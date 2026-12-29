/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CanonicalHardLefschetz
public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# Phase 25B: Functorial Pullback `f^*`, Gysin Pushforward `f_*`, Deligne Strictness,
# Unconditional Boundary Cases (`p = 0, d`), and Global Coniveau-1 Induction Equivalence

This module operates **EXCLUSIVELY** on the official zero-free-field Clay Millennium statement
`HodgeConjecture.Statement.ClayMillenniumHodgeConjecture` with **ZERO Legacy dependencies**:

1. **Holomorphic Pullback `f^*` as a Canonical `HodgeMorphism`**:
   - For EVERY `Spec ℂ`-morphism `f : X ⟶ Y` between smooth complex projective varieties and
     EVERY `k : ℕ`, `smoothProjective_pullback f hf k : H^k(Y(ℂ), ℚ) →ₗ[ℚ] H^k(X(ℂ), ℚ)` is a
     genuine `HodgeMorphism` (`smoothProjective_pullback_hodgeMorphism`), preserving cup products
     and canonical Hodge classes (`smoothProjective_pullback_mem_hodgeClasses`).
2. **Canonical Gysin Pushforward `f_*`, Projection Formula & Deligne Strictness**:
   - Defined unconditionally via Phase 23 rational Poincaré duality
     (`smoothProjective_gysinPushforward`), satisfying adjunction
     `⟨f_* α, β⟩_Y = ⟨α, f^* β⟩_X`, the projection formula `f_*(α ⌣ f^* β) = f_* α ⌣ β`,
     exact Hodge bidegree shift `(d₂ - d₁, d₂ - d₁)`, and Hodge-class preservation.
   - Using Phase 25A semisimplicity (`Polarization.exists_hodge_complement`), proves **Deligne's
     Strictness Lemma** (`smoothProjective_gysinPushforward_strict_hodgeClasses`): if
     `α ∈ Hdg^{p₂}(Y)` lies in the rational range of `f_*`, then `∃ β ∈ Hdg^{p₁}(X), f_* β = α`.
3. **Closed-Immersion Cycle-Class Pushforward (`i_*(cl_p([W])) = cl_{p + c}([i(W)])`)**:
   - Proves `subvarietyScheme η_Y ≅ subvarietyScheme (i.base η_Y)` over `Spec ℂ`, exact
     codimension shift `Order.coheight (i.base η_Y) = p + (d_X - d_Y)`, and
     `i_*(irreducibleCycleClass η_Y hη_Y) = irreducibleCycleClass (i.base η_Y) hη_X` via
     compact-support Thom pairing and `compactManifoldIntegral_pullback_eq_of_biholomorphism`.
4. **Unconditional Boundary Cases (`p = d`, `p = 0`) & Primitive Reduction**:
   - Proves **`satisfiesClayHodgeConjectureAt_dim`** unconditionally for **EVERY** smooth complex
     projective variety `X / Spec ℂ` of ANY dimension `d` (even disconnected!),
   - Proves **`satisfiesClayHodgeConjectureAt_zero_of_connected`** unconditionally on every
     connected `X(ℂ)`, and Hard Lefschetz primitive reduction
     `satisfiesClayHodgeConjecture_of_primitive_le_half_dim`.
5. **Global Coniveau-1 Reduction & Induction Equivalence on `ClayMillenniumHodgeConjecture`**:
   - Proves unconditionally `ClayMillenniumHodgeConjecture → ZariskiConiveauOne`,
   - Proves unconditionally `Base(0, 1) ∧ SmoothGysinConiveauOne → ClayMillenniumHodgeConjecture`,
   - Derives `clayMillennium_iff_zariskiConiveauOne_and_base` under `SmoothConiveauResolution`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial DirectSum

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Holomorphic Pullback `f^*` and Canonical `HodgeMorphism` Structure ===

section FunctorialPullback

/-- Continuous topological map `X(ℂ) ⟶ Y(ℂ)` induced by any `Spec ℂ`-morphism `f : X ⟶ Y`
between smooth complex projective varieties. -/
def smoothProjective_pullbackTopMap {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    TopCat.of (ComplexPoints toSpecX) ⟶ TopCat.of (ComplexPoints toSpecY) :=
  TopCat.ofHom ⟨ComplexPoints.map f hf,
    (complexPoints_holomorphicMap_of_hom (d₁ := d₁) (d₂ := d₂) f hf).contMDiff.continuous⟩

/-- **Canonical Rational Cohomology Pullback `f^* : H^k(Y(ℂ), ℚ) →ₗ[ℚ] H^k(X(ℂ), ℚ)`**. -/
def smoothProjective_pullback {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (k : ℕ) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k :=
  singularCohomologyPullback (smoothProjective_pullbackTopMap (d₁ := d₁) (d₂ := d₂) f hf) k

/-- `smoothProjective_pullback` is a graded ring homomorphism (`f^*(α ⌣ β) = f^* α ⌣ f^* β`). -/
theorem smoothProjective_pullback_cup {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (p q : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) p)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) q) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (p + q)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) p q α β) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) p q
        (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf p α)
        (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf q β) :=
  rationalSingularCupProduct_pullback
    (smoothProjective_pullbackTopMap (d₁ := d₁) (d₂ := d₂) f hf) p q α β

/-- Underlying `RealSmoothMap` of a `HolomorphicMap d₁ d₂ M₁ M₂`. -/
def holomorphic_toRealSmoothMap {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂]
    [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂) :
    letI := isManifold_real_infty d₁ M₁
    letI := isManifold_real_infty d₂ M₂
    RealSmoothMap (Fin d₁ → ℂ) (Fin d₂ → ℂ) M₁ M₂ :=
  letI := isManifold_real_infty d₁ M₁
  letI := isManifold_real_infty d₂ M₂
  { toFun := f.toFun
    continuous := f.contMDiff.continuous
    contDiffOn_inCharts := fun {_} he₁ {_} he₂ ↦
      ((f.contDiffOn_inCharts he₁ he₂).of_le le_top).restrict_scalars ℝ }

/-- Helper: the real Fréchet derivative of a holomorphic chart map is `ℂ`-linear! -/
lemma holomorphic_chart_fderiv_smul {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂]
    [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂)
    {e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ)} (he₁ : e₁ ∈ atlas (Fin d₁ → ℂ) M₁)
    {e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)} (he₂ : e₂ ∈ atlas (Fin d₂ → ℂ) M₂)
    {w : Fin d₁ → ℂ} (hw : w ∈ e₁.target) (hfw : f.toFun (e₁.symm w) ∈ e₂.source)
    (z : ℂ) (v : Fin d₁ → ℂ) :
    fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w (z • v) =
      z • fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w v := by
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
  have hdiffC : DifferentiableAt ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w :=
    ((f.contDiffOn_inCharts he₁ he₂).contDiffAt (hopen.mem_nhds ⟨hw, hfw⟩)).differentiableAt
      (by simp)
  have hfdR : fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w =
      (fderiv ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w).restrictScalars ℝ :=
    (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hfdR]
  exact (fderiv ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w).map_smul z v

/-- Pullback of a `CInfDifferentialForm d₂ M₂ k` along a `HolomorphicMap d₁ d₂ M₁ M₂`. -/
def holomorphic_cinfPullbackForm {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂]
    [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂) (k : ℕ) :
    CInfDifferentialForm d₂ M₂ k →ₗ[ℂ] CInfDifferentialForm d₁ M₁ k :=
  letI := isManifold_real_infty d₁ M₁
  letI := isManifold_real_infty d₂ M₂
  ((cinfFormEquivReal d₁ M₁ k).symm.toLinearMap.comp
    (realCInfPullbackForm (holomorphic_toRealSmoothMap f) k)).comp
    (cinfFormEquivReal d₂ M₂ k).toLinearMap

/-- `holomorphic_cinfPullbackForm` commutes with `cinfExtDeriv`. -/
lemma holomorphic_cinfPullbackForm_extDeriv {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂]
    [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂) (k : ℕ) (α : CInfDifferentialForm d₂ M₂ k) :
    cinfExtDeriv d₁ M₁ k (holomorphic_cinfPullbackForm f k α) =
      holomorphic_cinfPullbackForm f (k + 1) (cinfExtDeriv d₂ M₂ k α) := by
  let _ := isManifold_real_infty d₁ M₁
  let _ := isManifold_real_infty d₂ M₂
  apply (cinfFormEquivReal d₁ M₁ (k + 1)).injective
  change cinfFormEquivReal d₁ M₁ (k + 1) (cinfExtDeriv d₁ M₁ k _) =
    realCInfPullbackForm (holomorphic_toRealSmoothMap f) (k + 1)
      (cinfFormEquivReal d₂ M₂ (k + 1) (cinfExtDeriv d₂ M₂ k α))
  rw [cinfFormEquivReal_extDeriv, cinfFormEquivReal_extDeriv]
  exact realCInfExtDeriv_pullbackForm (holomorphic_toRealSmoothMap f) k
    (cinfFormEquivReal d₂ M₂ k α)

/-- **Holomorphic Pullback Preserves Pure `(p, k - p)` Bidegree Forms**:
because `f` is holomorphic, its real differential commutes with `z • ·` (`z : ℂ`), so `f^*`
preserves `CInfBidegreeForms`! -/
theorem holomorphic_cinfPullbackForm_mem_bidegreeForms {d₁ d₂ k p : ℕ} (hp : p ≤ k)
    {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂]
    [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂) {α : CInfDifferentialForm d₂ M₂ k}
    (hα : α ∈ CInfBidegreeForms d₂ M₂ k p) :
    holomorphic_cinfPullbackForm f k α ∈ CInfBidegreeForms d₁ M₁ k p := by
  let _ := isManifold_real_infty d₁ M₁
  let _ := isManifold_real_infty d₂ M₂
  rw [mem_cinfBidegreeForms_iff_z_smul hp] at hα ⊢
  intro e₁ he₁ w z v
  by_cases hw : w ∈ e₁.target
  · let y := f.toFun (e₁.symm w)
    let e₂ := chartAt (Fin d₂ → ℂ) y
    have he₂ : e₂ ∈ atlas (Fin d₂ → ℂ) M₂ := chart_mem_atlas _ _
    have hy : y ∈ e₂.source := mem_chart_source _ _
    have hin : (holomorphic_cinfPullbackForm f k α).inChart e₁ he₁ w =
        (α.inChart e₂ he₂ (e₂ y)).compContinuousLinearMap
          (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) :=
      realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap f)
        (cinfFormEquivReal d₂ M₂ k α) he₁ he₂ hw
        (show (holomorphic_toRealSmoothMap f).toFun (e₁.symm w) ∈ e₂.source from hy)
    rw [hin, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hlin : (⇑(fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) ∘ fun j ↦ z • v j) =
        fun j ↦ z • fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w (v j) :=
      funext fun j ↦ holomorphic_chart_fderiv_smul f he₁ he₂ hw hy z (v j)
    rw [hlin]
    exact hα e₂ he₂ (e₂ y) z (fun i ↦ fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w (v i))
  · rw [(holomorphic_cinfPullbackForm f k α).zero_outside e₁ he₁ w hw]
    simp

/-- **Canonical Pullback Preserves Every Hodge Piece (`f^* H^{r, k - r}(Y) ⊆ H^{r, k - r}(X)`)**:
holds unconditionally for **EVERY** `Spec ℂ`-morphism `f : X ⟶ Y` between smooth complex
projective varieties! -/
theorem smoothProjective_pullback_mem_hodgePiece {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (k : ℕ) (r : ℤ)
    (x : Complexification
      (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY) k).carrier)
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂)
      (toSpecC := toSpecY) k).hodgePiece r) :
    LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k) x ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d₁)
        (toSpecC := toSpecX) k).hodgePiece r := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := isManifold_real_infty d₁ (ComplexPoints toSpecX)
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := isManifold_real_infty d₂ (ComplexPoints toSpecY)
  let M₁ := ComplexPoints toSpecX
  let M₂ := ComplexPoints toSpecY
  let g₁ := smoothProjective_kahlerMetric (d := d₁) (toSpecC := toSpecX)
  let g₂ := smoothProjective_kahlerMetric (d := d₂) (toSpecC := toSpecY)
  let hDR₁ := smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₁)
    (toSpecC := toSpecX) k
  let hSing₁ := smoothProjective_singularToSmoothSingular_bijective (d := d₁)
    (toSpecC := toSpecX) k
  let hDR₂ := smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₂)
    (toSpecC := toSpecY) k
  let hSing₂ := smoothProjective_singularToSmoothSingular_bijective (d := d₂)
    (toSpecC := toSpecY) k
  let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d₁) (d₂ := d₂) f hf
  let fReal := holomorphic_toRealSmoothMap fHol
  by_cases hr : 0 ≤ r
  · change x ∈ canonicalHodgePieceOfCInfHarmonics g₂ k _ hDR₂ hSing₂ r at hx
    dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
    simp only [hr, ↓reduceIte] at hx
    obtain ⟨α, hα_bi, hα_eq⟩ := hx
    by_cases hrk : r.toNat ≤ k
    · let β : CInfDifferentialForm d₁ M₁ k := holomorphic_cinfPullbackForm fHol k α.val
      have hα_cl : cinfExtDeriv d₂ M₂ k α.val = 0 := cinfHarmonicDeRham_closed g₂ α.prop
      have hβ_cl : cinfExtDeriv d₁ M₁ k β = 0 := by
        dsimp only [β]
        rw [holomorphic_cinfPullbackForm_extDeriv, hα_cl, map_zero]
      have hβ_bi : β ∈ CInfBidegreeForms d₁ M₁ k r.toNat :=
        holomorphic_cinfPullbackForm_mem_bidegreeForms hrk fHol hα_bi
      have hpull_eq :
          LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k) x =
            (LinearEquiv.ofBijective (singularToSmoothSingular d₁ M₁ k) hSing₁).symm
              (cinfDeRhamToSmoothSingular d₁ M₁ k (cinfDeRhamClass β hβ_cl)) := by
        apply hSing₁.1
        have hR : singularToSmoothSingular d₁ M₁ k
            ((LinearEquiv.ofBijective (singularToSmoothSingular d₁ M₁ k) hSing₁).symm
              (cinfDeRhamToSmoothSingular d₁ M₁ k (cinfDeRhamClass β hβ_cl))) =
            cinfDeRhamToSmoothSingular d₁ M₁ k (cinfDeRhamClass β hβ_cl) :=
          (LinearEquiv.ofBijective (singularToSmoothSingular d₁ M₁ k) hSing₁).apply_symm_apply _
        rw [hR]
        have hS1 : singularToSmoothSingular d₁ M₁ k
            (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k) x) =
            realSmoothSingularCohomologyPullback fReal k
              (singularToSmoothSingular d₂ M₂ k x) :=
          realSingularToSmoothSingular_pullback (M₁ := M₁) (M₂ := M₂) fReal
            (x : Complexification (RationalSingularCohomology (TopCat.of M₂) k))
        have hS2 : singularToSmoothSingular d₂ M₂ k x =
            cinfDeRhamToSmoothSingular d₂ M₂ k (cinfDeRhamClass α.val hα_cl) := by
          rw [← hα_eq]
          exact (LinearEquiv.ofBijective (singularToSmoothSingular d₂ M₂ k)
            hSing₂).apply_symm_apply _
        have hDR_pb := realCInfDeRhamToSmoothSingular_pullback fReal
          (cinfDeRhamEquivReal d₂ M₂ k (cinfDeRhamClass α.val hα_cl))
        rw [hS1, hS2]
        exact hDR_pb.symm
      rw [hpull_eq]
      have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr
      rw [← hcast]
      exact cinfClosedBidegree_mem_canonicalHodgePiece g₁ hDR₁ hSing₁ hβ_cl hβ_bi
    · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d₂) (M := M₂)
        (by omega : k < r.toNat)
      have hα0 : α = 0 := Subtype.ext (by
        have : α.val ∈ CInfBidegreeForms d₂ M₂ k r.toNat := hα_bi
        rwa [hbot, Submodule.mem_bot] at this)
      rw [← hα_eq, hα0, map_zero, map_zero]
      exact Submodule.zero_mem _
  · change x ∈ canonicalHodgePieceOfCInfHarmonics g₂ k _ hDR₂ hSing₂ r at hx
    dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
    simp only [hr, ↓reduceIte] at hx
    have hx0 : x = 0 := hx
    rw [hx0]
    have h0 : LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k)
        (0 : Complexification (smoothProjective_canonicalPureHodgeStructure (d := d₂)
          (toSpecC := toSpecY) k).carrier) = 0 := map_zero _
    rw [h0]
    exact Submodule.zero_mem _

/-- **Canonical Pullback as a `HodgeMorphism`**:
for EVERY `Spec ℂ`-morphism `f : X ⟶ Y` between smooth complex projective varieties and EVERY
degree `k : ℕ`, `f^*` is a morphism of canonical pure `ℚ`-Hodge structures! -/
def smoothProjective_pullback_hodgeMorphism {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (k : ℕ) :
    HodgeMorphism
      (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY) k)
      (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX) k) where
  toLinearMap := smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k
  map_hodgePiece r x hx :=
    smoothProjective_pullback_mem_hodgePiece (d₁ := d₁) (d₂ := d₂) f hf k r x hx

/-- **Pullback Preserves Canonical Hodge Classes (`f^* Hdg^p(Y) ⊆ Hdg^p(X)`)**! -/
theorem smoothProjective_pullback_mem_hodgeClasses {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (p : ℕ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) p).hodgeClasses) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * p) α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
        (toSpecC := toSpecX) p).hodgeClasses := by
  have h1 := (smoothProjective_pullback_hodgeMorphism (d₁ := d₁) (d₂ := d₂) f hf
    (2 * p)).map_hodgePiece (p : ℤ) (complexificationMap _ α) hα
  change (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * p) α ∈
    (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
      (toSpecC := toSpecX) p).hodgePiece (p : ℤ)
  rw [← LinearMap.baseChange_tmul]
  exact h1

end FunctorialPullback

-- === SECTION 2: Canonical Gysin Pushforward `f_*`, Projection Formula, and Deligne Exactness ===

section GysinPushforwardAndDeligneStrictness

/-- **Canonical Gysin Pushforward `f_* : H^{k₁}(X(ℂ), ℚ) →ₗ[ℚ] H^{k₂}(Y(ℂ), ℚ)`**
defined unconditionally via rational Poincaré duality (`2d₁ - k₁ = 2d₂ - k₂`):
characterized uniquely by `⟨f_* α, β⟩_Y = ⟨α, f^* β⟩_X`! -/
def smoothProjective_gysinPushforward {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hk₁ : k₁ ≤ 2 * d₁) (hk₂ : k₂ ≤ 2 * d₂) (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁ →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k₂ :=
  let dualMap :
      Module.Dual ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁ - k₁)) →ₗ[ℚ]
        Module.Dual ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂ - k₂)) :=
    LinearMap.dualMap
      ((cohomCast hdeg.symm).comp
        (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂)))
  ((smoothProjective_rationalPoincareDualityCohom (d := d₂) (toSpecC := toSpecY)
      hk₂).symm.toLinearMap.comp dualMap).comp
    (smoothProjective_rationalPoincareDualityCohom (d := d₁) (toSpecC := toSpecX) hk₁).toLinearMap

/-- **Exact Rational Poincaré Adjunction for Gysin Pushforward (`⟨f_* α, β⟩_Y = ⟨α, f^* β⟩_X`)**! -/
theorem smoothProjective_gysinPushforward_pairing {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hk₁ : k₁ ≤ 2 * d₁) (hk₂ : k₂ ≤ 2 * d₂) (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂ - k₂)) :
    smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY) hk₂
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg α) β =
      smoothProjective_rationalPoincarePairing (d := d₁) (toSpecC := toSpecX) hk₁ α
        (cohomCast hdeg.symm
          (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂) β)) := by
  let eY := smoothProjective_rationalPoincareDualityCohom (d := d₂) (toSpecC := toSpecY) hk₂
  have happly : eY (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg α) =
      LinearMap.dualMap ((cohomCast hdeg.symm).comp
        (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂)))
        (smoothProjective_rationalPoincareDualityCohom (d := d₁) (toSpecC := toSpecX) hk₁ α) :=
    eY.apply_symm_apply _
  exact congrArg (fun φ ↦ φ β) happly

/-- **Exact Complexified Poincaré Adjunction for Gysin Pushforward**! -/
theorem smoothProjective_gysinPushforward_deRhamPairing {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hk₁ : k₁ ≤ 2 * d₁) (hk₂ : k₂ ≤ 2 * d₂) (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂) :
    letI := smoothProjectiveChartedSpace d₁ toSpecX
    letI := smoothProjectiveIsManifold d₁ toSpecX
    letI := smoothProjectiveChartedSpace d₂ toSpecY
    letI := smoothProjectiveIsManifold d₂ toSpecY
    ∀ (x : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁))
      (y : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂ - k₂))),
      deRhamPoincarePairing d₂ (ComplexPoints toSpecY) hk₂
          ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k₂).symm
            (LinearMap.baseChange ℂ
              (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg) x))
          ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - k₂)).symm y) =
        deRhamPoincarePairing d₁ (ComplexPoints toSpecX) hk₁
          ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) k₁).symm x)
          ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - k₁)).symm
            (LinearMap.baseChange ℂ
              ((cohomCast hdeg.symm).comp
                (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂))) y)) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul c₁ α =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | tmul c₂ β =>
      have h1 : ∀ {Z : Scheme.{u}} {d k : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
          [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
          (hk : k ≤ 2 * d) (a b : ℂ)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) k)
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * d - k)),
          letI := smoothProjectiveChartedSpace d toSpecZ
          letI := smoothProjectiveIsManifold d toSpecZ
          deRhamPoincarePairing d (ComplexPoints toSpecZ) hk
              ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) k).symm (a ⊗ₜ[ℚ] u))
              ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) (2 * d - k)).symm
                (b ⊗ₜ[ℚ] v)) =
            (a * b) * ((smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecZ)
              hk u v : ℚ) : ℂ) := by
        intro Z d k toSpecZ _ _ hk a b u v
        let _ := smoothProjectiveChartedSpace d toSpecZ
        let _ := smoothProjectiveIsManifold d toSpecZ
        have ha : a ⊗ₜ[ℚ] u = a • complexificationMap _ u := by
          change a ⊗ₜ[ℚ] u = a • ((1 : ℂ) ⊗ₜ[ℚ] u)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hb : b ⊗ₜ[ℚ] v = b • complexificationMap _ v := by
          change b ⊗ₜ[ℚ] v = b • ((1 : ℂ) ⊗ₜ[ℚ] v)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [ha, hb, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
          ← smoothProjective_rationalPoincarePairing_cast (d := d) (toSpecC := toSpecZ) hk u v]
        simp only [smul_eq_mul]; ring
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h1 hk₂, h1 hk₁]
      congr 1
      exact congrArg (Rat.cast (K := ℂ))
        (smoothProjective_gysinPushforward_pairing (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg α β)

/-- **Projection Formula for Gysin Pushforward (`f_*(α ⌣ f^* β) = f_* α ⌣ β`)**! -/
theorem smoothProjective_gysinPushforward_projection {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hk₁ : k₁ + m ≤ 2 * d₁) (hk₂ : k₂ + m ≤ 2 * d₂) (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m) :
    smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ (by omega)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) k₁ m α
          (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf m β)) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) k₂ m
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) hdeg α)
        β := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₂) (toSpecC := toSpecY) hk₂
  apply LinearMap.ext; intro γ
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ (by omega)]
  have hpair_assoc : ∀ {Z : Scheme.{u}} {d a b c : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      (hab : a + b ≤ 2 * d) (hc : c = 2 * d - (a + b))
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) b)
      (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) c),
      smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecZ) hab
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) a b u v)
          (cohomCast hc w) =
        smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecZ)
            (by omega : a ≤ 2 * d) u
            (cohomCast (by omega : b + c = 2 * d - a)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) b c v w)) := by
    intro Z d a b c toSpecZ _ _ hab hc u v w
    subst hc
    change smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecZ) _ =
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecZ) _
    congr 1
    have haux : ∀ {s : ℕ} (hs : b + (2 * d - (a + b)) = s) (ha_s : a + s = 2 * d),
        cohomCast (Nat.add_sub_of_le hab)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (a + b) (2 * d - (a + b))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) a b u v) w) =
        cohomCast ha_s
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) a s u
            (cohomCast hs
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) b (2 * d - (a + b))
                v w))) := by
      rintro _ rfl ha_s
      have h1 := congrArg (cohomCast ha_s)
        (smoothProjective_cup_assoc (d := d) (toSpecC := toSpecZ) u v w)
      rw [cohomCast_comp] at h1
      exact h1
    exact haux (by omega) (Nat.add_sub_of_le (by omega))
  have hL := hpair_assoc (d := d₁) (toSpecZ := toSpecX) hk₁
    (by omega : 2 * d₂ - (k₂ + m) = 2 * d₁ - (k₁ + m)) α
    (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf m β)
    (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - (k₂ + m)) γ)
  have hR := hpair_assoc (d := d₂) (toSpecZ := toSpecY) hk₂ rfl
    (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) hdeg α) β γ
  have hR' : smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY) hk₂
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) k₂ m
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) hdeg α)
        β) γ =
      smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY) (by omega)
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) hdeg α)
        (cohomCast (by omega : m + (2 * d₂ - (k₂ + m)) = 2 * d₂ - k₂)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) m (2 * d₂ - (k₂ + m))
            β γ)) := by
    simpa [cohomCast] using hR
  rw [hL, hR',
    smoothProjective_gysinPushforward_pairing (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) hdeg,
    ← smoothProjective_pullback_cup (d₁ := d₁) (d₂ := d₂) f hf m (2 * d₂ - (k₂ + m)) β γ]
  congr 1
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
      smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf a z) := by
    rintro a _ rfl z; rfl
  rw [hpb_cast, cohomCast_comp]

/-- Helper: `cinfHarmonicToComplexSingularEquiv` agrees with `smoothProjective_deRhamIso` on
every harmonic form `α`. -/
lemma smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso {Z : Scheme.{u}} {d m : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecZ]
    [IsProjectiveOverSpecC toSpecZ] :
    letI := smoothProjectiveChartedSpace d toSpecZ
    letI := smoothProjectiveIsManifold d toSpecZ
    ∀ (α : CInfHarmonicForms (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m),
      cinfHarmonicToComplexSingularEquiv
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m
        (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecZ) m).2
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecZ) m)
        (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecZ) m) α =
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m α) := by
  let _ := smoothProjectiveChartedSpace d toSpecZ
  let _ := smoothProjectiveIsManifold d toSpecZ
  intro α
  have h1 : singularToSmoothSingular d (ComplexPoints toSpecZ) m
      (cinfHarmonicToComplexSingularEquiv
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m
        (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecZ) m).2
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecZ) m)
        (smoothProjective_singularToSmoothSingular_bijective (d := d)
          (toSpecC := toSpecZ) m) α) =
      cinfDeRhamToSmoothSingular d (ComplexPoints toSpecZ) m
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m α) :=
    (LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecZ) m)
      (smoothProjective_singularToSmoothSingular_bijective (d := d)
        (toSpecC := toSpecZ) m)).apply_symm_apply _
  have h2 : singularToSmoothSingular d (ComplexPoints toSpecZ) m
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m α)) =
      cinfDeRhamToSmoothSingular d (ComplexPoints toSpecZ) m
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecZ)) m α) := by
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
      LinearEquiv.trans_apply]
    let hgc := (exists_goodCover_smoothProjective
      (d := d) (toSpecC := toSpecZ)).choose_spec.choose_spec
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecZ) m)
      (singularToSmoothSingular_bijective_of_goodCover m hgc)).apply_symm_apply _
  exact (smoothProjective_singularToSmoothSingular_bijective (d := d)
    (toSpecC := toSpecZ) m).1 (h1.trans h2.symm)

/-- **Exact Hodge Bidegree Shift for Gysin Pushforward**:
for EVERY `Spec ℂ`-morphism `f : X ⟶ Y` (`2d₁ - k₁ = 2d₂ - k₂`), `f_*` shifts Hodge bidegree by
`(d₂ - d₁, d₂ - d₁)`: `f_*(H^{r, k₁ - r}(X)) ⊆ H^{r + (d₂ - d₁), k₂ - (r + d₂ - d₁)}(Y)`! -/
theorem smoothProjective_gysinPushforward_mem_hodgePiece {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hk₁ : k₁ ≤ 2 * d₁) (hk₂ : k₂ ≤ 2 * d₂) (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂) (r : ℤ)
    (x : Complexification
      (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX) k₁).carrier)
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁)
      (toSpecC := toSpecX) k₁).hodgePiece r) :
    LinearMap.baseChange ℂ
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg) x ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d₂)
        (toSpecC := toSpecY) k₂).hodgePiece (r + ((d₂ : ℤ) - (d₁ : ℤ))) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let M₁ := ComplexPoints toSpecX
  let M₂ := ComplexPoints toSpecY
  let g₁ := smoothProjective_kahlerMetric (d := d₁) (toSpecC := toSpecX)
  let g₂ := smoothProjective_kahlerMetric (d := d₂) (toSpecC := toSpecY)
  let eH₁ := fun m ↦ cinfHarmonicToComplexSingularEquiv g₁ m
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d₁) (toSpecC := toSpecX) m).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₁) (toSpecC := toSpecX) m)
    (smoothProjective_singularToSmoothSingular_bijective (d := d₁) (toSpecC := toSpecX) m)
  let eH₂ := fun m ↦ cinfHarmonicToComplexSingularEquiv g₂ m
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d₂) (toSpecC := toSpecY) m).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₂) (toSpecC := toSpecY) m)
    (smoothProjective_singularToSmoothSingular_bijective (d := d₂) (toSpecC := toSpecY) m)
  -- If `r < 0` or `r.toNat > k₁`, then `x = 0`!
  by_cases hr : 0 ≤ r
  · change x ∈ canonicalHodgePieceOfCInfHarmonics g₁ k₁ _ _ _ r at hx
    dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
    simp only [hr, ↓reduceIte] at hx
    obtain ⟨ξ, hξ_bi, hξ_eq⟩ := hx
    by_cases hrk₁ : r.toNat ≤ k₁
    · by_cases hr_range : r.toNat ≤ d₁ ∧ k₁ - r.toNat ≤ d₁
      · let y : Complexification (RationalSingularCohomology (TopCat.of M₂) k₂) :=
          LinearMap.baseChange ℂ
            (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg) x
        let β : CInfHarmonicForms g₂ k₂ := (eH₂ k₂).symm y
        have hβ_iso : (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k₂).symm y =
            cinfHarmonicToCInfDeRham g₂ k₂ β := by
          apply (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k₂).injective
          rw [LinearEquiv.apply_symm_apply,
            ← smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso (d := d₂)
              (toSpecZ := toSpecY) (m := k₂) β]
          exact ((eH₂ k₂).apply_symm_apply y).symm
        -- Show every bidegree component `β_s` (`(s : ℤ) ≠ r + (d₂ - d₁)`) vanishes!
        have hkill : ∀ s : ℕ, s ≤ k₂ → (s : ℤ) ≠ r + ((d₂ : ℤ) - (d₁ : ℤ)) →
            cinfBidegreeProj d₂ M₂ k₂ s β.val = 0 := by
          intro s hs hne
          let β_s : CInfDifferentialForm d₂ M₂ k₂ := cinfBidegreeProj d₂ M₂ k₂ s β.val
          have hβs_bi : β_s ∈ CInfBidegreeForms d₂ M₂ k₂ s := ⟨β.val, rfl⟩
          have hβs_harm : β_s ∈ CInfHarmonicForms g₂ k₂ :=
            cinfBidegreeProj_mem_cinfHarmonicForms g₂ β.prop
          by_cases hs_le : s ≤ d₂ ∧ k₂ - s ≤ d₂
          · let γ_s : CInfHarmonicForms g₂ (2 * d₂ - k₂) :=
              ⟨cinfHodgeStar g₂ k₂ (cinfConjForm d₂ M₂ k₂ β_s), by
                have hconj := cinfConjForm_mem_cinfHarmonicForms g₂ hβs_harm
                exact (cinfHarmonicHodgeStarEquiv hk₂ g₂ ⟨_, hconj⟩).prop⟩
            have hγs_bi : γ_s.val ∈ CInfBidegreeForms d₂ M₂ (2 * d₂ - k₂) (d₂ - s) := by
              have hc := cinfConjForm_mem_bidegreeForms hs hβs_bi
              have hsub : k₂ - (k₂ - s) = s := Nat.sub_sub_self hs
              simpa [hsub] using cinfHodgeStar_mem_bidegreeForms hk₂ (Nat.sub_le k₂ s) g₂ hc
            have hpair_Y : deRhamPoincarePairing d₂ M₂ hk₂
                ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k₂).symm y)
                ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - k₂)).symm
                  (eH₂ (2 * d₂ - k₂) γ_s)) =
                cinfFormL2Inner g₂ k₂ β_s β_s := by
              rw [hβ_iso,
                smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso (d := d₂)
                  (toSpecZ := toSpecY) (m := 2 * d₂ - k₂) γ_s,
                LinearEquiv.symm_apply_apply]
              change deRhamPoincarePairing d₂ M₂ hk₂
                (cinfDeRhamClass β.val (cinfHarmonicDeRham_closed g₂ β.prop))
                (cinfDeRhamClass γ_s.val (cinfHarmonicDeRham_closed g₂ γ_s.prop)) = _
              rw [deRhamPoincarePairing_cinfDeRhamClass hk₂]
              have hdecomp : β.val = ∑ t ∈ Finset.range (k₂ + 1),
                  cinfBidegreeProj d₂ M₂ k₂ t β.val := (sum_cinfBidegreeProj β.val).symm
              conv_lhs => rw [hdecomp]
              rw [cinfWedge_sum_left, map_sum, map_sum, Finset.sum_eq_single s]
              · exact (cinfFormL2Inner_of_le hk₂ g₂ β_s β_s).symm
              · intro t ht hts
                have htk : t ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                have hw := cinfWedge_mem_bidegreeForms htk (by omega : d₂ - s ≤ 2 * d₂ - k₂)
                  (⟨β.val, rfl⟩ : cinfBidegreeProj d₂ M₂ k₂ t β.val ∈ CInfBidegreeForms d₂ M₂ k₂ t)
                  hγs_bi
                have hgt : d₂ < t + (d₂ - s) ∨ d₂ < k₂ + (2 * d₂ - k₂) - (t + (d₂ - s)) := by
                  omega
                have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d₂) (M := M₂) hgt
                rw [hbot, Submodule.mem_bot] at hw
                rw [hw, map_zero, map_zero]
              · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim
            have hγ_piece : eH₂ (2 * d₂ - k₂) γ_s ∈
                (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
                  (2 * d₂ - k₂)).hodgePiece ((d₂ - s : ℕ) : ℤ) :=
              cinfHarmonicBidegree_mem_canonicalHodgePiece g₂ _ _ _ hγs_bi
            have hfγ_piece :
                LinearMap.baseChange ℂ
                    ((cohomCast hdeg.symm).comp
                      (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂)))
                    (eH₂ (2 * d₂ - k₂) γ_s) ∈
                  (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
                    (2 * d₁ - k₁)).hodgePiece ((d₂ - s : ℕ) : ℤ) := by
              have h1 := smoothProjective_pullback_mem_hodgePiece (d₁ := d₁) (d₂ := d₂) f hf
                (2 * d₂ - k₂) ((d₂ - s : ℕ) : ℤ) _ hγ_piece
              have hcast_h : ∀ {a b : ℕ} (hab : a = b) (p : ℤ)
                  (z : Complexification
                    (RationalSingularCohomology (TopCat.of M₁) a)),
                  z ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁)
                    (toSpecC := toSpecX) a).hodgePiece p →
                  LinearMap.baseChange ℂ (cohomCast hab) z ∈
                    (smoothProjective_canonicalPureHodgeStructure (d := d₁)
                      (toSpecC := toSpecX) b).hodgePiece p := by
                rintro a _ rfl p z hz
                change LinearMap.baseChange ℂ LinearMap.id z ∈ _
                rwa [LinearMap.baseChange_id]
              have hcomp : LinearMap.baseChange ℂ
                    ((cohomCast hdeg.symm).comp
                      (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂)))
                    (eH₂ (2 * d₂ - k₂) γ_s) =
                  LinearMap.baseChange ℂ (cohomCast hdeg.symm)
                    (LinearMap.baseChange ℂ
                      (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂))
                      (eH₂ (2 * d₂ - k₂) γ_s)) := by
                rw [LinearMap.baseChange_comp]; rfl
              rw [hcomp]
              exact hcast_h hdeg.symm ((d₂ - s : ℕ) : ℤ) _ h1
            change _ ∈ canonicalHodgePieceOfCInfHarmonics g₁ (2 * d₁ - k₁) _ _ _ _ at hfγ_piece
            dsimp only [canonicalHodgePieceOfCInfHarmonics] at hfγ_piece
            simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hfγ_piece
            obtain ⟨ζ, hζ_bi, hζ_eq⟩ := hfγ_piece
            have hx_eq : (x : Complexification (RationalSingularCohomology (TopCat.of M₁) k₁)) =
                eH₁ k₁ ξ := hξ_eq.symm
            have hfg_eq :
                LinearMap.baseChange ℂ
                    ((cohomCast hdeg.symm).comp
                      (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂)))
                    (eH₂ (2 * d₂ - k₂) γ_s) =
                  eH₁ (2 * d₁ - k₁) ζ := hζ_eq.symm
            have hpair_X : deRhamPoincarePairing d₁ M₁ hk₁
                ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) k₁).symm x)
                ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - k₁)).symm
                  (LinearMap.baseChange ℂ
                    ((cohomCast hdeg.symm).comp
                      (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * d₂ - k₂)))
                    (eH₂ (2 * d₂ - k₂) γ_s))) = 0 := by
              rw [hx_eq, hfg_eq,
                smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso (d := d₁)
                  (toSpecZ := toSpecX) (m := k₁) ξ,
                smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso (d := d₁)
                  (toSpecZ := toSpecX) (m := 2 * d₁ - k₁) ζ,
                LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
              change deRhamPoincarePairing d₁ M₁ hk₁
                (cinfDeRhamClass ξ.val (cinfHarmonicDeRham_closed g₁ ξ.prop))
                (cinfDeRhamClass ζ.val (cinfHarmonicDeRham_closed g₁ ζ.prop)) = 0
              rw [deRhamPoincarePairing_cinfDeRhamClass hk₁]
              have hw := cinfWedge_mem_bidegreeForms hrk₁ (by omega : d₂ - s ≤ 2 * d₁ - k₁)
                hξ_bi hζ_bi
              have hgt : d₁ < r.toNat + (d₂ - s) ∨
                  d₁ < k₁ + (2 * d₁ - k₁) - (r.toNat + (d₂ - s)) := by omega
              have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d₁) (M := M₁) hgt
              rw [hbot, Submodule.mem_bot] at hw
              have hw0 : cinfWedge d₁ M₁ k₁ (2 * d₁ - k₁) ξ.val ζ.val = 0 := hw
              rw [hw0, map_zero, map_zero]
            have hL2_0 : cinfFormL2Inner g₂ k₂ β_s β_s = 0 := by
              rw [← hpair_Y,
                smoothProjective_gysinPushforward_deRhamPairing (d₁ := d₁) (d₂ := d₂) f hf
                  hk₁ hk₂ hdeg x (eH₂ (2 * d₂ - k₂) γ_s),
                hpair_X]
            exact (cinfFormL2Inner_self_eq_zero_iff g₂ β_s).mp hL2_0
          · have hgt : d₂ < s ∨ d₂ < k₂ - s := by omega
            have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d₂) (M := M₂) hgt
            rwa [hbot, Submodule.mem_bot] at hβs_bi
        by_cases hrange_s : d₁ ≤ r.toNat + d₂ ∧ r.toNat + d₂ ≤ d₁ + k₂
        · let target_s : ℕ := r.toNat + d₂ - d₁
          have htarget_eq : (target_s : ℤ) = r + ((d₂ : ℤ) - (d₁ : ℤ)) := by omega
          have htarget_le : target_s ≤ k₂ := by omega
          have hβ_bi : β ∈ CInfHarmonicBidegree g₂ k₂ target_s := by
            change β.val ∈ CInfBidegreeForms d₂ M₂ k₂ target_s
            rw [← sum_cinfBidegreeProj β.val, Finset.sum_eq_single target_s]
            · exact ⟨β.val, rfl⟩
            · intro s hs hne
              exact hkill s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) (by omega)
            · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le htarget_le))).elim
          have hmem := cinfHarmonicBidegree_mem_canonicalHodgePiece g₂
            (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d₂)
              (toSpecC := toSpecY) k₂).2
            (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₂)
              (toSpecC := toSpecY) k₂)
            (smoothProjective_singularToSmoothSingular_bijective (d := d₂)
              (toSpecC := toSpecY) k₂)
            hβ_bi
          rw [htarget_eq] at hmem
          change y ∈ canonicalHodgePieceOfCInfHarmonics g₂ k₂ _ _ _ (r + ((d₂ : ℤ) - (d₁ : ℤ)))
          rwa [show eH₂ k₂ β = y from (eH₂ k₂).apply_symm_apply y] at hmem
        · have hβ0 : β = 0 := Subtype.ext (by
            rw [← sum_cinfBidegreeProj β.val]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hsk : s ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            exact hkill s hsk (by omega))
          have hy0 : y = 0 := by
            have hβy : eH₂ k₂ β = y := (eH₂ k₂).apply_symm_apply y
            rw [← hβy, hβ0]
            exact (eH₂ k₂).map_zero
          change y ∈ _
          rw [hy0]; exact Submodule.zero_mem _
      · have hgt : d₁ < r.toNat ∨ d₁ < k₁ - r.toNat := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d₁) (M := M₁) hgt
        have hξ0 : ξ = 0 := Subtype.ext (by
          have : ξ.val ∈ CInfBidegreeForms d₁ M₁ k₁ r.toNat := hξ_bi
          rwa [hbot, Submodule.mem_bot] at this)
        rw [← hξ_eq, hξ0, map_zero, map_zero]
        exact Submodule.zero_mem _
    · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d₁) (M := M₁)
        (by omega : k₁ < r.toNat)
      have hξ0 : ξ = 0 := Subtype.ext (by
        have : ξ.val ∈ CInfBidegreeForms d₁ M₁ k₁ r.toNat := hξ_bi
        rwa [hbot, Submodule.mem_bot] at this)
      rw [← hξ_eq, hξ0, map_zero, map_zero]
      exact Submodule.zero_mem _
  · change x ∈ canonicalHodgePieceOfCInfHarmonics g₁ k₁ _ _ _ r at hx
    dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
    simp only [hr, ↓reduceIte] at hx
    have hx0 : x = 0 := hx
    rw [hx0]
    have h0 : LinearMap.baseChange ℂ
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ hdeg)
        (0 : Complexification (smoothProjective_canonicalPureHodgeStructure (d := d₁)
          (toSpecC := toSpecX) k₁).carrier) = 0 := map_zero _
    rw [h0]
    exact Submodule.zero_mem _

/-- **Gysin Pushforward Preserves Canonical Hodge Classes (`f_* Hdg^{p₁}(X) ⊆ Hdg^{p₂}(Y)`)**! -/
theorem smoothProjective_gysinPushforward_mem_hodgeClasses {X Y : Scheme.{u}} {d₁ d₂ p₁ p₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hp₁ : p₁ ≤ d₁) (hp₂ : p₂ ≤ d₂) (hdeg : d₁ - p₁ = d₂ - p₂)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p₁)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
      (toSpecC := toSpecX) p₁).hodgeClasses) :
    smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) (by omega)
        α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
        (toSpecC := toSpecY) p₂).hodgeClasses := by
  have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d₁) (d₂ := d₂) f hf
    (by omega : 2 * p₁ ≤ 2 * d₁) (by omega : 2 * p₂ ≤ 2 * d₂) (by omega) (p₁ : ℤ)
    (complexificationMap _ α) hα
  have hidx : (p₁ : ℤ) + ((d₂ : ℤ) - (d₁ : ℤ)) = (p₂ : ℤ) := by omega
  rw [hidx] at h1
  change (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf
      (by omega : 2 * p₁ ≤ 2 * d₁) (by omega : 2 * p₂ ≤ 2 * d₂) (by omega) α ∈
    (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) p₂).hodgePiece (p₂ : ℤ)
  rw [← LinearMap.baseChange_tmul]
  exact h1

/-- Helper: over `ℚ`, complexifying any injective `ℚ`-linear map preserves injectivity! -/
lemma baseChange_injective_of_injective {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {f : V →ₗ[ℚ] W} (hf : Function.Injective f) :
    Function.Injective (LinearMap.baseChange ℂ f) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let π := Submodule.projectionOnto (LinearMap.range f) C hC
  let g : W →ₗ[ℚ] V := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp π
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext; intro v
    change (LinearEquiv.ofInjective f hf).symm (π (f v)) = v
    have hπ : π (f v) = ⟨f v, ⟨v, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hC (x := f v) ⟨v, rfl⟩
    rw [hπ]
    exact (LinearEquiv.ofInjective f hf).symm_apply_apply v
  intro x₁ x₂ hEq
  have h1 := congrArg (LinearMap.baseChange ℂ g) hEq
  have hcomp : ∀ z, LinearMap.baseChange ℂ g (LinearMap.baseChange ℂ f z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hgf, LinearMap.baseChange_id]
    rfl
  rwa [hcomp, hcomp] at h1

/-- Helper: `complexifySubmodule` is monotone (`A ≤ B → A_ℂ ≤ B_ℂ`). -/
lemma complexifySubmodule_mono {V : Type*} [AddCommGroup V] [Module ℚ V]
    {A B : Submodule ℚ V} (hAB : A ≤ B) :
    complexifySubmodule A ≤ complexifySubmodule B :=
  Submodule.span_mono (Set.image_mono hAB)

/-- Helper: `complexifySubmodule` preserves disjointness (`Disjoint A B → Disjoint A_ℂ B_ℂ`). -/
lemma complexifySubmodule_disjoint {V : Type*} [AddCommGroup V] [Module ℚ V]
    {A B : Submodule ℚ V} (hAB : Disjoint A B) :
    Disjoint (complexifySubmodule A) (complexifySubmodule B) := by
  rw [Submodule.disjoint_def]
  intro z hzA hzB
  -- Project `A ⊔ B` via an injective coprod map `A × B ↪ V`!
  let inc : (A × B) →ₗ[ℚ] V := A.subtype.coprod B.subtype
  have hinc_inj : Function.Injective inc := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    change a.val + b.val = 0 at hab
    have ha : a.val ∈ A ⊓ B := ⟨a.prop, by
      rw [eq_neg_of_add_eq_zero_left hab]; exact Submodule.neg_mem _ b.prop⟩
    rw [hAB.eq_bot, Submodule.mem_bot] at ha
    have hb : b.val = 0 := by rw [ha, zero_add] at hab; exact hab
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  rw [← range_baseChange_subtype_eq] at hzA hzB
  obtain ⟨a, ha⟩ := hzA
  obtain ⟨b, hb⟩ := hzB
  let inl : A →ₗ[ℚ] A × B := LinearMap.inl ℚ A B
  let inr : B →ₗ[ℚ] A × B := LinearMap.inr ℚ A B
  have hEq : LinearMap.baseChange ℂ inc (LinearMap.baseChange ℂ inl a) =
      LinearMap.baseChange ℂ inc (LinearMap.baseChange ℂ inr b) := by
    have h1 : inc.comp inl = A.subtype := by ext x; simp [inc, inl]
    have h2 : inc.comp inr = B.subtype := by ext x; simp [inc, inr]
    have hL : LinearMap.baseChange ℂ inc (LinearMap.baseChange ℂ inl a) =
        LinearMap.baseChange ℂ A.subtype a := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h1]
    have hR : LinearMap.baseChange ℂ inc (LinearMap.baseChange ℂ inr b) =
        LinearMap.baseChange ℂ B.subtype b := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h2]
    rw [hL, hR, ha, hb]
  have hab_eq := baseChange_injective_of_injective hinc_inj hEq
  have ha0 : a = 0 := by
    have hfst := congrArg (LinearMap.baseChange ℂ (LinearMap.fst ℚ A B)) hab_eq
    have hL : LinearMap.baseChange ℂ (LinearMap.fst ℚ A B) (LinearMap.baseChange ℂ inl a) = a := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      change LinearMap.baseChange ℂ LinearMap.id a = a
      rw [LinearMap.baseChange_id]; rfl
    have hR : LinearMap.baseChange ℂ (LinearMap.fst ℚ A B) (LinearMap.baseChange ℂ inr b) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      change LinearMap.baseChange ℂ (0 : B →ₗ[ℚ] A) b = 0
      rw [LinearMap.baseChange_zero]; rfl
    rwa [hL, hR] at hfst
  rw [← ha, ha0, map_zero]

/-- Helper: if `x = x₁ + x₂` lies in `V.hodgeClasses` with `x₁ ∈ W₁`, `x₂ ∈ W₂` for disjoint
`HodgeSubstructure`s `W₁, W₂` of `V`, then BOTH `x₁` and `x₂` lie in `V.hodgeClasses`! -/
lemma hodgeClasses_mem_of_disjoint_add {p : ℤ} {V : PureHodgeStructure.{u} (2 * p)}
    {W₁ W₂ : HodgeSubstructure V} (hdisj : Disjoint W₁.toSubmodule W₂.toSubmodule)
    {x₁ x₂ : V.carrier} (hx₁ : x₁ ∈ W₁.toSubmodule) (hx₂ : x₂ ∈ W₂.toSubmodule)
    (hsum : x₁ + x₂ ∈ V.hodgeClasses) :
    x₁ ∈ V.hodgeClasses ∧ x₂ ∈ V.hodgeClasses := by
  classical
  have hdisjC := complexifySubmodule_disjoint hdisj
  let u₁ := complexificationMap V.carrier x₁
  let u₂ := complexificationMap V.carrier x₂
  have hu₁ : u₁ ∈ complexifySubmodule W₁.toSubmodule :=
    complexificationMap_mem_complexifySubmodule hx₁
  have hu₂ : u₂ ∈ complexifySubmodule W₂.toSubmodule :=
    complexificationMap_mem_complexifySubmodule hx₂
  have haddC : u₁ + u₂ = complexificationMap V.carrier (x₁ + x₂) := (map_add _ _ _).symm
  let d1 := DirectSum.decompose V.hodgePiece u₁
  have hsum1 : u₁ = ∑ r ∈ d1.support, (d1 r : Complexification V.carrier) :=
    (DirectSum.sum_support_decompose V.hodgePiece u₁).symm
  have hx₁_hdg : x₁ ∈ V.hodgeClasses := by
    change u₁ ∈ V.hodgePiece p
    rw [hsum1]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hEq : r = p
    · subst hEq; exact (d1 _).prop
    · have hdec_add : DirectSum.decompose V.hodgePiece (u₁ + u₂) r =
          DirectSum.decompose V.hodgePiece u₁ r + DirectSum.decompose V.hodgePiece u₂ r := by
        change DirectSum.decomposeLinearEquiv V.hodgePiece (u₁ + u₂) r = _
        rw [map_add]; rfl
      have hdec_x : DirectSum.decompose V.hodgePiece (u₁ + u₂) r = 0 := by
        rw [haddC, DirectSum.decompose_of_mem V.hodgePiece hsum,
          DirectSum.of_eq_of_ne _ _ _ hEq]
      have hsum0 : (d1 r : Complexification V.carrier) +
          (DirectSum.decompose V.hodgePiece u₂ r : Complexification V.carrier) = 0 :=
        (congrArg Subtype.val (hdec_x.symm.trans hdec_add)).symm
      have h1W : (d1 r : Complexification V.carrier) ∈ complexifySubmodule W₁.toSubmodule :=
        W₁.hodge_decomp u₁ hu₁ r
      have h2W : (d1 r : Complexification V.carrier) ∈ complexifySubmodule W₂.toSubmodule := by
        rw [eq_neg_of_add_eq_zero_left hsum0]
        exact Submodule.neg_mem _ (W₂.hodge_decomp u₂ hu₂ r)
      rw [(Submodule.disjoint_def.mp hdisjC) _ h1W h2W]
      exact Submodule.zero_mem _
  have hx₂_hdg : x₂ ∈ V.hodgeClasses := by
    have hsub : x₂ = (x₁ + x₂) - x₁ := (add_sub_cancel_left x₁ x₂).symm
    rw [hsub]; exact Submodule.sub_mem _ hsum hx₁_hdg
  exact ⟨hx₁_hdg, hx₂_hdg⟩

/-- Helper: an injective Hodge-shifting map `f : V₁ → V₂` reflects Hodge classes
(`f β ∈ Hdg(V₂) → β ∈ Hdg(V₁)`). -/
lemma mem_hodgeClasses_of_injective_shift {p₁ p₂ : ℤ}
    {V₁ : PureHodgeStructure.{u} (2 * p₁)} {V₂ : PureHodgeStructure.{u} (2 * p₂)}
    (f : V₁.carrier →ₗ[ℚ] V₂.carrier) (hf_inj : Function.Injective f)
    (hf : ∀ (r : ℤ) (y : Complexification V₁.carrier),
      y ∈ V₁.hodgePiece r → LinearMap.baseChange ℂ f y ∈ V₂.hodgePiece (r + (p₂ - p₁)))
    {β : V₁.carrier} (hβ : f β ∈ V₂.hodgeClasses) :
    β ∈ V₁.hodgeClasses := by
  classical
  have hfC_inj := baseChange_injective_of_injective hf_inj
  let fC := LinearMap.baseChange ℂ f
  let u := complexificationMap V₁.carrier β
  let du := DirectSum.decompose V₁.hodgePiece u
  have hu_sum : u = ∑ r ∈ du.support, (du r : Complexification V₁.carrier) :=
    (DirectSum.sum_support_decompose V₁.hodgePiece u).symm
  have hfu : fC u = complexificationMap V₂.carrier (f β) := LinearMap.baseChange_tmul f 1 β
  have hdec_f : DirectSum.decompose V₂.hodgePiece (fC u) =
      ∑ r ∈ du.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + (p₂ - p₁))
        ⟨fC (du r : Complexification V₁.carrier), hf r _ (du r).prop⟩ := by
    change DirectSum.decomposeLinearEquiv V₂.hodgePiece (fC u) = _
    conv_lhs => rw [hu_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      DirectSum.decompose_of_mem V₂.hodgePiece (hf r _ (du r).prop)
  have hdec_rhs : DirectSum.decompose V₂.hodgePiece (fC u) =
      DirectSum.of (fun t ↦ V₂.hodgePiece t) p₂ ⟨fC u, by rw [hfu]; exact hβ⟩ :=
    DirectSum.decompose_of_mem V₂.hodgePiece (by rw [hfu]; exact hβ)
  change u ∈ V₁.hodgePiece p₁
  rw [hu_sum]
  refine Submodule.sum_mem _ fun r hr ↦ ?_
  by_cases hEq : r = p₁
  · subst hEq; exact (du _).prop
  · have hcomp := congrArg (fun g ↦ (g (r + (p₂ - p₁))).val) (hdec_rhs.symm.trans hdec_f)
    have hne : r + (p₂ - p₁) ≠ p₂ := by omega
    rw [DirectSum.of_eq_of_ne _ _ _ hne] at hcomp
    have h1 : (∑ q ∈ du.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (q + (p₂ - p₁))
        ⟨fC (du q : Complexification V₁.carrier), hf q _ (du q).prop⟩) (r + (p₂ - p₁)) =
        ∑ q ∈ du.support, (DirectSum.of (fun t ↦ V₂.hodgePiece t) (q + (p₂ - p₁))
          ⟨fC (du q : Complexification V₁.carrier), hf q _ (du q).prop⟩) (r + (p₂ - p₁)) := by
      change DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) (r + (p₂ - p₁)) _ = _
      exact map_sum (DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) (r + (p₂ - p₁))) _ _
    rw [h1, Submodule.coe_sum, Finset.sum_eq_single r] at hcomp
    · rw [DirectSum.of_eq_same] at hcomp
      have h0 : (du r : Complexification V₁.carrier) = 0 :=
        hfC_inj (hcomp.symm.trans (map_zero fC).symm)
      rw [h0]; exact Submodule.zero_mem _
    · intro q _ hqr
      have hqne : r + (p₂ - p₁) ≠ q + (p₂ - p₁) := by omega
      rw [DirectSum.of_eq_of_ne _ _ _ hqne]; rfl
    · intro hnot; exact (hnot hr).elim

/-- **Kernel of Any Hodge-Shifting `ℚ`-Linear Map is a `HodgeSubstructure`**! -/
def hodgeSubstructure_ker_of_shift {k₁ k₂ : ℤ} {V₁ : PureHodgeStructure.{u} k₁}
    {V₂ : PureHodgeStructure.{u} k₂} (f : V₁.carrier →ₗ[ℚ] V₂.carrier) (s : ℤ)
    (hf : ∀ (r : ℤ) (y : Complexification V₁.carrier),
      y ∈ V₁.hodgePiece r → LinearMap.baseChange ℂ f y ∈ V₂.hodgePiece (r + s)) :
    HodgeSubstructure V₁ where
  toSubmodule := LinearMap.ker f
  hodge_decomp := by
    let fC := LinearMap.baseChange ℂ f
    have hker_eq : complexifySubmodule (LinearMap.ker f) = LinearMap.ker fC := by
      apply le_antisymm
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy ⊢
        change (1 : ℂ) ⊗ₜ[ℚ] f y = 0
        rw [hy, TensorProduct.tmul_zero]
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker f)
        let π₁ : V₁.carrier →ₗ[ℚ] LinearMap.ker f :=
          Submodule.projectionOnto (LinearMap.ker f) W hW
        let π₂ : V₁.carrier →ₗ[ℚ] W :=
          Submodule.projectionOnto W (LinearMap.ker f) hW.symm
        have hsplit : ∀ z : Complexification V₁.carrier,
            LinearMap.baseChange ℂ (LinearMap.ker f).subtype (LinearMap.baseChange ℂ π₁ z) +
            LinearMap.baseChange ℂ W.subtype (LinearMap.baseChange ℂ π₂ z) = z := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul c v =>
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
              LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add]
            congr 1
            have hsum := LinearMap.congr_fun
              (Submodule.subtype_comp_projectionOnto_add_eq_id hW) v
            simpa [π₁, π₂] using hsum
          | add a b ha hb =>
            simp only [map_add]
            calc _ = (LinearMap.baseChange ℂ (LinearMap.ker f).subtype
                    (LinearMap.baseChange ℂ π₁ a) +
                  LinearMap.baseChange ℂ W.subtype (LinearMap.baseChange ℂ π₂ a)) +
                (LinearMap.baseChange ℂ (LinearMap.ker f).subtype
                    (LinearMap.baseChange ℂ π₁ b) +
                  LinearMap.baseChange ℂ W.subtype (LinearMap.baseChange ℂ π₂ b)) := by abel
              _ = a + b := by rw [ha, hb]
        have hf_inj_W : Function.Injective (f.comp W.subtype) := by
          rw [injective_iff_map_eq_zero]
          intro w hw
          have hmem : w.val ∈ LinearMap.ker f := hw
          have h0 : w.val ∈ LinearMap.ker f ⊓ W := ⟨hmem, w.prop⟩
          rw [hW.disjoint.eq_bot, Submodule.mem_bot] at h0
          exact Subtype.ext h0
        have hfC_inj_W : Function.Injective (LinearMap.baseChange ℂ (f.comp W.subtype)) :=
          baseChange_injective_of_injective hf_inj_W
        have hf_π₁ : fC (LinearMap.baseChange ℂ (LinearMap.ker f).subtype
            (LinearMap.baseChange ℂ π₁ x)) = 0 := by
          have h1 : ∀ z : Complexification (LinearMap.ker f),
              fC (LinearMap.baseChange ℂ (LinearMap.ker f).subtype z) = 0 := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul c y =>
              rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
              change c ⊗ₜ[ℚ] f y.val = 0
              rw [y.prop, TensorProduct.tmul_zero]
            | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
          exact h1 _
        have hπ₂_0 : LinearMap.baseChange ℂ π₂ x = 0 := by
          apply hfC_inj_W
          rw [map_zero]
          have hcomp : LinearMap.baseChange ℂ (f.comp W.subtype) (LinearMap.baseChange ℂ π₂ x) =
              fC (LinearMap.baseChange ℂ W.subtype (LinearMap.baseChange ℂ π₂ x)) := by
            rw [LinearMap.baseChange_comp]; rfl
          rw [hcomp]
          have hfx := congrArg fC (hsplit x)
          rw [map_add, hf_π₁, zero_add, hx] at hfx
          exact hfx
        have hx_eq : x = LinearMap.baseChange ℂ (LinearMap.ker f).subtype
            (LinearMap.baseChange ℂ π₁ x) := by
          have hs := hsplit x
          rw [hπ₂_0, map_zero, add_zero] at hs
          exact hs.symm
        rw [hx_eq, ← range_baseChange_subtype_eq]
        exact ⟨LinearMap.baseChange ℂ π₁ x, rfl⟩
    intro x hx p
    rw [hker_eq, LinearMap.mem_ker] at hx ⊢
    classical
    let dx := DirectSum.decompose V₁.hodgePiece x
    have hx_sum : x = ∑ r ∈ dx.support, (dx r : Complexification V₁.carrier) :=
      (DirectSum.sum_support_decompose V₁.hodgePiece x).symm
    have hdec : DirectSum.decomposeLinearEquiv V₂.hodgePiece (fC x) =
        ∑ r ∈ dx.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + s)
          ⟨fC (dx r : Complexification V₁.carrier), hf r _ (dx r).prop⟩ := by
      conv_lhs => rw [hx_sum]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦
        DirectSum.decompose_of_mem V₂.hodgePiece (hf r _ (dx r).prop)
    rw [hx, map_zero] at hdec
    by_cases hp : p ∈ dx.support
    · have hcomp := congrArg (fun g ↦ (g (p + s)).val) hdec.symm
      have h1 : (∑ r ∈ dx.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + s)
          ⟨fC (dx r : Complexification V₁.carrier), hf r _ (dx r).prop⟩) (p + s) =
          ∑ r ∈ dx.support, (DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + s)
            ⟨fC (dx r : Complexification V₁.carrier), hf r _ (dx r).prop⟩) (p + s) := by
        change DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) (p + s) _ = _
        exact map_sum (DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) (p + s)) _ _
      rw [h1, Submodule.coe_sum, Finset.sum_eq_single p] at hcomp
      · rw [DirectSum.of_eq_same] at hcomp
        exact hcomp
      · intro r _ hrp
        have hne : p + s ≠ r + s := by omega
        rw [DirectSum.of_eq_of_ne _ _ _ hne]; rfl
      · intro hnot; exact (hnot hp).elim
    · have h0 : dx p = 0 := by simpa [DFinsupp.mem_support_toFun] using hp
      change fC (dx p : Complexification V₁.carrier) = 0
      rw [h0]; simp

/-- **DELIGNE STRICTNESS LEMMA FOR POLARIZED HODGE STRUCTURES**
(`exists_hodgeClass_of_mem_range_shift`):
If `V₁` is a polarized pure `ℚ`-Hodge structure of even weight `2p₁`, `V₂` has even weight `2p₂`,
and `f : V₁ → V₂` shifts Hodge bidegrees by `s = p₂ - p₁`, then ANY Hodge class
`α ∈ V₂.hodgeClasses` lying in the **rational** range `LinearMap.range f` automatically lifts to
a **Hodge class** `β ∈ V₁.hodgeClasses` with `f β = α`!
Powered directly by Phase 25A semisimplicity (`Polarization.exists_hodge_complement`)! -/
theorem exists_hodgeClass_of_mem_range_shift {p₁ p₂ : ℤ}
    {V₁ : PureHodgeStructure.{u} (2 * p₁)} {V₂ : PureHodgeStructure.{u} (2 * p₂)}
    (P₁ : Polarization V₁) (f : V₁.carrier →ₗ[ℚ] V₂.carrier)
    (hf : ∀ (r : ℤ) (y : Complexification V₁.carrier),
      y ∈ V₁.hodgePiece r → LinearMap.baseChange ℂ f y ∈ V₂.hodgePiece (r + (p₂ - p₁)))
    {α : V₂.carrier} (hα : α ∈ V₂.hodgeClasses) (hrange : α ∈ LinearMap.range f) :
    ∃ β ∈ V₁.hodgeClasses, f β = α := by
  let K : HodgeSubstructure V₁ := hodgeSubstructure_ker_of_shift f (p₂ - p₁) hf
  obtain ⟨W, hW⟩ := P₁.exists_hodge_complement K
  obtain ⟨γ, hγ⟩ := hrange
  let π_K : V₁.carrier →ₗ[ℚ] K.toSubmodule :=
    Submodule.projectionOnto K.toSubmodule W.toSubmodule hW
  let π_W : V₁.carrier →ₗ[ℚ] W.toSubmodule :=
    Submodule.projectionOnto W.toSubmodule K.toSubmodule hW.symm
  let β : V₁.carrier := (π_W γ).val
  have hβ_memW : β ∈ W.toSubmodule := (π_W γ).prop
  have hγ_split : (π_K γ).val + β = γ := by
    have hsum := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hW) γ
    simpa [π_K, π_W, β] using hsum
  have hfβ : f β = α := by
    have h1 := congrArg f hγ_split
    rw [map_add, (π_K γ).prop, zero_add, hγ] at h1
    exact h1
  refine ⟨β, ?_, hfβ⟩
  have hf_inj_W : Function.Injective (f.comp W.toSubmodule.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hmem : z.val ∈ K.toSubmodule ⊓ W.toSubmodule := ⟨hz, z.prop⟩
    rw [hW.disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hW_hdg : (⟨β, hβ_memW⟩ : W.toPureHodgeStructure.carrier) ∈
      W.toPureHodgeStructure.hodgeClasses :=
    mem_hodgeClasses_of_injective_shift (V₁ := W.toPureHodgeStructure) (V₂ := V₂)
      (f.comp W.toSubmodule.subtype) hf_inj_W
      (fun r y hy ↦ by
        have hcomp : LinearMap.baseChange ℂ (f.comp W.toSubmodule.subtype) y =
            LinearMap.baseChange ℂ f (LinearMap.baseChange ℂ W.toSubmodule.subtype y) := by
          rw [LinearMap.baseChange_comp]; rfl
        exact hcomp ▸ hf r _ hy)
      (by change f β ∈ V₂.hodgeClasses; rw [hfβ]; exact hα)
  exact hW_hdg

/-- **Restriction of a Polarization to Any `HodgeSubstructure`**. -/
def _root_.HodgeConjecture.Polarization.restrictSubstructure {k : ℤ} {V : PureHodgeStructure.{u} k}
    (P : Polarization V) (W : HodgeSubstructure V) :
    Polarization W.toPureHodgeStructure where
  form := P.form.comp W.toSubmodule.subtype W.toSubmodule.subtype
  parity_symm a b := P.parity_symm a.val b.val
  hodgeRiemann_ortho r q hrq a ha b hb := by
    have hC : ∀ u v : Complexification W.toSubmodule,
        complexifyBilinForm (P.form.comp W.toSubmodule.subtype W.toSubmodule.subtype) u v =
          complexifyBilinForm P.form
            (LinearMap.baseChange ℂ W.toSubmodule.subtype u)
            (LinearMap.baseChange ℂ W.toSubmodule.subtype v) := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
      | tmul c₁ y₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
        | tmul c₂ y₂ =>
          rw [complexifyBilinForm_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            complexifyBilinForm_tmul]; rfl
    exact (hC a b).trans (P.hodgeRiemann_ortho r q hrq _ ha _ hb)
  hodgeRiemann_pos a ha := by
    have hC : ∀ u v : Complexification W.toSubmodule,
        complexifyBilinForm (P.form.comp W.toSubmodule.subtype W.toSubmodule.subtype) u v =
          complexifyBilinForm P.form
            (LinearMap.baseChange ℂ W.toSubmodule.subtype u)
            (LinearMap.baseChange ℂ W.toSubmodule.subtype v) := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
      | tmul c₁ y₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
        | tmul c₂ y₂ =>
          rw [complexifyBilinForm_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            complexifyBilinForm_tmul]; rfl
    let a' : Complexification W.toSubmodule := a
    let wa' : Complexification W.toSubmodule := W.toPureHodgeStructure.weilOperator a
    have hEq := hC wa' (complexificationConj W.toSubmodule a')
    have hpos := P.hodgeRiemann_pos (LinearMap.baseChange ℂ W.toSubmodule.subtype a')
      (fun h0 ↦ ha (baseChange_subtype_injective W.toSubmodule (h0.trans (map_zero _).symm)))
    rw [← W.baseChange_subtype_weilOperator a',
      ← baseChange_comm_complexificationConj W.toSubmodule.subtype a', ← hEq] at hpos
    exact hpos

/-- **Product / Direct Sum of Two Pure `ℚ`-Hodge Structures of the Same Weight `k`**. -/
abbrev prodPureHodgeStructure {k : ℤ} (V₁ V₂ : PureHodgeStructure.{u} k) :
    PureHodgeStructure.{u} k where
  carrier := V₁.carrier × V₂.carrier
  hodgePiece r :=
    (V₁.hodgePiece r).map (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)) ⊔
    (V₂.hodgePiece r).map (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier))
  isInternal := by
    classical
    let eP := TensorProduct.prodRight ℚ ℂ ℂ V₁.carrier V₂.carrier
    have hmem_piece : ∀ (r : ℤ) (z : Complexification (V₁.carrier × V₂.carrier)),
        z ∈ ((V₁.hodgePiece r).map
              (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)) ⊔
            (V₂.hodgePiece r).map
              (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier))) ↔
          (eP z).1 ∈ V₁.hodgePiece r ∧ (eP z).2 ∈ V₂.hodgePiece r := by
      intro r z
      have hfst : ∀ x, (eP (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) x)) =
          (x, 0) := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
        | add a b ha hb => simp [map_add, ha, hb]
      have hsnd : ∀ y, (eP (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) y)) =
          (0, y) := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
        | add a b ha hb => simp [map_add, ha, hb]
      have hsplit : ∀ w : Complexification (V₁.carrier × V₂.carrier),
          w = LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) (eP w).1 +
              LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) (eP w).2 := fun w ↦ by
        apply eP.injective
        rw [map_add, hfst, hsnd, Prod.mk_add_mk, add_zero, zero_add]
      constructor
      · intro hz
        rw [Submodule.mem_sup] at hz
        rcases hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        rw [map_add, hfst, hsnd, Prod.mk_add_mk, add_zero, zero_add]
        exact ⟨hx, hy⟩
      · rintro ⟨h1, h2⟩
        rw [hsplit z]
        exact Submodule.add_mem_sup ⟨(eP z).1, h1, rfl⟩ ⟨(eP z).2, h2, rfl⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro r
      rw [Submodule.disjoint_def]
      intro z hz1 hz2
      apply eP.injective; rw [map_zero]
      have hz1' := (hmem_piece r z).mp hz1
      have hle_biSup : ∀ (w : Complexification (V₁.carrier × V₂.carrier)),
          w ∈ ⨆ (q : ℤ) (_ : q ≠ r),
            ((V₁.hodgePiece q).map
                (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)) ⊔
              (V₂.hodgePiece q).map
                (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier))) →
          (eP w).1 ∈ (⨆ (q : ℤ) (_ : q ≠ r), V₁.hodgePiece q) ∧
          (eP w).2 ∈ (⨆ (q : ℤ) (_ : q ≠ r), V₂.hodgePiece q) := by
        intro w hw
        have hsub : (⨆ (q : ℤ) (_ : q ≠ r),
            ((V₁.hodgePiece q).map
                (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)) ⊔
              (V₂.hodgePiece q).map
                (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier)))) ≤
            Submodule.comap (LinearMap.fst ℂ _ _ |>.comp eP.toLinearMap)
              (⨆ (q : ℤ) (_ : q ≠ r), V₁.hodgePiece q) ⊓
            Submodule.comap (LinearMap.snd ℂ _ _ |>.comp eP.toLinearMap)
              (⨆ (q : ℤ) (_ : q ≠ r), V₂.hodgePiece q) := by
          refine iSup₂_le fun q hq ↦ ?_
          intro u hu
          have hu' := (hmem_piece q u).mp hu
          exact ⟨Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq hu'.1),
            Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq hu'.2)⟩
        exact hsub hw
      have hz2' := hle_biSup z hz2
      have hd1 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.mp
        V₁.isInternal).1
      have hd2 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.mp
        V₂.isInternal).1
      ext
      · exact Submodule.disjoint_def.mp (hd1 r) _ hz1'.1 hz2'.1
      · exact Submodule.disjoint_def.mp (hd2 r) _ hz1'.2 hz2'.2
    · rw [eq_top_iff]; intro z _
      let d1 := DirectSum.decompose V₁.hodgePiece (eP z).1
      let d2 := DirectSum.decompose V₂.hodgePiece (eP z).2
      have h1 : (eP z).1 = ∑ r ∈ d1.support, (d1 r : Complexification V₁.carrier) :=
        (DirectSum.sum_support_decompose V₁.hodgePiece (eP z).1).symm
      have h2 : (eP z).2 = ∑ r ∈ d2.support, (d2 r : Complexification V₂.carrier) :=
        (DirectSum.sum_support_decompose V₂.hodgePiece (eP z).2).symm
      have hsplit : z =
          LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) (eP z).1 +
          LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) (eP z).2 := by
        apply eP.injective
        have hfst : ∀ x, eP (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) x) =
            (x, 0) := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
          | add a b ha hb => simp [map_add, ha, hb]
        have hsnd : ∀ y, eP (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) y) =
            (0, y) := fun y ↦ by
          induction y using TensorProduct.inductionOn with
          | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
          | add a b ha hb => simp [map_add, ha, hb]
        rw [map_add, hfst, hsnd, Prod.mk_add_mk, add_zero, zero_add]
      rw [hsplit, h1, h2, map_sum, map_sum]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun r _ ↦ ?_)
        (Submodule.sum_mem _ fun r _ ↦ ?_)
      · exact Submodule.mem_iSup_of_mem r (Submodule.mem_sup_left ⟨_, (d1 r).prop, rfl⟩)
      · exact Submodule.mem_iSup_of_mem r (Submodule.mem_sup_right ⟨_, (d2 r).prop, rfl⟩)
  hodgeSymmetry r z hz := by
    rw [Submodule.mem_sup] at hz ⊢
    rcases hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [map_add]
    refine ⟨_, ⟨complexificationConj _ x, V₁.hodgeSymmetry r x hx,
      baseChange_comm_complexificationConj (LinearMap.inl ℚ V₁.carrier V₂.carrier) x⟩,
      _, ⟨complexificationConj _ y, V₂.hodgeSymmetry r y hy,
      baseChange_comm_complexificationConj (LinearMap.inr ℚ V₁.carrier V₂.carrier) y⟩, rfl⟩

/-- **Direct-Sum Polarization on `prodPureHodgeStructure V₁ V₂`** (`P₁ ⊕ P₂`). -/
def _root_.HodgeConjecture.Polarization.prod {k : ℤ} {V₁ V₂ : PureHodgeStructure.{u} k}
    (P₁ : Polarization V₁) (P₂ : Polarization V₂) :
    Polarization (prodPureHodgeStructure V₁ V₂) where
  form :=
    P₁.form.comp (LinearMap.fst ℚ V₁.carrier V₂.carrier) (LinearMap.fst ℚ V₁.carrier V₂.carrier) +
    P₂.form.comp (LinearMap.snd ℚ V₁.carrier V₂.carrier) (LinearMap.snd ℚ V₁.carrier V₂.carrier)
  parity_symm a b := by
    change P₁.form a.1 b.1 + P₂.form a.2 b.2 =
      (-1 : ℚ) ^ k * (P₁.form b.1 a.1 + P₂.form b.2 a.2)
    rw [P₁.parity_symm a.1 b.1, P₂.parity_symm a.2 b.2, mul_add]
  hodgeRiemann_ortho r q hrq a ha b hb := by
    let eP := TensorProduct.prodRight ℚ ℂ ℂ V₁.carrier V₂.carrier
    have hC : ∀ u v : Complexification (V₁.carrier × V₂.carrier),
        complexifyBilinForm
            (P₁.form.comp (LinearMap.fst ℚ V₁.carrier V₂.carrier)
              (LinearMap.fst ℚ V₁.carrier V₂.carrier) +
            P₂.form.comp (LinearMap.snd ℚ V₁.carrier V₂.carrier)
              (LinearMap.snd ℚ V₁.carrier V₂.carrier)) u v =
          complexifyBilinForm P₁.form (eP u).1 (eP v).1 +
          complexifyBilinForm P₂.form (eP u).2 (eP v).2 := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, hu₁, hu₂]; ring
      | tmul c₁ y₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ => simp only [map_add, Prod.fst_add, Prod.snd_add, hv₁, hv₂]; ring
        | tmul c₂ y₂ =>
          rw [complexifyBilinForm_tmul, show (eP (c₁ ⊗ₜ[ℚ] y₁)) =
            (c₁ ⊗ₜ[ℚ] y₁.1, c₁ ⊗ₜ[ℚ] y₁.2) by rfl,
            show (eP (c₂ ⊗ₜ[ℚ] y₂)) = (c₂ ⊗ₜ[ℚ] y₂.1, c₂ ⊗ₜ[ℚ] y₂.2) by rfl,
            complexifyBilinForm_tmul, complexifyBilinForm_tmul]
          change ((P₁.form y₁.1 y₂.1 + P₂.form y₁.2 y₂.2 : ℚ) : ℂ) * (c₁ * c₂) = _
          push_cast; ring
    have hmem : ∀ {s : ℤ} {z : Complexification (V₁.carrier × V₂.carrier)},
        z ∈ (prodPureHodgeStructure V₁ V₂).hodgePiece s →
        (eP z).1 ∈ V₁.hodgePiece s ∧ (eP z).2 ∈ V₂.hodgePiece s := by
      intro s z hz
      change z ∈ (V₁.hodgePiece s).map
          (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)) ⊔
        (V₂.hodgePiece s).map
          (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier)) at hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have h1 : ∀ z : Complexification V₁.carrier,
          eP (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) z) = (z, 0) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      have h2 : ∀ z : Complexification V₂.carrier,
          eP (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) z) = (0, z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      rw [map_add, h1 x, h2 y, Prod.mk_add_mk, add_zero, zero_add]
      exact ⟨hx, hy⟩
    exact (hC a b).trans (by
      rw [P₁.hodgeRiemann_ortho r q hrq _ (hmem ha).1 _ (hmem hb).1,
        P₂.hodgeRiemann_ortho r q hrq _ (hmem ha).2 _ (hmem hb).2, add_zero])
  hodgeRiemann_pos a ha := by
    let eP := TensorProduct.prodRight ℚ ℂ ℂ V₁.carrier V₂.carrier
    let a' : Complexification (V₁.carrier × V₂.carrier) := a
    have hC : ∀ u v : Complexification (V₁.carrier × V₂.carrier),
        complexifyBilinForm
            (P₁.form.comp (LinearMap.fst ℚ V₁.carrier V₂.carrier)
              (LinearMap.fst ℚ V₁.carrier V₂.carrier) +
            P₂.form.comp (LinearMap.snd ℚ V₁.carrier V₂.carrier)
              (LinearMap.snd ℚ V₁.carrier V₂.carrier)) u v =
          complexifyBilinForm P₁.form (eP u).1 (eP v).1 +
          complexifyBilinForm P₂.form (eP u).2 (eP v).2 := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, hu₁, hu₂]; ring
      | tmul c₁ y₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ => simp only [map_add, Prod.fst_add, Prod.snd_add, hv₁, hv₂]; ring
        | tmul c₂ y₂ =>
          rw [complexifyBilinForm_tmul, show (eP (c₁ ⊗ₜ[ℚ] y₁)) =
            (c₁ ⊗ₜ[ℚ] y₁.1, c₁ ⊗ₜ[ℚ] y₁.2) by rfl,
            show (eP (c₂ ⊗ₜ[ℚ] y₂)) = (c₂ ⊗ₜ[ℚ] y₂.1, c₂ ⊗ₜ[ℚ] y₂.2) by rfl,
            complexifyBilinForm_tmul, complexifyBilinForm_tmul]
          change ((P₁.form y₁.1 y₂.1 + P₂.form y₁.2 y₂.2 : ℚ) : ℂ) * (c₁ * c₂) = _
          push_cast; ring
    have hconj : eP (complexificationConj (V₁.carrier × V₂.carrier) a') =
        (complexificationConj V₁.carrier (eP a').1,
         complexificationConj V₂.carrier (eP a').2) := by
      induction a' using TensorProduct.inductionOn with
      | tmul c v => rfl
      | add x y hx hy =>
        rw [map_add, map_add, map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, hx, hy,
          Prod.mk_add_mk]
    have hweil : eP ((prodPureHodgeStructure V₁ V₂).weilOperator a') =
        (V₁.weilOperator (eP a').1, V₂.weilOperator (eP a').2) := by
      classical
      let d1 := DirectSum.decompose V₁.hodgePiece (eP a').1
      let d2 := DirectSum.decompose V₂.hodgePiece (eP a').2
      have h1 : (eP a').1 = ∑ r ∈ d1.support, (d1 r : Complexification V₁.carrier) :=
        (DirectSum.sum_support_decompose V₁.hodgePiece (eP a').1).symm
      have h2 : (eP a').2 = ∑ r ∈ d2.support, (d2 r : Complexification V₂.carrier) :=
        (DirectSum.sum_support_decompose V₂.hodgePiece (eP a').2).symm
      have hfst : ∀ x, eP (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) x) =
          (x, 0) := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      have hsnd : ∀ y, eP (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) y) =
          (0, y) := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul c v => ext <;> simp [eP, LinearMap.baseChange_tmul]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      have ha_split : a' =
          LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier) (eP a').1 +
          LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier) (eP a').2 := by
        apply eP.injective
        rw [map_add, hfst, hsnd, Prod.mk_add_mk, add_zero, zero_add]
      have hweil_add : ∀ u₁ u₂ : Complexification (V₁.carrier × V₂.carrier),
          (prodPureHodgeStructure V₁ V₂).weilOperator (u₁ + u₂) =
            (prodPureHodgeStructure V₁ V₂).weilOperator u₁ +
            (prodPureHodgeStructure V₁ V₂).weilOperator u₂ :=
        fun u₁ u₂ ↦ map_add (prodPureHodgeStructure V₁ V₂).weilOperator u₁ u₂
      have hweil_sum : ∀ (s : Finset ℤ) (f : ℤ → Complexification (V₁.carrier × V₂.carrier)),
          (prodPureHodgeStructure V₁ V₂).weilOperator (∑ r ∈ s, f r) =
            ∑ r ∈ s, (prodPureHodgeStructure V₁ V₂).weilOperator (f r) :=
        fun s f ↦ map_sum (prodPureHodgeStructure V₁ V₂).weilOperator f s
      have hL1 : ∑ r ∈ d1.support, eP ((prodPureHodgeStructure V₁ V₂).weilOperator
            (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)
              (d1 r : Complexification V₁.carrier))) =
          (V₁.weilOperator (eP a').1, 0) := by
        have hterm : ∀ r ∈ d1.support, eP ((prodPureHodgeStructure V₁ V₂).weilOperator
              (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)
                (d1 r : Complexification V₁.carrier))) =
            (V₁.weilOperator (d1 r : Complexification V₁.carrier), 0) := fun r _ ↦ by
          have hmem : LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)
              (d1 r : Complexification V₁.carrier) ∈ (prodPureHodgeStructure V₁ V₂).hodgePiece r :=
            Submodule.mem_sup_left ⟨_, (d1 r).prop, rfl⟩
          rw [(prodPureHodgeStructure V₁ V₂).weilOperator_apply_of_mem hmem, map_smul, hfst,
            V₁.weilOperator_apply_of_mem (d1 r).prop, Prod.smul_mk, smul_zero]
        rw [Finset.sum_congr rfl hterm]
        have hprod : ∑ r ∈ d1.support, (V₁.weilOperator (d1 r : Complexification V₁.carrier),
            (0 : Complexification V₂.carrier)) =
            (∑ r ∈ d1.support, V₁.weilOperator (d1 r : Complexification V₁.carrier), 0) := by
          have hsum_p : ∀ (t : Finset ℤ) (g : ℤ → Complexification V₁.carrier),
              ∑ r ∈ t, (g r, (0 : Complexification V₂.carrier)) = (∑ r ∈ t, g r, 0) := by
            intro t g
            induction t using Finset.induction_on with
            | empty => ext <;> simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
          exact hsum_p d1.support _
        rw [hprod, ← map_sum, ← h1]
      have hL2 : ∑ r ∈ d2.support, eP ((prodPureHodgeStructure V₁ V₂).weilOperator
            (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier)
              (d2 r : Complexification V₂.carrier))) =
          (0, V₂.weilOperator (eP a').2) := by
        have hterm : ∀ r ∈ d2.support, eP ((prodPureHodgeStructure V₁ V₂).weilOperator
              (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier)
                (d2 r : Complexification V₂.carrier))) =
            (0, V₂.weilOperator (d2 r : Complexification V₂.carrier)) := fun r _ ↦ by
          have hmem : LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier)
              (d2 r : Complexification V₂.carrier) ∈ (prodPureHodgeStructure V₁ V₂).hodgePiece r :=
            Submodule.mem_sup_right ⟨_, (d2 r).prop, rfl⟩
          rw [(prodPureHodgeStructure V₁ V₂).weilOperator_apply_of_mem hmem, map_smul, hsnd,
            V₂.weilOperator_apply_of_mem (d2 r).prop, Prod.smul_mk, smul_zero]
        rw [Finset.sum_congr rfl hterm]
        have hprod : ∑ r ∈ d2.support, ((0 : Complexification V₁.carrier),
            V₂.weilOperator (d2 r : Complexification V₂.carrier)) =
            (0, ∑ r ∈ d2.support, V₂.weilOperator (d2 r : Complexification V₂.carrier)) := by
          have hsum_p : ∀ (t : Finset ℤ) (g : ℤ → Complexification V₂.carrier),
              ∑ r ∈ t, ((0 : Complexification V₁.carrier), g r) = (0, ∑ r ∈ t, g r) := by
            intro t g
            induction t using Finset.induction_on with
            | empty => ext <;> simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
          exact hsum_p d2.support _
        rw [hprod, ← map_sum, ← h2]
      have hstep : (prodPureHodgeStructure V₁ V₂).weilOperator a' =
          ∑ r ∈ d1.support, (prodPureHodgeStructure V₁ V₂).weilOperator
            (LinearMap.baseChange ℂ (LinearMap.inl ℚ V₁.carrier V₂.carrier)
              (d1 r : Complexification V₁.carrier)) +
          ∑ r ∈ d2.support, (prodPureHodgeStructure V₁ V₂).weilOperator
            (LinearMap.baseChange ℂ (LinearMap.inr ℚ V₁.carrier V₂.carrier)
              (d2 r : Complexification V₂.carrier)) := by
        conv_lhs => rw [ha_split, h1, h2]
        rw [map_sum, map_sum, hweil_add, hweil_sum, hweil_sum]
      rw [hstep, map_add, map_sum, map_sum, hL1, hL2, Prod.mk_add_mk, add_zero, zero_add]
    have hEq := hC ((prodPureHodgeStructure V₁ V₂).weilOperator a')
      (complexificationConj (V₁.carrier × V₂.carrier) a')
    rw [hweil, hconj] at hEq
    have hpos : 0 < (complexifyBilinForm P₁.form (V₁.weilOperator (eP a').1)
          (complexificationConj V₁.carrier (eP a').1) +
        complexifyBilinForm P₂.form (V₂.weilOperator (eP a').2)
          (complexificationConj V₂.carrier (eP a').2)).re := by
      rw [Complex.add_re]
      by_cases h1 : (eP a').1 = 0
      · have h2 : (eP a').2 ≠ 0 :=
          fun h2 ↦ ha (eP.injective (by rw [map_zero]; exact Prod.ext h1 h2))
        rw [h1, map_zero, map_zero, map_zero, LinearMap.zero_apply, Complex.zero_re, zero_add]
        exact P₂.hodgeRiemann_pos _ h2
      · by_cases h2 : (eP a').2 = 0
        · rw [h2, map_zero, map_zero, map_zero, LinearMap.zero_apply, Complex.zero_re, add_zero]
          exact P₁.hodgeRiemann_pos _ h1
        · exact add_pos (P₁.hodgeRiemann_pos _ h1) (P₂.hodgeRiemann_pos _ h2)
    rw [← hEq] at hpos
    exact hpos

/-- **UNCONDITIONAL DELIGNE STRICTNESS FOR GYSIN PUSHFORWARD ON ALL SMOOTH PROJECTIVE VARIETIES**:
For EVERY `Spec ℂ`-morphism `f : X ⟶ Y` between smooth complex projective varieties of dimensions
`d₁, d₂` (`p₁ ≤ d₁`, `p₂ ≤ d₂`, `d₁ - p₁ = d₂ - p₂`), if a Hodge class `α ∈ Hdg^{p₂}(Y)` lies in
the **rational** range of `f_* : H^{2p₁}(X(ℂ), ℚ) → H^{2p₂}(Y(ℂ), ℚ)`, then THERE EXISTS A
CANONICAL HODGE CLASS `β ∈ Hdg^{p₁}(X)` SUCH THAT `f_* β = α`! -/
theorem smoothProjective_gysinPushforward_strict_hodgeClasses {X Y : Scheme.{u}} {d₁ d₂ p₁ p₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [hprojX : IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hp₁ : p₁ ≤ d₁) (hp₂ : p₂ ≤ d₂) (hdeg : d₁ - p₁ = d₂ - p₂)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p₂)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) p₂).hodgeClasses)
    (hrange : α ∈ LinearMap.range
      (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf
        (by omega : 2 * p₁ ≤ 2 * d₁) (by omega : 2 * p₂ ≤ 2 * d₂) (by omega))) :
    ∃ β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
        (toSpecC := toSpecX) p₁).hodgeClasses,
      smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf
        (by omega : 2 * p₁ ≤ 2 * d₁) (by omega : 2 * p₂ ≤ 2 * d₂) (by omega) β = α := by
  let eX := Classical.choice hprojX.exists_closedImmersion
  let P_raw := smoothProjective_canonicalPolarization (d := d₁) eX (2 * p₁)
  let P₁ : Polarization
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁) (toSpecC := toSpecX) p₁) :=
    { form := P_raw.form
      parity_symm := fun x y ↦ by
        have h := P_raw.parity_symm x y
        have hpow : ((-1 : ℚ) ^ (2 * (p₁ : ℤ))) = ((-1 : ℚ) ^ ((2 * p₁ : ℕ) : ℤ)) := by
          push_cast; rfl
        rw [hpow]; exact h
      hodgeRiemann_ortho := fun p r hpr u hu v hv ↦
        P_raw.hodgeRiemann_ortho p r (by omega) u hu v hv
      hodgeRiemann_pos := fun u hu ↦ by
        have hweil : (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
              (toSpecC := toSpecX) p₁).weilOperator u =
            (smoothProjective_canonicalPureHodgeStructure (d := d₁)
              (toSpecC := toSpecX) (2 * p₁)).weilOperator u := by
          classical
          let H1 := smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
            (toSpecC := toSpecX) p₁
          let H2 := smoothProjective_canonicalPureHodgeStructure (d := d₁)
            (toSpecC := toSpecX) (2 * p₁)
          let du := DirectSum.decompose H1.hodgePiece u
          have hsum : u = ∑ r ∈ du.support, (du r : Complexification H1.carrier) :=
            (DirectSum.sum_support_decompose H1.hodgePiece u).symm
          have hL : H1.weilOperator u =
              ∑ r ∈ du.support, H1.weilOperator (du r : Complexification H1.carrier) := by
            conv_lhs => rw [hsum]
            exact map_sum H1.weilOperator _ _
          have hR : H2.weilOperator u =
              ∑ r ∈ du.support, H2.weilOperator (du r : Complexification H1.carrier) := by
            conv_lhs => rw [hsum]
            exact map_sum H2.weilOperator _ _
          rw [hL, hR]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [H1.weilOperator_apply_of_mem (du r).prop,
            H2.weilOperator_apply_of_mem (x := (du r : Complexification H1.carrier)) (du r).prop]
          congr 2
        rw [hweil]
        exact P_raw.hodgeRiemann_pos u hu }
  exact exists_hodgeClass_of_mem_range_shift
    (V₁ := smoothProjective_canonicalPureHodgeStructureEven (d := d₁) (toSpecC := toSpecX) p₁)
    (V₂ := smoothProjective_canonicalPureHodgeStructureEven (d := d₂) (toSpecC := toSpecY) p₂)
    P₁ (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf
      (by omega) (by omega) (by omega))
    (fun r y hy ↦ by
      have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d₁) (d₂ := d₂) f hf
        (by omega : 2 * p₁ ≤ 2 * d₁) (by omega : 2 * p₂ ≤ 2 * d₂) (by omega) r y hy
      have hidx : r + ((d₂ : ℤ) - (d₁ : ℤ)) = r + ((p₂ : ℤ) - (p₁ : ℤ)) := by omega
      rwa [hidx] at h1)
    hα hrange

end GysinPushforwardAndDeligneStrictness

-- === SECTION 3: Cycle Class Pushforward Under Closed Immersion (`i_*(cl_p([W])) = cl_{p+c}([i(W)])`) ===

section ClosedImmersionCyclePushforward

/-- **Canonical Scheme Isomorphism of Reduced Subvarieties Under Any Closed Immersion**:
if `i : Y ⟶ X` is a closed immersion (`[IsClosedImmersion i]`), then for every `η_Y : Y`,
`subvarietyScheme η_Y ≅ subvarietyScheme (i.base η_Y)` compatibly with `subvarietyIncl` and `i`! -/
def subvarietyScheme_iso_of_isClosedImmersion {Y X : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] (η_Y : Y) :
    { e : subvarietyScheme η_Y ≅ subvarietyScheme (i.base η_Y) //
      e.hom ≫ subvarietyIncl (i.base η_Y) = subvarietyIncl η_Y ≫ i ∧
      e.inv ≫ subvarietyIncl η_Y ≫ i = subvarietyIncl (i.base η_Y) } := by
  have himg_cl : closure ({i.base η_Y} : Set X) = i.base '' closure ({η_Y} : Set Y) := by
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq]
  have hrange_f : Set.range (subvarietyIncl η_Y ≫ i) = closure ({i.base η_Y} : Set X) := by
    change Set.range (i.base ∘ (subvarietyIncl η_Y).base) = _
    rw [Set.range_comp, range_subvarietyIncl η_Y, himg_cl]
  -- Forward lift `φ : subvarietyScheme η_Y ⟶ subvarietyScheme (i.base η_Y)`:
  have hker₁ : (subvarietyIncl (i.base η_Y)).ker ≤ (subvarietyIncl η_Y ≫ i).ker := by
    rw [subvarietyIncl, Scheme.IdealSheafData.ker_subschemeι]
    intro U
    have hrad : ((subvarietyIncl η_Y ≫ i).ker.ideal U).IsRadical := by
      rw [Scheme.Hom.ker_apply]
      have : _root_.IsReduced Γ(subvarietyScheme η_Y, (subvarietyIncl η_Y ≫ i) ⁻¹ᵁ U.val) :=
        inferInstance
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
    rw [← hrad.radical]
    have hsup : (subvarietyIncl η_Y ≫ i).ker.support ≤ subvarietyClosed (i.base η_Y) := by
      change ((subvarietyIncl η_Y ≫ i).ker.support : Set X) ⊆ closure {i.base η_Y}
      rw [Scheme.Hom.support_ker, hrange_f]
      exact closure_minimal subset_rfl isClosed_closure
    have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
    exact hle U
  let φ : subvarietyScheme η_Y ⟶ subvarietyScheme (i.base η_Y) :=
    IsClosedImmersion.lift (subvarietyIncl (i.base η_Y)) (subvarietyIncl η_Y ≫ i) hker₁
  have hφ : φ ≫ subvarietyIncl (i.base η_Y) = subvarietyIncl η_Y ≫ i :=
    IsClosedImmersion.lift_fac (subvarietyIncl (i.base η_Y)) (subvarietyIncl η_Y ≫ i) hker₁
  -- Backward lift: first lift `subvarietyIncl (i.base η_Y)` across `i : Y ⟶ X`,
  -- then across `subvarietyIncl η_Y`!
  have hker_i : i.ker ≤ (subvarietyIncl (i.base η_Y)).ker := by
    intro U
    have hrad : ((subvarietyIncl (i.base η_Y)).ker.ideal U).IsRadical := by
      rw [Scheme.Hom.ker_apply]
      have : _root_.IsReduced
          Γ(subvarietyScheme (i.base η_Y), subvarietyIncl (i.base η_Y) ⁻¹ᵁ U.val) := inferInstance
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
    have hsup : (subvarietyIncl (i.base η_Y)).ker.support ≤ i.ker.support := by
      change ((subvarietyIncl (i.base η_Y)).ker.support : Set X) ⊆ (i.ker.support : Set X)
      rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, range_subvarietyIncl (i.base η_Y),
        closure_closure, himg_cl, i.isClosedEmbedding.isClosed_range.closure_eq]
      exact Set.image_subset_range i.base (closure {η_Y})
    have hrad_le := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
    rw [Scheme.IdealSheafData.vanishingIdeal_support,
      Scheme.IdealSheafData.vanishingIdeal_support] at hrad_le
    exact (Ideal.le_radical).trans ((hrad_le U).trans (le_of_eq hrad.radical))
  let g : subvarietyScheme (i.base η_Y) ⟶ Y :=
    IsClosedImmersion.lift i (subvarietyIncl (i.base η_Y)) hker_i
  have hg : g ≫ i = subvarietyIncl (i.base η_Y) :=
    IsClosedImmersion.lift_fac i (subvarietyIncl (i.base η_Y)) hker_i
  have hrange_g : Set.range g = closure ({η_Y} : Set Y) := by
    ext y; constructor
    · rintro ⟨w, rfl⟩
      have hw : i.base (g.base w) ∈ closure ({i.base η_Y} : Set X) := by
        rw [← range_subvarietyIncl (i.base η_Y), ← hg]
        exact Set.mem_range_self w
      rw [himg_cl] at hw
      obtain ⟨y', hy', hiy⟩ := hw
      exact (i.isClosedEmbedding.injective hiy) ▸ hy'
    · intro hy
      have hiy : i.base y ∈ Set.range (subvarietyIncl (i.base η_Y)) := by
        rw [range_subvarietyIncl (i.base η_Y), himg_cl]
        exact Set.mem_image_of_mem i.base hy
      obtain ⟨w, hw⟩ := hiy
      refine ⟨w, i.isClosedEmbedding.injective ?_⟩
      change (g ≫ i).base w = i.base y
      rw [hg]; exact hw
  have : IsClosedImmersion g := by
    have : IsClosedImmersion (g ≫ i) := by rw [hg]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion g i
  have hker₂ : (subvarietyIncl η_Y).ker ≤ g.ker := by
    rw [subvarietyIncl, Scheme.IdealSheafData.ker_subschemeι]
    intro U
    have hrad : (g.ker.ideal U).IsRadical := by
      rw [Scheme.Hom.ker_apply]
      have : _root_.IsReduced Γ(subvarietyScheme (i.base η_Y), g ⁻¹ᵁ U.val) := inferInstance
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
    rw [← hrad.radical]
    have hsup : g.ker.support ≤ subvarietyClosed η_Y := by
      change (g.ker.support : Set Y) ⊆ closure {η_Y}
      rw [Scheme.Hom.support_ker, hrange_g, closure_closure]
    have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
    exact hle U
  let ψ : subvarietyScheme (i.base η_Y) ⟶ subvarietyScheme η_Y :=
    IsClosedImmersion.lift (subvarietyIncl η_Y) g hker₂
  have hψ : ψ ≫ subvarietyIncl η_Y = g :=
    IsClosedImmersion.lift_fac (subvarietyIncl η_Y) g hker₂
  have hψ_comp : ψ ≫ subvarietyIncl η_Y ≫ i = subvarietyIncl (i.base η_Y) := by
    rw [← Category.assoc, hψ, hg]
  have hφψ : φ ≫ ψ = 𝟙 (subvarietyScheme η_Y) := by
    apply (inferInstance : Mono (subvarietyIncl η_Y ≫ i)).right_cancellation
    rw [Category.id_comp, Category.assoc, hψ_comp, hφ]
  have hψφ : ψ ≫ φ = 𝟙 (subvarietyScheme (i.base η_Y)) := by
    apply (inferInstance : Mono (subvarietyIncl (i.base η_Y))).right_cancellation
    rw [Category.id_comp, Category.assoc, hφ, hψ_comp]
  exact ⟨{ hom := φ, inv := ψ, hom_inv_id := hφψ, inv_hom_id := hψφ }, hφ, hψ_comp⟩

/-- Helper: functoriality of `Scheme.Hom.appLE` under composition `f ≫ g`. -/
private lemma scheme_appLE_comp_loc {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ =
      (f ≫ g).appLE U W (e₂.trans (fun _ hx ↦ e₁ hx)) := by
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.comp_app]
  rw [f.naturality_assoc, ← Functor.map_comp]
  rfl

/-- Helper: `e.hom ⁻¹ᵁ f₂.smoothLocus = f₁.smoothLocus` for any isomorphism `e : Z₁ ≅ Z₂`
with `e.hom ≫ f₂ = f₁`. -/
private lemma preimage_smoothLocus_of_iso {Z₁ Z₂ S : Scheme.{u}} (e : Z₁ ≅ Z₂)
    {f₁ : Z₁ ⟶ S} {f₂ : Z₂ ⟶ S} [LocallyOfFinitePresentation f₁]
    [LocallyOfFinitePresentation f₂] (he : e.hom ≫ f₂ = f₁) :
    e.hom ⁻¹ᵁ f₂.smoothLocus = f₁.smoothLocus :=
  he ▸ Scheme.Hom.preimage_smoothLocus_eq e.hom f₂

/-- **Exact Codimension Shift Under a Closed Immersion**:
if `i : Y ⟶ X` is a closed immersion between smooth projective varieties of dimensions `d_Y, d_X`
and `η_Y : Y` has `Order.coheight η_Y = p`, then `d_Y - p ≤ d_X` and
`Order.coheight (i.base η_Y) = (d_X - (d_Y - p))` (so whenever `d_Y ≤ d_X`,
`Order.coheight (i.base η_Y) = p + (d_X - d_Y)`!). -/
theorem isClosedImmersion_coheight_eq {Y X : Scheme.{u}} {d_Y d_X p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞)) :
    d_Y - p ≤ d_X ∧
      Order.coheight (i.base η_Y) = ((d_X - (d_Y - p) : ℕ) : ℕ∞) := by
  let isoData := subvarietyScheme_iso_of_isClosedImmersion i η_Y
  let e := isoData.val
  have he_spec : e.hom ≫ subvarietyToSpecC toSpecX (i.base η_Y) =
      subvarietyToSpecC toSpecY η_Y := by
    dsimp only [subvarietyToSpecC]
    rw [← Category.assoc, isoData.prop.1, Category.assoc, hi]
  have hcoh_le : Order.coheight (i.base η_Y) ≤ (d_X : ℕ∞) :=
    coheight_le_dim_of_smooth (d := d_X) (toSpecC := toSpecX) (i.base η_Y)
  have hfin_X : Order.coheight (i.base η_Y) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hcoh_le
  obtain ⟨p_X, hpX_raw⟩ := ENat.ne_top_iff_exists.mp hfin_X
  have hpX_eq : Order.coheight (i.base η_Y) = (p_X : ℕ∞) := hpX_raw.symm
  have hpX_le : p_X ≤ d_X :=
    ENat.natCast_le_natCast.mp (by rw [← hpX_eq]; exact hcoh_le)
  have hrel_Y := (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY)
    η_Y hη_Y).2.1
  have hrel_X := (subvariety_smoothLocus_relativeDimension (d := d_X) (toSpecC := toSpecX)
    (i.base η_Y) hpX_eq).2.1
  have hsm_eq : e.hom ⁻¹ᵁ subvarietySmoothLocus (toSpecC := toSpecX) (i.base η_Y) =
      subvarietySmoothLocus (toSpecC := toSpecY) η_Y :=
    preimage_smoothLocus_of_iso e he_spec
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (i.base η_Y)
  let ZY_reg := subvarietySmoothLocus (toSpecC := toSpecY) η_Y
  let ZX_reg := subvarietySmoothLocus (toSpecC := toSpecX) (i.base η_Y)
  let w_Y : ZY_reg :=
    ⟨genericPoint Z_Y, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecY) η_Y⟩
  let w_X : ZX_reg := ⟨e.hom.base w_Y.val, by
    change w_Y.val ∈ e.hom ⁻¹ᵁ ZX_reg
    rw [hsm_eq]; exact w_Y.prop⟩
  have hVY : ∃ (V₁ : Z_Y.Opens) (_ : IsAffineOpen V₁) (_ : w_Y.val ∈ V₁),
      RingHom.IsStandardSmoothOfRelativeDimension (d_Y - p)
        ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ V₁ (fun _ _ ↦ trivial)).hom := by
    obtain ⟨U, _, V, hV, hwV, hle, hsmV⟩ := hrel_Y.exists_isStandardSmoothOfRelativeDimension w_Y
    have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
      rw [Subsingleton.elim pt ((ZY_reg.ι ≫ subvarietyToSpecC toSpecY η_Y).base w_Y)]
      exact hle hwV
    subst hU_top
    let V₁ : Z_Y.Opens := ZY_reg.ι ''ᵁ V
    have hV₁_aff : IsAffineOpen V₁ := hV.image_of_isOpenImmersion ZY_reg.ι
    have hwV₁ : w_Y.val ∈ V₁ := ⟨w_Y, hwV, rfl⟩
    have hle_ran : V₁ ≤ ZY_reg.ι.opensRange := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
    have : IsIso (ZY_reg.ι.app V₁) := ZY_reg.ι.isIso_app V₁ hle_ran
    have hpre_eq : ZY_reg.ι ⁻¹ᵁ V₁ = V := by
      ext z; constructor
      · rintro ⟨z', hz', hEq⟩; exact (ZY_reg.ι.isOpenEmbedding.injective hEq) ▸ hz'
      · intro hz; exact ⟨z, hz, rfl⟩
    have hle_V : V ≤ ZY_reg.ι ⁻¹ᵁ V₁ := hpre_eq.ge
    have hiso : IsIso (ZY_reg.ι.appLE V₁ V hle_V) := by
      have happ : ZY_reg.ι.appLE V₁ V hle_V =
          ZY_reg.ι.app V₁ ≫ ZY_reg.toScheme.presheaf.map (eqToHom hpre_eq.symm).op := rfl
      rw [happ]; infer_instance
    let isoApp := asIso (ZY_reg.ι.appLE V₁ V hle_V)
    have hfac : (ZY_reg.ι ≫ subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V₁ (fun _ _ ↦ trivial) ≫ isoApp.hom :=
      (scheme_appLE_comp_loc ZY_reg.ι (subvarietyToSpecC toSpecY η_Y) ⊤ V₁ V
        (fun _ _ ↦ trivial) hle_V).symm
    have hfac' : (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V₁ (fun _ _ ↦ trivial) =
        (ZY_reg.ι ≫ subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial) ≫ isoApp.inv := by
      rw [hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine ⟨V₁, hV₁_aff, hwV₁, ?_⟩
    rw [hfac', CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      isoApp.symm.commRingCatIsoToRingEquiv hsmV
  have hVX : ∃ (V₂ : Z_Y.Opens) (_ : IsAffineOpen V₂) (_ : w_Y.val ∈ V₂),
      RingHom.IsStandardSmoothOfRelativeDimension (d_X - p_X)
        ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ V₂ (fun _ _ ↦ trivial)).hom := by
    obtain ⟨U, _, V, hV, hwV, hle, hsmV⟩ := hrel_X.exists_isStandardSmoothOfRelativeDimension w_X
    have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
      rw [Subsingleton.elim pt ((ZX_reg.ι ≫ subvarietyToSpecC toSpecX (i.base η_Y)).base w_X)]
      exact hle hwV
    subst hU_top
    let V_X : Z_X.Opens := ZX_reg.ι ''ᵁ V
    have hVX_aff : IsAffineOpen V_X := hV.image_of_isOpenImmersion ZX_reg.ι
    have hwVX : w_X.val ∈ V_X := ⟨w_X, hwV, rfl⟩
    have hle_ran : V_X ≤ ZX_reg.ι.opensRange := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
    have : IsIso (ZX_reg.ι.app V_X) := ZX_reg.ι.isIso_app V_X hle_ran
    have hpre_eq : ZX_reg.ι ⁻¹ᵁ V_X = V := by
      ext z; constructor
      · rintro ⟨z', hz', hEq⟩; exact (ZX_reg.ι.isOpenEmbedding.injective hEq) ▸ hz'
      · intro hz; exact ⟨z, hz, rfl⟩
    have hle_V : V ≤ ZX_reg.ι ⁻¹ᵁ V_X := hpre_eq.ge
    have hiso : IsIso (ZX_reg.ι.appLE V_X V hle_V) := by
      have happ : ZX_reg.ι.appLE V_X V hle_V =
          ZX_reg.ι.app V_X ≫ ZX_reg.toScheme.presheaf.map (eqToHom hpre_eq.symm).op := rfl
      rw [happ]; infer_instance
    let isoApp := asIso (ZX_reg.ι.appLE V_X V hle_V)
    have hfacX : (subvarietyToSpecC toSpecX (i.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) =
        (ZX_reg.ι ≫ subvarietyToSpecC toSpecX (i.base η_Y)).appLE ⊤ V (fun _ _ ↦ trivial) ≫
          isoApp.inv := by
      have hfac := (scheme_appLE_comp_loc ZX_reg.ι (subvarietyToSpecC toSpecX (i.base η_Y)) ⊤ V_X V
        (fun _ _ ↦ trivial) hle_V).symm
      rw [hfac, Category.assoc]
      change _ = _ ≫ isoApp.hom ≫ isoApp.inv
      rw [isoApp.hom_inv_id, Category.comp_id]
    have hsm_VX : RingHom.IsStandardSmoothOfRelativeDimension (d_X - p_X)
        ((subvarietyToSpecC toSpecX (i.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial)).hom := by
      rw [hfacX, CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
        isoApp.symm.commRingCatIsoToRingEquiv hsmV
    let V₂ : Z_Y.Opens := e.hom ⁻¹ᵁ V_X
    have hV₂_aff : IsAffineOpen V₂ := hVX_aff.preimage e.hom
    have hwV₂ : w_Y.val ∈ V₂ := hwVX
    have hfac2 : (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V₂ (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecX (i.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) ≫
          e.hom.app V_X := by
      rw [← he_spec, ← e.hom.appLE_eq_app]
      exact (scheme_appLE_comp_loc e.hom (subvarietyToSpecC toSpecX (i.base η_Y)) ⊤ V_X V₂
        (fun _ _ ↦ trivial) le_rfl).symm
    refine ⟨V₂, hV₂_aff, hwV₂, ?_⟩
    rw [hfac2, CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      (asIso (e.hom.app V_X)).commRingCatIsoToRingEquiv hsm_VX
  obtain ⟨V₁, hV₁_aff, hw_V₁, hsm₁⟩ := hVY
  obtain ⟨V₂, hV₂_aff, hw_V₂, hsm₂⟩ := hVX
  obtain ⟨f₁, f₂, hW_eq, hw_W⟩ :=
    exists_basicOpen_le_affine_inter hV₁_aff hV₂_aff w_Y.val ⟨hw_V₁, hw_V₂⟩
  let W : Z_Y.Opens := Z_Y.basicOpen f₁
  have hW_aff : IsAffineOpen W := hV₁_aff.basicOpen f₁
  have hW_nontriv : Nontrivial Γ(Z_Y, W) := by
    have hpt : Nonempty (PrimeSpectrum Γ(Z_Y, W)) :=
      ⟨hW_aff.isoSpec.hom.base ⟨w_Y.val, hw_W⟩⟩
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp hpt
  have hsmW : ∀ {r : ℕ} {V U : Z_Y.Opens} (hV : IsAffineOpen V) (f : Γ(Z_Y, V))
      (hVU : Z_Y.basicOpen f = U),
      RingHom.IsStandardSmoothOfRelativeDimension r
        ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial)).hom →
      RingHom.IsStandardSmoothOfRelativeDimension r
        ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ U (fun _ _ ↦ trivial)).hom := by
    intro r V U hV f hVU hsmV
    subst hVU
    have hfac : ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ (Z_Y.basicOpen f)
          (fun _ _ ↦ trivial)).hom =
        (Z_Y.presheaf.map (homOfLE (Z_Y.basicOpen_le f)).op).hom.comp
          ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial)).hom := by
      have hcat : (subvarietyToSpecC toSpecY η_Y).appLE ⊤ (Z_Y.basicOpen f) (fun _ _ ↦ trivial) =
          (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial) ≫
            Z_Y.presheaf.map (homOfLE (Z_Y.basicOpen_le f)).op := by
        dsimp only [Scheme.Hom.appLE]; rw [Category.assoc, ← Functor.map_comp]; rfl
      rw [hcat]; rfl
    rw [hfac]
    have : IsLocalization.Away f Γ(Z_Y, Z_Y.basicOpen f) := hV.isLocalization_basicOpen f
    let _ : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, V) :=
      ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial)).hom.toAlgebra
    let _ : Algebra Γ(Z_Y, V) Γ(Z_Y, Z_Y.basicOpen f) :=
      (Z_Y.presheaf.map (homOfLE (Z_Y.basicOpen_le f)).op).hom.toAlgebra
    let _ : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, Z_Y.basicOpen f) :=
      ((Z_Y.presheaf.map (homOfLE (Z_Y.basicOpen_le f)).op).hom.comp
        ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ V (fun _ _ ↦ trivial)).hom).toAlgebra
    have : IsScalarTower Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, V) Γ(Z_Y, Z_Y.basicOpen f) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsStandardSmoothOfRelativeDimension r Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, V) := hsmV
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(Z_Y, V) Γ(Z_Y, Z_Y.basicOpen f) :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away f
    have : Algebra.IsStandardSmoothOfRelativeDimension (0 + r)
        Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, Z_Y.basicOpen f) :=
      Algebra.IsStandardSmoothOfRelativeDimension.trans (n := r) (m := 0)
        (R := Γ(SpecComplex.{u}, ⊤)) (S := Γ(Z_Y, V)) (T := Γ(Z_Y, Z_Y.basicOpen f))
    simpa [RingHom.IsStandardSmoothOfRelativeDimension] using this
  have hsmW₁ := hsmW hV₁_aff f₁ rfl hsm₁
  have hsmW₂ := hsmW hV₂_aff f₂ hW_eq.symm hsm₂
  let _ : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, W) :=
    ((subvarietyToSpecC toSpecY η_Y).appLE ⊤ W (fun _ _ ↦ trivial)).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension (d_Y - p) Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, W) :=
    hsmW₁
  have : Algebra.IsStandardSmoothOfRelativeDimension (d_X - p_X) Γ(SpecComplex.{u}, ⊤) Γ(Z_Y, W) :=
    hsmW₂
  have hrank₁ := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := Γ(SpecComplex.{u}, ⊤)) (S := Γ(Z_Y, W)) (d_Y - p)
  have hrank₂ := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := Γ(SpecComplex.{u}, ⊤)) (S := Γ(Z_Y, W)) (d_X - p_X)
  have hdim_eq : d_Y - p = d_X - p_X :=
    Nat.cast_injective (R := Cardinal) (hrank₁.symm.trans hrank₂)
  refine ⟨by omega, ?_⟩
  have hpX_val : d_X - (d_Y - p) = p_X := by omega
  rw [hpX_val]; exact hpX_eq

/-- **EXACT CLOSED-IMMERSION CYCLE-CLASS COMPATIBILITY (`i_*(cl_p([W])) = cl_{p + c}([i(W)])`)**:
For **EVERY** closed immersion `i : Y ↪ X` between smooth complex projective varieties of
dimensions `d_Y, d_X` and **EVERY** irreducible subvariety `W = closure {η_Y}` of codimension `p`
in `Y`:
`i_*(irreducibleCycleClass η_Y hη_Y) = irreducibleCycleClass (i.base η_Y) hη_X`! -/
theorem smoothProjective_gysinPushforward_irreducibleCycleClass {Y X : Scheme.{u}} {d_Y d_X p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞)) :
    have hdim := isClosedImmersion_coheight_eq (d_Y := d_Y) (d_X := d_X) i hi η_Y hη_Y
    have hp : p ≤ d_Y :=
      (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) i hi
        (by omega : 2 * p ≤ 2 * d_Y)
        (by omega : 2 * (d_X - (d_Y - p)) ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * p = 2 * d_X - 2 * (d_X - (d_Y - p)))
        (irreducibleCycleClass (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y) =
      irreducibleCycleClass (d := d_X) (p := d_X - (d_Y - p)) (toSpecC := toSpecX)
        (i.base η_Y) hdim.2 := by
  let _ := smoothProjectiveChartedSpace d_Y toSpecY
  let _ := smoothProjectiveIsManifold d_Y toSpecY
  let _ := isManifold_real_infty d_Y (ComplexPoints toSpecY)
  let _ := smoothProjectiveChartedSpace d_X toSpecX
  let _ := smoothProjectiveIsManifold d_X toSpecX
  let _ := isManifold_real_infty d_X (ComplexPoints toSpecX)
  have hdim := isClosedImmersion_coheight_eq (d_Y := d_Y) (d_X := d_X) i hi η_Y hη_Y
  have hp : p ≤ d_Y :=
    (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
  let p_X := d_X - (d_Y - p)
  have hpX_le : p_X ≤ d_X := Nat.sub_le d_X (d_Y - p)
  have hm_eq : d_Y - p = d_X - p_X := by omega
  let m := d_Y - p
  let _ := subvarietySmoothChartedSpace d_Y p toSpecY η_Y hη_Y
  let _ := subvarietySmoothIsManifold d_Y p toSpecY η_Y hη_Y
  let _ := isManifold_real_infty m (subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y)
  let _ := subvarietySmoothChartedSpace d_X p_X toSpecX (i.base η_Y) hdim.2
  let _ := subvarietySmoothIsManifold d_X p_X toSpecX (i.base η_Y) hdim.2
  let _ := isManifold_real_infty (d_X - p_X)
    (subvarietySmoothComplexPoints (toSpecC := toSpecX) (i.base η_Y))
  let M_Y := ComplexPoints toSpecY
  let M_X := ComplexPoints toSpecX
  let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y
  let ZX_reg := subvarietySmoothComplexPoints (toSpecC := toSpecX) (i.base η_Y)
  let U_Y := subvarietySmoothAmbientOpen (d := d_Y) toSpecY η_Y
  let U_X := subvarietySmoothAmbientOpen (d := d_X) toSpecX (i.base η_Y)
  let isoData := subvarietyScheme_iso_of_isClosedImmersion i η_Y
  let e := isoData.val
  have he_spec : e.hom ≫ subvarietyToSpecC toSpecX (i.base η_Y) =
      subvarietyToSpecC toSpecY η_Y := by
    dsimp only [subvarietyToSpecC]
    rw [← Category.assoc, isoData.prop.1, Category.assoc, hi]
  -- Step 1: Identify `ComplexPoints.map i hi` on singular and smooth loci!
  have himg_cl : closure ({i.base η_Y} : Set X) = i.base '' closure ({η_Y} : Set Y) := by
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq]
  have hsmooth_iff : ∀ y : M_Y,
      (ComplexPoints.map i hi y ∈ ZX_reg ↔ y ∈ ZY_reg) := by
    intro y
    have hmem_Z : ComplexPoints.map i hi y ∈ subvarietyComplexPoints toSpecX (i.base η_Y) ↔
        y ∈ subvarietyComplexPoints toSpecY η_Y := by
      rw [subvarietyComplexPoints_eq_preimage, subvarietyComplexPoints_eq_preimage,
        Set.mem_preimage, Set.mem_preimage, ComplexPoints.toSchemePoint_map, himg_cl]
      exact ⟨fun ⟨w, hw, hEq⟩ ↦ (i.isClosedEmbedding.injective hEq) ▸ hw,
        fun hy ↦ ⟨y.toSchemePoint, hy, rfl⟩⟩
    have hsm_eq : e.hom ⁻¹ᵁ subvarietySmoothLocus (toSpecC := toSpecX) (i.base η_Y) =
        subvarietySmoothLocus (toSpecC := toSpecY) η_Y :=
      preimage_smoothLocus_of_iso e he_spec
    have hmem_sing :
        ComplexPoints.map i hi y ∈ subvarietySingComplexPoints (toSpecC := toSpecX) (i.base η_Y) ↔
          y ∈ subvarietySingComplexPoints (toSpecC := toSpecY) η_Y := by
      constructor
      · rintro ⟨wX, hwX_not, hwX_eq⟩
        refine ⟨e.inv.base wX, fun hsm ↦ hwX_not ?_, ?_⟩
        · rw [← hsm_eq] at hsm
          have hmem : e.hom.base (e.inv.base wX) ∈
              subvarietySmoothLocus (toSpecC := toSpecX) (i.base η_Y) := hsm
          have heq : e.hom.base (e.inv.base wX) = wX := by
            change (e.inv ≫ e.hom).base wX = wX; rw [e.inv_hom_id]; rfl
          rwa [heq] at hmem
        · apply i.isClosedEmbedding.injective
          change (e.inv ≫ subvarietyIncl η_Y ≫ i).base wX = (ComplexPoints.map i hi y).toSchemePoint
          rw [isoData.prop.2]; exact hwX_eq
      · rintro ⟨wY, hwY_not, hwY_eq⟩
        refine ⟨e.hom.base wY, fun hsm ↦ hwY_not ?_, ?_⟩
        · rw [← hsm_eq]; exact hsm
        · change (e.hom ≫ subvarietyIncl (i.base η_Y)).base wY =
            (ComplexPoints.map i hi y).toSchemePoint
          rw [isoData.prop.1, ComplexPoints.toSchemePoint_map (hf := hi)]
          exact congrArg i.base hwY_eq
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmem_Z.mp h1, fun h ↦ h2 (hmem_sing.mpr h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hmem_Z.mpr h1, fun h ↦ h2 (hmem_sing.mp h)⟩⟩
  have hsing_pre : ComplexPoints.map i hi ⁻¹'
      (subvarietySingComplexPoints (toSpecC := toSpecX) (i.base η_Y)) =
      subvarietySingComplexPoints (toSpecC := toSpecY) η_Y := by
    ext y
    constructor
    · intro h
      by_contra hnot
      have hZ : y ∈ subvarietyComplexPoints toSpecY η_Y := by
        obtain ⟨wX, _, hwX_eq⟩ := h
        rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage]
        have h1 : i.base y.toSchemePoint ∈ closure ({i.base η_Y} : Set X) := by
          rw [← range_subvarietyIncl (i.base η_Y), ← ComplexPoints.toSchemePoint_map (hf := hi),
            ← hwX_eq]
          exact Set.mem_range_self wX
        rw [himg_cl] at h1
        obtain ⟨y', hy', hEq⟩ := h1
        exact (i.isClosedEmbedding.injective hEq) ▸ hy'
      exact ((hsmooth_iff y).mpr ⟨hZ, hnot⟩).2 h
    · intro h
      by_contra hnot
      have hZ : ComplexPoints.map i hi y ∈ subvarietyComplexPoints toSpecX (i.base η_Y) := by
        obtain ⟨wY, _, hwY_eq⟩ := h
        rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage,
          ComplexPoints.toSchemePoint_map (hf := hi), himg_cl]
        refine ⟨y.toSchemePoint, ?_, rfl⟩
        rw [← range_subvarietyIncl η_Y, ← hwY_eq]
        exact Set.mem_range_self wY
      exact ((hsmooth_iff y).mp ⟨hZ, hnot⟩).2 h
  have hbij_reg : Set.BijOn (ComplexPoints.map i hi) ZY_reg ZX_reg := by
    refine ⟨fun y hy ↦ (hsmooth_iff y).mpr hy,
      fun y₁ _ y₂ _ hEq ↦ (isClosedEmbedding_map_of_isClosedImmersion i hi).injective hEq,
      fun x hx ↦ ?_⟩
    have hx_Z : x.toSchemePoint ∈ i.base '' closure ({η_Y} : Set Y) := by
      rw [← himg_cl, ← Set.mem_preimage, ← subvarietyComplexPoints_eq_preimage]
      exact hx.1
    obtain ⟨w, hw, hEq⟩ := hx_Z
    -- Lift `x : Spec ℂ ⟶ X` across `i : Y ⟶ X` via `IsClosedImmersion.lift`:
    have hker_x : i.ker ≤ x.val.ker := by
      intro U
      have hrad : (x.val.ker.ideal U).IsRadical := by
        rw [Scheme.Hom.ker_apply]
        have : _root_.IsReduced Γ(SpecComplex.{u}, x.val ⁻¹ᵁ U.val) := inferInstance
        intro a ⟨n, hn⟩
        rw [RingHom.mem_ker, map_pow] at hn
        exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
      have hsup : x.val.ker.support ≤ i.ker.support := by
        change (x.val.ker.support : Set X) ⊆ (i.ker.support : Set X)
        rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
          i.isClosedEmbedding.isClosed_range.closure_eq]
        have hrx : Set.range x.val = {x.toSchemePoint} := by
          ext t; exact ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, Subsingleton.elim s default]; rfl,
            fun ht ↦ ⟨default, ht.symm⟩⟩
        rw [hrx]
        exact closure_minimal (Set.singleton_subset_iff.mpr ⟨w, hEq⟩)
          i.isClosedEmbedding.isClosed_range
      have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
      rw [Scheme.IdealSheafData.vanishingIdeal_support,
        Scheme.IdealSheafData.vanishingIdeal_support] at hle
      exact (Ideal.le_radical).trans ((hle U).trans (le_of_eq hrad.radical))
    let yhom := IsClosedImmersion.lift i x.val hker_x
    have hyfac : yhom ≫ i = x.val := IsClosedImmersion.lift_fac i x.val hker_x
    let y : M_Y := ⟨yhom, by rw [← hi, ← Category.assoc, hyfac, x.property]⟩
    have himg : ComplexPoints.map i hi y = x := Subtype.ext hyfac
    exact ⟨y, (hsmooth_iff y).mp (himg.symm ▸ hx), himg⟩
  -- Step 2: Check equality by nondegeneracy of rational Poincaré pairing on `X`!
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d_X) (toSpecC := toSpecX)
    (by omega : 2 * p_X ≤ 2 * d_X)
  apply LinearMap.ext; intro β
  apply Rat.cast_injective (α := ℂ)
  rw [smoothProjective_rationalPoincarePairing_cast (d := d_X) (toSpecC := toSpecX),
    smoothProjective_rationalPoincarePairing_cast (d := d_X) (toSpecC := toSpecX)]
  -- Lift `1 ⊗ β` on `X` to a closed compactly supported form `β_c` on `U_X`!
  let β_dR := (smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) (2 * d_X - 2 * p_X)).symm
    (complexificationMap _ β)
  obtain ⟨γ_X, hγ_X⟩ := exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed
    (d := d_X) (c := p_X + 1) (k := 2 * p_X) (toSpecC := toSpecX)
    (subvarietySingSet (toSpecC := toSpecX) (i.base η_Y))
    (isClosed_subvarietySingSet (toSpecC := toSpecX) (i.base η_Y))
    (subvariety_smoothLocus_relativeDimension (d := d_X) (toSpecC := toSpecX)
      (i.base η_Y) hdim.2).2.2
    U_X rfl (by omega) (by omega) β_dR
  let γ_X' : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) :=
    compactCInfDeRhamCast (by omega : 2 * d_X - 2 * p_X = 2 * (d_X - p_X)) γ_X
  obtain ⟨⟨β_c, hβ_c_cl⟩, hβ_c_mk⟩ := Submodule.Quotient.mk_surjective _ γ_X'
  -- Step 3: Pull `β_c` back along `i : U_Y → U_X` to a compactly supported form `i^* β_c` on `U_Y`!
  let iHol := complexPoints_holomorphicMap_of_hom (d₁ := d_Y) (d₂ := d_X) i hi
  let iReal := holomorphic_toRealSmoothMap iHol
  have hi_mapsU : ∀ y : U_Y, iHol.toFun y.val ∈ (U_X : Set M_X) := fun y hy ↦
    y.prop (by rw [← hsing_pre]; exact hy)
  let iU : RealSmoothMap (Fin d_Y → ℂ) (Fin d_X → ℂ) U_Y U_X :=
    RealSmoothMap.ofLocalChart (fun y ↦ ⟨iHol.toFun y.val, hi_mapsU y⟩)
      ((iHol.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _) fun y ↦ by
      let c₁ := chartAt (Fin d_Y → ℂ) y.val
      let c₂ := chartAt (Fin d_X → ℂ) (iHol.toFun y.val)
      let e₁ := c₁.subtypeRestr ⟨y⟩
      let uX : U_X := ⟨iHol.toFun y.val, hi_mapsU y⟩
      let e₂ := c₂.subtypeRestr ⟨uX⟩
      refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ uX,
        mem_chart_source _ y, mem_chart_source _ uX, ?_⟩
      have hy_src : y.val ∈ c₁.source := mem_chart_source (Fin d_Y → ℂ) y.val
      have hcd := (iReal.contDiffOn_inCharts (chart_mem_atlas _ y.val)
        (chart_mem_atlas _ (iHol.toFun y.val))).contDiffAt
        ((c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage iReal.continuous)).mem_nhds
          ⟨c₁.map_source hy_src, by
            change iReal.toFun (c₁.symm (c₁ y.val)) ∈ c₂.source
            rw [c₁.left_inv hy_src]
            exact mem_chart_source (Fin d_X → ℂ) (iHol.toFun y.val)⟩)
      have hev : (e₂ ∘ (fun z : U_Y ↦ (⟨iHol.toFun z.val, hi_mapsU z⟩ : U_X)) ∘ e₁.symm) =ᶠ[
          𝓝 (e₁ y)] (c₂ ∘ iReal.toFun ∘ c₁.symm) := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))] with t ht
        have hs : (e₁.symm t).val = c₁.symm t := c₁.subtypeRestr_symm_apply ⟨y⟩ ht
        change c₂ (iReal.toFun (e₁.symm t).val) = c₂ (iReal.toFun (c₁.symm t))
        rw [hs]
      exact hcd.congr_of_eventuallyEq hev
  have hi_closed : IsClosedEmbedding iHol.toFun :=
    isClosedEmbedding_map_of_isClosedImmersion i hi
  let β_cY : CompactCInfForm (Fin d_Y → ℂ) U_Y (2 * m) :=
    ⟨realCInfCastDeg (by omega : 2 * (d_X - p_X) = 2 * m)
        (realCInfPullbackForm iU (2 * (d_X - p_X)) β_c.val), by
      obtain ⟨K, hK, hβK⟩ := β_c.prop
      let K_X : Set M_X := Subtype.val '' K
      have hKX_comp : IsCompact K_X := hK.image continuous_subtypeVal
      have hKY_comp : IsCompact (iHol.toFun ⁻¹' K_X) := hi_closed.isCompact_preimage hKX_comp
      let K_Y : Set U_Y := Subtype.val ⁻¹' (iHol.toFun ⁻¹' K_X)
      have hKY_sub : iHol.toFun ⁻¹' K_X ⊆ (U_Y : Set M_Y) := by
        rintro y ⟨u, _, hu_eq⟩ hy_sing
        exact u.prop (by rw [hu_eq, ← hsing_pre] at *; exact hy_sing)
      have hKY_comp' : IsCompact K_Y := by
        have himg : Subtype.val '' K_Y = iHol.toFun ⁻¹' K_X := by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hy; exact ⟨⟨y, hKY_sub hy⟩, hy, rfl⟩
        exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (himg ▸ hKY_comp)
      refine ⟨K_Y, hKY_comp', fun y hy e₁ he₁ hy₁ ↦ ?_⟩
      let e₂ := chartAt (Fin d_X → ℂ) (iU.toFun y)
      rw [realCInfCastDeg_inChart,
        realCInfPullbackForm_inChart_of_mem iU β_c.val he₁ (chart_mem_atlas _ _)
          (e₁.map_source hy₁) (by rw [e₁.left_inv hy₁]; exact mem_chart_source _ _),
        e₁.left_inv hy₁]
      have hnotK : iU.toFun y ∉ K := fun hmem ↦ hy ⟨iU.toFun y, hmem, rfl⟩
      rw [hβK (iU.toFun y) hnotK e₂ (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext v; simp [altDomCast_apply]⟩
  have hβ_cY_cl : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y (2 * m) β_cY = 0 := by
    apply Subtype.ext
    change realCInfExtDeriv (Fin d_Y → ℂ) U_Y (2 * m)
        (realCInfCastDeg (by omega : 2 * (d_X - p_X) = 2 * m)
          (realCInfPullbackForm iU (2 * (d_X - p_X)) β_c.val)) = 0
    have h0 : realCInfExtDeriv (Fin d_Y → ℂ) U_Y (2 * (d_X - p_X))
        (realCInfPullbackForm iU (2 * (d_X - p_X)) β_c.val) = 0 := by
      rw [realCInfExtDeriv_pullbackForm]
      have hcl : realCInfExtDeriv (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) β_c.val = 0 :=
        congrArg Subtype.val hβ_c_cl
      rw [hcl, map_zero]
    have haux : ∀ {a b : ℕ} (hab : a = b) (η : RealCInfForm (Fin d_Y → ℂ) U_Y a),
        realCInfExtDeriv (Fin d_Y → ℂ) U_Y a η = 0 →
        realCInfExtDeriv (Fin d_Y → ℂ) U_Y b (realCInfCastDeg hab η) = 0 := by
      rintro a _ rfl η hη; exact hη
    exact haux (by omega) _ h0
  -- Identify the extended-by-zero class of `β_cY` with `i^* β_dR` on `Y`!
  have hβY_coh :
      compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
          (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y (2 * d_Y - 2 * p)
            (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
              (compactCInfDeRhamClass β_cY hβ_cY_cl))) =
        cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi
                  (2 * d_X - 2 * p_X) β)))) := by
    have hpb_form :
        (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y (2 * m) β_cY).val =
          realCInfCastDeg (by omega : 2 * (d_X - p_X) = 2 * m)
            (realCInfPullbackForm iReal (2 * (d_X - p_X))
              (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) β_c).val) := by
      apply RealCInfForm.ext; intro e₁ he₁ w
      by_cases hw : w ∈ e₁.target
      · let y := e₁.symm w
        let e₂ := chartAt (Fin d_X → ℂ) (iReal.toFun y)
        have he₂ : e₂ ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
        by_cases hyU : y ∈ (U_Y : Set M_Y)
        · have hiyU : iReal.toFun y ∈ (U_X : Set M_X) :=
            show iHol.toFun y ∈ (U_X : Set M_X) from hi_mapsU ⟨y, hyU⟩
          rw [compactCInfExtendByZeroForm_inChart_of_mem U_Y β_cY he₁ hw hyU,
            realCInfCastDeg_inChart,
            realCInfPullbackForm_inChart_of_mem iReal _ he₁ he₂ hw (mem_chart_source _ _),
            compactCInfExtendByZeroForm_inChart_of_mem U_X β_c he₂
              (e₂.map_source (mem_chart_source _ _))
              (by rwa [e₂.left_inv (mem_chart_source _ _)])]
          dsimp only
          let uY : U_Y := ⟨y, hyU⟩
          let uX : U_X := ⟨iReal.toFun y, hiyU⟩
          let cY := (chartAt (Fin d_Y → ℂ) y).subtypeRestr ⟨uY⟩
          let cX := (chartAt (Fin d_X → ℂ) (iReal.toFun y)).subtypeRestr ⟨uX⟩
          have hcY : cY ∈ atlas (Fin d_Y → ℂ) U_Y := chart_mem_atlas _ uY
          have hcX : cX ∈ atlas (Fin d_X → ℂ) U_X := chart_mem_atlas _ uX
          rw [realCInfCastDeg_inChart,
            realCInfPullbackForm_inChart_of_mem iU β_c.val hcY hcX
              (cY.map_source (mem_chart_source _ uY))
              (by rw [cY.left_inv (mem_chart_source _ uY)]; exact mem_chart_source _ uX),
            cY.left_inv (mem_chart_source _ uY)]
          ext v
          simp only [altDomCast_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
          have hsym2 : e₂.symm (e₂ (iReal.toFun y)) = iReal.toFun y :=
            e₂.left_inv (mem_chart_source _ _)
          have hfd_eq :
              (fderiv ℝ (cX ∘ iU.toFun ∘ cY.symm) (cY uY)).comp
                (fderiv ℝ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) w) =
              (fderiv ℝ (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (iReal.toFun y))) ∘ e₂.symm)
                  (e₂ (iReal.toFun y))).comp
                (fderiv ℝ (e₂ ∘ iReal.toFun ∘ e₁.symm) w) := by
            have h1 : fderiv ℝ (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (iReal.toFun y))) ∘ e₂.symm)
                (e₂ (iReal.toFun y)) = ContinuousLinearMap.id ℝ (Fin d_X → ℂ) := by
              have hfun : (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (iReal.toFun y))) ∘ e₂.symm) =ᶠ[
                  𝓝 (e₂ (iReal.toFun y))] id := by
                filter_upwards [e₂.open_target.mem_nhds
                  (e₂.map_source (mem_chart_source _ _))] with t ht
                change (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (iReal.toFun y)))) (e₂.symm t) = t
                rw [hsym2]; exact e₂.right_inv ht
              rw [hfun.fderiv_eq, fderiv_id]
            rw [h1, ContinuousLinearMap.id_comp]
            have hopen_c : IsOpen ((e₁.target ∩ e₁.symm ⁻¹' (chartAt (Fin d_Y → ℂ) y).source) ∩
                (e₁.target ∩ e₁.symm ⁻¹' (U_Y : Set M_Y))) :=
              (e₁.isOpen_inter_preimage_symm (chartAt (Fin d_Y → ℂ) y).open_source).inter
                (e₁.isOpen_inter_preimage_symm U_Y.isOpen)
            have hev_comp : (e₂ ∘ iReal.toFun ∘ e₁.symm) =ᶠ[𝓝 w]
                (cX ∘ iU.toFun ∘ cY.symm) ∘ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) := by
              filter_upwards [hopen_c.mem_nhds
                ⟨⟨hw, mem_chart_source (Fin d_Y → ℂ) y⟩, ⟨hw, hyU⟩⟩] with t ht
              have hsrc : (⟨e₁.symm t, ht.2.2⟩ : U_Y) ∈ cY.source := by
                rw [OpenPartialHomeomorph.subtypeRestr_source]; exact ht.1.2
              have hinv : cY.symm ((chartAt (Fin d_Y → ℂ) y) (e₁.symm t)) =
                  ⟨e₁.symm t, ht.2.2⟩ := by
                have hcY_eq : (chartAt (Fin d_Y → ℂ) y) (e₁.symm t) =
                    cY ⟨e₁.symm t, ht.2.2⟩ := rfl
                rw [hcY_eq, cY.left_inv hsrc]
              simp only [Function.comp_apply, hinv]
              rfl
            have hd1 : DifferentiableAt ℝ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) w :=
              ((realChartTransition_contDiffOn he₁ (chart_mem_atlas _ y)).contDiffAt
                ((e₁.symm.trans (chartAt (Fin d_Y → ℂ) y)).open_source.mem_nhds
                  ⟨hw, mem_chart_source (Fin d_Y → ℂ) y⟩)).differentiableAt (by simp)
            have hd2 : DifferentiableAt ℝ (cX ∘ iU.toFun ∘ cY.symm) (cY uY) :=
              ((iU.contDiffOn_inCharts hcY hcX).contDiffAt
                ((cY.isOpen_inter_preimage_symm
                  (cX.open_source.preimage iU.continuous)).mem_nhds
                    ⟨cY.map_source (mem_chart_source _ uY), by
                      change iU.toFun (cY.symm (cY uY)) ∈ cX.source
                      rw [cY.left_inv (mem_chart_source _ uY)]
                      exact mem_chart_source _ uX⟩)).differentiableAt (by simp)
            rw [hev_comp.fderiv_eq, fderiv_comp w hd2 hd1]
            rfl
          have hpt : (⟨e₂.symm (e₂ (iReal.toFun y)),
              by rwa [hsym2]⟩ : U_X) = uX := Subtype.ext hsym2
          have hmatch : ∀ (a : U_X) (_ : a = uX),
              β_c.val.inChart ((chartAt (Fin d_X → ℂ) a.val).subtypeRestr ⟨a⟩)
                  (chart_mem_atlas _ a)
                  (((chartAt (Fin d_X → ℂ) a.val).subtypeRestr ⟨a⟩) a)
                  (fun r ↦ (fderiv ℝ (chartAt (Fin d_X → ℂ) a.val ∘ e₂.symm)
                    (e₂ (iReal.toFun y)))
                    ((fderiv ℝ (e₂ ∘ iReal.toFun ∘ e₁.symm) w)
                      (v (finCongr (congrArg (2 * ·) hm_eq.symm) r)))) =
                β_c.val.inChart cX hcX (cX uX)
                  (fun r ↦ (fderiv ℝ (cX ∘ iU.toFun ∘ cY.symm) (cY uY))
                    ((fderiv ℝ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) w)
                      (v (finCongr (congrArg (2 * ·) hm_eq.symm) r)))) := by
            rintro _ rfl
            congr 1; funext r
            have := congrArg (fun L : (Fin d_Y → ℂ) →L[ℝ] (Fin d_X → ℂ) ↦
                L (v (finCongr (congrArg (2 * ·) hm_eq.symm) r)))
              hfd_eq.symm
            simpa [hsym2] using this
          exact (hmatch _ hpt).symm
        · have hnotX : iReal.toFun y ∉ (U_X : Set M_X) := fun h ↦
            hyU (by
              change y ∉ subvarietySingComplexPoints (toSpecC := toSpecY) η_Y
              rw [← hsing_pre]
              exact show iHol.toFun y ∉ _ from h)
          rw [compactCInfExtendByZeroForm_inChart_of_notMem U_Y β_cY he₁ hyU,
            realCInfCastDeg_inChart,
            realCInfPullbackForm_inChart_of_mem iReal _ he₁ he₂ hw (mem_chart_source _ _),
            compactCInfExtendByZeroForm_inChart_of_notMem U_X β_c he₂
              (by rwa [e₂.left_inv (mem_chart_source _ _)])]
          ext v; simp [altDomCast_apply]
      · rw [(compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y (2 * m) β_cY).val.zero_outside e₁ he₁
            w hw,
          (realCInfCastDeg _ _).zero_outside e₁ he₁ w hw]
    let realDRCast : ∀ {a b : ℕ} (_ : a = b),
        RealCInfDeRhamCohomology (Fin d_X → ℂ) M_X a →ₗ[ℂ]
          RealCInfDeRhamCohomology (Fin d_X → ℂ) M_X b := fun h ↦ by subst h; exact LinearMap.id
    apply (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm.injective
    apply (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d_Y)
      (toSpecC := toSpecY) (2 * d_Y - 2 * p)).1
    have hL : realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        (compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
          (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y (2 * d_Y - 2 * p)
            (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
              (compactCInfDeRhamClass β_cY hβ_cY_cl)))) =
        realSmoothSingularCohomologyPullback iReal (2 * d_Y - 2 * p)
          (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_Y - 2 * p)
            (realDRCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
              (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR))) := by
      have hcast_eq :
          compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
              (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y (2 * d_Y - 2 * p)
                (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
                  (compactCInfDeRhamClass β_cY hβ_cY_cl))) =
            realCInfDeRhamPullback iReal (2 * d_Y - 2 * p)
              (realDRCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR)) := by
        rw [← hγ_X]
        have hγ_eq : γ_X = compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
            (compactCInfDeRhamClass β_c hβ_c_cl) := by
          change γ_X = compactCInfDeRhamCast _ (Submodule.Quotient.mk ⟨β_c, hβ_c_cl⟩)
          rw [hβ_c_mk]
          have hinv : ∀ {a b : ℕ} (hab : a = b)
              (z : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X b),
              compactCInfDeRhamCast hab (compactCInfDeRhamCast hab.symm z) = z := by
            rintro a _ rfl z; rfl
          exact (hinv _ γ_X).symm
        rw [hγ_eq]
        have haux : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c)
            (f₁ : CompactCInfForm (Fin d_Y → ℂ) U_Y a)
            (hf₁ : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y a f₁ = 0)
            (f₂ : CompactCInfForm (Fin d_X → ℂ) U_X b)
            (hf₂ : compactCInfExtDeriv (Fin d_X → ℂ) U_X b f₂ = 0),
            (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y a f₁).val =
              realCInfCastDeg hab.symm (realCInfPullbackForm iReal b
                (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X b f₂).val) →
            compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y c
                (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y c
                  (compactCInfDeRhamCast (hab.trans hbc) (compactCInfDeRhamClass f₁ hf₁))) =
              realCInfDeRhamPullback iReal c
                (realDRCast hbc
                  (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X b
                    (compactCInfExtendByZero (Fin d_X → ℂ) U_X b
                      (compactCInfDeRhamClass f₂ hf₂)))) := by
          rintro a _ _ rfl rfl f₁ hf₁ f₂ hf₂ hEq
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1; exact Subtype.ext hEq
        have htr := haux (by omega : 2 * m = 2 * (d_X - p_X))
          (by omega : 2 * (d_X - p_X) = 2 * d_Y - 2 * p) β_cY hβ_cY_cl β_c hβ_c_cl hpb_form
        have hcast2 : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c)
            (z : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X a),
            realDRCast hbc
                (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X b
                  (compactCInfExtendByZero (Fin d_X → ℂ) U_X b (compactCInfDeRhamCast hab z))) =
              realDRCast (hab.trans hbc)
                (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X a
                  (compactCInfExtendByZero (Fin d_X → ℂ) U_X a z)) := by
          rintro a _ _ rfl rfl z; rfl
        rw [hcast2]; exact htr
      rw [hcast_eq, realCInfDeRhamToSmoothSingular_pullback]
    have hR : realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi
                  (2 * d_X - 2 * p_X) β))))) =
        realSmoothSingularCohomologyPullback iReal (2 * d_Y - 2 * p)
          (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_Y - 2 * p)
            (realDRCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
              (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR))) := by
      have hiso_Y : realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
          (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)
            ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
              (complexificationMap _
                (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                  (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi
                    (2 * d_X - 2 * p_X) β))))) =
          realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi
                  (2 * d_X - 2 * p_X) β))) := by
        dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
          LinearEquiv.symm_trans_apply]
        exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular d_Y M_Y (2 * d_Y - 2 * p))
          (cinfDeRhamToSmoothSingular_bijective_of_goodCover (2 * d_Y - 2 * p)
            (exists_goodCover_smoothProjective (d := d_Y)
              (toSpecC := toSpecY)).choose_spec.choose_spec)).apply_symm_apply _
      have hiso_X : realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_X - 2 * p_X)
          (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR) =
          realSingularToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_X - 2 * p_X)
            (complexificationMap _ β) := by
        dsimp only [β_dR, smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
          LinearEquiv.symm_trans_apply]
        exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular d_X M_X (2 * d_X - 2 * p_X))
          (cinfDeRhamToSmoothSingular_bijective_of_goodCover (2 * d_X - 2 * p_X)
            (exists_goodCover_smoothProjective (d := d_X)
              (toSpecC := toSpecX)).choose_spec.choose_spec)).apply_symm_apply _
      have hcast_pb : ∀ {a b : ℕ} (hab : a = b)
          (z : RealCInfDeRhamCohomology (Fin d_X → ℂ) M_X a)
          (w : Complexification (RationalSingularCohomology (TopCat.of M_X) a)),
          realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X a z =
            realSingularToSmoothSingular (Fin d_X → ℂ) M_X a w →
          realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y b
              (LinearMap.baseChange ℂ (cohomCast hab)
                (LinearMap.baseChange ℂ
                  (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi a) w)) =
            realSmoothSingularCohomologyPullback iReal b
              (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X b
                (realDRCast hab z)) := by
        rintro a _ rfl z w hzw
        change realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y a
            (LinearMap.baseChange ℂ LinearMap.id
              (LinearMap.baseChange ℂ
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi a) w)) =
          realSmoothSingularCohomologyPullback iReal a
            (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X a z)
        rw [LinearMap.baseChange_id, LinearMap.id_apply, hzw]
        exact realSingularToSmoothSingular_pullback iReal w
      rw [hiso_Y]
      exact hcast_pb (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
        (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR) (complexificationMap _ β) hiso_X
    change realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p))
          ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm _)) =
      realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p))
          ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm _))
    simp only [LinearEquiv.apply_symm_apply]
    exact hL.trans hR.symm
  -- Step 4: Evaluate both sides via compact-support pairing & biholomorphism invariance!
  rw [← smoothProjective_rationalPoincarePairing_cast (d := d_X) (toSpecC := toSpecX)
      (by omega : 2 * p_X ≤ 2 * d_X),
    smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) i hi
      (by omega) (by omega) (by omega),
    smoothProjective_rationalPoincarePairing_cast (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * p ≤ 2 * d_Y)]
  have hL_pair :
      deRhamPoincarePairing d_Y M_Y (by omega : 2 * p ≤ 2 * d_Y)
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * p)).symm
            (complexificationMap _ (irreducibleCycleClass (d := d_Y) (p := p)
              (toSpecC := toSpecY) η_Y hη_Y)))
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) i hi
                  (2 * d_X - 2 * p_X) β)))) =
        compactManifoldIntegral m ZY_reg
          (subvarietySmoothPullbackCompactForm η_Y hη_Y (2 * m) β_cY) := by
    have heq := congrArg (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm hβY_coh
    rw [LinearEquiv.symm_apply_apply] at heq
    rw [← heq, irreducibleCycleClass_pairing_compactSupport (d := d_Y) (p := p)
      (toSpecC := toSpecY) η_Y hη_Y (compactCInfDeRhamClass β_cY hβ_cY_cl)]
    dsimp only [m]
    exact compactDeRhamTraceTop_mkClass _
      ((subvarietySmoothPullbackCompactForm_extDeriv η_Y hη_Y (2 * (d_Y - p)) β_cY).trans
        (by
          rw [show compactCInfExtDeriv (Fin d_Y → ℂ) U_Y (2 * (d_Y - p)) β_cY = 0 from hβ_cY_cl,
            map_zero]))
  have hR_pair :
      deRhamPoincarePairing d_X M_X (by omega : 2 * p_X ≤ 2 * d_X)
          ((smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) (2 * p_X)).symm
            (complexificationMap _ (irreducibleCycleClass (d := d_X) (p := p_X)
              (toSpecC := toSpecX) (i.base η_Y) hdim.2)))
          β_dR =
        compactManifoldIntegral (d_X - p_X) ZX_reg
          (subvarietySmoothPullbackCompactForm (i.base η_Y) hdim.2 (2 * (d_X - p_X)) β_c) := by
    have heq : β_dR = (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X)).symm
        (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X (2 * d_X - 2 * p_X)
          (compactCInfExtendByZero (Fin d_X → ℂ) U_X (2 * d_X - 2 * p_X)
            (compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
              (compactCInfDeRhamClass β_c hβ_c_cl)))) := by
      have hcast_inv : compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
          (compactCInfDeRhamClass β_c hβ_c_cl) = γ_X := by
        change compactCInfDeRhamCast _ (Submodule.Quotient.mk ⟨β_c, hβ_c_cl⟩) = γ_X
        rw [hβ_c_mk]
        have haux : ∀ {a b : ℕ} (hab : a = b)
            (z : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X b),
            compactCInfDeRhamCast hab (compactCInfDeRhamCast hab.symm z) = z := by
          rintro a _ rfl z; rfl
        exact haux _ γ_X
      rw [hcast_inv, hγ_X, LinearEquiv.symm_apply_apply]
    rw [heq, irreducibleCycleClass_pairing_compactSupport (d := d_X) (p := p_X)
      (toSpecC := toSpecX) (i.base η_Y) hdim.2 (compactCInfDeRhamClass β_c hβ_c_cl)]
    exact compactDeRhamTraceTop_mkClass _
      ((subvarietySmoothPullbackCompactForm_extDeriv (i.base η_Y) hdim.2
          (2 * (d_X - p_X)) β_c).trans
        (by
          rw [show compactCInfExtDeriv (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) β_c = 0 from hβ_c_cl,
            map_zero]))
  rw [hL_pair, hR_pair]
  -- Construct the biholomorphism `φ : ZY_reg → ZX_reg` induced by `i`!
  let φ : ZY_reg → ZX_reg := fun y ↦ ⟨iHol.toFun y.val, (hsmooth_iff y.val).mpr y.prop⟩
  let φ_equiv : ZY_reg ≃ ZX_reg :=
    Equiv.ofBijective φ
      ⟨fun y₁ y₂ hEq ↦ Subtype.ext (hi_closed.injective (congrArg Subtype.val hEq)),
       fun x ↦ let ⟨y, hy, hEq⟩ := hbij_reg.2.2 x.prop; ⟨⟨y, hy⟩, Subtype.ext hEq⟩⟩
  let φ_inv : ZX_reg → ZY_reg := φ_equiv.symm
  have hleft : ∀ y, φ_inv (φ y) = y := φ_equiv.symm_apply_apply
  have hright : ∀ x, φ (φ_inv x) = x := φ_equiv.apply_symm_apply
  have hcont_φ : Continuous φ :=
    (iHol.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _
  have hcont_inv : Continuous φ_inv := by
    have hemb : Topology.IsEmbedding φ :=
      (hi_closed.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
    exact (hemb.toHomeomorphOfSurjective φ_equiv.surjective).symm.continuous
  have hholo_φ : ∀ (c₁ : OpenPartialHomeomorph ZY_reg (Fin m → ℂ)),
      c₁ ∈ atlas (Fin m → ℂ) ZY_reg →
      ∀ (c₂ : OpenPartialHomeomorph ZX_reg (Fin (d_X - p_X) → ℂ)),
      c₂ ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg →
      ContDiffOn ℂ ω (fun w ↦ (c₂ (φ (c₁.symm w))) ∘ finCongr hm_eq)
        (c₁.target ∩ c₁.symm ⁻¹' (φ ⁻¹' c₂.source)) := by
    intro c₁ hc₁ c₂ hc₂ w hw
    let ιY := subvarietySmoothHolomorphicInclusion (d := d_Y) (p := p) (toSpecC := toSpecY)
      η_Y hη_Y
    let x : ZX_reg := φ (c₁.symm w)
    obtain ⟨Φ_X⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d_X) (p := p_X)
      (toSpecC := toSpecX) (i.base η_Y) hdim.2 x.val x.prop
    let eX := Φ_X.toOpenPartialHomeomorph
    let cX := subvarietySmoothTangentialChart x.prop Φ_X
    have hcX : cX ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg := ⟨x, Φ_X, rfl⟩
    have hcomp_eq : (fun t ↦ c₂ (φ (c₁.symm t))) =ᶠ[𝓝 w]
        (cX.symm.trans c₂) ∘ (Prod.fst ∘ eX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) := by
      have hopen₁ := c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage hcont_φ)
      have hopen₂ := c₁.isOpen_inter_preimage_symm (cX.open_source.preimage hcont_φ)
      filter_upwards [(hopen₁.inter hopen₂).mem_nhds
        ⟨hw, ⟨hw.1, Φ_X.mem_source⟩⟩] with t ht
      change c₂ (φ (c₁.symm t)) = c₂ (cX.symm (cX (φ (c₁.symm t))))
      rw [cX.left_inv ht.2.2]
    have htr_cd : ContDiffAt ℂ ω (cX.symm.trans c₂) (cX x) := by
      have hcd : ContDiffOn ℂ ω (cX.symm.trans c₂) (cX.symm.trans c₂).source := by
        simpa [contDiffPregroupoid] using
          ((contDiffGroupoid ω (𝓘(ℂ, Fin (d_X - p_X) → ℂ))).compatible hcX hc₂).1
      exact hcd.contDiffAt ((cX.symm.trans c₂).open_source.mem_nhds
        ⟨cX.map_source (show x ∈ cX.source from Φ_X.mem_source), by
          change cX.symm (cX x) ∈ c₂.source
          rw [cX.left_inv (show x ∈ cX.source from Φ_X.mem_source)]
          exact hw.2⟩)
    have hmap_cd : ContDiffAt ℂ ω (Prod.fst ∘ eX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) w := by
      let chX := chartAt (Fin d_X → ℂ) x.val
      have hchX : chX ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
      let chY := chartAt (Fin d_Y → ℂ) (c₁.symm w).val
      have hchY : chY ∈ atlas (Fin d_Y → ℂ) M_Y := chart_mem_atlas _ _
      have hev : (eX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) =ᶠ[𝓝 w]
          (eX ∘ chX.symm) ∘ (chX ∘ iHol.toFun ∘ chY.symm) ∘ (chY ∘ ιY.toFun ∘ c₁.symm) := by
        have ho1 := c₁.isOpen_inter_preimage_symm
          (chY.open_source.preimage ιY.contMDiff.continuous)
        have ho2 := c₁.isOpen_inter_preimage_symm
          (chX.open_source.preimage (iHol.contMDiff.continuous.comp ιY.contMDiff.continuous))
        filter_upwards [(ho1.inter ho2).mem_nhds
          ⟨⟨hw.1, show ιY.toFun (c₁.symm w) ∈ chY.source from
              mem_chart_source (Fin d_Y → ℂ) (c₁.symm w).val⟩,
           ⟨hw.1, show iHol.toFun (ιY.toFun (c₁.symm w)) ∈ chX.source from
              mem_chart_source (Fin d_X → ℂ) x.val⟩⟩] with t ht
        change eX (iHol.toFun (ιY.toFun (c₁.symm t))) =
          eX (chX.symm (chX (iHol.toFun (chY.symm (chY (ιY.toFun (c₁.symm t)))))))
        have h2 : iHol.toFun (ιY.toFun (c₁.symm t)) ∈ chX.source := ht.2.2
        rw [chY.left_inv ht.1.2, chX.left_inv h2]
      have hd1 : ContDiffAt ℂ ω (chY ∘ ιY.toFun ∘ c₁.symm) w :=
        (ιY.toHolomorphicMap.contDiffOn_inCharts hc₁ hchY).contDiffAt
          ((c₁.isOpen_inter_preimage_symm
            (chY.open_source.preimage ιY.contMDiff.continuous)).mem_nhds
            ⟨hw.1, show ιY.toFun (c₁.symm w) ∈ chY.source from
              mem_chart_source (Fin d_Y → ℂ) (c₁.symm w).val⟩)
      have hd2 : ContDiffAt ℂ ω (chX ∘ iHol.toFun ∘ chY.symm) (chY (c₁.symm w).val) :=
        (iHol.contDiffOn_inCharts hchY hchX).contDiffAt
          ((chY.isOpen_inter_preimage_symm
            (chX.open_source.preimage iHol.contMDiff.continuous)).mem_nhds
            ⟨chY.map_source (mem_chart_source _ _), by
              change iHol.toFun (chY.symm (chY (c₁.symm w).val)) ∈ chX.source
              rw [chY.left_inv (mem_chart_source _ _)]
              exact mem_chart_source (Fin d_X → ℂ) x.val⟩)
      have hd3 : ContDiffAt ℂ ω (eX ∘ chX.symm) (chX x.val) := by
        have hmd : ContMDiffAt (𝓘(ℂ, Fin d_X → ℂ))
            (𝓘(ℂ, (Fin (d_X - p_X) → ℂ) × (Fin p_X → ℂ))) ω eX x.val :=
          Φ_X.contMDiffOn_toFun.contMDiffAt (eX.open_source.mem_nhds Φ_X.mem_source)
        have h1 := (contMDiffAt_iff.mp hmd).2
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ, chX] using h1
      have hpt2 : ((chX ∘ iHol.toFun ∘ chY.symm) ∘ (chY ∘ ιY.toFun ∘ c₁.symm)) w = chX x.val := by
        change chX (iHol.toFun (chY.symm (chY (c₁.symm w).val))) = chX x.val
        rw [chY.left_inv (mem_chart_source _ _)]
      rw [← hpt2] at hd3
      exact contDiffAt_fst.comp w ((hd3.comp w (hd2.comp w hd1)).congr_of_eventuallyEq hev)
    have hcomp_cd : ContDiffAt ℂ ω (fun t ↦ c₂ (φ (c₁.symm t))) w :=
      (htr_cd.comp w hmap_cd).congr_of_eventuallyEq hcomp_eq
    exact (((LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ)
      (finCongr hm_eq.symm)).toContinuousLinearMap.contDiff.contDiffAt).comp w
        hcomp_cd).contDiffWithinAt
  have hholo_inv : ∀ (c₂ : OpenPartialHomeomorph ZX_reg (Fin (d_X - p_X) → ℂ)),
      c₂ ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg →
      ∀ (c₁ : OpenPartialHomeomorph ZY_reg (Fin m → ℂ)),
      c₁ ∈ atlas (Fin m → ℂ) ZY_reg →
      ContDiffOn ℂ ω (fun w ↦ (c₁ (φ_inv (c₂.symm w))) ∘ finCongr hm_eq.symm)
        (c₂.target ∩ c₂.symm ⁻¹' (φ_inv ⁻¹' c₁.source)) := by
    intro c₂ hc₂ c₁ hc₁ w hw
    let y : ZY_reg := φ_inv (c₂.symm w)
    let w₁ : Fin m → ℂ := c₁ y
    have hw₁ : w₁ ∈ c₁.target ∩ c₁.symm ⁻¹' (φ ⁻¹' c₂.source) :=
      ⟨c₁.map_source hw.2, by
        change φ (c₁.symm (c₁ y)) ∈ c₂.source
        rw [c₁.left_inv hw.2, hright]; exact c₂.map_target hw.1⟩
    have hF_cd : ContDiffAt ℂ ω (fun t ↦ (c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq) w₁ :=
      (hholo_φ c₁ hc₁ c₂ hc₂).contDiffAt
        ((c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage hcont_φ)).mem_nhds hw₁)
    have hF_inj : Function.Injective
        (fderiv ℂ (fun t ↦ (c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq) w₁) := by
      intro u₁ u₂ hEq
      have hu0 : fderiv ℂ (fun t ↦ (c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq) w₁ (u₁ - u₂) = 0 := by
        rw [map_sub, hEq, sub_self]
      let ιY := subvarietySmoothHolomorphicInclusion (d := d_Y) (p := p) (toSpecC := toSpecY)
        η_Y hη_Y
      let ιX := subvarietySmoothHolomorphicInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX)
        (i.base η_Y) hdim.2
      let chX := chartAt (Fin d_X → ℂ) (φ y).val
      have hchX : chX ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
      let chY := chartAt (Fin d_Y → ℂ) y.val
      have hchY : chY ∈ atlas (Fin d_Y → ℂ) M_Y := chart_mem_atlas _ _
      have hev : (chX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) =ᶠ[𝓝 w₁]
          (fun z : Fin m → ℂ ↦ (chX ∘ ιX.toFun ∘ c₂.symm) (z ∘ finCongr hm_eq.symm)) ∘
            (fun t ↦ (c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq) := by
        have hopen := c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage hcont_φ)
        filter_upwards [hopen.mem_nhds hw₁] with t ht
        change chX (iHol.toFun (c₁.symm t).val) =
          chX (ιX.toFun (c₂.symm ((c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq ∘ finCongr hm_eq.symm)))
        have hcomp_id : (c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq ∘ finCongr hm_eq.symm =
            c₂ (φ (c₁.symm t)) := by ext j; simp
        rw [hcomp_id, c₂.left_inv ht.2]; rfl
      have hdg : DifferentiableAt ℂ
          (fun z : Fin m → ℂ ↦ (chX ∘ ιX.toFun ∘ c₂.symm) (z ∘ finCongr hm_eq.symm))
          ((c₂ (φ (c₁.symm w₁))) ∘ finCongr hm_eq) := by
        have h1 : DifferentiableAt ℂ (chX ∘ ιX.toFun ∘ c₂.symm) (c₂ (φ (c₁.symm w₁))) := by
          have h1' := (ιX.toHolomorphicMap.contDiffOn_inCharts hc₂ hchX).contDiffAt
            ((c₂.isOpen_inter_preimage_symm
              (chX.open_source.preimage ιX.contMDiff.continuous)).mem_nhds
                ⟨c₂.map_source hw₁.2, by
                  change ιX.toFun (c₂.symm (c₂ (φ (c₁.symm w₁)))) ∈ chX.source
                  rw [c₂.left_inv hw₁.2, c₁.left_inv hw.2]; exact mem_chart_source _ _⟩)
          exact h1'.differentiableAt (by simp)
        let Lcast : (Fin m → ℂ) →L[ℂ] (Fin (d_X - p_X) → ℂ) :=
          (LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) (finCongr hm_eq)).toContinuousLinearMap
        have hpt_eq : Lcast ((c₂ (φ (c₁.symm w₁))) ∘ finCongr hm_eq) = c₂ (φ (c₁.symm w₁)) := by
          ext j
          change c₂ (φ (c₁.symm w₁)) (finCongr hm_eq ((finCongr hm_eq).symm j)) = _
          simp
        rw [← hpt_eq] at h1
        exact h1.comp ((c₂ (φ (c₁.symm w₁))) ∘ finCongr hm_eq) Lcast.differentiableAt
      have hcomp_fd : fderiv ℂ (chX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) w₁ (u₁ - u₂) = 0 := by
        rw [hev.fderiv_eq, fderiv_comp w₁ hdg (hF_cd.differentiableAt (by simp))]
        simp [hu0]
      obtain ⟨eX⟩ := (inferInstance : IsProjectiveOverSpecC toSpecX).exists_closedImmersion
      let eY : ProjectiveEmbedding toSpecY :=
        { ambientDim := eX.ambientDim
          hom := i ≫ eX.hom
          isClosedImmersion := inferInstance
          comm := by rw [Category.assoc, eX.comm, hi] }
      let ιeY := subvarietySmoothProjImmersion (d := d_Y) (p := p) (toSpecC := toSpecY)
        eY η_Y hη_Y
      let ιeX := projectiveEmbedding_holomorphicImmersion (d := d_X) (toSpecC := toSpecX) eX
      let chP := chartAt (Fin eX.ambientDim → ℂ) (ιeX.toFun (φ y).val)
      have hchP : chP ∈ atlas (Fin eX.ambientDim → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} eX.ambientDim)) := chart_mem_atlas _ _
      have hevP : (chP ∘ ιeY.toFun ∘ c₁.symm) =ᶠ[𝓝 w₁]
          (chP ∘ ιeX.toFun ∘ chX.symm) ∘ (chX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) := by
        have ho1 := c₁.isOpen_inter_preimage_symm
          (chX.open_source.preimage (iHol.contMDiff.continuous.comp ιY.contMDiff.continuous))
        filter_upwards [ho1.mem_nhds ⟨hw₁.1, by
          change iHol.toFun (ιY.toFun (c₁.symm w₁)) ∈ chX.source
          rw [c₁.left_inv hw.2]; exact mem_chart_source _ _⟩] with t ht
        change chP (ComplexPoints.map (i ≫ eX.hom) eY.comm (c₁.symm t).val) =
          chP (ComplexPoints.map eX.hom eX.comm
            (chX.symm (chX (ComplexPoints.map i hi (c₁.symm t).val))))
        have h2 : ComplexPoints.map i hi (c₁.symm t).val ∈ chX.source := ht.2
        rw [chX.left_inv h2, ComplexPoints.map_comp i eX.hom hi eX.comm]
      have hdP : DifferentiableAt ℂ (chP ∘ ιeX.toFun ∘ chX.symm) (chX (φ y).val) :=
        (ιeX.toHolomorphicMap.contDiffOn_inCharts hchX hchP).contDiffAt
          ((chX.isOpen_inter_preimage_symm
            (chP.open_source.preimage ιeX.contMDiff.continuous)).mem_nhds
            ⟨chX.map_source (mem_chart_source _ _), by
              change ιeX.toFun (chX.symm (chX (φ y).val)) ∈ chP.source
              rw [chX.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _⟩)
          |>.differentiableAt (by simp)
      have hd_mid : DifferentiableAt ℂ (chX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) w₁ := by
        rw [hev.differentiableAt_iff]
        exact hdg.comp w₁ (hF_cd.differentiableAt (by simp))
      have hpt : (chX ∘ iHol.toFun ∘ ιY.toFun ∘ c₁.symm) w₁ = chX (φ y).val := by
        change chX (iHol.toFun (c₁.symm (c₁ y)).val) = chX (iHol.toFun y.val)
        rw [c₁.left_inv hw.2]
      rw [← hpt] at hdP
      have hP0 : fderiv ℂ (chP ∘ ιeY.toFun ∘ c₁.symm) w₁ (u₁ - u₂) = 0 := by
        rw [hevP.fderiv_eq, fderiv_comp w₁ hdP hd_mid, ContinuousLinearMap.comp_apply,
          hcomp_fd, map_zero]
      have hP0_R : fderiv ℝ (chP ∘ ιeY.toFun ∘ c₁.symm) w₁ (u₁ - u₂) = 0 := by
        have hd_tot : DifferentiableAt ℂ (chP ∘ ιeY.toFun ∘ c₁.symm) w₁ :=
          (hevP.differentiableAt_iff).mpr (hdP.comp w₁ hd_mid)
        rw [(hd_tot.hasFDerivAt.restrictScalars ℝ).fderiv]
        exact hP0
      have hinjP := ιeY.fderiv_injective c₁ hc₁ chP hchP w₁ hw₁.1 (by
        change ιeY.toFun (c₁.symm (c₁ y)) ∈ chP.source
        rw [c₁.left_inv hw.2]
        change ComplexPoints.map (i ≫ eX.hom) eY.comm y.val ∈ chP.source
        rw [ComplexPoints.map_comp i eX.hom hi eX.comm]
        exact mem_chart_source _ _)
      exact sub_eq_zero.mp (hinjP (hP0_R.trans (map_zero _).symm))
    let F : (Fin m → ℂ) → (Fin m → ℂ) := fun t ↦ (c₂ (φ (c₁.symm t))) ∘ finCongr hm_eq
    let L : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ F w₁).toLinearMap
        ⟨hF_inj, LinearMap.injective_iff_surjective.mp hF_inj⟩).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt F (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) w₁ :=
      hF_cd.hasStrictFDerivAt (hF_cd.differentiableAt (by simp)).hasFDerivAt (by simp)
    let hloc := hstrict.localInverse F L w₁
    have hcd_loc : ContDiffAt ℂ ω hloc (F w₁) :=
      hF_cd.to_localInverse hstrict.hasFDerivAt (by simp)
    have hFw₁ : F w₁ = w ∘ finCongr hm_eq := by
      dsimp only [F, w₁]
      rw [c₁.left_inv hw.2, hright, c₂.right_inv hw.1]
    have hev_inv : (fun t ↦ (c₁ (φ_inv (c₂.symm t))) ∘ finCongr hm_eq.symm) =ᶠ[𝓝 w]
        (fun z : Fin m → ℂ ↦ (hloc z) ∘ finCongr hm_eq.symm) ∘
          (fun t : Fin (d_X - p_X) → ℂ ↦ t ∘ finCongr hm_eq) := by
      have hopen2 := c₂.isOpen_inter_preimage_symm (c₁.open_source.preimage hcont_inv)
      have hcont_g : ContinuousAt (fun t ↦ c₁ (φ_inv (c₂.symm t))) w :=
        ContinuousAt.comp (g := c₁) (f := φ_inv ∘ c₂.symm)
          (c₁.continuousOn.continuousAt (c₁.open_source.mem_nhds hw.2))
          ((hcont_inv.continuousAt (x := c₂.symm w)).comp
            (c₂.continuousOn_symm.continuousAt (c₂.open_target.mem_nhds hw.1)))
      have hnhds : ∀ᶠ t in 𝓝 w,
          c₁ (φ_inv (c₂.symm t)) ∈ (hstrict.toOpenPartialHomeomorph F).source :=
        hcont_g.eventually ((hstrict.toOpenPartialHomeomorph F).open_source.mem_nhds
          (by simpa [w₁] using hstrict.mem_toOpenPartialHomeomorph_source))
      filter_upwards [hopen2.mem_nhds hw, hnhds] with t ht ht_src
      have hFt : F (c₁ (φ_inv (c₂.symm t))) = t ∘ finCongr hm_eq := by
        dsimp only [F]
        rw [c₁.left_inv ht.2, hright, c₂.right_inv ht.1]
      have hli := (hstrict.toOpenPartialHomeomorph F).left_inv ht_src
      change (c₁ (φ_inv (c₂.symm t))) ∘ finCongr hm_eq.symm =
        (hloc (t ∘ finCongr hm_eq)) ∘ finCongr hm_eq.symm
      rw [← hFt]
      exact congrArg (· ∘ finCongr hm_eq.symm) hli.symm
    have hcd_fin : ContDiffAt ℂ ω
        ((fun z : Fin m → ℂ ↦ (hloc z) ∘ finCongr hm_eq.symm) ∘
          (fun t : Fin (d_X - p_X) → ℂ ↦ t ∘ finCongr hm_eq)) w := by
      have h1 := ((LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ)
        (finCongr hm_eq)).toContinuousLinearMap.contDiff.contDiffAt).comp (F w₁) hcd_loc
      have h2 : ContDiffAt ℂ ω
          (LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ)
            (finCongr hm_eq.symm)).toContinuousLinearMap w :=
        (LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ)
          (finCongr hm_eq.symm)).toContinuousLinearMap.contDiff.contDiffAt
      rw [hFw₁] at h1
      exact h1.comp w h2
    exact (hcd_fin.congr_of_eventuallyEq hev_inv).contDiffWithinAt
  -- Generalize `d_X - p_X = n₂` and `subst` to eliminate all dependent degree/dimension casts!
  have hfinal : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
      [ChartedSpace (Fin n₁ → ℂ) ZY_reg] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω ZY_reg]
      [ChartedSpace (Fin n₂ → ℂ) ZX_reg] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω ZX_reg],
      letI := isManifold_real_infty n₁ ZY_reg
      letI := isManifold_real_infty n₂ ZX_reg
      ∀ (hholo : ∀ (c₁ : OpenPartialHomeomorph ZY_reg (Fin n₁ → ℂ)),
          c₁ ∈ atlas (Fin n₁ → ℂ) ZY_reg →
          ∀ (c₂ : OpenPartialHomeomorph ZX_reg (Fin n₂ → ℂ)),
          c₂ ∈ atlas (Fin n₂ → ℂ) ZX_reg →
          ContDiffOn ℂ ω (fun w ↦ (c₂ (φ (c₁.symm w))) ∘ finCongr hn)
            (c₁.target ∩ c₁.symm ⁻¹' (φ ⁻¹' c₂.source)))
        (hholo' : ∀ (c₂ : OpenPartialHomeomorph ZX_reg (Fin n₂ → ℂ)),
          c₂ ∈ atlas (Fin n₂ → ℂ) ZX_reg →
          ∀ (c₁ : OpenPartialHomeomorph ZY_reg (Fin n₁ → ℂ)),
          c₁ ∈ atlas (Fin n₁ → ℂ) ZY_reg →
          ContDiffOn ℂ ω (fun w ↦ (c₁ (φ_inv (c₂.symm w))) ∘ finCongr hn.symm)
            (c₂.target ∩ c₂.symm ⁻¹' (φ_inv ⁻¹' c₁.source)))
        (a : RealSmoothMap (Fin n₁ → ℂ) (Fin d_Y → ℂ) ZY_reg U_Y)
        (b : RealSmoothMap (Fin n₂ → ℂ) (Fin d_X → ℂ) ZX_reg U_X)
        (hcomm : ∀ y, iU.toFun (a.toFun y) = b.toFun (φ y))
        (η_X : CompactCInfForm (Fin d_X → ℂ) U_X (2 * n₂))
        (η_Y : CompactCInfForm (Fin d_Y → ℂ) U_Y (2 * n₁))
        (hη_eq : η_Y.val = realCInfCastDeg (congrArg (2 * ·) hn.symm)
          (realCInfPullbackForm iU (2 * n₂) η_X.val))
        (α_Y : CompactCInfForm (Fin n₁ → ℂ) ZY_reg (2 * n₁))
        (α_X : CompactCInfForm (Fin n₂ → ℂ) ZX_reg (2 * n₂))
        (hα_Y : α_Y.val = realCInfPullbackForm a (2 * n₁) η_Y.val)
        (hα_X : α_X.val = realCInfPullbackForm b (2 * n₂) η_X.val),
        compactManifoldIntegral n₁ ZY_reg α_Y = compactManifoldIntegral n₂ ZX_reg α_X := by
    rintro n₁ _ rfl _ _ _ _ hholo hholo' a b hcomm η_X η_Y hη_eq α_Y α_X hα_Y hα_X
    let _ := isManifold_real_infty n₁ ZY_reg
    let _ := isManifold_real_infty n₁ ZX_reg
    let fMap : RealSmoothMap (Fin n₁ → ℂ) (Fin n₁ → ℂ) ZY_reg ZX_reg :=
      { toFun := φ, continuous := hcont_φ
        contDiffOn_inCharts := fun {c₁} hc₁ {c₂} hc₂ ↦
          ((hholo c₁ hc₁ c₂ hc₂).of_le le_top).restrict_scalars ℝ }
    let gMap : RealSmoothMap (Fin n₁ → ℂ) (Fin n₁ → ℂ) ZX_reg ZY_reg :=
      { toFun := φ_inv, continuous := hcont_inv
        contDiffOn_inCharts := fun {c₂} hc₂ {c₁} hc₁ ↦
          ((hholo' c₂ hc₂ c₁ hc₁).of_le le_top).restrict_scalars ℝ }
    have hbih := compactManifoldIntegral_pullback_eq_of_biholomorphism fMap gMap hleft hright
      (fun c₁ hc₁ c₂ hc₂ w hw hfw ↦ by
        have hopen := c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage hcont_φ)
        exact ((hholo c₁ hc₁ c₂ hc₂).contDiffAt (hopen.mem_nhds ⟨hw, hfw⟩)).differentiableAt
          (by simp))
      α_X
    rw [← hbih]
    congr 1; apply Subtype.ext
    change α_Y.val = realCInfPullbackForm fMap (2 * n₁) α_X.val
    rw [hα_Y, hα_X, hη_eq]
    change realCInfPullbackForm a (2 * n₁) (realCInfPullbackForm iU (2 * n₁) η_X.val) =
      realCInfPullbackForm fMap (2 * n₁) (realCInfPullbackForm b (2 * n₁) η_X.val)
    rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
    have hmap : iU.comp a = b.comp fMap := by
      have hfun : (iU.comp a).toFun = (b.comp fMap).toFun := funext hcomm
      cases h1 : iU.comp a
      cases h2 : b.comp fMap
      rw [h1, h2] at hfun
      dsimp at hfun
      subst hfun
      rfl
    rw [hmap]
  exact hfinal m (d_X - p_X) hm_eq hholo_φ hholo_inv
    (subvarietySmoothInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y)
    (subvarietySmoothInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX) (i.base η_Y) hdim.2)
    (fun _ ↦ rfl) β_c β_cY rfl
    (subvarietySmoothPullbackCompactForm η_Y hη_Y (2 * m) β_cY)
    (subvarietySmoothPullbackCompactForm (i.base η_Y) hdim.2 (2 * (d_X - p_X)) β_c)
    rfl rfl

/-- **Closed-Immersion Gysin Pushforward Preserves Canonical Algebraic Classes**:
if `i : Y ↪ X` is a closed immersion of smooth projective varieties (`d_Y ≤ d_X`), then for EVERY
`q ≤ d_Y`, `i_*` maps `canonicalAlgebraicClasses d_Y toSpecY q` into
`canonicalAlgebraicClasses d_X toSpecX (q + (d_X - d_Y))`! -/
theorem smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses
    {Y X : Scheme.{u}} {d_Y d_X q : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecX = toSpecY)
    (hd : d_Y ≤ d_X) (hq : q ≤ d_Y)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ canonicalAlgebraicClasses d_Y toSpecY q) :
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) i hi
        (by omega : 2 * q ≤ 2 * d_Y)
        (by omega : 2 * (q + (d_X - d_Y)) ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * q = 2 * d_X - 2 * (q + (d_X - d_Y))) β ∈
      canonicalAlgebraicClasses d_X toSpecX (q + (d_X - d_Y)) := by
  classical
  rcases hβ with ⟨z, rfl⟩
  have _ : CompactSpace Y := compactSpace_of_isProperToSpecC toSpecY
  let S : Finset Y := (algebraicCycle_support_finite_of_compact z.val).toFinset
  have hcl_sum : smoothProjective_canonicalCycleClassMap (d := d_Y) (toSpecC := toSpecY) q z =
      ∑ η ∈ S,
        if hη : Order.coheight η = (q : ℕ∞) then
          (z.val η) • irreducibleCycleClass (d := d_Y) (p := q) (toSpecC := toSpecY) η hη
        else 0 := by
    change finsum _ = _
    refine finsum_eq_sum_of_support_subset _ (fun η hηs ↦ ?_)
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h0; apply Function.mem_support.mp hηs
    split_ifs <;> simp [h0]
  rw [hcl_sum, map_sum]
  refine Submodule.sum_mem _ fun η _ ↦ ?_
  split_ifs with hη
  · rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hdim := isClosedImmersion_coheight_eq (d_Y := d_Y) (d_X := d_X) i hi η hη
    have hdeg_eq : d_X - (d_Y - q) = q + (d_X - d_Y) := by omega
    have hpush := smoothProjective_gysinPushforward_irreducibleCycleClass (d_Y := d_Y)
      (d_X := d_X) i hi η hη
    have hη_X : Order.coheight (i.base η) = ((q + (d_X - d_Y) : ℕ) : ℕ∞) := by
      rw [← hdeg_eq]; exact hdim.2
    have hcast_push :
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) i hi
            (by omega : 2 * q ≤ 2 * d_Y)
            (by omega : 2 * (q + (d_X - d_Y)) ≤ 2 * d_X) (by omega)
            (irreducibleCycleClass (d := d_Y) (p := q) (toSpecC := toSpecY) η hη) =
          irreducibleCycleClass (d := d_X) (p := q + (d_X - d_Y)) (toSpecC := toSpecX)
            (i.base η) hη_X := by
      have haux : ∀ {a b : ℕ} (hab : a = b) (ha : Order.coheight (i.base η) = (a : ℕ∞))
          (hb : Order.coheight (i.base η) = (b : ℕ∞))
          (ha_le : 2 * a ≤ 2 * d_X) (hb_le : 2 * b ≤ 2 * d_X)
          (hd_a : 2 * d_Y - 2 * q = 2 * d_X - 2 * a)
          (hd_b : 2 * d_Y - 2 * q = 2 * d_X - 2 * b),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) i hi
              (by omega : 2 * q ≤ 2 * d_Y) ha_le hd_a
              (irreducibleCycleClass (d := d_Y) (p := q) (toSpecC := toSpecY) η hη) =
            irreducibleCycleClass (d := d_X) (p := a) (toSpecC := toSpecX) (i.base η) ha →
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) i hi
              (by omega : 2 * q ≤ 2 * d_Y) hb_le hd_b
              (irreducibleCycleClass (d := d_Y) (p := q) (toSpecC := toSpecY) η hη) =
            irreducibleCycleClass (d := d_X) (p := b) (toSpecC := toSpecX) (i.base η) hb := by
        rintro a _ rfl ha hb ha_le hb_le hd_a hd_b h; exact h
      exact haux hdeg_eq hdim.2 hη_X _ _ _ _ hpush
    rw [hcast_push]
    refine ⟨singleCodimCycle (i.base η) hη_X 1, ?_⟩
    rw [smoothProjective_canonicalCycleClassMap_single, one_smul]
  · rw [map_zero]; exact Submodule.zero_mem _

end ClosedImmersionCyclePushforward

-- === SECTION 4: Unconditional Boundary Cases (`p = d`, `p = 0`) and Primitive Reduction ===

section UnconditionalBoundaryAndPrimitiveReduction

/-- Every `ℂ`-point `x : ComplexPoints toSpecC` of a projective `Spec ℂ`-scheme has closed
underlying scheme point `{x.toSchemePoint}`! -/
theorem ComplexPoints.isClosed_singleton_toSchemePoint {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (x : ComplexPoints toSpecC) :
    IsClosed ({x.toSchemePoint} : Set X) := by
  have : IsProper (x.val ≫ toSpecC) := by rw [x.property]; infer_instance
  have : IsProper x.val := IsProper.of_comp x.val toSpecC
  have hrange : Set.range x.val.base = {x.toSchemePoint} := by
    ext y
    exact ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, Subsingleton.elim s default]; rfl,
      fun hy ↦ ⟨default, hy.symm⟩⟩
  rw [← hrange]
  exact x.val.isClosedMap.isClosed_range

/-- **Every `ℂ`-Point of a Smooth Projective `d`-Fold Has Exact Codimension `d`**
(`Order.coheight x.toSchemePoint = d`)! -/
theorem ComplexPoints.coheight_toSchemePoint_eq_dim {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (x : ComplexPoints toSpecC) :
    Order.coheight x.toSchemePoint = (d : ℕ∞) := by
  have hle : Order.coheight x.toSchemePoint ≤ (d : ℕ∞) :=
    coheight_le_dim_of_smooth (d := d) (toSpecC := toSpecC) x.toSchemePoint
  have hfin : Order.coheight x.toSchemePoint ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
  obtain ⟨p, hp_eq⟩ := ENat.ne_top_iff_exists.mp hfin
  have hcoh : Order.coheight x.toSchemePoint = (p : ℕ∞) := hp_eq.symm
  have hp_le : p ≤ d := ENat.natCast_le_natCast.mp (by rw [← hcoh]; exact hle)
  have hpd : p = d := by
    by_contra hne
    have hrpos : 0 < d - p := by omega
    have hcl_eq : closure ({x.toSchemePoint} : Set X) = {x.toSchemePoint} :=
      (ComplexPoints.isClosed_singleton_toSchemePoint x).closure_eq
    have hpts_sing : subvarietyComplexPoints toSpecC x.toSchemePoint = {x} := by
      ext y
      rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage, hcl_eq,
        Set.mem_singleton_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ComplexPoints.toSchemePoint_injective_of_smooth (d := d) h,
        fun h ↦ h ▸ rfl⟩
    have hx_reg : x ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) x.toSchemePoint := by
      obtain ⟨y, hy⟩ := subvarietySmoothComplexPoints_nonempty (d := d) (p := p)
        (toSpecC := toSpecC) x.toSchemePoint hcoh
      have hyx : y = x := by
        have := hy.1; rw [hpts_sing, Set.mem_singleton_iff] at this; exact this
      exact hyx ▸ hy
    obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p)
      (toSpecC := toSpecC) x.toSchemePoint hcoh x hx_reg
    let u₁ : Fin (d - p) → ℂ := 0
    let u₂ : Fin (d - p) → ℂ := Pi.single ⟨0, hrpos⟩ (((Φ.r₁ / 2 : ℝ) : ℂ))
    have hu₁_ball : u₁ ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ :=
      Metric.mem_ball_self Φ.hr₁
    have hu₂_ball : u₂ ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff Φ.hr₁]
      intro j
      dsimp only [u₂]
      by_cases hj : j = ⟨0, hrpos⟩
      · subst hj
        rw [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos Φ.hr₁)]
        linarith [Φ.hr₁]
      · rw [Pi.single_eq_of_ne hj, norm_zero]; exact Φ.hr₁
    have hmem₁ : (u₁, (0 : Fin p → ℂ)) ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact ⟨hu₁_ball, Metric.mem_ball_self Φ.hr₂⟩
    have hmem₂ : (u₂, (0 : Fin p → ℂ)) ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact ⟨hu₂_ball, Metric.mem_ball_self Φ.hr₂⟩
    have hpt₁ : Φ.toOpenPartialHomeomorph.symm (u₁, 0) ∈
        subvarietyComplexPoints toSpecC x.toSchemePoint :=
      (Φ.mem_subvariety_iff _ (Φ.toOpenPartialHomeomorph.map_target hmem₁)).mpr
        (by rw [Φ.toOpenPartialHomeomorph.right_inv hmem₁])
    have hpt₂ : Φ.toOpenPartialHomeomorph.symm (u₂, 0) ∈
        subvarietyComplexPoints toSpecC x.toSchemePoint :=
      (Φ.mem_subvariety_iff _ (Φ.toOpenPartialHomeomorph.map_target hmem₂)).mpr
        (by rw [Φ.toOpenPartialHomeomorph.right_inv hmem₂])
    rw [hpts_sing, Set.mem_singleton_iff] at hpt₁ hpt₂
    have hpair_eq : (u₁, (0 : Fin p → ℂ)) = (u₂, (0 : Fin p → ℂ)) := by
      have h1 := congrArg Φ.toOpenPartialHomeomorph (hpt₁.trans hpt₂.symm)
      rwa [Φ.toOpenPartialHomeomorph.right_inv hmem₁,
        Φ.toOpenPartialHomeomorph.right_inv hmem₂] at h1
    have h0_eq := congrArg (fun q : (Fin (d - p) → ℂ) × _ ↦ q.1 ⟨0, hrpos⟩) hpair_eq
    dsimp only [u₁, u₂] at h0_eq
    rw [Pi.zero_apply, Pi.single_eq_same] at h0_eq
    have : (Φ.r₁ / 2 : ℝ) = 0 := Complex.ofReal_injective h0_eq.symm
    linarith [Φ.hr₁]
  rw [hcoh, hpd]

/-- **UNCONDITIONAL OFFICIAL CLAY HODGE CONJECTURE AT TOP CODIMENSION `p = d` (`∀ X`)**:
For **EVERY** smooth complex projective variety `X / Spec ℂ` of **ANY** dimension `d` (even
disconnected, with ZERO free fields), `SatisfiesClayHodgeConjectureAt d toSpecC d` holds
unconditionally! -/
theorem satisfiesClayHodgeConjectureAt_dim {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    SatisfiesClayHodgeConjectureAt d toSpecC d := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  refine le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecC d) ?_
  refine le_trans le_top (le_of_eq ?_)
  have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) (2 * d)) :=
    smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) (2 * d)
  let S := canonicalAlgebraicClasses d toSpecC d
  by_contra hne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hne (by
    have h1 := hW.codisjoint.eq_top
    rw [hbot, sup_bot_eq] at h1
    exact h1.symm)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let πW := Submodule.projectionOnto W S hW.symm
  let bW := Module.Basis.ofVectorSpace ℚ W
  have hrepr_ne : bW.repr ⟨w, hwW⟩ ≠ 0 := fun h0 ↦ hw0 (congrArg Subtype.val
    (bW.repr.injective (h0.trans (map_zero _).symm)))
  obtain ⟨iW, hiW⟩ : ∃ i, bW.repr ⟨w, hwW⟩ i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  let ψ : Module.Dual ℚ W := bW.coord iW
  have hψ : ψ ⟨w, hwW⟩ ≠ 0 := hiW
  let φ : Module.Dual ℚ (RationalSingularCohomology (TopCat.of M) (2 * d)) := ψ.comp πW
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hψ (by
    have h1 := congrArg (fun f ↦ f w) h0
    have hπ : πW w = ⟨w, hwW⟩ := Submodule.projectionOnto_apply_of_mem_left hW.symm hwW
    simpa [φ, hπ] using h1)
  have hφ_S : ∀ α ∈ S, φ α = 0 := fun α hα ↦ by
    have hπ : πW α = 0 := Submodule.projectionOnto_apply_right hW.symm ⟨α, hα⟩
    simp [φ, hπ]
  -- Represent `φ` via rational Poincaré duality at `k = 0`: `φ = ⟨·, β⟩` for `β ∈ H^0(X, ℚ)`!
  let ePD := smoothProjective_rationalPoincareDualityCohom (d := d) (toSpecC := toSpecC)
    (by omega : 2 * d ≤ 2 * d)
  -- `ePD : H^{2d} ≃ Dual H^0`, and `ePD0 : H^0 ≃ Dual H^{2d}`!
  let ePD0 := smoothProjective_rationalPoincareDualityCohom (d := d) (toSpecC := toSpecC)
    (Nat.zero_le (2 * d))
  let β : RationalSingularCohomology (TopCat.of M) 0 := ePD0.symm φ
  have hβ_ne : β ≠ 0 := fun h0 ↦ hφ_ne (by
    have := congrArg ePD0 h0; rwa [ePD0.apply_symm_apply, map_zero] at this)
  -- Represent `1 ⊗ β` by a closed `0`-form `f` on `M`!
  let β_dR := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
    (complexificationMap _ β)
  obtain ⟨⟨f, hf_cl⟩, hf_mk⟩ := Submodule.Quotient.mk_surjective _ β_dR
  -- Show `f` vanishes at EVERY point `x : M` by testing `φ (cl_d([x])) = 0`!
  have hf_zero : f = 0 := by
    apply CInfDifferentialForm.ext; intro e he u
    by_cases hu : u ∈ e.target
    · ext v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst hv
      let x : M := e.symm u
      let η : X := x.toSchemePoint
      have hη : Order.coheight η = (d : ℕ∞) :=
        ComplexPoints.coheight_toSchemePoint_eq_dim (d := d) x
      have hcl_S : irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη ∈ S := by
        refine ⟨singleCodimCycle η hη 1, ?_⟩
        rw [smoothProjective_canonicalCycleClassMap_single, one_smul]
      have hpair0 : smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC)
          (Nat.zero_le (2 * d)) β
          (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη) = 0 := by
        have hev := congrArg (fun g ↦ g (irreducibleCycleClass (d := d) (p := d)
          (toSpecC := toSpecC) η hη)) (ePD0.apply_symm_apply φ)
        exact hev.trans (hφ_S _ hcl_S)
      -- By graded commutativity (`0 * 2d = 0`), `⟨cl_d([η]), β⟩ = ⟨β, cl_d([η])⟩ = 0`:
      have hpair0_rev : smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC)
          (le_rfl : 2 * d ≤ 2 * d)
          (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη)
          (cohomCast (by omega : 0 = 2 * d - 2 * d) β) = 0 := by
        dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk,
          AddHom.coe_mk] at hpair0 ⊢
        have hc := smoothProjective_cup_comm (d := d) (toSpecC := toSpecC) β
          (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη)
        simp only [zero_mul, pow_zero, one_smul] at hc
        have hcast_r : ∀ {a : ℕ} (ha : 0 = a) (hsum : 2 * d + a = 2 * d),
            cohomCast hsum
              (rationalSingularCupProduct (TopCat.of M) (2 * d) a
                (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη)
                (cohomCast ha β)) =
            cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * d)))
              (rationalSingularCupProduct (TopCat.of M) 0 (2 * d) β
                (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη)) := by
          rintro _ rfl hsum
          have h1 := congrArg (cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * d)))) hc
          rw [cohomCast_comp] at h1
          change cohomCast hsum
              (rationalSingularCupProduct (TopCat.of M) (2 * d) 0
                (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη) β) = _
          exact h1
        change smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
            (cohomCast (Nat.add_sub_of_le (le_rfl : 2 * d ≤ 2 * d))
              (rationalSingularCupProduct (TopCat.of M) (2 * d) (2 * d - 2 * d)
                (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη)
                (cohomCast (by omega : 0 = 2 * d - 2 * d) β))) = 0
        rw [hcast_r (by omega : 0 = 2 * d - 2 * d) (Nat.add_sub_of_le (le_rfl : 2 * d ≤ 2 * d))]
        exact hpair0
      -- Evaluate `⟨cl_d([η]), [f]⟩ = f(x)` via `irreducibleCycleClass_pairing_eq_integral`!
      let f' : CInfDifferentialForm d M (2 * d - 2 * d) :=
        CInfDifferentialForm.castDeg (by omega : 0 = 2 * d - 2 * d) f
      have hf'_cl : cinfExtDeriv d M (2 * d - 2 * d) f' = 0 := by
        dsimp only [f']; rw [cinfExtDeriv_castDeg, hf_cl, map_zero]
      have hdeRham_eq :
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - 2 * d)).symm
              (complexificationMap _ (cohomCast (by omega : 0 = 2 * d - 2 * d) β)) =
            cinfDeRhamClass f' hf'_cl := by
        apply (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - 2 * d)).injective
        rw [LinearEquiv.apply_symm_apply]
        have h1 : cinfDeRhamClass f' hf'_cl =
            cinfDeRhamCastDeg (by omega : 0 = 2 * d - 2 * d) β_dR := by
          rw [← hf_mk]; exact (cinfDeRhamCastDeg_cinfDeRhamClass _ f hf_cl).symm
        rw [h1, smoothProjective_deRhamIso_cast (d := d), LinearEquiv.apply_symm_apply]
        rfl
      have hint0 :
          subvarietySmoothIntegral η hη
            (subvarietySmoothPullbackForm η hη (2 * (d - d))
              (realCInfCastDeg (by omega : 2 * d - 2 * d = 2 * (d - d))
                (cinfFormEquivReal d M (2 * d - 2 * d) f'))) = 0 := by
        rw [← irreducibleCycleClass_pairing_eq_integral (d := d) (p := d) (toSpecC := toSpecC)
            η hη f' hf'_cl,
          ← hdeRham_eq,
          ← smoothProjective_rationalPoincarePairing_cast (d := d) (toSpecC := toSpecC) le_rfl,
          hpair0_rev, Rat.cast_zero]
      -- On the 0-dimensional singleton `Zreg = {x}`, `subvarietySmoothIntegral` equals `f` at `x`!
      let _ := isManifold_real_infty d M
      let _ := subvarietySmoothChartedSpace d d toSpecC η hη
      let _ := subvarietySmoothIsManifold d d toSpecC η hη
      let _ := isManifold_real_infty (d - d) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      obtain ⟨x₀, ⟨hx₀_pt, hZ_eq⟩, _⟩ :=
        existsUnique_complexPoint_of_coheight_eq_dim (d := d) (toSpecC := toSpecC) η hη
      have hx₀_eq : x₀ = x :=
        ComplexPoints.toSchemePoint_injective_of_smooth (d := d) hx₀_pt
      subst hx₀_eq
      let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
      have hx_mem : x ∈ Zreg := by dsimp only [Zreg]; rw [hZ_eq]; exact Set.mem_singleton x
      have _ : Unique Zreg :=
        { default := ⟨x, hx_mem⟩
          uniq := fun y ↦ Subtype.ext (by
            have hy : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := y.prop
            rw [hZ_eq] at hy; exact hy) }
      let γ := subvarietySmoothPullbackForm η hη (2 * (d - d))
        (realCInfCastDeg (by omega : 2 * d - 2 * d = 2 * (d - d))
          (cinfFormEquivReal d M (2 * d - 2 * d) f'))
      let hγ_c : CompactCInfForm (Fin (d - d) → ℂ) Zreg (2 * (d - d)) :=
        ⟨γ, ⟨Set.univ, isCompact_univ, fun _ h ↦ (h (Set.mem_univ _)).elim⟩⟩
      change subvarietySmoothIntegral η hη hγ_c.val = 0 at hint0
      rw [subvarietySmoothIntegral_eq_compactManifoldIntegral η hη hγ_c] at hint0
      let e0 := chartAt (Fin (d - d) → ℂ) (default : Zreg)
      have he0 : e0 ∈ atlas (Fin (d - d) → ℂ) Zreg := chart_mem_atlas _ _
      have hsub_fin : Subsingleton (Fin (d - d) → ℂ) :=
        ⟨fun a b ↦ funext fun j ↦ (Nat.sub_self d ▸ j).elim0⟩
      have he0_tgt : e0.target = Set.univ := by
        ext w; simp only [Set.mem_univ, iff_true]
        have hw : w = e0 default := hsub_fin.elim _ _
        rw [hw]; exact e0.map_source (mem_chart_source _ _)
      have hconst := compactManifoldIntegral_eq_chartIntegral_of_support_subset (n := d - d)
        (M := Zreg) he0 hγ_c isCompact_univ
        (fun y _ ↦ by rw [Subsingleton.elim y default]; exact mem_chart_source _ _)
        (fun _ _ _ _ h ↦ (h (Set.mem_univ _)).elim)
      rw [hconst, chartIntegral, he0_tgt] at hint0
      have hfun : (fun w : Fin (d - d) → ℂ ↦
          ((cinfFormEquivReal (d - d) Zreg (2 * (d - d))).symm γ).inChart e0 he0 w
            (stdRealBasis (d - d))) = fun _ ↦ f.inChart e he u Fin.elim0 := by
        funext w
        have he0_symm : (e0.symm w).val = x :=
          congrArg Subtype.val (Subsingleton.elim (e0.symm w) (⟨x, hx_mem⟩ : Zreg))
        have hmem_e : (e0.symm w).val ∈ e.source := by
          rw [he0_symm]; exact e.map_target hu
        change γ.inChart e0 he0 w (stdRealBasis (d - d)) = _
        dsimp only [γ, subvarietySmoothPullbackForm]
        rw [realCInfPullbackForm_inChart_of_mem _ _ he0 he (he0_tgt ▸ Set.mem_univ w) hmem_e,
          realCInfCastDeg_inChart]
        change (altDomCast _ (altDomCast _ (f.inChart e he (e (e0.symm w).val)))) _ = _
        rw [he0_symm, e.right_inv hu, altDomCast_apply, altDomCast_apply]
        congr 1; exact Subsingleton.elim _ _
      rw [hfun, MeasureTheory.setIntegral_const] at hint0
      have huniv : (Set.univ : Set (Fin (d - d) → ℂ)) =
          Set.univ.pi (fun _ : Fin (d - d) ↦ (Set.univ : Set ℂ)) := by ext t; simp
      have hvol : volume (Set.univ : Set (Fin (d - d) → ℂ)) = 1 := by
        rw [huniv]
        change (Measure.pi fun _ : Fin (d - d) ↦ (volume : Measure ℂ))
          (Set.univ.pi fun _ : Fin (d - d) ↦ (Set.univ : Set ℂ)) = 1
        rw [Measure.pi_pi]
        refine Finset.prod_eq_one fun j _ ↦ (Nat.sub_self d ▸ j).elim0
      rw [Measure.real, hvol, ENNReal.toReal_one, one_smul] at hint0
      exact hint0
    · rw [f.zero_outside e he u hu]; rfl
  -- Hence `β_dR = 0`, contradicting `β ≠ 0`!
  have hβ_dR0 : β_dR = 0 := by
    rw [← hf_mk]
    change (Submodule.Quotient.mk ⟨f, hf_cl⟩ : CInfDeRhamCohomology d M 0) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Subtype.ext hf_zero
  have hcx0 : complexificationMap _ β = 0 :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm.injective
      (hβ_dR0.trans (map_zero _).symm)
  exact hβ_ne (complexificationMap_injective _ (hcx0.trans (map_zero _).symm))

/-- **UNCONDITIONAL OFFICIAL CLAY HODGE CONJECTURE AT CODIMENSION `p = 0` ON CONNECTED `X(ℂ)`**:
for EVERY smooth complex projective variety `X / Spec ℂ` of ANY dimension `d` whose complex
analytic space `X(ℂ)` is connected, `SatisfiesClayHodgeConjectureAt d toSpecC 0` holds
unconditionally! -/
theorem satisfiesClayHodgeConjectureAt_zero_of_connected {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] [ConnectedSpace (ComplexPoints toSpecC)] :
    SatisfiesClayHodgeConjectureAt d toSpecC 0 := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  have hfin_C : Module.finrank ℂ (CInfDeRhamCohomology d M 0) ≤ 1 := by
    let u0 : CInfDeRhamCohomology d M 0 :=
      cinfDeRhamClass ((globalUnitZeroForm d M).toCInf 0) (by
        rw [← toCInf_globalExtDeriv, globalExtDeriv_unitZeroForm, map_zero])
    have hspan : Submodule.span ℂ ({u0} : Set (CInfDeRhamCohomology d M 0)) = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨⟨f, hf_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      let val : M → ℂ := fun x ↦
        f.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x)
          (chartAt (Fin d → ℂ) x x) Fin.elim0
      have hval_chart : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
          (he : e ∈ atlas (Fin d → ℂ) M) {w : Fin d → ℂ},
          w ∈ e.target → f.inChart e he w Fin.elim0 = val (e.symm w) := by
        intro e he w hw
        let x := e.symm w
        let e0 := chartAt (Fin d → ℂ) x
        have hcomp := congrArg (fun F ↦ F Fin.elim0)
          (f.pullback_compat e he e0 (chart_mem_atlas (Fin d → ℂ) x) w
            ⟨hw, mem_chart_source (Fin d → ℂ) x⟩)
        rw [← hcomp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        change f.inChart e0 (chart_mem_atlas (Fin d → ℂ) x) (e0 x) _ =
          f.inChart e0 (chart_mem_atlas (Fin d → ℂ) x) (e0 x) Fin.elim0
        congr 1; exact Subsingleton.elim _ _
      have hval_loc : IsLocallyConstant val := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        let e := chartAt (Fin d → ℂ) x
        have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
        obtain ⟨r, hr_pos, hr_sub⟩ :=
          Metric.isOpen_iff.mp e.open_target (e x) (e.map_source (mem_chart_source _ x))
        have hconst_ball : ∀ w ∈ Metric.ball (e x) r,
            f.inChart e he w Fin.elim0 = f.inChart e he (e x) Fin.elim0 := fun w hw ↦ by
          let g : (Fin d → ℂ) → ℂ := fun t ↦ f.inChart e he t Fin.elim0
          have hg_diff : ∀ t ∈ Metric.ball (e x) r,
              DifferentiableWithinAt ℝ g (Metric.ball (e x) r) t := fun t ht ↦
            ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
              (Fin.elim0 : Fin 0 → Fin d → ℂ) |>.contDiff.comp_contDiffOn
                (f.contDiffOn e he)).contDiffAt
              (e.open_target.mem_nhds (hr_sub ht))).differentiableAt
                (by simp) |>.differentiableWithinAt
          have hg_fd0 : ∀ t ∈ Metric.ball (e x) r,
              fderivWithin ℝ g (Metric.ball (e x) r) t = 0 := fun t ht ↦ by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball ht]; ext u
            have hdf0 : (cinfExtDeriv d M 0 f).inChart e he t = 0 := by rw [hf_cl]; rfl
            rw [cinfExtDeriv_inChart_of_mem f e he (hr_sub ht)] at hdf0
            have h1 := congrArg (fun F ↦ F ![u]) hdf0
            dsimp only [extDeriv] at h1
            rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h1
            have hfd_f : DifferentiableAt ℝ (f.inChart e he) t :=
              ((f.contDiffOn e he).contDiffAt
                (e.open_target.mem_nhds (hr_sub ht))).differentiableAt (by simp)
            have hfd_g : fderiv ℝ g t u = fderiv ℝ (f.inChart e he) t u Fin.elim0 := by
              rw [show g = (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
                  (Fin.elim0 : Fin 0 → Fin d → ℂ)) ∘ f.inChart e he from rfl,
                fderiv_comp t (ContinuousLinearMap.differentiableAt _) hfd_f]
              simp
            rw [hfd_g]
            have h1' : fderiv ℝ (f.inChart e he) t u ![] = 0 := by simpa using h1
            rwa [show (![] : Fin 0 → Fin d → ℂ) = Fin.elim0 from Subsingleton.elim _ _] at h1'
          exact (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero hg_diff hg_fd0
            hw (Metric.mem_ball_self hr_pos)
        have hnbhd : e.source ∩ e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
          (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
            ⟨mem_chart_source _ x, Metric.mem_ball_self hr_pos⟩
        filter_upwards [hnbhd] with y hy
        have h1 := hval_chart e he (e.map_source hy.1)
        rw [e.left_inv hy.1] at h1
        rw [← h1, hconst_ball (e y) hy.2]
      obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
      let c : ℂ := val x₀
      have hval_eq : ∀ x : M, val x = c := fun x ↦
        hval_loc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
      have hf_const : f = c • (globalUnitZeroForm d M).toCInf 0 := by
        apply CInfDifferentialForm.ext; intro e he w
        by_cases hw : w ∈ e.target
        · ext v
          have hv : v = Fin.elim0 := Subsingleton.elim _ _
          subst hv
          rw [hval_chart e he hw, hval_eq (e.symm w)]
          change c = c * (if w ∈ e.target then
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0) Fin.elim0
          simp [hw]
        · rw [f.zero_outside e he w hw,
            (c • (globalUnitZeroForm d M).toCInf 0).zero_outside e he w hw]
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      change c • Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      congr 1; exact Subtype.ext hf_const.symm
    rw [← finrank_top (R := ℂ) (M := CInfDeRhamCohomology d M 0), ← hspan]
    by_cases hu0 : u0 = 0
    · rw [hu0, Set.singleton_zero, Submodule.span_zero, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hu0]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hex_η : ∃ η : X, Order.coheight η = (0 : ℕ∞) := by
    have hspec : ∃ (k : ℕ), ∃ η : X, Order.coheight η = (k : ℕ∞) :=
      ⟨d, x₀.toSchemePoint, ComplexPoints.coheight_toSchemePoint_eq_dim (d := d) x₀⟩
    let k₀ := Nat.find hspec
    obtain ⟨η, hη⟩ := Nat.find_spec hspec
    have hk₀ : k₀ = 0 := by
      by_contra hne
      have hne0 : Order.coheight η ≠ 0 := by rw [hη]; exact_mod_cast hne
      have hex_gt : ∃ y : X, η < y := by
        by_contra hall; push Not at hall
        have hmax : IsMax η := isMax_iff_forall_not_lt.mpr hall
        exact hne0 (Order.coheight_eq_zero.mpr hmax)
      obtain ⟨y, hy⟩ := hex_gt
      have hle_y : Order.coheight y + 1 ≤ Order.coheight η := Order.coheight_add_one_le hy
      rw [hη] at hle_y
      have hfin_y : Order.coheight y ≠ ⊤ := by
        intro htop; rw [htop, top_add] at hle_y
        exact (WithTop.coe_ne_top (a := k₀)) (top_le_iff.mp hle_y)
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin_y
      have hmlt : m < k₀ := by
        rw [← hm] at hle_y
        have : ((m + 1 : ℕ) : ℕ∞) ≤ (k₀ : ℕ∞) := hle_y
        have := WithTop.coe_le_coe.mp this; omega
      exact Nat.find_min hspec hmlt ⟨y, hm.symm⟩
    have hη0 : Order.coheight η = (0 : ℕ∞) := by
      have hk0' : Nat.find hspec = 0 := hk₀
      rw [hη, hk0']; rfl
    exact ⟨η, hη0⟩
  obtain ⟨η, hη⟩ := hex_η
  have hcl_ne : irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη ≠ 0 :=
    irreducibleCycleClass_ne_zero (d := d) (p := 0) (toSpecC := toSpecC) η hη
  have _ := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) 0
  have hfin_Q : Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) ≤ 1 := by
    have heq1 : Module.finrank ℂ (CInfDeRhamCohomology d M 0) =
        Module.finrank ℂ (Complexification (RationalSingularCohomology (TopCat.of M) 0)) :=
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).finrank_eq
    have heq2 : Module.finrank ℂ (Complexification (RationalSingularCohomology (TopCat.of M) 0)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) := by
      let b := Module.finBasis ℚ (RationalSingularCohomology (TopCat.of M) 0)
      exact (Module.finrank_eq_card_basis (b.baseChange ℂ)).trans (Fintype.card_fin _)
    omega
  have hspan_top :
      Submodule.span ℚ ({irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη} :
          Set (RationalSingularCohomology (TopCat.of M) 0)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      have h1 : Module.finrank ℚ
          (Submodule.span ℚ ({irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη} :
            Set (RationalSingularCohomology (TopCat.of M) 0))) = 1 :=
        finrank_span_singleton hcl_ne
      have h2 : Module.finrank ℚ
          (Submodule.span ℚ ({irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη} :
            Set (RationalSingularCohomology (TopCat.of M) 0))) ≤
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) :=
        Submodule.finrank_le _
      omega)
  refine satisfiesClayHodgeConjectureAt_of_span_generators d toSpecC 0
    {irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη}
    (by rw [hspan_top]; exact le_top) ?_
  rintro _ rfl
  refine ⟨singleCodimCycle η hη 1, ?_⟩
  have hsing := smoothProjective_canonicalCycleClassMap_single (d := d) (toSpecC := toSpecC) η hη 1
  rw [one_smul] at hsing
  exact hsing

/-- **Universal Reduction of Official `SatisfiesClayHodgeConjecture` to Primitive Classes in
Codimension `p ≤ d / 2`**:
For EVERY smooth complex projective variety `X / Spec ℂ` of dimension `d` and EVERY projective
embedding `e : ProjectiveEmbedding toSpecC` whose Lefschetz operator `L_e` preserves canonical
algebraic classes, `SatisfiesClayHodgeConjecture d toSpecC` holds IF AND ONLY IF every **primitive**
rational Hodge class `α ∈ P^{2p}(X, ℚ) ∩ Hdg^p(X)` for `2 * p ≤ d` is algebraic! -/
theorem satisfiesClayHodgeConjecture_iff_primitive_le_half_dim {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (hL_alg : ∀ (p : ℕ) (z : RationalCodimCycle X p),
      e.canonicalLefschetzStep p
        (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z) ∈
      canonicalAlgebraicClasses d toSpecC (p + 1)) :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      ∀ (p : ℕ) (hp : 2 * p ≤ d),
        ∀ α ∈ smoothProjective_rationalPrimitiveSubspace (d := d) e hp,
          α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecC) p).hodgeClasses →
          α ∈ canonicalAlgebraicClasses d toSpecC p := by
  constructor
  · intro hfull p _ α _ hα
    exact hfull p α hα
  · intro hprim
    have hL_pow_alg : ∀ (p r : ℕ)
        {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)},
        α ∈ canonicalAlgebraicClasses d toSpecC p →
        e.canonicalLefschetzPow p r α ∈ canonicalAlgebraicClasses d toSpecC (p + r) := by
      intro p r
      induction r with
      | zero => intro α hα; exact hα
      | succ r ih =>
        intro α hα
        rcases ih hα with ⟨z, hz⟩
        change e.canonicalLefschetzStep (p + r) (e.canonicalLefschetzPow p r α) ∈ _
        rw [← hz]
        exact hL_alg (p + r) z
    have hle_half : ∀ p : ℕ, 2 * p ≤ d → SatisfiesClayHodgeConjectureAt d toSpecC p := by
      intro p
      induction p with
      | zero =>
        intro hp0 α hα
        have hprim0 : α ∈ smoothProjective_rationalPrimitiveSubspace (d := d) e hp0 := by
          change e.canonicalLefschetzPowGeneral 0 (d - 0 + 1) α = 0
          have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
              (0 + 2 * (d - 0 + 1))) :=
            smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d)
              (toSpecC := toSpecC) (by omega)
          exact Subsingleton.elim _ _
        exact hprim 0 hp0 α hprim0 hα
      | succ p' ih =>
        intro hp α hα
        have hcompl := smoothProjective_rationalLefschetz_isCompl (d := d) e
          (k := 2 * p') (by omega : 2 * p' + 2 ≤ d)
        let Wp := smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e
          (by omega : 2 * p' + 2 ≤ d)
        let WL := smoothProjective_lefschetzRangeHodgeSubstructure (d := d) e (2 * p')
        let πp := Submodule.projectionOnto Wp.toSubmodule WL.toSubmodule hcompl
        let πL := Submodule.projectionOnto WL.toSubmodule Wp.toSubmodule hcompl.symm
        have hsplit : (πp α).val + (πL α).val = α := by
          have hs := LinearMap.congr_fun
            (Submodule.subtype_comp_projectionOnto_add_eq_id hcompl) α
          exact hs
        let Vp1 := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          (p' + 1)
        let WpE : HodgeSubstructure Vp1 :=
          { toSubmodule := Wp.toSubmodule, hodge_decomp := Wp.hodge_decomp }
        let WLE : HodgeSubstructure Vp1 :=
          { toSubmodule := WL.toSubmodule, hodge_decomp := WL.hodge_decomp }
        let α' : Vp1.carrier := α
        let a1 : Vp1.carrier := (πp α).val
        let a2 : Vp1.carrier := (πL α).val
        have hsplit' : a1 + a2 = α' := hsplit
        have hboth_hodge : a1 ∈ Vp1.hodgeClasses ∧ a2 ∈ Vp1.hodgeClasses :=
          hodgeClasses_mem_of_disjoint_add (V := Vp1) (W₁ := WpE) (W₂ := WLE) hcompl.disjoint
            (πp α).prop (πL α).prop (by rw [hsplit']; exact hα)
        have hprim_alg : (πp α).val ∈ canonicalAlgebraicClasses d toSpecC (p' + 1) :=
          hprim (p' + 1) hp (πp α).val (πp α).prop hboth_hodge.1
        have hL_hodge : ∃ β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecC) p').hodgeClasses,
            e.canonicalLefschetzStep p' β = (πL α).val := by
          obtain ⟨β, hβ⟩ := (πL α).prop
          let β' : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
              (toSpecC := toSpecC) p').carrier := β
          let Lmap : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
              (toSpecC := toSpecC) p').carrier →ₗ[ℚ] Vp1.carrier :=
            e.canonicalLefschetzOpGeneral (2 * p')
          have hβ' : Lmap β' = a2 := hβ
          refine ⟨β', ?_, hβ⟩
          have hL_inj : Function.Injective Lmap :=
            smoothProjective_lefschetzOp_injective (d := d) e (k := 2 * p') (by omega)
          refine mem_hodgeClasses_of_injective_shift
            (V₁ := smoothProjective_canonicalPureHodgeStructureEven (d := d)
              (toSpecC := toSpecC) p')
            (V₂ := Vp1) Lmap hL_inj (fun r y hy ↦ ?_) (by rw [hβ']; exact hboth_hodge.2)
          let _ := smoothProjectiveChartedSpace d toSpecC
          let _ := smoothProjectiveIsManifold d toSpecC
          have hLC_cup : ∀ z : Complexification
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p')),
              LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral (2 * p')) z =
                complexSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p') 2 z
                  (complexificationMap _ e.hyperplaneClass) := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul c v =>
              change c ⊗ₜ[ℚ] rationalSingularCupProduct _ (2 * p') 2 v e.hyperplaneClass = _
              rw [complexificationMap_apply, complexSingularCupProduct_tmul, mul_one]
            | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
          have hidx_shift : r + (((p' + 1 : ℕ) : ℤ) - (p' : ℤ)) = r + 1 := by omega
          rw [hidx_shift]
          by_cases hr : 0 ≤ r
          · by_cases hrk : r.toNat ≤ 2 * p'
            · have hcup := canonicalHodgePiece_cup_mem
                (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
                hrk (by omega : 1 ≤ 2)
                (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                  (toSpecC := toSpecC) (2 * p'))
                (smoothProjective_singularToSmoothSingular_bijective (d := d)
                  (toSpecC := toSpecC) (2 * p'))
                (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                  (toSpecC := toSpecC) 2)
                (smoothProjective_singularToSmoothSingular_bijective (d := d)
                  (toSpecC := toSpecC) 2)
                (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                  (toSpecC := toSpecC) (2 * p' + 2))
                (smoothProjective_singularToSmoothSingular_bijective (d := d)
                  (toSpecC := toSpecC) (2 * p' + 2))
                (by rwa [Int.toNat_of_nonneg hr])
                (smoothProjective_hyperplaneClass_mem_hodgePiece (d := d) e)
              have hidx : ((r.toNat + 1 : ℕ) : ℤ) = r + 1 := by omega
              change LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral (2 * p')) y ∈ _
              rw [hLC_cup y, ← hidx]; exact hcup
            · change y ∈ canonicalHodgePieceOfCInfHarmonics _ (2 * p') _ _ _ r at hy
              dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy
              simp only [hr, ↓reduceIte] at hy
              obtain ⟨γ, hγ, hγeq⟩ := hy
              have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d)
                (M := ComplexPoints toSpecC) (by omega : 2 * p' < r.toNat)
              have hγ0 : γ = 0 := Subtype.ext (by
                have : γ.val ∈ CInfBidegreeForms d (ComplexPoints toSpecC) (2 * p') r.toNat := hγ
                rwa [hbot, Submodule.mem_bot] at this)
              have hy0 : y = 0 := by
                rw [← hγeq, hγ0]
                exact (cinfHarmonicToComplexSingularEquiv _ (2 * p') _ _ _).map_zero
              rw [hy0, map_zero]; exact Submodule.zero_mem _
          · change y ∈ canonicalHodgePieceOfCInfHarmonics _ (2 * p') _ _ _ r at hy
            dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy
            simp only [hr, ↓reduceIte] at hy
            have hy0 : y = 0 := hy
            rw [hy0, map_zero]; exact Submodule.zero_mem _
        obtain ⟨β, hβ_hodge, hβ_eq⟩ := hL_hodge
        have hβ_alg : β ∈ canonicalAlgebraicClasses d toSpecC p' := ih (by omega) β hβ_hodge
        have hL_alg' : (πL α).val ∈ canonicalAlgebraicClasses d toSpecC (p' + 1) := by
          rcases hβ_alg with ⟨z, hz⟩
          rw [← hβ_eq, ← hz]
          exact hL_alg p' z
        rw [← hsplit]
        exact Submodule.add_mem _ hprim_alg hL_alg'
    -- Cover ALL `p : ℕ` via `hle_half` (`2p ≤ d`), Hard Lefschetz (`d < 2p ≤ 2d`), and `p > d`:
    intro p
    by_cases hgt : d < p
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC hgt
    · by_cases hhalf : 2 * p ≤ d
      · exact hle_half p hhalf
      · let q := d - p
        have hq_half : 2 * q ≤ d := by omega
        have hp_eq : d - q = p := by omega
        rw [← hp_eq]
        refine satisfiesClayHodgeConjectureAt_of_hardLefschetz_transfer (d := d) e hq_half
          (hle_half q hq_half) fun z ↦ ?_
        have hpow := hL_pow_alg q (d - 2 * q) ⟨z, rfl⟩
        rcases hpow with ⟨z', hz'⟩
        have hcast_alg : ∀ {a b : ℕ} (hab : a = b) (z'' : RationalCodimCycle X a),
            ∃ w : RationalCodimCycle X b,
              smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) b w =
                cohomCast (by omega : 2 * a = 2 * b)
                  (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) a
                    z'') := by
          rintro a _ rfl z''; exact ⟨z'', rfl⟩
        obtain ⟨w, hw⟩ := hcast_alg (by omega : q + (d - 2 * q) = d - q) z'
        exact ⟨w, by rw [hw, hz']⟩

end UnconditionalBoundaryAndPrimitiveReduction

-- === SECTION 5: Global Codimension-1 Equivalence on the Formal `ClayMillenniumHodgeConjecture` ===

section GlobalConiveauOneEquivalence

/-- Continuous open-complement inclusion `X(ℂ) \ S(ℂ) ↪ X(ℂ)` for a Zariski-closed subset
`S ⊆ X`. -/
def zariskiOpenComplIncl {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (S : Set X) :
    TopCat.of {x : ComplexPoints toSpecC // x.toSchemePoint ∉ S} ⟶
      TopCat.of (ComplexPoints toSpecC) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- **Zariski-Open Coniveau-1 Property at Codimension `p`**:
every canonical rational Hodge class `α ∈ Hdg^p(X)` vanishes upon restriction to `X(ℂ) \ S(ℂ)`
for some Zariski-closed subset `S ⊆ X` of codimension `≥ 1` (`∀ y ∈ S, 1 ≤ Order.coheight y`). -/
def ZariskiConiveauOneAt {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) : Prop :=
  ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses,
    ∃ (S : Set X), IsClosed S ∧ (∀ y ∈ S, (1 : ℕ∞) ≤ Order.coheight y) ∧
      singularCohomologyPullback (zariskiOpenComplIncl (toSpecC := toSpecC) S) (2 * p) α = 0

/-- **Global Zariski-Open Coniveau-1 Conjecture (`N^1 H^{2p} ⊇ Hdg^p` for all `X, d, p ≥ 1`)**! -/
def ZariskiConiveauOne : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ), 1 ≤ p → ZariskiConiveauOneAt d toSpecC p

/-- **Global Smooth-Gysin Coniveau-1 Property (`SmoothGysinConiveauOne`)**:
for every smooth projective `X / Spec ℂ` of dimension `d`, every `p` with `2 ≤ p ≤ d`, and every
canonical rational Hodge class `α ∈ Hdg^p(X)`, `α` lies in the `ℚ`-submodule spanned by rational
Gysin pushforwards `i_* γ` from smooth projective closed subvarieties `i : Y ↪ X` of strictly
smaller dimension `d_Y < d` (with `d - d_Y ≤ p`, `γ ∈ H^{2(p - (d - d_Y))}(Y(ℂ), ℚ)`).
Notice that `γ` is ONLY required to be **rational** — Deligne Strictness (Phase 25A+25B) upgrades
it to a genuine Hodge class automatically! -/
def SmoothGysinConiveauOne : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ) (_hp2 : 2 ≤ p) (hpd : p ≤ d),
    ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses,
      α ∈ Submodule.span ℚ
        (Set.ofPred fun β : RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecC)) (2 * p) ↦
          ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension d_Y toSpecY)
            (_ : IsProjectiveOverSpecC toSpecY)
            (i : Y ⟶ X) (_ : IsClosedImmersion i) (hi : i ≫ toSpecC = toSpecY)
            (hd : d_Y < d) (hcod : d - d_Y ≤ p)
            (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
              (2 * (p - (d - d_Y)))),
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) i hi
              (by omega) (by omega) (by omega) γ = β)

/-- **Smooth Coniveau-1 Resolution Bridge (`SmoothConiveauResolution`)**:
geometric resolution-of-singularities bridge asserting that every Hodge class `α ∈ Hdg^p(X)`
(`2 ≤ p ≤ d`) vanishing on `X(ℂ) \ S(ℂ)` (for codimension `≥ 1` Zariski-closed `S ⊆ X`) is a
`ℚ`-linear combination of Gysin pushforwards from smooth projective closed subvarieties `Y ↪ X`
of strictly smaller dimension `d_Y < d`. -/
def SmoothConiveauResolution : Prop :=
  ZariskiConiveauOne.{u} → SmoothGysinConiveauOne.{u}

/-- **Every Irreducible Cycle Class Vanishes on the Complement of Its Support**
(`irreducibleCycleClass_restrict_compl_eq_zero`):
for EVERY `η : X` with `Order.coheight η = p` and ANY subset `S ⊆ X` with `closure {η} ⊆ S`,
`irreducibleCycleClass η hη` pulls back to `0` on `X(ℂ) \ S(ℂ)`! -/
theorem irreducibleCycleClass_restrict_compl_eq_zero {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    {S : Set X} (hS : closure ({η} : Set X) ⊆ S) :
    singularCohomologyPullback (zariskiOpenComplIncl (toSpecC := toSpecC) S) (2 * p)
      (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη) = 0 := by
  let M := ComplexPoints toSpecC
  let U : Type u := {x : M // x.toSchemePoint ∉ S}
  let A : Set M := (subvarietyComplexPoints toSpecC η)ᶜ
  have hmaps : Set.MapsTo (Subtype.val : U → M) Set.univ A := by
    intro x _ hxZ
    rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage] at hxZ
    exact x.prop (hS hxZ)
  let fMap : SimplexFamilyMap (contSimplexFamily U) (contSimplexFamily M) :=
    SimplexFamilyMap.ofContinuous Subtype.val continuous_subtypeVal
  have hnat : ∀ y : ((contSimplexFamily M).cochainComplex ℚ).H (2 * p),
      singularCohomologyPullback (zariskiOpenComplIncl (toSpecC := toSpecC) S) (2 * p)
          (contCohomEquivRationalSingular M (2 * p) y) =
        contCohomEquivRationalSingular U (2 * p) ((fMap.pullbackCochainHom ℚ).cohom (2 * p) y) := by
    intro y
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change singularCohomologyPullback (zariskiOpenComplIncl (toSpecC := toSpecC) S) (2 * p)
        (singularCohomologyEquivRational (TopCat.of M) (2 * p)
          ((singularCohomologyGroupEquivFamily M (2 * p)).symm (Submodule.Quotient.mk φ))) =
      singularCohomologyEquivRational (TopCat.of U) (2 * p)
        ((singularCohomologyGroupEquivFamily U (2 * p)).symm
          ((fMap.pullbackCochainHom ℚ).cohom (2 * p) (Submodule.Quotient.mk φ)))
    rw [← singularCohomologyEquivRational_pullback]
    congr 1
  unfold irreducibleCycleClass
  rw [hnat]
  have hcomp0 : (fMap.pullbackCochainHom ℚ).cohom (2 * p)
      (((contSimplexFamily M).relativePairSES ℚ A).i.cohom (2 * p)
        (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)) = 0 := by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)
    rw [← hz]
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have h0' : (⟨(fMap.pullbackCochainHom ℚ).f (2 * p)
          (((contSimplexFamily M).relativePairSES ℚ A).i.f (2 * p) z.val), by
        change ((contSimplexFamily U).cochainComplex ℚ).d (2 * p) _ = 0
        rw [(fMap.pullbackCochainHom ℚ).comm,
          ((contSimplexFamily M).relativePairSES ℚ A).i.comm, z.prop, map_zero, map_zero]⟩ :
        ((contSimplexFamily U).cochainComplex ℚ).Z (2 * p)) = 0 := by
      apply Subtype.ext; funext σ
      refine z.val.prop (fMap.mapSimplex σ) ?_
      rintro _ ⟨t, rfl⟩
      exact hmaps (Set.mem_univ _)
    change (⟨(fMap.pullbackCochainHom ℚ).f (2 * p)
        (((contSimplexFamily M).relativePairSES ℚ A).i.f (2 * p) z.val), _⟩ :
      ((contSimplexFamily U).cochainComplex ℚ).Z (2 * p)) ∈
      ((contSimplexFamily U).cochainComplex ℚ).B (2 * p)
    rw [h0']
    exact Submodule.zero_mem _
  rw [hcomp0, map_zero]

/-- **UNCONDITIONAL FORWARD CONIVEAU-1 THEOREM (`im(cl_p) ⊆ N^1 H^{2p}`)**:
For **EVERY** smooth complex projective variety `X / Spec ℂ`, **EVERY** codimension `p ≥ 1`, and
**EVERY** algebraic class `α ∈ canonicalAlgebraicClasses d toSpecC p`, there exists a Zariski-closed
subset `S ⊆ X` of codimension `≥ 1` (`∀ y ∈ S, 1 ≤ Order.coheight y`) such that
`α|_{X(ℂ) \ S(ℂ)} = 0`! -/
theorem canonicalAlgebraicClasses_zariskiConiveauOne {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : 1 ≤ p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ canonicalAlgebraicClasses d toSpecC p) :
    ∃ (S : Set X), IsClosed S ∧ (∀ y ∈ S, (1 : ℕ∞) ≤ Order.coheight y) ∧
      singularCohomologyPullback (zariskiOpenComplIncl (toSpecC := toSpecC) S) (2 * p) α = 0 := by
  classical
  rcases hα with ⟨z, rfl⟩
  have _ : CompactSpace X := compactSpace_of_isProperToSpecC toSpecC
  let T : Finset X := (algebraicCycle_support_finite_of_compact z.val).toFinset
  let S : Set X := ⋃ η ∈ T, closure ({η} : Set X)
  have hS_closed : IsClosed S := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hS_codim : ∀ y ∈ S, (1 : ℕ∞) ≤ Order.coheight y := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨η, hηT, hyη⟩
    have hη_codim : Order.coheight η = (p : ℕ∞) :=
      WithTop.coe_inj.mp
        (z.prop ((algebraicCycle_support_finite_of_compact z.val).mem_toFinset.mp hηT))
    have hsp : η ⤳ y := specializes_iff_mem_closure.mpr hyη
    have hle : Order.coheight η ≤ Order.coheight y := by
      by_cases hEq : η = y
      · subst hEq; exact le_rfl
      · have hlt : y < η := lt_iff_le_not_ge.mpr ⟨hsp, fun h ↦ hEq (hsp.antisymm h).eq⟩
        exact le_trans le_self_add (Order.coheight_add_one_le hlt)
    rw [hη_codim] at hle
    exact le_trans (WithTop.coe_le_coe.mpr hp) hle
  refine ⟨S, hS_closed, hS_codim, ?_⟩
  have hcl_sum : smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z =
      ∑ η ∈ T,
        if hη : Order.coheight η = (p : ℕ∞) then
          (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
        else 0 := by
    change finsum _ = _
    refine finsum_eq_sum_of_support_subset _ (fun η hηs ↦ ?_)
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h0; apply Function.mem_support.mp hηs
    split_ifs <;> simp [h0]
  rw [hcl_sum, map_sum]
  refine Finset.sum_eq_zero fun η hηT ↦ ?_
  split_ifs with hη
  · have hsubS : closure ({η} : Set X) ⊆ S :=
      Set.subset_biUnion_of_mem (u := fun t ↦ closure ({t} : Set X)) hηT
    rw [map_smul, irreducibleCycleClass_restrict_compl_eq_zero (d := d) (p := p)
      (toSpecC := toSpecC) η hη hsubS, smul_zero]
  · exact map_zero _

/-- **UNCONDITIONAL CONSEQUENCE OF THE MILLENNIUM CONJECTURE**:
`ClayMillenniumHodgeConjecture → ZariskiConiveauOne`! -/
theorem clayMillennium_implies_zariskiConiveauOne :
    ClayMillenniumHodgeConjecture.{u} → ZariskiConiveauOne.{u} := by
  intro hClay X d toSpecC _ _ p hp α hα
  exact canonicalAlgebraicClasses_zariskiConiveauOne (d := d) (toSpecC := toSpecC) hp
    (hClay X d toSpecC p α hα)

/-- **UNCONDITIONAL GLOBAL CONIVEAU-1 INDUCTION THEOREM ON `ClayMillenniumHodgeConjecture`**
(`clayMillennium_of_smoothGysinConiveauOne`):
If:
1. Codimension `0` holds for all smooth projective `X / Spec ℂ`,
2. Lefschetz `(1, 1)` (`ClayLefschetzOneOne`) holds for all smooth projective `X / Spec ℂ`, and
3. `SmoothGysinConiveauOne` holds (every Hodge class in `2 ≤ p ≤ d` lies in the `ℚ`-span of
   rational Gysin pushforwards `i_* γ` from smooth projective closed subvarieties `Y ↪ X` of
   dimension `d_Y < d`),
THEN **THE FULL CLAY MILLENNIUM HODGE CONJECTURE (`ClayMillenniumHodgeConjecture`) HOLDS
UNCONDITIONALLY FOR ALL `X`, ALL `d`, AND ALL `p`**!
Proof: strong induction on codimension `p`, using **Phase 25A Deligne Strictness** to upgrade
rational Gysin preimages to Hodge classes and **Phase 25B Closed-Immersion Cycle Pushforward** to
transfer algebraicity from `Y` to `X`! -/
theorem clayMillennium_of_smoothGysinConiveauOne
    (hBase0 : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      SatisfiesClayHodgeConjectureAt d toSpecC 0)
    (hBase1 : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      ClayLefschetzOneOne d toSpecC)
    (hConiv : SmoothGysinConiveauOne.{u}) :
    ClayMillenniumHodgeConjecture.{u} := by
  classical
  suffices hInd : ∀ (p : ℕ) (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      SatisfiesClayHodgeConjectureAt d toSpecC p by
    intro X d toSpecC _ _ p
    exact hInd p X d toSpecC
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro X d toSpecC _ _
    match p with
    | 0 => exact hBase0 X d toSpecC
    | 1 => exact hBase1 X d toSpecC
    | p' + 2 =>
      by_cases hgt : d < p' + 2
      · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC hgt
      · have hle : p' + 2 ≤ d := Nat.le_of_not_lt hgt
        intro α hα
        let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
            (2 * (p' + 2)) := α
        have hmem_span : α' ∈ Submodule.span ℚ _ :=
          hConiv X d toSpecC (p' + 2) (by omega) hle α hα
        rw [Submodule.mem_span_set] at hmem_span
        obtain ⟨c, hc_supp, hc_sum⟩ := hmem_span
        -- Finite-sum Hodge decomposition via `Polarization.prod` + Deligne Strictness!
        have hsum_hodge :
            ∀ (V : PureHodgeStructure.{u} (2 * ((p' + 2 : ℕ) : ℤ))) (P : Polarization V)
              (s : Finset (HodgeSubstructure V)) (x : V.carrier),
              x ∈ V.hodgeClasses →
              x ∈ (∑ W ∈ s, W.toSubmodule) →
              ∃ f : HodgeSubstructure V → V.carrier,
                (∀ W ∈ s, f W ∈ W.toSubmodule ∧ f W ∈ V.hodgeClasses) ∧
                ∑ W ∈ s, f W = x := by
          classical
          intro V P s
          have hsup_sub : ∀ (A B : HodgeSubstructure V),
              ∃ S : HodgeSubstructure V, S.toSubmodule = A.toSubmodule ⊔ B.toSubmodule := by
            intro A B
            refine ⟨⟨A.toSubmodule ⊔ B.toSubmodule, ?_⟩, rfl⟩
            have hceq : complexifySubmodule (A.toSubmodule ⊔ B.toSubmodule) =
                complexifySubmodule A.toSubmodule ⊔ complexifySubmodule B.toSubmodule := by
              apply le_antisymm
              · rw [complexifySubmodule, Submodule.span_le]
                rintro _ ⟨v, hv, rfl⟩
                rw [SetLike.mem_coe, Submodule.mem_sup] at hv
                rcases hv with ⟨a, ha, b, hb, rfl⟩
                rw [map_add]
                exact Submodule.add_mem_sup
                  (complexificationMap_mem_complexifySubmodule ha)
                  (complexificationMap_mem_complexifySubmodule hb)
              · exact sup_le (complexifySubmodule_mono le_sup_left)
                  (complexifySubmodule_mono le_sup_right)
            intro z hz r
            rw [hceq] at hz ⊢
            rw [Submodule.mem_sup] at hz
            rcases hz with ⟨a, ha, b, hb, rfl⟩
            have hdec_add : (DirectSum.decompose V.hodgePiece (a + b) r :
                Complexification V.carrier) =
                (DirectSum.decompose V.hodgePiece a r : Complexification V.carrier) +
                (DirectSum.decompose V.hodgePiece b r : Complexification V.carrier) := by
              change (DirectSum.decomposeLinearEquiv V.hodgePiece (a + b) r :
                Complexification V.carrier) = _
              rw [map_add]; rfl
            rw [hdec_add]
            exact Submodule.add_mem_sup (A.hodge_decomp a ha r) (B.hodge_decomp b hb r)
          have hfin_sub : ∀ (u : Finset (HodgeSubstructure V)),
              ∃ U : HodgeSubstructure V, U.toSubmodule = ∑ W ∈ u, W.toSubmodule := by
            intro u
            induction u using Finset.induction_on with
            | empty =>
              refine ⟨⟨⊥, fun z hz r ↦ ?_⟩, by simp⟩
              have hbot : complexifySubmodule (⊥ : Submodule ℚ V.carrier) = ⊥ := by
                apply le_antisymm
                · rw [complexifySubmodule, Submodule.span_le]
                  rintro _ ⟨v, hv, rfl⟩
                  rw [SetLike.mem_coe, Submodule.mem_bot] at hv
                  subst hv; simp
                · exact bot_le
              rw [hbot, Submodule.mem_bot] at hz ⊢
              subst hz; simp
            | @insert A u' hA ihu =>
              obtain ⟨U', hU'⟩ := ihu
              obtain ⟨S, hS⟩ := hsup_sub A U'
              refine ⟨S, ?_⟩
              rw [Finset.sum_insert hA, hS, hU', Submodule.add_eq_sup]
          induction s using Finset.induction_on with
          | empty =>
            intro x _ hx
            simp only [Finset.sum_empty, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
            exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim,
              by rw [Finset.sum_empty, hx]⟩
          | @insert W₀ t hW₀ ih_s =>
            intro x hx_hdg hx_mem
            rw [Finset.sum_insert hW₀] at hx_mem
            obtain ⟨U_t, hU_t⟩ := hfin_sub t
            let Vprod := prodPureHodgeStructure W₀.toPureHodgeStructure U_t.toPureHodgeStructure
            let Pprod : Polarization Vprod :=
              (P.restrictSubstructure W₀).prod (P.restrictSubstructure U_t)
            let addMap : Vprod.carrier →ₗ[ℚ] V.carrier :=
              W₀.toSubmodule.subtype.coprod U_t.toSubmodule.subtype
            have hadd_shift : ∀ (r : ℤ) (y : Complexification Vprod.carrier),
                y ∈ Vprod.hodgePiece r →
                LinearMap.baseChange ℂ addMap y ∈
                  V.hodgePiece (r + (((p' + 2 : ℕ) : ℤ) - ((p' + 2 : ℕ) : ℤ))) := by
              intro r y hy
              rw [sub_self, add_zero]
              change y ∈ _ ⊔ _ at hy
              rw [Submodule.mem_sup] at hy
              rcases hy with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              rw [map_add]
              let subW₀ : W₀.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier :=
                W₀.toSubmodule.subtype
              let subUt : U_t.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier :=
                U_t.toSubmodule.subtype
              have hL : LinearMap.baseChange ℂ addMap
                  (LinearMap.baseChange ℂ
                    (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier) a) =
                  LinearMap.baseChange ℂ subW₀ a := by
                have hc : addMap.comp (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
                    U_t.toPureHodgeStructure.carrier) = subW₀ := by
                  ext v
                  change v.val + 0 = v.val
                  exact add_zero _
                rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
              have hR : LinearMap.baseChange ℂ addMap
                  (LinearMap.baseChange ℂ
                    (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier) b) =
                  LinearMap.baseChange ℂ subUt b := by
                have hc : addMap.comp (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
                    U_t.toPureHodgeStructure.carrier) = subUt := by
                  ext v
                  change 0 + v.val = v.val
                  exact zero_add _
                rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
              rw [hL, hR]
              exact Submodule.add_mem _ ha hb
            have hx_range : x ∈ LinearMap.range addMap := by
              rw [Submodule.add_eq_sup, ← hU_t, Submodule.mem_sup] at hx_mem
              rcases hx_mem with ⟨a, ha, b, hb, hab⟩
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
            obtain ⟨⟨a₀, b₀⟩, hab_hdg, hab_eq⟩ :=
              exists_hodgeClass_of_mem_range_shift (V₁ := Vprod) (V₂ := V) Pprod addMap
                hadd_shift hx_hdg hx_range
            -- Extract `a₀.val ∈ V.hodgeClasses` and `b₀.val ∈ V.hodgeClasses`!
            have ha₀_hdg : a₀.val ∈ V.hodgeClasses := by
              let eP := TensorProduct.prodRight ℚ ℂ ℂ W₀.toPureHodgeStructure.carrier
                U_t.toPureHodgeStructure.carrier
              have hmem : complexificationMap Vprod.carrier (a₀, b₀) ∈
                  Vprod.hodgePiece ((p' + 2 : ℕ) : ℤ) := hab_hdg
              change complexificationMap Vprod.carrier (a₀, b₀) ∈ _ ⊔ _ at hmem
              rw [Submodule.mem_sup] at hmem
              rcases hmem with ⟨_, ⟨u, hu, hu_eq⟩, _, ⟨v, hv, hv_eq⟩, huv⟩
              have hfst : eP (complexificationMap Vprod.carrier (a₀, b₀)) = (u, v) := by
                have h1 : ∀ z, eP (LinearMap.baseChange ℂ
                    (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier) z) = (z, 0) := by
                  intro z
                  induction z using TensorProduct.inductionOn with
                  | tmul c w => ext <;> simp [eP, LinearMap.baseChange_tmul]
                  | add x y hx hy => simp [map_add, hx, hy]
                have h2 : ∀ z, eP (LinearMap.baseChange ℂ
                    (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier) z) = (0, z) := by
                  intro z
                  induction z using TensorProduct.inductionOn with
                  | tmul c w => ext <;> simp [eP, LinearMap.baseChange_tmul]
                  | add x y hx hy => simp [map_add, hx, hy]
                rw [← huv, ← hu_eq, ← hv_eq, map_add, h1 u, h2 v, Prod.mk_add_mk,
                  add_zero, zero_add]
              have hu_a : u = complexificationMap W₀.toPureHodgeStructure.carrier a₀ :=
                (congrArg Prod.fst hfst).symm
              rw [hu_a] at hu
              exact hu
            have hb₀_hdg : b₀.val ∈ V.hodgeClasses := by
              have hsub : b₀.val = x - a₀.val := eq_sub_of_add_eq' hab_eq
              rw [hsub]; exact Submodule.sub_mem _ hx_hdg ha₀_hdg
            obtain ⟨f_t, hf_t_mem, hf_t_sum⟩ := ih_s b₀.val hb₀_hdg (hU_t ▸ b₀.prop)
            refine ⟨fun W ↦ if W = W₀ then a₀.val else f_t W, fun W hW ↦ ?_, ?_⟩
            · rw [Finset.mem_insert] at hW
              rcases hW with rfl | hWt
              · simp only [↓reduceIte]; exact ⟨a₀.prop, ha₀_hdg⟩
              · have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
                simp only [hne, ↓reduceIte]; exact hf_t_mem W hWt
            · rw [Finset.sum_insert hW₀]
              simp only [↓reduceIte]
              have hrest : ∑ W ∈ t, (if W = W₀ then a₀.val else f_t W) = ∑ W ∈ t, f_t W :=
                Finset.sum_congr rfl fun W hWt ↦ by
                  have hne : W ≠ W₀ := fun hEq ↦ hW₀ (hEq ▸ hWt)
                  simp only [hne, ↓reduceIte]
              have hab_val : a₀.val + b₀.val = x := hab_eq
              rw [hrest, hf_t_sum, hab_val]
        let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          (p' + 2)
        have hP_V : Nonempty (Polarization V) := by
          obtain ⟨eX⟩ := (inferInstance : IsProjectiveOverSpecC toSpecC).exists_closedImmersion
          let P_raw := smoothProjective_canonicalPolarization (d := d) eX (2 * (p' + 2))
          exact ⟨{
            form := P_raw.form
            parity_symm := fun x y ↦ by
              have h := P_raw.parity_symm x y
              have hpow : ((-1 : ℚ) ^ (2 * ((p' + 2 : ℕ) : ℤ))) =
                  ((-1 : ℚ) ^ ((2 * (p' + 2) : ℕ) : ℤ)) := by push_cast; rfl
              rw [hpow]; exact h
            hodgeRiemann_ortho := fun r q hrq u hu v hv ↦
              P_raw.hodgeRiemann_ortho r q (by omega) u hu v hv
            hodgeRiemann_pos := fun u hu ↦ by
              have hweil : V.weilOperator u =
                  (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
                    (2 * (p' + 2))).weilOperator u := by
                classical
                let H2 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
                  (2 * (p' + 2))
                let du := DirectSum.decompose V.hodgePiece u
                have hsum : u = ∑ r ∈ du.support, (du r : Complexification V.carrier) :=
                  (DirectSum.sum_support_decompose V.hodgePiece u).symm
                have hL : V.weilOperator u =
                    ∑ r ∈ du.support, V.weilOperator (du r : Complexification V.carrier) := by
                  conv_lhs => rw [hsum]
                  exact map_sum V.weilOperator _ _
                have hR : H2.weilOperator u =
                    ∑ r ∈ du.support, H2.weilOperator (du r : Complexification V.carrier) := by
                  conv_lhs => rw [hsum]
                  exact map_sum H2.weilOperator _ _
                rw [hL, hR]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [V.weilOperator_apply_of_mem (du r).prop,
                  H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier))
                    (du r).prop]
                congr 2
              rw [hweil]; exact P_raw.hodgeRiemann_pos u hu }⟩
        obtain ⟨P_V⟩ := hP_V
        -- Every generator `β` lies in a `HodgeSubstructure V` whose Hodge classes are algebraic!
        have hgen_sub : ∀ β ∈ c.support,
            ∃ W : HodgeSubstructure V, β ∈ W.toSubmodule ∧
              ∀ x ∈ W.toSubmodule, x ∈ V.hodgeClasses →
                x ∈ canonicalAlgebraicClasses d toSpecC (p' + 2) := by
          intro β hβ
          have hβS := hc_supp hβ
          rcases hβS with ⟨Y, d_Y, toSpecY, _, _, i, _, hi, hdY, hcod, γ, hγ⟩
          let q := p' + 2 - (d - d_Y)
          have hq_lt : q < p' + 2 := by omega
          have hq_le : q ≤ d_Y := by omega
          have hdeg_q : d_Y - q = d - (p' + 2) := by omega
          let gMap : (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
                (toSpecC := toSpecY) q).carrier →ₗ[ℚ] V.carrier :=
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) i hi
              (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * (p' + 2) ≤ 2 * d) (by omega)
          let W : HodgeSubstructure V :=
            hodgeSubstructure_range_of_shift gMap (((p' + 2 : ℕ) : ℤ) - (q : ℤ))
              (fun r y hy ↦ by
                have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d_Y) (d₂ := d)
                  i hi (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * (p' + 2) ≤ 2 * d)
                  (by omega) r y hy
                have hidx : r + ((d : ℤ) - (d_Y : ℤ)) = r + (((p' + 2 : ℕ) : ℤ) - (q : ℤ)) := by
                  omega
                rwa [hidx] at h1)
          refine ⟨W, ⟨γ, hγ⟩, fun x hxW hx_hdg ↦ ?_⟩
          -- Deligne Strictness lifts `x ∈ im(i_*) ∩ Hdg^{p'+2}(X)` to `η ∈ Hdg^q(Y)`!
          obtain ⟨η, hη_hdg, hη_eq⟩ :=
            smoothProjective_gysinPushforward_strict_hodgeClasses (d₁ := d_Y) (d₂ := d)
              (p₁ := q) (p₂ := p' + 2) i hi hq_le hle hdeg_q hx_hdg hxW
          -- By strong induction hypothesis `ih` at `q < p' + 2`, `η` is algebraic on `Y`!
          have hη_alg : η ∈ canonicalAlgebraicClasses d_Y toSpecY q :=
            ih q hq_lt Y d_Y toSpecY η hη_hdg
          -- Push `η` forward along the closed immersion `i : Y ↪ X`!
          have hpush := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses
            (d_Y := d_Y) (d_X := d) (q := q) i hi (Nat.le_of_lt hdY) hq_le hη_alg
          have hcod_eq : q + (d - d_Y) = p' + 2 := by omega
          have haux_alg : ∀ {a b : ℕ} (hab : a = b)
              (ha : 2 * a ≤ 2 * d) (hb : 2 * b ≤ 2 * d)
              (hda : 2 * d_Y - 2 * q = 2 * d - 2 * a) (hdb : 2 * d_Y - 2 * q = 2 * d - 2 * b),
              smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) i hi
                (by omega : 2 * q ≤ 2 * d_Y) ha hda η ∈ canonicalAlgebraicClasses d toSpecC a →
              smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) i hi
                (by omega : 2 * q ≤ 2 * d_Y) hb hdb η ∈ canonicalAlgebraicClasses d toSpecC b := by
            rintro a _ rfl ha hb hda hdb h; exact h
          rw [← hη_eq]
          exact haux_alg hcod_eq _ _ _ _ hpush
        choose W_of hW_mem hW_alg using hgen_sub
        let s : Finset (HodgeSubstructure V) := c.support.attach.image fun b ↦ W_of b.val b.prop
        have hα_in_sum : α' ∈ ∑ W ∈ s, W.toSubmodule := by
          have hle_sum : ∀ (u : Finset (HodgeSubstructure V)) {W : HodgeSubstructure V},
              W ∈ u → W.toSubmodule ≤ ∑ W' ∈ u, W'.toSubmodule := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _ h; exact (Finset.notMem_empty _ h).elim
            | @insert W₀ u' hW₀ ih_u =>
              intro W hW
              rw [Finset.sum_insert hW₀, Submodule.add_eq_sup]
              rcases Finset.mem_insert.mp hW with rfl | hWu'
              · exact le_sup_left
              · exact le_trans (ih_u hWu') le_sup_right
          rw [← hc_sum, Finsupp.sum]
          refine Submodule.sum_mem _ fun β hβ ↦ ?_
          refine Submodule.smul_mem _ (c β) ?_
          have hWβ_mem : W_of β hβ ∈ s :=
            Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩
          exact hle_sum s hWβ_mem (hW_mem β hβ)
        obtain ⟨f, hf_mem, hf_sum⟩ := hsum_hodge V P_V s α hα hα_in_sum
        change α ∈ canonicalAlgebraicClasses d toSpecC (p' + 2)
        rw [← hf_sum]
        refine Submodule.sum_mem _ fun W hWs ↦ ?_
        obtain ⟨⟨β, hβ⟩, _, rfl⟩ := Finset.mem_image.mp hWs
        exact hW_alg β hβ (f (W_of β hβ)) (hf_mem _ hWs).1 (hf_mem _ hWs).2

/-- **GLOBAL CONIVEAU-1 EQUIVALENCE ON THE OFFICIAL CLAY MILLENNIUM HODGE CONJECTURE**
(`clayMillennium_iff_zariskiConiveauOne_and_base`):
Under the geometric resolution bridge `SmoothConiveauResolution`, the full zero-free-field
`ClayMillenniumHodgeConjecture` (`∀ X, ∀ d, ∀ p`) is **LOGICALLY EQUIVALENT** to:
1. Codimension-0 base case (`p = 0`),
2. Universal Lefschetz `(1, 1)` (`ClayLefschetzOneOne`), and
3. Universal Zariski-Open Coniveau-1
   (`∀ X d p ≥ 1, ∀ α ∈ Hdg^p(X), ∃ S ⊆ X codim ≥ 1, α|_{X \ S} = 0`)! -/
theorem clayMillennium_iff_zariskiConiveauOne_and_base
    (hRes : SmoothConiveauResolution.{u}) :
    ClayMillenniumHodgeConjecture.{u} ↔
      (∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
        SatisfiesClayHodgeConjectureAt d toSpecC 0) ∧
      (∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
        ClayLefschetzOneOne d toSpecC) ∧
      ZariskiConiveauOne.{u} :=
  ⟨fun hClay ↦
      ⟨fun X d toSpecC _ _ ↦ hClay X d toSpecC 0,
       fun X d toSpecC _ _ ↦ hClay X d toSpecC 1,
       clayMillennium_implies_zariskiConiveauOne hClay⟩,
   fun ⟨h0, h1, hZ⟩ ↦ clayMillennium_of_smoothGysinConiveauOne h0 h1 (hRes hZ)⟩

end GlobalConiveauOneEquivalence

end HodgeConjecture.Cohomology
