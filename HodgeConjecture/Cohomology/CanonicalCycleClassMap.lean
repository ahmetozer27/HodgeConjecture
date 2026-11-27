/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.SubvarietyVolumeAndCutoff

/-!
# Phase 24, Module 24C-2: Canonical Rational Cycle Class Map `cl_p`, Hodge `(p, p)`-Type

This module completes **Phase 24** by combining:
- `irreducibleCycleClass` (`LocalCohomologyThomClass.lean`, Module 24B-1),
- `exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed` (`FiniteUnionPoincareDuality.lean`,
  Module 24B-2),
- `irreducibleCycleClass_pairing_compactSupport` (`CompactSupportThomPairing.lean`, Module 24B-3),
- `subvarietySmoothIntegral_pullback_extDeriv_eq_zero` (`SubvarietyVolumeAndCutoff.lean`,
  Module 24C-1),

to deliver the **unconditional, zero-free-field canonical rational cycle class map**
`smoothProjective_canonicalCycleClassMap` for EVERY smooth complex projective variety `X / Spec ℂ`
and EVERY codimension `p : ℕ`:

1. **Exact Global Pairing Formula (`irreducibleCycleClass_pairing_eq_integral`)**:
   For every irreducible closed subvariety `Z = closure {η}` of codimension `p ≤ d` and every
   closed global `C^∞` `(2d - 2p)`-form `α` on `X(ℂ)`:
   `⟨cl_p([Z]), [α]⟩_{X(ℂ)} = ∫_{Z_reg(ℂ)} ι_{Z_reg}^* α`.
2. **Canonical `ℚ`-Linear Cycle Class Map (`smoothProjective_canonicalCycleClassMap`)**:
   Defined on `RationalCodimCycle X p` via `finsum` over the finite support of `z` (on compact `X`),
   with **zero free structure fields**.
3. **Unconditional Hodge `(p, p)`-Type**
   (`smoothProjective_canonicalCycleClassMap_mem_hodgeClasses`):
   Using `C^∞` harmonic decomposition `α = ∑_s α_s`, bidegree vanishing of
   `ι_{Z_reg}^* (⋆ conj α_s)` for `s ≠ p`, and `L²`-orthogonality, proves `cl_p(z) ∈ Hdg^p(X)` for
   all `z ∈ Z^p(X)_ℚ`.
4. **Kähler Positivity & Universal Non-Vanishing (`irreducibleCycleClass_kahler_pos`,
   `irreducibleCycleClass_ne_zero`)**:
   Testing against `ω_e^{d - p}` proves `∫_{Z_reg} ω_Z^{d - p} > 0`, rational Lefschetz positivity
   `traceTop(cl_p([Z]) ⌣ e^*(c₁(𝒪(1)))^{d - p}) > 0`, and `cl_p([Z]) ≠ 0` unconditionally!
5. **Exact Top-Degree Calibration (`smoothProjective_canonicalTraceTop_cycleClassMap`)** &
   **Codimension-0 Fundamental Class (`irreducibleCycleClass_zero_eq_cupUnit_of_connected`)**:
   Proves `traceTop(cl_d(z)) = AlgebraicCycle.degree toSpecC z.val` for all 0-cycles `z` and
   `cl_0([X]) = 1` on connected `X(ℂ)`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial

universe u

namespace HodgeConjecture.Cohomology

/-- Helper: wedging any alternating `k`-form on the right with the constant `1` `0`-form is the
identity. -/
private lemma altWedge_constOfIsEmpty_one_right {N k : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 0) → Fin N → ℂ) :
    altWedge a (ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ)) v =
      a v := by
  have h := altWedge_eq_perm_sum a
    (ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ)) v
  simp only [Nat.factorial_zero, mul_one, ContinuousAlternatingMap.constOfIsEmpty_apply] at h
  have hterm : ∀ τ : Equiv.Perm (Fin (k + 0)),
      (Equiv.Perm.sign τ : ℤ) • a (fun i : Fin k ↦ v (τ (Fin.castAdd 0 i))) = a v := by
    intro τ
    have hmap : a (fun i : Fin k ↦ v (τ (Fin.castAdd 0 i))) =
        (Equiv.Perm.sign τ : ℤ) • a v := a.map_perm v τ
    rw [hmap, ← mul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  have hsum : (∑ τ : Equiv.Perm (Fin (k + 0)),
      (Equiv.Perm.sign τ : ℤ) • a (fun i : Fin k ↦ v (τ (Fin.castAdd 0 i)))) =
      (k.factorial : ℂ) * a v := by
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp
  rw [hsum] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) h

/-- Helper: `complexificationMap : V →ₗ[ℚ] Complexification V` is injective over `ℚ`. -/
private lemma ccm_complexificationMap_injective {V : Type*} [AddCommGroup V] [Module ℚ V] :
    Function.Injective (complexificationMap V) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let b := Module.Basis.ofVectorSpace ℚ V
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have hzero : ((b.baseChange ℂ).repr (complexificationMap V v)) i = 0 := by
    rw [hv, map_zero, Finsupp.zero_apply]
  have hbase : ((b.baseChange ℂ).repr (complexificationMap V v)) i = ((b.repr v i : ℚ) : ℂ) := by
    change ((b.baseChange ℂ).repr ((1 : ℂ) ⊗ₜ[ℚ] v)) i = _
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]; rfl
  rw [hbase] at hzero
  exact Rat.cast_injective (α := ℂ) (hzero.trans Rat.cast_zero.symm)

-- === BÖLÜM 1: Küresel Poincaré Eşleşmesi `⟨cl_p([Z]), [α]⟩ = ∫_{Z_reg} ι^* α` ===

section GlobalPairingIdentity

/-- Pulling back a compactly supported extension-by-zero form on `U₀ = X(ℂ) \ Z_sing(ℂ)` along the
global inclusion `Z_reg(ℂ) ↪ X(ℂ)` agrees identically with pulling back along `Z_reg(ℂ) ↪ U₀`. -/
lemma subvarietySmoothPullbackForm_compactCInfExtendByZeroForm {X : Scheme.{u}} {d p : ℕ}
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
    subvarietySmoothPullbackForm η hη k
        (compactCInfExtendByZeroForm (Fin d → ℂ)
          (subvarietySmoothAmbientOpen (d := d) toSpecC η) k β).val =
      (subvarietySmoothPullbackCompactForm η hη k β).val := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let M := ComplexPoints toSpecC
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let ιG := subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  let ιU := subvarietySmoothInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  apply RealCInfForm.ext; intro c hc w
  by_cases hw : w ∈ c.target
  · let y : Zreg := c.symm w
    let u : U₀ := ⟨y.val, y.prop.2⟩
    let eX := chartAt (Fin d → ℂ) y.val
    have heX : eX ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    let eU := eX.subtypeRestr ⟨u⟩
    have heU : eU ∈ atlas (Fin d → ℂ) U₀ := chart_mem_atlas (Fin d → ℂ) u
    have hyX : ιG.toFun (c.symm w) ∈ eX.source := mem_chart_source (Fin d → ℂ) y.val
    have hyU : ιU.toFun (c.symm w) ∈ eU.source := mem_chart_source (Fin d → ℂ) u
    change (realCInfPullbackForm ιG k (compactCInfExtendByZeroForm (Fin d → ℂ) U₀ k β).val).inChart
        c hc w =
      (realCInfPullbackForm ιU k β.val).inChart c hc w
    rw [realCInfPullbackForm_inChart_of_mem ιG _ hc heX hw hyX,
      realCInfPullbackForm_inChart_of_mem ιU _ hc heU hw hyU]
    have hmem_tgt : eX y.val ∈ eX.target := eX.map_source hyX
    have hsym_eq : eX.symm (eX y.val) = y.val := eX.left_inv hyX
    have hu_mem : eX.symm (eX y.val) ∈ (U₀ : Set M) := by rw [hsym_eq]; exact y.prop.2
    have hself_eq : (eX ∘ eX.symm) =ᶠ[𝓝 (eX y.val)] id := by
      filter_upwards [eX.open_target.mem_nhds hmem_tgt] with t ht
      exact eX.right_inv ht
    have hfd_id : fderiv ℝ (eX ∘ eX.symm) (eX y.val) = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      rw [hself_eq.fderiv_eq, fderiv_id]
    have hev_eq : (β.val.inChart eU heU (eU u)).compContinuousLinearMap
          (fderiv ℝ (eX ∘ eX.symm) (eX y.val)) = β.val.inChart eU heU (eU u) := by
      rw [hfd_id]; ext v; rfl
    have h1 : (compactCInfExtendByZeroForm (Fin d → ℂ) U₀ k β).val.inChart eX heX (eX y.val) =
        β.val.inChart eU heU (eU u) := by
      rw [compactCInfExtendByZeroForm_inChart_of_mem U₀ β heX hmem_tgt hu_mem]
      have hx2 : (⟨eX.symm (eX y.val), hu_mem⟩ : U₀) = u := Subtype.ext hsym_eq
      have heU2 : ∀ (x : U₀) (_hx : x = u),
          ((β.val.inChart ((chartAt (Fin d → ℂ) x.val).subtypeRestr ⟨x⟩)
              (chart_mem_atlas (Fin d → ℂ) x)
              (((chartAt (Fin d → ℂ) x.val).subtypeRestr ⟨x⟩) x)).compContinuousLinearMap
            (fderiv ℝ (chartAt (Fin d → ℂ) x.val ∘ eX.symm) (eX y.val))) =
          β.val.inChart eU heU (eU u) := by
        rintro _ rfl; exact hev_eq
      exact heU2 ⟨eX.symm (eX y.val), hu_mem⟩ hx2
    have hfun_eq : (eX ∘ ιG.toFun ∘ c.symm) = (eU ∘ ιU.toFun ∘ c.symm) := funext fun _ ↦ rfl
    change ((compactCInfExtendByZeroForm (Fin d → ℂ) U₀ k β).val.inChart eX heX
      (eX y.val)).compContinuousLinearMap (fderiv ℝ (eX ∘ ιG.toFun ∘ c.symm) w) = _
    rw [h1, hfun_eq]; rfl
  · change (realCInfPullbackForm ιG k _).inChart c hc w =
      (realCInfPullbackForm ιU k _).inChart c hc w
    rw [(realCInfPullbackForm ιG k _).zero_outside c hc w hw,
      (realCInfPullbackForm ιU k _).zero_outside c hc w hw]

/-- **EXACT GLOBAL PAIRING IDENTITY (`irreducibleCycleClass_pairing_eq_integral`)**:
For EVERY smooth complex projective variety `X / Spec ℂ` of dimension `d`, EVERY irreducible closed
subvariety `Z = closure {η}` of codimension `p` (`Order.coheight η = p`), and EVERY closed global
`C^∞` `(2d - 2p)`-form `α` on `X(ℂ)`:
`⟨cl_p([Z]), [α]⟩_{X(ℂ)} = ∫_{Z_reg(ℂ)} ι_{Z_reg}^* α`! -/
theorem irreducibleCycleClass_pairing_eq_integral {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      CInfDifferentialForm d (ComplexPoints toSpecC) (2 * d - 2 * p))
    (hα : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      cinfExtDeriv d (ComplexPoints toSpecC) (2 * d - 2 * p) α = 0) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    have hp : p ≤ d :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
    deRhamPoincarePairing d (ComplexPoints toSpecC) (by omega : 2 * p ≤ 2 * d)
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
          (complexificationMap _ (irreducibleCycleClass (d := d) (p := p)
            (toSpecC := toSpecC) η hη)))
        (cinfDeRhamClass α hα) =
      subvarietySmoothIntegral η hη
        (subvarietySmoothPullbackForm η hη (2 * (d - p))
          (realCInfCastDeg (by omega : 2 * d - 2 * p = 2 * (d - p))
            (cinfFormEquivReal d (ComplexPoints toSpecC) (2 * d - 2 * p) α))) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let M := ComplexPoints toSpecC
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  have hdim_data := subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη
  have hp : p ≤ d := hdim_data.1
  have hsing_codim : ∀ y ∈ subvarietySingSet (toSpecC := toSpecC) η,
      ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight y := hdim_data.2.2
  -- Step 1: Lift `[α]` to a compactly supported de Rham class `γ` on `U₀ = X(ℂ) \ Z_sing(ℂ)`:
  obtain ⟨γ, hγ⟩ := exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed
    (d := d) (c := p + 1) (k := 2 * p) (toSpecC := toSpecC)
    (subvarietySingSet (toSpecC := toSpecC) η)
    (isClosed_subvarietySingSet (toSpecC := toSpecC) η) hsing_codim U₀ rfl
    (by omega) (by omega) (cinfDeRhamClass α hα)
  have hcast_deg : 2 * (d - p) = 2 * d - 2 * p := by omega
  let β_coh : CompactCInfDeRhamCohomology (Fin d → ℂ) U₀ (2 * (d - p)) :=
    compactCInfDeRhamCast hcast_deg.symm γ
  have hβ_cast : compactCInfDeRhamCast hcast_deg β_coh = γ := by
    dsimp only [β_coh]
    have haux : ∀ {a b : ℕ} (hab : a = b) (x : CompactCInfDeRhamCohomology (Fin d → ℂ) U₀ b),
        compactCInfDeRhamCast hab (compactCInfDeRhamCast hab.symm x) = x := by
      rintro a _ rfl x; rfl
    exact haux hcast_deg γ
  have hα_eq : cinfDeRhamClass α hα =
      (cinfDeRhamEquivReal d M (2 * d - 2 * p)).symm
        (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * p)
          (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * p)
            (compactCInfDeRhamCast hcast_deg β_coh))) := by
    rw [hβ_cast, hγ, LinearEquiv.symm_apply_apply]
  -- Step 2: Pick a closed compactly supported form `β_c` representing `β_coh`:
  obtain ⟨⟨β_c, hβ_closed⟩, hβ_mk⟩ := Submodule.Quotient.mk_surjective _ β_coh
  -- Step 3: Apply `irreducibleCycleClass_pairing_compactSupport`:
  have hpair_compact :
      deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d)
          ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
            (complexificationMap _ (irreducibleCycleClass (d := d) (p := p)
              (toSpecC := toSpecC) η hη)))
          (cinfDeRhamClass α hα) =
        subvarietySmoothIntegral η hη
          (subvarietySmoothPullbackForm η hη (2 * (d - p))
            (compactCInfExtendByZeroForm (Fin d → ℂ) U₀ (2 * (d - p)) β_c).val) := by
    rw [hα_eq, irreducibleCycleClass_pairing_compactSupport (d := d) (p := p)
      (toSpecC := toSpecC) η hη β_coh, ← hβ_mk]
    have hpb_cl : compactCInfExtDeriv (Fin (d - p) → ℂ)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (2 * (d - p))
        (subvarietySmoothPullbackCompactForm η hη (2 * (d - p)) β_c) = 0 :=
      (subvarietySmoothPullbackCompactForm_extDeriv η hη (2 * (d - p)) β_c).trans (by
        have h0 : compactCInfExtDeriv (Fin d → ℂ) U₀ (2 * (d - p)) β_c = 0 := hβ_closed
        rw [h0, map_zero])
    change compactDeRhamTraceTop (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (compactCInfDeRhamClass (subvarietySmoothPullbackCompactForm η hη (2 * (d - p)) β_c)
          hpb_cl) = _
    rw [compactDeRhamTraceTop_mkClass,
      ← subvarietySmoothIntegral_eq_compactManifoldIntegral η hη
        (subvarietySmoothPullbackCompactForm η hη (2 * (d - p)) β_c),
      subvarietySmoothPullbackForm_compactCInfExtendByZeroForm η hη (2 * (d - p)) β_c]
  dsimp only [M] at hpair_compact
  dsimp only
  rw [hpair_compact]
  -- Step 4: Express `ext₀(β_c) - α` as `0` (if `p = d`) or `dξ` (if `p < d`) and use Stokes!
  let α_real : RealCInfForm (Fin d → ℂ) M (2 * (d - p)) :=
    realCInfCastDeg hcast_deg.symm (cinfFormEquivReal d M (2 * d - 2 * p) α)
  let extβ : RealCInfForm (Fin d → ℂ) M (2 * (d - p)) :=
    (compactCInfExtendByZeroForm (Fin d → ℂ) U₀ (2 * (d - p)) β_c).val
  have hα_real_closed : realCInfExtDeriv (Fin d → ℂ) M (2 * (d - p)) α_real = 0 := by
    dsimp only [α_real]
    have h0 : realCInfExtDeriv (Fin d → ℂ) M (2 * d - 2 * p)
        (cinfFormEquivReal d M (2 * d - 2 * p) α) = 0 := by
      rw [← cinfFormEquivReal_extDeriv, hα, map_zero]
    have hcast_d : ∀ {a b : ℕ} (h : a = b) (η_f : RealCInfForm (Fin d → ℂ) M a),
        realCInfExtDeriv (Fin d → ℂ) M a η_f = 0 →
        realCInfExtDeriv (Fin d → ℂ) M b (realCInfCastDeg h η_f) = 0 := by
      rintro a _ rfl η_f hη_f; exact hη_f
    exact hcast_d hcast_deg.symm _ h0
  have hextβ_closed : realCInfExtDeriv (Fin d → ℂ) M (2 * (d - p)) extβ = 0 := by
    have h1 := congrArg Subtype.val
      (compactCInfExtDeriv_extendByZeroForm (E := Fin d → ℂ) U₀ (k := 2 * (d - p)) β_c)
    have h2 : compactCInfExtDeriv (Fin d → ℂ) U₀ (2 * (d - p)) β_c = 0 := hβ_closed
    rw [h2, map_zero] at h1
    exact h1
  -- Show `[extβ] = [α_real]` in `RealCInfDeRhamCohomology (Fin d → ℂ) M (2 * (d - p))`:
  have hcoh_eq :
      realCInfDeRhamClass extβ hextβ_closed = realCInfDeRhamClass α_real hα_real_closed := by
    have hcast_coh : ∀ {a b : ℕ} (h : a = b)
        (η₁ : CompactCInfForm (Fin d → ℂ) U₀ a) (hη₁ : compactCInfExtDeriv (Fin d → ℂ) U₀ a η₁ = 0)
        (η₂ : CInfDifferentialForm d M b) (hη₂ : cinfExtDeriv d M b η₂ = 0),
        compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M b
            (compactCInfExtendByZero (Fin d → ℂ) U₀ b
              (compactCInfDeRhamCast h (Submodule.Quotient.mk ⟨η₁, hη₁⟩))) =
          cinfDeRhamEquivReal d M b (cinfDeRhamClass η₂ hη₂) →
        realCInfDeRhamClass (compactCInfExtendByZeroForm (Fin d → ℂ) U₀ a η₁).val (by
          have := congrArg Subtype.val
            (compactCInfExtDeriv_extendByZeroForm (E := Fin d → ℂ) U₀ (k := a) η₁)
          rw [hη₁, map_zero] at this; exact this) =
        realCInfDeRhamClass (realCInfCastDeg h.symm (cinfFormEquivReal d M b η₂)) (by
          subst h
          change realCInfExtDeriv (Fin d → ℂ) M a (cinfFormEquivReal d M a η₂) = 0
          rw [← cinfFormEquivReal_extDeriv, hη₂, map_zero]) := by
      rintro a _ rfl η₁ hη₁ η₂ hη₂ heq
      exact heq
    have hγ' : compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * p)
          (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * p)
            (compactCInfDeRhamCast hcast_deg (Submodule.Quotient.mk ⟨β_c, hβ_closed⟩))) =
        cinfDeRhamEquivReal d M (2 * d - 2 * p) (cinfDeRhamClass α hα) := by
      rw [hβ_mk, hβ_cast, hγ]
    exact hcast_coh hcast_deg β_c hβ_closed α hα hγ'
  have hdiff_exact : (⟨extβ, hextβ_closed⟩ : RealCInfClosedForms (Fin d → ℂ) M (2 * (d - p))) -
      ⟨α_real, hα_real_closed⟩ ∈ RealCInfExactForms (Fin d → ℂ) M (2 * (d - p)) :=
    (Submodule.Quotient.eq _).mp hcoh_eq
  by_cases hpd : p = d
  · subst hpd
    have hsub0 : 2 * (p - p) = 0 := by omega
    have hzero : ∀ (m : ℕ) (_hm : m = 0)
        (x y : RealCInfClosedForms (Fin p → ℂ) M m),
        x - y ∈ RealCInfExactForms (Fin p → ℂ) M m → x.val = y.val := by
      rintro _ rfl x y hxy
      rw [RealCInfExactForms, Submodule.mem_bot, sub_eq_zero] at hxy
      exact congrArg Subtype.val hxy
    have heq_form : extβ = α_real :=
      hzero (2 * (p - p)) hsub0 ⟨extβ, hextβ_closed⟩ ⟨α_real, hα_real_closed⟩ hdiff_exact
    change subvarietySmoothIntegral η hη (subvarietySmoothPullbackForm η hη (2 * (p - p)) extβ) =
      subvarietySmoothIntegral η hη (subvarietySmoothPullbackForm η hη (2 * (p - p)) α_real)
    rw [heq_form]
  · have hplt : p < d := lt_of_le_of_ne hp hpd
    have hpos : 2 * (d - p) - 1 + 1 = 2 * (d - p) := by omega
    have hex_ξ : ∃ ξ : RealCInfForm (Fin d → ℂ) M (2 * (d - p) - 1),
        realCInfCastDeg hpos (realCInfExtDeriv (Fin d → ℂ) M (2 * (d - p) - 1) ξ) =
          extβ - α_real := by
      have haux : ∀ {n m : ℕ} (hnm : n + 1 = m)
          (z : RealCInfClosedForms (Fin d → ℂ) M m),
          z ∈ RealCInfExactForms (Fin d → ℂ) M m →
          ∃ ξ : RealCInfForm (Fin d → ℂ) M n,
            realCInfCastDeg hnm (realCInfExtDeriv (Fin d → ℂ) M n ξ) = z.val := by
        rintro n _ rfl z ⟨ξ, hξ⟩
        exact ⟨ξ, (realCInfCastDeg_rfl _).trans hξ⟩
      exact haux hpos (⟨extβ, hextβ_closed⟩ - ⟨α_real, hα_real_closed⟩) hdiff_exact
    obtain ⟨ξ, hξ⟩ := hex_ξ
    have hpull_sub : subvarietySmoothPullbackForm η hη (2 * (d - p)) extβ -
        subvarietySmoothPullbackForm η hη (2 * (d - p)) α_real =
        subvarietySmoothPullbackForm η hη (2 * (d - p))
          (realCInfCastDeg hpos (realCInfExtDeriv (Fin d → ℂ) M (2 * (d - p) - 1) ξ)) := by
      rw [← map_sub, hξ]
    have hint_diff := subvarietySmoothIntegral_sub η hη
      (subvarietySmoothPullbackForm η hη (2 * (d - p)) extβ)
      (subvarietySmoothPullbackForm η hη (2 * (d - p)) α_real)
      (subvarietySmoothLocus_pullback_integrable η hη extβ)
      (subvarietySmoothLocus_pullback_integrable η hη α_real)
    rw [hpull_sub, subvarietySmoothIntegral_pullback_extDeriv_eq_zero η hη hplt ξ] at hint_diff
    exact sub_eq_zero.mp hint_diff.symm

end GlobalPairingIdentity

-- === BÖLÜM 2: Kanonik `ℚ`-Doğrusal Döngü Sınıfı Dönüşümü `cl_p` ve Hodge `(p, p)`-Tipi ===

section CanonicalCycleClassMapAndHodgeType

/-- On any compact scheme `X`, every rational algebraic cycle has finite support. -/
lemma algebraicCycle_support_finite_of_compact {X : Scheme.{u}} [CompactSpace X]
    (c : AlgebraicCycle X ℚ) : c.support.Finite := by
  have hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (c.support ∩ U).Finite := fun x ↦ by
    obtain ⟨t, ht, hfin⟩ := c.supportLocallyFiniteWithinDomain x (Set.mem_univ x)
    obtain ⟨U, hUt, hU_open, hxU⟩ := mem_nhds_iff.mp ht
    exact ⟨U, hU_open, hxU, hfin.subset fun y hy ↦ ⟨hUt hy.2, hy.1⟩⟩
  choose U hU_open hxU hU_fin using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  refine (s.finite_toSet.biUnion fun x _ ↦ hU_fin x).subset fun y hy ↦ ?_
  obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact Set.mem_iUnion₂.mpr ⟨x, hx, hy, hyU⟩

/-- The rational codimension-`p` cycle `q • [η] ∈ Z^p(X)_ℚ` supported at a single point `η : X`
with `Order.coheight η = p`. -/
def singleCodimCycle {X : Scheme.{u}} {p : ℕ} (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (q : ℚ) : RationalCodimCycle X p := by
  classical
  refine ⟨Function.locallyFinsuppWithin.single η q, ?_⟩
  intro x hx
  have hx_eq : x = η := by
    by_contra hne
    apply hx
    change Function.locallyFinsuppWithin.single η q x = 0
    simp [Function.locallyFinsuppWithin.single_apply, hne]
  subst hx_eq
  change ((Order.coheight x : ℕ∞) : WithTop ℕ∞) = (p : WithTop ℕ∞)
  rw [hη]; rfl

/-- Helper: finiteness of the support of the summand in `smoothProjective_canonicalCycleClassMap`.
-/
private lemma canonicalCycleClassMap_summand_finite_support
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ) (z : RationalCodimCycle X p) :
    (Function.support fun η : X ↦
      if hη : Order.coheight η = (p : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
      else 0).Finite := by
  have _ : CompactSpace X := compactSpace_of_isProperToSpecC toSpecC
  refine (algebraicCycle_support_finite_of_compact z.val).subset fun η hηs ↦ ?_
  intro h0
  rw [Function.mem_support] at hηs
  apply hηs
  by_cases hη : Order.coheight η = (p : ℕ∞)
  · simp [hη, h0]
  · simp [hη]

/-- **UNCONDITIONAL CANONICAL RATIONAL CYCLE CLASS MAP**
(`smoothProjective_canonicalCycleClassMap`):
For **EVERY** smooth complex projective variety `X / Spec ℂ` of relative dimension `d` and **EVERY**
codimension `p : ℕ`, maps `z ∈ Z^p(X)_ℚ` to `∑_η z(η) · cl_p([closure {η}]) ∈ H^{2p}_sing(X(ℂ), ℚ)`
with ZERO free structure fields! -/
def smoothProjective_canonicalCycleClassMap
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    RationalCodimCycle X p →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) where
  toFun z :=
    finsum fun η : X ↦
      if hη : Order.coheight η = (p : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
      else 0
  map_add' z₁ z₂ := by
    have hfin₁ := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z₁
    have hfin₂ := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z₂
    rw [← finsum_add_distrib hfin₁ hfin₂]
    refine finsum_congr fun η ↦ ?_
    split_ifs with hη
    · change (z₁.val η + z₂.val η) • _ = _
      rw [add_smul]
    · simp
  map_smul' q z := by
    have hfin := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z
    rw [RingHom.id_apply, smul_finsum' q hfin]
    refine finsum_congr fun η ↦ ?_
    split_ifs with hη
    · change (q * z.val η) • _ = _
      rw [mul_smul]
    · simp

/-- Evaluation of `smoothProjective_canonicalCycleClassMap` on a single irreducible cycle `q • [η]`.
-/
theorem smoothProjective_canonicalCycleClassMap_single
    {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (η : X) (hη : Order.coheight η = (p : ℕ∞)) (q : ℚ) :
    smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p
        (singleCodimCycle η hη q) =
      q • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη := by
  classical
  dsimp only [smoothProjective_canonicalCycleClassMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_single _ η]
  · simp only [hη, ↓reduceDIte, singleCodimCycle, Function.locallyFinsuppWithin.single_apply,
      ↓reduceIte]
  · intro x hx
    split_ifs with hx'
    · change (Function.locallyFinsuppWithin.single η q x) • _ = 0
      simp [Function.locallyFinsuppWithin.single_apply, hx]
    · rfl

/-- Helper: `cinfHarmonicToComplexSingularEquiv` agrees with `smoothProjective_deRhamIso` on all
harmonic forms! -/
private lemma cinfHarmonicToComplexSingularEquiv_eq_deRhamIso
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ)
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      CInfHarmonicForms (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    cinfHarmonicToComplexSingularEquiv
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k
        (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) k).2
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
        (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k) α =
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k α) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  apply (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k).1
  have h1 : singularToSmoothSingular d M k
      (cinfHarmonicToComplexSingularEquiv
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k
        (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) k).2
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
        (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k) α) =
      cinfDeRhamToSmoothSingular d M k
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k α) :=
    (LinearEquiv.ofBijective (singularToSmoothSingular d M k)
      (smoothProjective_singularToSmoothSingular_bijective
        (d := d) (toSpecC := toSpecC) k)).apply_symm_apply _
  have h2 : singularToSmoothSingular d M k
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k α)) =
      cinfDeRhamToSmoothSingular d M k
        (cinfHarmonicToCInfDeRham
          (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k α) := by
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover, LinearEquiv.trans_apply]
    let hgc := (exists_goodCover_smoothProjective
      (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d M k)
      (singularToSmoothSingular_bijective_of_goodCover k hgc)).apply_symm_apply _
  exact h1.trans h2.symm

/-- Helper: if `α` is harmonic of degree `k ≤ 2n`, then `⋆(conj α)` is closed. -/
private lemma cinfExtDeriv_hodgeStar_conj_harmonic {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfExtDeriv n M (2 * n - k) (cinfHodgeStar g k (cinfConjForm n M k α)) = 0 := by
  cases k with
  | zero =>
    exact cinfDifferentialForm_eq_zero_of_gt (by omega : 2 * n < 2 * n - 0 + 1) _
  | succ k' =>
    have hdstar0 : cinfDStar g k' α = 0 := ((cinfHarmonicDeRham_succ_iff g α).mp hα).2
    let γ : CInfDifferentialForm n M (2 * n - (k' + 1)) :=
      cinfHodgeStar g (k' + 1) (cinfConjForm n M (k' + 1) α)
    have hconj_dstar : cinfConjForm n M k' (cinfDStar g k' α) = 0 := by rw [hdstar0, map_zero]
    have h1 : CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')
        (cinfHodgeStar g (2 * n - (k' + 1) + 1)
          (cinfExtDeriv n M (2 * n - (k' + 1)) γ)) = 0 := by
      dsimp only [cinfDStar] at hconj_dstar
      simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, map_neg, neg_eq_zero] at hconj_dstar
      rw [cinfConjForm_castDeg, ← cinfHodgeStar_conj, ← cinfExtDeriv_conjForm,
        ← cinfHodgeStar_conj] at hconj_dstar
      exact hconj_dstar
    have h2 : cinfHodgeStar g (2 * n - (k' + 1) + 1)
        (cinfExtDeriv n M (2 * n - (k' + 1)) γ) = 0 :=
      (CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')).injective
        (by rw [map_zero]; exact h1)
    have hinv := cinfHodgeStar_hodgeStar (by omega : 2 * n - (k' + 1) + 1 ≤ 2 * n) g
      (cinfExtDeriv n M (2 * n - (k' + 1)) γ)
    rw [h2, map_zero] at hinv
    have hsign : ((-1 : ℂ) ^ (2 * n - (k' + 1) + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcast0 : CInfDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (2 * n - (k' + 1) + 1)) = 2 * n - (k' + 1) + 1)
        (0 : CInfDifferentialForm n M (2 * n - (2 * n - (2 * n - (k' + 1) + 1)))) = 0 :=
      map_zero _
    rw [hcast0] at hinv
    exact smul_eq_zero.mp hinv.symm |>.resolve_left hsign

/-- **UNCONDITIONAL HODGE `(p, p)`-TYPE FOR EVERY IRREDUCIBLE CYCLE CLASS**:
For EVERY smooth projective variety `X / Spec ℂ` of dimension `d` and EVERY irreducible closed
subvariety `closure {η}` of codimension `p`, `irreducibleCycleClass η hη` is a canonical rational
Hodge class of bidegree `(p, p)`! -/
theorem irreducibleCycleClass_mem_hodgeClasses {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
        p).hodgeClasses := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let M := ComplexPoints toSpecC
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let g := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
  have hp : p ≤ d :=
    (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
  let eH := cinfHarmonicToComplexSingularEquiv g (2 * p)
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) (2 * p)).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
  let α : CInfHarmonicForms g (2 * p) :=
    eH.symm (complexificationMap _
      (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη))
  have hα_iso : (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
      (complexificationMap _ (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη)) =
      cinfHarmonicToCInfDeRham g (2 * p) α := by
    apply (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).injective
    rw [LinearEquiv.apply_symm_apply, ← cinfHarmonicToComplexSingularEquiv_eq_deRhamIso (2 * p) α]
    exact (eH.apply_symm_apply _).symm
  -- Show `cinfBidegreeProj d M (2 * p) s α.val = 0` for every `s ≠ p` (`s ≤ 2 * p`):
  have hkill : ∀ s : ℕ, s ≤ 2 * p → s ≠ p → cinfBidegreeProj d M (2 * p) s α.val = 0 := by
    intro s hs hne
    let α_s : CInfDifferentialForm d M (2 * p) := cinfBidegreeProj d M (2 * p) s α.val
    have hαs_bi : α_s ∈ CInfBidegreeForms d M (2 * p) s := ⟨α.val, rfl⟩
    have hαs_harm : α_s ∈ CInfHarmonicForms g (2 * p) :=
      cinfBidegreeProj_mem_cinfHarmonicForms g α.prop
    by_cases hs_le_d : s ≤ d ∧ 2 * p - s ≤ d
    · let β_s : CInfDifferentialForm d M (2 * d - 2 * p) :=
        cinfHodgeStar g (2 * p) (cinfConjForm d M (2 * p) α_s)
      have hβs_closed : cinfExtDeriv d M (2 * d - 2 * p) β_s = 0 :=
        cinfExtDeriv_hodgeStar_conj_harmonic (by omega : 2 * p ≤ 2 * d) g hαs_harm
      have hβs_bi : β_s ∈ CInfBidegreeForms d M (2 * d - 2 * p) (d - s) := by
        have hconj : cinfConjForm d M (2 * p) α_s ∈ CInfBidegreeForms d M (2 * p) (2 * p - s) :=
          cinfConjForm_mem_bidegreeForms hs hαs_bi
        have hsub : 2 * p - (2 * p - s) = s := Nat.sub_sub_self hs
        simpa [hsub] using cinfHodgeStar_mem_bidegreeForms (by omega : 2 * p ≤ 2 * d)
          (Nat.sub_le (2 * p) s) g hconj
      -- Pullback of `β_s` to the `(d - p)`-dimensional complex submanifold `Z_reg(ℂ)` is `0`!
      let ιβ : RealCInfForm (Fin (d - p) → ℂ) Zreg (2 * (d - p)) :=
        subvarietySmoothPullbackForm η hη (2 * (d - p))
          (realCInfCastDeg (by omega : 2 * d - 2 * p = 2 * (d - p))
            (cinfFormEquivReal d M (2 * d - 2 * p) β_s))
      have hιβ_zero : ιβ = 0 := by
        let ιβ_c : CInfDifferentialForm (d - p) Zreg (2 * (d - p)) :=
          (cinfFormEquivReal (d - p) Zreg (2 * (d - p))).symm ιβ
        have hbi_Z : ιβ_c ∈ CInfBidegreeForms (d - p) Zreg (2 * (d - p)) (d - s) := by
          rw [mem_cinfBidegreeForms_iff_z_smul (by omega : d - s ≤ 2 * (d - p))]
          intro c hc w z v
          by_cases hw : w ∈ c.target
          · let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p)
              (toSpecC := toSpecC) η hη
            let ιG := subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
            let eX := chartAt (Fin d → ℂ) (c.symm w).val
            have heX : eX ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
            have hyX : ιG.toFun (c.symm w) ∈ eX.source := mem_chart_source _ _
            have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (ιZ.toFun ⁻¹' eX.source)) :=
              c.isOpen_inter_preimage_symm (eX.open_source.preimage ιZ.contMDiff.continuous)
            have hcdC : ContDiffAt ℂ ω (eX ∘ ιZ.toFun ∘ c.symm) w :=
              (ιZ.toHolomorphicMap.contDiffOn_inCharts hc heX).contDiffAt
                (hopen.mem_nhds ⟨hw, hyX⟩)
            have hdiffC : DifferentiableAt ℂ (eX ∘ ιZ.toFun ∘ c.symm) w :=
              hcdC.differentiableAt (by simp)
            let L : (Fin (d - p) → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (eX ∘ ιG.toFun ∘ c.symm) w
            have hL_C : ∀ (a : ℂ) (u : Fin (d - p) → ℂ), L (a • u) = a • L u := fun a u ↦ by
              have hfd : L = (fderiv ℂ (eX ∘ ιZ.toFun ∘ c.symm) w).restrictScalars ℝ :=
                (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
              rw [hfd]
              exact (fderiv ℂ (eX ∘ ιZ.toFun ∘ c.symm) w).map_smul a u
            have hin : ιβ_c.inChart c hc w =
                (altDomCast (by omega : 2 * d - 2 * p = 2 * (d - p))
                  (β_s.inChart eX heX (eX (c.symm w)))).compContinuousLinearMap L := by
              change ιβ.inChart c hc w = _
              dsimp only [ιβ, subvarietySmoothPullbackForm]
              rw [realCInfPullbackForm_inChart_of_mem ιG _ hc heX hw hyX, realCInfCastDeg_inChart]
              rfl
            rw [hin]
            simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, altDomCast_apply]
            have hcomp :
                (L ∘ fun j ↦ z • v j) ∘ finCongr (by omega : 2 * d - 2 * p = 2 * (d - p)) =
                  fun i ↦ z • ((L ∘ v) ∘ finCongr (by omega : 2 * d - 2 * p = 2 * (d - p))) i :=
              funext fun i ↦ hL_C z _
            rw [hcomp]
            have hβ_z := (mem_cinfBidegreeForms_iff_z_smul
              (by omega : d - s ≤ 2 * d - 2 * p)).mp hβs_bi eX heX (eX (c.symm w)) z
              ((L ∘ v) ∘ finCongr (by omega : 2 * d - 2 * p = 2 * (d - p)))
            have hdeg_sub : 2 * d - 2 * p - (d - s) = 2 * (d - p) - (d - s) := by omega
            rw [hdeg_sub] at hβ_z
            exact hβ_z
          · rw [ιβ_c.zero_outside c hc w hw]; simp
        have hgt : d - p < d - s ∨ d - p < 2 * (d - p) - (d - s) := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d - p) (M := Zreg)
          (k := 2 * (d - p)) (p := d - s) hgt
        rw [hbot, Submodule.mem_bot] at hbi_Z
        exact (cinfFormEquivReal (d - p) Zreg (2 * (d - p))).symm.injective
          (hbi_Z.trans (map_zero _).symm)
      have hint0 : subvarietySmoothIntegral η hη ιβ = 0 := by
        rw [hιβ_zero]
        let P := canonicalSubvarietyChartPartition d p toSpecC η hη
        have hz : ∀ j : P.idx, subvarietyChartTermInt P j
            (0 : RealCInfForm (Fin (d - p) → ℂ) Zreg (2 * (d - p))) = 0 := fun j ↦ by
          dsimp only [subvarietyChartTermInt]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w _ ↦ ?_
          change _ * (0 : ℂ) = 0; ring
        change ∑' j : P.idx, subvarietyChartTermInt P j 0 = 0
        rw [show (fun j : P.idx ↦ subvarietyChartTermInt P j
            (0 : RealCInfForm (Fin (d - p) → ℂ) Zreg (2 * (d - p)))) = fun _ ↦ (0 : ℂ) from
          funext hz, tsum_zero]
      have hpair0 := irreducibleCycleClass_pairing_eq_integral (d := d) (p := p)
        (toSpecC := toSpecC) η hη β_s hβs_closed
      rw [hα_iso] at hpair0
      have hL2_0 : cinfFormL2Inner g (2 * p) α.val α_s = 0 := by
        rw [cinfFormL2Inner_of_le (by omega : 2 * p ≤ 2 * d)]
        have h1 := deRhamPoincarePairing_cinfDeRhamClass (by omega : 2 * p ≤ 2 * d)
          α.val (cinfHarmonicDeRham_closed g α.prop) β_s hβs_closed
        exact h1.symm.trans (hpair0.trans hint0)
      have hdiag : cinfFormL2Inner g (2 * p) α.val α_s = cinfFormL2Inner g (2 * p) α_s α_s := by
        conv_lhs => rw [← sum_cinfBidegreeProj α.val]
        rw [cinfFormL2Inner_sum_left]
        rw [Finset.sum_eq_single s]
        · intro r hr hrs
          exact cinfFormL2Inner_bidegree_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            hs hrs g ⟨α.val, rfl⟩ hαs_bi
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim
      rw [hdiag] at hL2_0
      exact (cinfFormL2Inner_self_eq_zero_iff g α_s).mp hL2_0
    · have hgt : d < s ∨ d < 2 * p - s := by omega
      have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d) (M := M) (k := 2 * p) (p := s) hgt
      rw [hbot, Submodule.mem_bot] at hαs_bi
      exact hαs_bi
  -- Therefore `α ∈ CInfHarmonicBidegree g (2 * p) p`:
  have hα_bi : α ∈ CInfHarmonicBidegree g (2 * p) p := by
    change α.val ∈ CInfBidegreeForms d M (2 * p) p
    rw [← sum_cinfBidegreeProj α.val]
    rw [Finset.sum_eq_single p]
    · exact ⟨α.val, rfl⟩
    · intro s hs hsp
      exact hkill s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsp
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hmem := cinfHarmonicBidegree_mem_canonicalHodgePiece g
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) (2 * p)).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
    hα_bi
  change complexificationMap _ (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη) ∈
    canonicalHodgePieceOfCInfHarmonics g (2 * p) _ _ _ (p : ℤ)
  rwa [show eH α = complexificationMap _
      (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη) from
    eH.apply_symm_apply _] at hmem

/-- **UNCONDITIONAL HODGE `(p, p)`-TYPE FOR EVERY ALGEBRAIC CYCLE CLASS**:
For EVERY smooth projective variety `X / Spec ℂ`, EVERY codimension `p : ℕ`, and EVERY rational
codimension-`p` cycle `z ∈ Z^p(X)_ℚ`:
`smoothProjective_canonicalCycleClassMap p z ∈ Hdg^p(X)`! -/
theorem smoothProjective_canonicalCycleClassMap_mem_hodgeClasses
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ) (z : RationalCodimCycle X p) :
    smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
        p).hodgeClasses := by
  classical
  let H := (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
    p).hodgeClasses
  have hfin := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z
  change (finsum fun η : X ↦
      if hη : Order.coheight η = (p : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
      else 0) ∈ H
  rw [finsum_eq_sum _ hfin]
  refine Submodule.sum_mem H fun η _ ↦ ?_
  split_ifs with hη
  · exact Submodule.smul_mem H (z.val η)
      (irreducibleCycleClass_mem_hodgeClasses (d := d) (p := p) (toSpecC := toSpecC) η hη)
  · exact Submodule.zero_mem H

end CanonicalCycleClassMapAndHodgeType

-- === BÖLÜM 3: Kähler Pozitifliği & Evrensel Sıfırdan Farklılık (`cl_p([Z]) ≠ 0`) ===

section KahlerPositivityAndNonVanishing

/-- Every irreducible closed subvariety `closure {η}` of codimension `p` in a smooth projective
variety `X / Spec ℂ` has a nonempty complex smooth locus `Z_reg(ℂ)`! -/
theorem subvarietySmoothComplexPoints_nonempty {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    (subvarietySmoothComplexPoints (toSpecC := toSpecC) η).Nonempty := by
  let _ : SmoothOfRelativeDimension (d - p)
      ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyToSpecC toSpecC η) :=
    (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).2.1
  have _ : Nonempty (subvarietySmoothLocus (toSpecC := toSpecC) η).toScheme :=
    let ⟨z, hz⟩ := subvarietySmoothLocus_nonempty (toSpecC := toSpecC) η; ⟨⟨z, hz⟩⟩
  obtain ⟨z⟩ := nonempty_complexPoints_of_smooth
    ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyToSpecC toSpecC η) (d := d - p)
  let x : ComplexPoints toSpecC := ComplexPoints.map
    ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyIncl η)
    (by rw [Category.assoc]; rfl) z
  refine ⟨x, ?_, ?_⟩
  · rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage, ← range_subvarietyIncl η]
    exact Set.mem_range_self _
  · rintro ⟨w, hw_not, hweq⟩
    have hz_eq : w = (subvarietySmoothLocus (toSpecC := toSpecC) η).ι z.toSchemePoint :=
      (subvarietyIncl η).isClosedEmbedding.injective hweq
    subst hz_eq
    exact hw_not z.toSchemePoint.prop

/-- **KÄHLER POSITIVITY OF IRREDUCIBLE CYCLE CLASSES (`irreducibleCycleClass_kahler_pos`)**:
For EVERY projective embedding `e : X ↪ ℙ^N_ℂ` and EVERY irreducible subvariety `closure {η}` of
codimension `p`, pairing `cl_p([Z])` with the `(d - p)`-th Fubini–Study Kähler power `ω_e^{d - p}`
is strictly positive (`0 < Re ⟨cl_p([Z]), [ω_e^{d - p}]⟩`)! -/
theorem irreducibleCycleClass_kahler_pos {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    have hp : p ≤ d :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
    0 < (deRhamPoincarePairing d (ComplexPoints toSpecC) (by omega : 2 * p ≤ 2 * d)
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
          (complexificationMap _ (irreducibleCycleClass (d := d) (p := p)
            (toSpecC := toSpecC) η hη)))
        (cinfDeRhamClass
          (CInfDifferentialForm.castDeg (by omega : 2 * (d - p) = 2 * d - 2 * p)
            ((globalTwoFormPower
              (projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC)
                e).inducedKahlerForm (d - p)).toCInf (2 * (d - p))))
          (by
            have h0 : cinfExtDeriv d (ComplexPoints toSpecC) (2 * (d - p))
                ((globalTwoFormPower
                  (projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC)
                    e).inducedKahlerForm (d - p)).toCInf (2 * (d - p))) = 0 := by
              rw [← toCInf_globalExtDeriv,
                globalExtDeriv_twoFormPower_of_closed
                  (projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC)
                    e).inducedKahlerForm_closed (d - p)]
              apply CInfDifferentialForm.ext; intro c hc w; rfl
            rw [cinfExtDeriv_castDeg, h0, map_zero]))).re := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let M := ComplexPoints toSpecC
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let m := d - p
  let ιe := projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e
  let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let gZ := ιeZ.inducedKahlerMetric
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  have hp : p ≤ d :=
    (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
  let ω_cinf : CInfDifferentialForm d M (2 * d - 2 * p) :=
    CInfDifferentialForm.castDeg (by omega : 2 * m = 2 * d - 2 * p)
      ((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m))
  have hω_closed : cinfExtDeriv d M (2 * d - 2 * p) ω_cinf = 0 := by
    have h0 : cinfExtDeriv d M (2 * m)
        ((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m)) = 0 := by
      rw [← toCInf_globalExtDeriv,
        globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed m]
      apply CInfDifferentialForm.ext; intro c hc w; rfl
    dsimp only [ω_cinf]; rw [cinfExtDeriv_castDeg, h0, map_zero]
  change 0 < (deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d)
    ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
      (complexificationMap _ (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη)))
    (cinfDeRhamClass ω_cinf hω_closed)).re
  rw [irreducibleCycleClass_pairing_eq_integral (d := d) (p := p) (toSpecC := toSpecC) η hη
    ω_cinf hω_closed]
  let γ : RealCInfForm (Fin m → ℂ) Zreg (2 * m) :=
    subvarietySmoothPullbackForm η hη (2 * m)
      (realCInfCastDeg (by omega : 2 * d - 2 * p = 2 * m)
        (cinfFormEquivReal d M (2 * d - 2 * p) ω_cinf))
  -- Pointwise chart evaluation: `γ.inChart c hc w (stdRealBasis m) = m! * volVal ω_Z`!
  have hγ_eval : ∀ (c : OpenPartialHomeomorph Zreg (Fin m → ℂ))
      (hc : c ∈ atlas (Fin m → ℂ) Zreg) {w : Fin m → ℂ}, w ∈ c.target →
      γ.inChart c hc w (stdRealBasis m) =
        (((m.factorial : ℝ) * volVal (ιeZ.inducedKahlerForm.inChart c hc w) : ℝ) : ℂ) := by
    intro c hc w hw
    let y : Zreg := c.symm w
    let eX := chartAt (Fin d → ℂ) y.val
    have heX : eX ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    have hyX : y.val ∈ eX.source := mem_chart_source _ _
    let eP := chartAt (Fin e.ambientDim → ℂ) (ιe.toFun y.val)
    have heP : eP ∈ atlas (Fin e.ambientDim → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) := chart_mem_atlas _ _
    have hyP : ιe.toFun y.val ∈ eP.source := mem_chart_source _ _
    let ιG := subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
    let L : (Fin m → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (eX ∘ ιG.toFun ∘ c.symm) w
    have hω_pull : (ιe.inducedKahlerForm.inChart eX heX (eX y.val)).compContinuousLinearMap L =
        ιeZ.inducedKahlerForm.inChart c hc w := by
      dsimp only [HolomorphicImmersion.inducedKahlerForm]
      rw [pullbackForm_inChart_of_mem ιeZ.toHolomorphicMap _ hc heP hw hyP,
        pullbackForm_inChart_of_mem ιe.toHolomorphicMap _ heX heP (eX.map_source hyX)
          (show ιe.toFun (eX.symm (eX y.val)) ∈ eP.source by rw [eX.left_inv hyX]; exact hyP)]
      have hF₁_open : IsOpen (c.target ∩ c.symm ⁻¹' (ιZ.toFun ⁻¹' eX.source)) :=
        c.isOpen_inter_preimage_symm (eX.open_source.preimage ιZ.contMDiff.continuous)
      have hF₂_open : IsOpen (eX.target ∩ eX.symm ⁻¹' (ιe.toFun ⁻¹' eP.source)) :=
        eX.isOpen_inter_preimage_symm (eP.open_source.preimage ιe.contMDiff.continuous)
      have hF₁_diff : DifferentiableAt ℝ (eX ∘ ιZ.toFun ∘ c.symm) w :=
        (((ιZ.toHolomorphicMap.contDiffOn_inCharts hc heX).contDiffAt
          (hF₁_open.mem_nhds ⟨hw, hyX⟩)).restrict_scalars ℝ).differentiableAt (by simp)
      have hF₂_diff : DifferentiableAt ℝ (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val) :=
        (((ιe.toHolomorphicMap.contDiffOn_inCharts heX heP).contDiffAt
          (hF₂_open.mem_nhds ⟨eX.map_source hyX, by
            change ιe.toFun (eX.symm (eX y.val)) ∈ eP.source
            rw [eX.left_inv hyX]; exact hyP⟩)).restrict_scalars ℝ).differentiableAt (by simp)
      have hev : (eP ∘ ιeZ.toFun ∘ c.symm) =ᶠ[𝓝 w] (eP ∘ ιe.toFun ∘ eX.symm) ∘
          (eX ∘ ιZ.toFun ∘ c.symm) := by
        filter_upwards [hF₁_open.mem_nhds ⟨hw, hyX⟩] with t ht
        change eP (ιe.toFun (ιZ.toFun (c.symm t))) =
          eP (ιe.toFun (eX.symm (eX (ιZ.toFun (c.symm t)))))
        rw [eX.left_inv ht.2]
      have hchain : fderiv ℝ (eP ∘ ιeZ.toFun ∘ c.symm) w =
          (fderiv ℝ (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val)).comp L := by
        rw [hev.fderiv_eq]; exact fderiv_comp w hF₂_diff hF₁_diff
      rw [hchain, eX.left_inv hyX]; ext v; rfl
    have hγ_in : γ.inChart c hc w =
        altTwoFormPower (ιeZ.inducedKahlerForm.inChart c hc w) m := by
      dsimp only [γ, subvarietySmoothPullbackForm]
      rw [realCInfPullbackForm_inChart_of_mem ιG _ hc heX hw hyX, realCInfCastDeg_inChart]
      have hcancel : altDomCast (by omega : 2 * d - 2 * p = 2 * m)
          ((cinfFormEquivReal d M (2 * d - 2 * p) ω_cinf).inChart eX heX (eX y.val)) =
          altTwoFormPower (ιe.inducedKahlerForm.inChart eX heX (eX y.val)) m := by
        dsimp only [ω_cinf]
        change altDomCast (by omega : 2 * d - 2 * p = 2 * m)
          (altDomCast (by omega : 2 * m = 2 * d - 2 * p)
            ((globalTwoFormPower ιe.inducedKahlerForm m).inChart eX heX (eX y.val))) = _
        rw [globalTwoFormPower_inChart_of_mem ιe.inducedKahlerForm m eX heX (eX.map_source hyX)]
        ext v; simp only [altDomCast_apply]; congr 1
      change (altDomCast (by omega : 2 * d - 2 * p = 2 * m)
          ((cinfFormEquivReal d M (2 * d - 2 * p) ω_cinf).inChart eX heX
            (eX y.val))).compContinuousLinearMap L = _
      rw [hcancel, altTwoFormPower_compCLM, hω_pull]
    rw [hγ_in]
    have hvol := kahlerTwoForm_volume_pos (ιeZ.inducedKahlerForm.inChart c hc w)
      (gZ.real c hc w) (gZ.oneOne c hc w) (fun u hu ↦ gZ.pos c hc hw u hu)
    have hval_real : ((m.factorial : ℂ)⁻¹ *
        altTwoFormPower (ιeZ.inducedKahlerForm.inChart c hc w) m (stdRealBasis m)) =
        (volVal (ιeZ.inducedKahlerForm.inChart c hc w) : ℂ) :=
      Complex.ext rfl (hvol.1.trans (Complex.ofReal_im _).symm)
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmul := congrArg ((m.factorial : ℂ) * ·) hval_real
    rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul] at hmul
    rw [hmul, Complex.ofReal_mul, Complex.ofReal_natCast]
  -- Each chart integral is real and nonnegative, and strictly positive on a chart covering `y₀`:
  have hγ_int : subvarietySmoothFormIntegrable η hη γ :=
    subvarietySmoothLocus_pullback_integrable η hη _
  have hbd_sum : Summable (fun j : P.idx ↦ (subvarietyChartTermNorm P j γ).toReal) :=
    ENNReal.summable_toReal hγ_int.ne
  have hnorm_j : ∀ j : P.idx,
      ‖subvarietyChartTermInt P j γ‖ ≤ (subvarietyChartTermNorm P j γ).toReal := fun j ↦ by
    let cj := P.chart j
    have hcj := P.chart_mem j
    have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
      (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hcont_γ : ContinuousOn (fun w ↦ γ.inChart cj hcj w (stdRealBasis m)) cj.target :=
      (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous.comp_continuousOn
        (γ.contDiffOn cj hcj).continuousOn
    have hmeas : AEStronglyMeasurable
        (fun w ↦ P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖)
        (volume.restrict cj.target) :=
      (hcont_pou.mul (continuous_norm.comp_continuousOn hcont_γ)).aestronglyMeasurable
        cj.open_target.measurableSet
    calc ‖subvarietyChartTermInt P j γ‖
        ≤ ∫ w in cj.target,
            ‖(P.pou j (cj.symm w) : ℂ) * γ.inChart cj hcj w (stdRealBasis m)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ w in cj.target, P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖ :=
          MeasureTheory.setIntegral_congr_fun cj.open_target.measurableSet fun w _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.pou.nonneg j _)]
      _ = (subvarietyChartTermNorm P j γ).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun w ↦ mul_nonneg (P.pou.nonneg j _) (norm_nonneg _)) hmeas
  have hsum_term : Summable (fun j : P.idx ↦ subvarietyChartTermInt P j γ) :=
    Summable.of_norm_bounded hbd_sum hnorm_j
  have hre_tsum : (subvarietySmoothIntegral η hη γ).re =
      ∑' j : P.idx, (subvarietyChartTermInt P j γ).re := by
    change Complex.reCLM (∑' j : P.idx, subvarietyChartTermInt P j γ) = _
    exact Complex.reCLM.map_tsum hsum_term
  have hre_sum : Summable (fun j : P.idx ↦ (subvarietyChartTermInt P j γ).re) :=
    Summable.of_norm_bounded hbd_sum fun j ↦
      (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans (hnorm_j j)
  have hterm_re : ∀ j : P.idx, (subvarietyChartTermInt P j γ).re =
      ∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
        ((m.factorial : ℝ) * volVal (ιeZ.inducedKahlerForm.inChart (P.chart j)
          (P.chart_mem j) w)) := fun j ↦ by
    let cj := P.chart j
    have hcj := P.chart_mem j
    have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
      (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hcont_γ : ContinuousOn (fun w ↦ γ.inChart cj hcj w (stdRealBasis m)) cj.target :=
      (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous.comp_continuousOn
        (γ.contDiffOn cj hcj).continuousOn
    have hlt : subvarietyChartTermNorm P j γ < ⊤ :=
      lt_of_le_of_lt (le_tsum (fun i ↦ subvarietyChartTermNorm P i γ) j) hγ_int
    have hbj : Integrable (fun w ↦ P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖)
        (volume.restrict cj.target) := by
      refine ⟨(hcont_pou.mul (continuous_norm.comp_continuousOn hcont_γ)).aestronglyMeasurable
        cj.open_target.measurableSet, ?_⟩
      dsimp only [HasFiniteIntegral]
      exact lt_of_eq_of_lt (MeasureTheory.lintegral_congr fun w ↦
        Real.eNorm_eq_ofReal (mul_nonneg (P.pou.nonneg j (cj.symm w)) (norm_nonneg _))) hlt
    have hint_j : Integrable (fun w ↦ (P.pou j (cj.symm w) : ℂ) *
        γ.inChart cj hcj w (stdRealBasis m)) (volume.restrict cj.target) :=
      hbj.mono' (((Complex.continuous_ofReal.comp_continuousOn hcont_pou).mul
        hcont_γ).aestronglyMeasurable cj.open_target.measurableSet) (ae_of_all _ fun w ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.pou.nonneg j _)])
    change Complex.reCLM (∫ w in cj.target, (P.pou j (cj.symm w) : ℂ) *
      γ.inChart cj hcj w (stdRealBasis m)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_j]
    refine MeasureTheory.setIntegral_congr_fun cj.open_target.measurableSet fun w hw ↦ ?_
    change ((P.pou j (cj.symm w) : ℂ) * γ.inChart cj hcj w (stdRealBasis m)).re = _
    rw [hγ_eval cj hcj hw, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm_nn : ∀ j : P.idx, 0 ≤ (subvarietyChartTermInt P j γ).re := fun j ↦ by
    rw [hterm_re j]
    refine MeasureTheory.setIntegral_nonneg (P.chart j).open_target.measurableSet fun w hw ↦ ?_
    have hv : 0 < volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w) :=
      (kahlerTwoForm_volume_pos (ιeZ.inducedKahlerForm.inChart (P.chart j)
        (P.chart_mem j) w) (gZ.real (P.chart j) (P.chart_mem j) w)
        (gZ.oneOne (P.chart j) (P.chart_mem j) w)
        (fun u hu ↦ gZ.pos (P.chart j) (P.chart_mem j) hw u hu)).2
    have hpou := P.pou.nonneg j ((P.chart j).symm w)
    positivity
  -- Pick `y₀ ∈ Z_reg(ℂ)` and `j₀ : P.idx` with `P.pou j₀ y₀ > 0`:
  obtain ⟨y₀_val, hy₀⟩ := subvarietySmoothComplexPoints_nonempty (d := d) (p := p)
    (toSpecC := toSpecC) η hη
  let y₀ : Zreg := ⟨y₀_val, hy₀⟩
  have hex_j₀ : ∃ j₀ : P.idx, 0 < P.pou j₀ y₀ := by
    by_contra hall; push Not at hall
    have h0 : ∀ j : P.idx, P.pou j y₀ = 0 := fun j ↦
      le_antisymm (hall j) (P.pou.nonneg j y₀)
    have hsum1 := P.pou.sum_eq_one (Set.mem_univ y₀)
    simp only [h0, finsum_zero] at hsum1
    exact zero_ne_one hsum1
  obtain ⟨j₀, hj₀_pos⟩ := hex_j₀
  have hy₀_src : y₀ ∈ (P.chart j₀).source :=
    P.subord j₀ (subset_tsupport _ hj₀_pos.ne')
  let cj₀ := P.chart j₀
  have hcj₀ := P.chart_mem j₀
  let w₀ : Fin m → ℂ := cj₀ y₀
  have hw₀ : w₀ ∈ cj₀.target := cj₀.map_source hy₀_src
  let f₀ : (Fin m → ℂ) → ℝ := fun w ↦ P.pou j₀ (cj₀.symm w) *
    ((m.factorial : ℝ) * volVal (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w))
  have hf₀_pos : 0 < f₀ w₀ := by
    dsimp only [f₀]
    rw [cj₀.left_inv hy₀_src]
    have hv : 0 < volVal (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w₀) :=
      (kahlerTwoForm_volume_pos (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w₀)
        (gZ.real cj₀ hcj₀ w₀) (gZ.oneOne cj₀ hcj₀ w₀)
        (fun u hu ↦ gZ.pos cj₀ hcj₀ hw₀ u hu)).2
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  have hf₀_cont : ContinuousOn f₀ cj₀.target := by
    have h1 : ContinuousOn (fun w ↦ P.pou j₀ (cj₀.symm w)) cj₀.target :=
      (subvarietyChartPartition_pou_contDiffOn P j₀ cj₀ hcj₀).continuousOn
    let ev := ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)
    have h2 : ContinuousOn (fun w ↦ (m.factorial : ℝ) *
        volVal (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w)) cj₀.target :=
      (Complex.continuous_re.comp_continuousOn
        (ev.continuous.comp_continuousOn (γ.contDiffOn cj₀ hcj₀).continuousOn)).congr
        fun w hw ↦ by
          change _ = (γ.inChart cj₀ hcj₀ w (stdRealBasis m)).re
          rw [hγ_eval cj₀ hcj₀ hw, Complex.ofReal_re]
    exact h1.mul h2
  have hf₀_int : IntegrableOn f₀ cj₀.target volume := by
    have hlt : subvarietyChartTermNorm P j₀ γ < ⊤ :=
      lt_of_le_of_lt (le_tsum (fun i ↦ subvarietyChartTermNorm P i γ) j₀) hγ_int
    refine ⟨hf₀_cont.aestronglyMeasurable cj₀.open_target.measurableSet, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hae : ∀ᵐ w ∂(volume.restrict cj₀.target),
        ‖f₀ w‖ₑ = ENNReal.ofReal
          (P.pou j₀ (cj₀.symm w) * ‖γ.inChart cj₀ hcj₀ w (stdRealBasis m)‖) :=
      (MeasureTheory.ae_restrict_iff' cj₀.open_target.measurableSet).mpr
        (ae_of_all _ fun w hw ↦ by
          have hv : 0 < volVal (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w) :=
            (kahlerTwoForm_volume_pos (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w)
              (gZ.real cj₀ hcj₀ w) (gZ.oneOne cj₀ hcj₀ w)
              (fun u hu ↦ gZ.pos cj₀ hcj₀ hw u hu)).2
          have hnn : 0 ≤ f₀ w := by
            have := P.pou.nonneg j₀ (cj₀.symm w); dsimp only [f₀]; positivity
          rw [Real.eNorm_eq_ofReal hnn, hγ_eval cj₀ hcj₀ hw, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)])
    rw [MeasureTheory.lintegral_congr_ae hae]
    exact hlt
  -- Find an open ball `B(w₀, r) ⊆ cj₀.target` on which `f₀ ≥ f₀ w₀ / 2 > 0`:
  have hf₀_at : ContinuousAt f₀ w₀ := hf₀_cont.continuousAt (cj₀.open_target.mem_nhds hw₀)
  have hnbhd : {w | f₀ w₀ / 2 < f₀ w} ∩ cj₀.target ∈ 𝓝 w₀ :=
    Filter.inter_mem (hf₀_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hf₀_pos)))
      (cj₀.open_target.mem_nhds hw₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnbhd
  have hball_sub : Metric.ball w₀ r ⊆ cj₀.target := hr_sub.trans Set.inter_subset_right
  have hball_pos : 0 < (volume (Metric.ball w₀ r)).toReal := by
    have hne0 : volume (Metric.ball w₀ r) ≠ 0 := (Metric.measure_ball_pos volume w₀ hr_pos).ne'
    have hnetop : volume (Metric.ball w₀ r) ≠ ⊤ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos hne0 hnetop
  have hterm_j₀_pos : 0 < (subvarietyChartTermInt P j₀ γ).re := by
    rw [hterm_re j₀]
    calc (0 : ℝ) < (f₀ w₀ / 2) * (volume (Metric.ball w₀ r)).toReal :=
          mul_pos (half_pos hf₀_pos) hball_pos
      _ = ∫ _ in Metric.ball w₀ r, (f₀ w₀ / 2) := by
          rw [MeasureTheory.setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Metric.ball w₀ r, f₀ w :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hf₀_int.mono_set hball_sub) Metric.isOpen_ball.measurableSet fun w hw ↦
            (hr_sub hw).1.le
      _ ≤ ∫ w in cj₀.target, f₀ w :=
          MeasureTheory.setIntegral_mono_set hf₀_int
            ((MeasureTheory.ae_restrict_iff' cj₀.open_target.measurableSet).mpr
              (ae_of_all _ fun w hw ↦ by
                have hv : 0 < volVal (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w) :=
                  (kahlerTwoForm_volume_pos (ιeZ.inducedKahlerForm.inChart cj₀ hcj₀ w)
                    (gZ.real cj₀ hcj₀ w) (gZ.oneOne cj₀ hcj₀ w)
                    (fun u hu ↦ gZ.pos cj₀ hcj₀ hw u hu)).2
                have := P.pou.nonneg j₀ (cj₀.symm w); dsimp only [f₀]; positivity))
            (MeasureTheory.ae_of_all _ fun _ hw ↦ hball_sub hw)
  rw [hre_tsum]
  exact lt_of_lt_of_le hterm_j₀_pos (hre_sum.le_tsum j₀ fun j _ ↦ hterm_nn j)

/-- **UNIVERSAL NON-VANISHING OF EVERY IRREDUCIBLE ALGEBRAIC CYCLE CLASS**:
For EVERY smooth complex projective variety `X / Spec ℂ` of dimension `d` and EVERY irreducible
closed subvariety `closure {η}` of codimension `p`, `irreducibleCycleClass η hη ≠ 0`! -/
theorem irreducibleCycleClass_ne_zero {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη ≠ 0 := by
  intro h0
  obtain ⟨e⟩ := hproj.exists_closedImmersion
  have hpos := irreducibleCycleClass_kahler_pos (d := d) (p := p) (toSpecC := toSpecC) e η hη
  dsimp only at hpos
  rw [h0, map_zero, map_zero, map_zero, LinearMap.zero_apply, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **UNIVERSAL RATIONAL LEFSCHETZ DEGREE POSITIVITY (`deg_e(Z) > 0`)**:
For EVERY projective embedding `e : X ↪ ℙ^N_ℂ` and EVERY irreducible closed subvariety `closure {η}`
of codimension `p`,
`0 < smoothProjective_canonicalTraceTop (cl_p([Z]) ⌣ e^*(c₁(𝒪(1)))^{d - p})`! -/
theorem irreducibleCycleClass_lefschetz_traceTop_pos {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    have hp : p ≤ d :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
    0 < smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
      (cohomCast (by omega : 2 * (p + (d - p)) = 2 * d)
        (e.canonicalLefschetzPow p (d - p)
          (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη))) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let ιe := projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e
  have hp : p ≤ d :=
    (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
  let m := d - p
  let z_cls := irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
  let z_dR : CInfDeRhamCohomology d M (2 * p) :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
      (complexificationMap _ z_cls)
  have hcast_iso : ∀ {a b : ℕ} (hab : a = b) (u : CInfDeRhamCohomology d M a),
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) b (cinfDeRhamCastDeg hab u) =
        LinearMap.baseChange ℂ (cohomCast hab)
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) a u) := by
    rintro a _ rfl u
    change smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) a u =
      LinearMap.baseChange ℂ LinearMap.id _
    rw [LinearMap.baseChange_id]; rfl
  have hK_iso : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 2
      (deRhamToCInfDeRham d M 2
        (deRhamClass ιe.inducedKahlerForm ιe.inducedKahlerForm_closed)) =
      (Real.pi : ℂ) • complexificationMap _ e.hyperplaneClass := by
    apply (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2).1
    let uK : CInfDeRhamCohomology d M 2 :=
      deRhamToCInfDeRham d M 2 (deRhamClass ιe.inducedKahlerForm ιe.inducedKahlerForm_closed)
    have hL : singularToSmoothSingular d M 2
        (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 2 uK) =
        cinfDeRhamToSmoothSingular d M 2 uK := by
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc := (exists_goodCover_smoothProjective
        (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular d M 2)
        (singularToSmoothSingular_bijective_of_goodCover 2 hgc)).apply_symm_apply _
    change singularToSmoothSingular d M 2
        (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 2 uK) = _
    rw [hL, map_smul]
    exact smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := d) e
  -- Inductively identify `deRhamIso (2*(p+r)) [z_dR ∧ ω_e^r] = π^r • (1 ⊗ L_e^r(z_cls))`!
  have hwedge_pow : ∀ (r : ℕ),
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * (p + r))
          (cinfDeRhamCastDeg (by omega : 2 * p + 2 * r = 2 * (p + r))
            (cinfDeRhamWedge d M (2 * p) (2 * r) z_dR
              (deRhamToCInfDeRham d M (2 * r)
                (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm r)
                  (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed r))))) =
        ((Real.pi : ℂ) ^ r) • complexificationMap _ (e.canonicalLefschetzPow p r z_cls) := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, one_smul]
      obtain ⟨⟨α, hα⟩, hα_mk⟩ := Submodule.Quotient.mk_surjective _ z_dR
      have hα0 : cinfExtDeriv d M (2 * p) α = 0 := hα
      have h1_cl : cinfExtDeriv d M 0 ((globalUnitZeroForm d M).toCInf 0) = 0 := by
        rw [← toCInf_globalExtDeriv, globalExtDeriv_unitZeroForm, map_zero]
      have h1 : cinfDeRhamCastDeg (by omega : 2 * p + 2 * 0 = 2 * (p + 0))
          (cinfDeRhamWedge d M (2 * p) 0 z_dR
            (deRhamToCInfDeRham d M 0
              (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm 0)
                (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed 0)))) =
          z_dR := by
        rw [← hα_mk]
        change cinfDeRhamCastDeg rfl
          (cinfDeRhamWedge d M (2 * p) 0 (cinfDeRhamClass α hα0)
            (cinfDeRhamClass ((globalUnitZeroForm d M).toCInf 0) h1_cl)) = cinfDeRhamClass α hα0
        rw [cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamCastDeg_cinfDeRhamClass]
        congr 1
        apply CInfDifferentialForm.ext; intro c hc w
        by_cases hw : w ∈ c.target
        · ext v
          rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, altDomCast_apply]
          classical
          change altWedge (α.inChart c hc w)
            (if w ∈ c.target then
              ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0)
            (v ∘ finCongr rfl) = α.inChart c hc w v
          simp only [hw, ↓reduceIte]
          exact altWedge_constOfIsEmpty_one_right (α.inChart c hc w) v
        · rw [(CInfDifferentialForm.castDeg _ _).zero_outside c hc w hw, α.zero_outside c hc w hw]
      rw [h1]
      exact (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).apply_symm_apply _
    | succ r ih =>
      -- Use pointwise `altWedge_assoc`: `z_dR ∧ (ω^r ∧ ω) = (z_dR ∧ ω^r) ∧ ω`!
      have hassoc_dR :
          cinfDeRhamCastDeg (by omega : 2 * p + 2 * (r + 1) = 2 * (p + (r + 1)))
              (cinfDeRhamWedge d M (2 * p) (2 * (r + 1)) z_dR
                (deRhamToCInfDeRham d M (2 * (r + 1))
                  (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm (r + 1))
                    (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed (r + 1))))) =
            cinfDeRhamWedge d M (2 * (p + r)) 2
              (cinfDeRhamCastDeg (by omega : 2 * p + 2 * r = 2 * (p + r))
                (cinfDeRhamWedge d M (2 * p) (2 * r) z_dR
                  (deRhamToCInfDeRham d M (2 * r)
                    (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm r)
                      (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed r)))))
              (deRhamToCInfDeRham d M 2
                (deRhamClass ιe.inducedKahlerForm ιe.inducedKahlerForm_closed)) := by
        obtain ⟨⟨α, hα⟩, hα_mk⟩ := Submodule.Quotient.mk_surjective _ z_dR
        have hα0 : cinfExtDeriv d M (2 * p) α = 0 := hα
        rw [← hα_mk]
        have hpow_cl : ∀ k : ℕ,
            cinfExtDeriv d M (2 * k)
              ((globalTwoFormPower ιe.inducedKahlerForm k).toCInf (2 * k)) = 0 := fun k ↦ by
          rw [← toCInf_globalExtDeriv,
            globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed k, map_zero]
        have hK_cl : cinfExtDeriv d M 2 (ιe.inducedKahlerForm.toCInf 2) = 0 := by
          rw [← toCInf_globalExtDeriv, ιe.inducedKahlerForm_closed, map_zero]
        change cinfDeRhamCastDeg (by omega : 2 * p + 2 * (r + 1) = 2 * (p + (r + 1)))
            (cinfDeRhamWedge d M (2 * p) (2 * (r + 1)) (cinfDeRhamClass α hα0)
              (cinfDeRhamClass
                ((globalTwoFormPower ιe.inducedKahlerForm (r + 1)).toCInf (2 * (r + 1)))
                (hpow_cl (r + 1)))) =
          cinfDeRhamWedge d M (2 * (p + r)) 2
            (cinfDeRhamCastDeg (by omega : 2 * p + 2 * r = 2 * (p + r))
              (cinfDeRhamWedge d M (2 * p) (2 * r) (cinfDeRhamClass α hα0)
                (cinfDeRhamClass ((globalTwoFormPower ιe.inducedKahlerForm r).toCInf (2 * r))
                  (hpow_cl r))))
            (cinfDeRhamClass (ιe.inducedKahlerForm.toCInf 2) hK_cl)
        rw [cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamCastDeg_cinfDeRhamClass,
          cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamCastDeg_cinfDeRhamClass,
          cinfDeRhamWedge_cinfDeRhamClass]
        congr 1
        apply CInfDifferentialForm.ext; intro c hc w
        ext v
        simp only [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, altDomCast_apply]
        have hcast_r : ∀ {a b : ℕ} (hab : a = b)
            (A : (Fin d → ℂ) [⋀^Fin (2 * p)]→L[ℝ] ℂ) (B : (Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ)
            (x : Fin (2 * p + b) → Fin d → ℂ),
            altWedge A (altDomCast hab B) x =
              altWedge A B (x ∘ finCongr (by omega : 2 * p + a = 2 * p + b)) := by
          rintro a _ rfl A B x; rfl
        have hcast_l : ∀ {a b : ℕ} (hab : a = b)
            (A : (Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ) (B : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
            (x : Fin (b + 2) → Fin d → ℂ),
            altWedge (altDomCast hab A) B x =
              altWedge A B (x ∘ finCongr (by omega : a + 2 = b + 2)) := by
          rintro a _ rfl A B x; rfl
        change altWedge (α.inChart c hc w)
            (altDomCast (by omega : 2 * r + 2 = 2 * (r + 1))
              (altWedge
                (((globalTwoFormPower ιe.inducedKahlerForm r).toCInf (2 * r)).inChart c hc w)
                ((ιe.inducedKahlerForm.toCInf 2).inChart c hc w)))
            (v ∘ finCongr (by omega : 2 * p + 2 * (r + 1) = 2 * (p + (r + 1)))) = _
        rw [hcast_r (by omega : 2 * r + 2 = 2 * (r + 1)),
          hcast_l (by omega : 2 * p + 2 * r = 2 * (p + r))]
        have h1 := congrArg
          (fun F ↦ F ((v ∘ finCongr (by omega : 2 * p + 2 * (r + 1) = 2 * (p + (r + 1)))) ∘
            finCongr (by omega : 2 * p + (2 * r + 2) = 2 * p + 2 * (r + 1))))
          (altWedge_assoc (α.inChart c hc w)
            (((globalTwoFormPower ιe.inducedKahlerForm r).toCInf (2 * r)).inChart c hc w)
            ((ιe.inducedKahlerForm.toCInf 2).inChart c hc w))
        simp only [altDomCast_apply] at h1
        rw [← h1]
        congr 1
      rw [hassoc_dR]
      have hwedge := smoothProjective_deRhamIso_wedge_eq_cup (d := d) (toSpecC := toSpecC)
        (cinfDeRhamCastDeg (by omega : 2 * p + 2 * r = 2 * (p + r))
          (cinfDeRhamWedge d M (2 * p) (2 * r) z_dR
            (deRhamToCInfDeRham d M (2 * r)
              (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm r)
                (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed r)))))
        (deRhamToCInfDeRham d M 2
          (deRhamClass ιe.inducedKahlerForm ιe.inducedKahlerForm_closed))
      change smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * (p + r) + 2) _ = _
      rw [hwedge, ih, hK_iso, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
        mul_comm (Real.pi : ℂ) _, ← pow_succ, complexSingularCupProduct_complexificationMap]
      rfl
  -- Apply `smoothProjective_canonicalTraceTopC` to `hwedge_pow m`:
  let top_cls : RationalSingularCohomology (TopCat.of M) (2 * d) :=
    cohomCast (by omega : 2 * (p + m) = 2 * d) (e.canonicalLefschetzPow p m z_cls)
  have htop_iso :
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)
          (cinfDeRhamCastDeg (by omega : 2 * p + 2 * m = 2 * d)
            (cinfDeRhamWedge d M (2 * p) (2 * m) z_dR
              (deRhamToCInfDeRham d M (2 * m)
                (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm m)
                  (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed m))))) =
        ((Real.pi : ℂ) ^ m) • complexificationMap _ top_cls := by
    have hcomp_c : cinfDeRhamCastDeg (by omega : 2 * p + 2 * m = 2 * d)
        (cinfDeRhamWedge d M (2 * p) (2 * m) z_dR
          (deRhamToCInfDeRham d M (2 * m)
            (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm m)
              (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed m)))) =
        cinfDeRhamCastDeg (by omega : 2 * (p + m) = 2 * d)
          (cinfDeRhamCastDeg (by omega : 2 * p + 2 * m = 2 * (p + m))
            (cinfDeRhamWedge d M (2 * p) (2 * m) z_dR
              (deRhamToCInfDeRham d M (2 * m)
                (deRhamClass (globalTwoFormPower ιe.inducedKahlerForm m)
                  (globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed m))))) := by
      have haux : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (u : CInfDeRhamCohomology d M a),
          cinfDeRhamCastDeg (h1.trans h2) u = cinfDeRhamCastDeg h2 (cinfDeRhamCastDeg h1 u) := by
        rintro a _ _ rfl rfl u; rfl
      exact haux (by omega) (by omega) _
    rw [hcomp_c, hcast_iso (by omega : 2 * (p + m) = 2 * d), hwedge_pow m, map_smul]
    rfl
  let ω_cinf : CInfDifferentialForm d M (2 * d - 2 * p) :=
    CInfDifferentialForm.castDeg (by omega : 2 * m = 2 * d - 2 * p)
      ((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m))
  have hω_closed : cinfExtDeriv d M (2 * d - 2 * p) ω_cinf = 0 := by
    have h0 : cinfExtDeriv d M (2 * m)
        ((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m)) = 0 := by
      rw [← toCInf_globalExtDeriv,
        globalExtDeriv_twoFormPower_of_closed ιe.inducedKahlerForm_closed m]
      apply CInfDifferentialForm.ext; intro c hc w; rfl
    dsimp only [ω_cinf]; rw [cinfExtDeriv_castDeg, h0, map_zero]
  have hpair_eq :
      deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d) z_dR (cinfDeRhamClass ω_cinf hω_closed) =
        ((Real.pi : ℂ) ^ m) *
          ((smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) top_cls : ℚ) : ℂ) := by
    have htr := congrArg (smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC))
      htop_iso
    rw [map_smul, smul_eq_mul,
      ← smoothProjective_canonicalTraceTop_cast (d := d) (toSpecC := toSpecC)] at htr
    rw [← htr]
    dsimp only [smoothProjective_canonicalTraceTopC, deRhamPoincarePairing]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    congr 1
    obtain ⟨⟨α, hα⟩, hα_mk⟩ := Submodule.Quotient.mk_surjective _ z_dR
    have hα0 : cinfExtDeriv d M (2 * p) α = 0 := hα
    rw [← hα_mk]
    change cinfDeRhamCastDeg (Nat.add_sub_of_le (by omega : 2 * p ≤ 2 * d))
        (cinfDeRhamWedge d M (2 * p) (2 * d - 2 * p) (cinfDeRhamClass α hα0)
          (cinfDeRhamClass ω_cinf hω_closed)) =
      cinfDeRhamCastDeg (by omega : 2 * p + 2 * m = 2 * d)
        (cinfDeRhamWedge d M (2 * p) (2 * m) (cinfDeRhamClass α hα0)
          (cinfDeRhamClass ((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m)) _))
    rw [cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamCastDeg_cinfDeRhamClass,
      cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamCastDeg_cinfDeRhamClass]
    congr 1
    apply CInfDifferentialForm.ext; intro c hc w
    have hcast_r : ∀ {a b : ℕ} (hab : a = b) (h1 : 2 * p + a = 2 * d) (h2 : 2 * p + b = 2 * d)
        (A : (Fin d → ℂ) [⋀^Fin (2 * p)]→L[ℝ] ℂ) (B : (Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
        altDomCast h2 (altWedge A (altDomCast hab B)) = altDomCast h1 (altWedge A B) := by
      rintro a _ rfl _ _ A B; rfl
    change altDomCast (Nat.add_sub_of_le (by omega : 2 * p ≤ 2 * d))
        (altWedge (α.inChart c hc w) (altDomCast (by omega : 2 * m = 2 * d - 2 * p)
          (((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m)).inChart c hc w))) =
      altDomCast (by omega : 2 * p + 2 * m = 2 * d)
        (altWedge (α.inChart c hc w)
          (((globalTwoFormPower ιe.inducedKahlerForm m).toCInf (2 * m)).inChart c hc w))
    exact hcast_r (by omega) (by omega) (Nat.add_sub_of_le (by omega : 2 * p ≤ 2 * d)) _ _
  have hpos := irreducibleCycleClass_kahler_pos (d := d) (p := p) (toSpecC := toSpecC) e η hη
  change 0 < (deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d) z_dR
    (cinfDeRhamClass ω_cinf hω_closed)).re at hpos
  rw [hpair_eq] at hpos
  have hre : (((Real.pi : ℂ) ^ m) *
      ((smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) top_cls : ℚ) : ℂ)).re =
      (Real.pi ^ m) *
        (smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) top_cls : ℝ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hpos
  have hpi_pos : (0 : ℝ) < Real.pi ^ m := pow_pos Real.pi_pos m
  have hq_real : (0 : ℝ) <
      (smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) top_cls : ℝ) := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hpi_pos.le hle]
  exact_mod_cast hq_real

end KahlerPositivityAndNonVanishing

-- === BÖLÜM 4: Üst Derece Kalibrasyonu (`p = d`), Eşboyut-0 (`p = 0`) & Paket Sarmalayıcıları ===

section TopCalibrationAndZeroCodimension

/-- On any smooth `Spec ℂ`-scheme, `ComplexPoints.toSchemePoint : X(ℂ) → X` is injective:
two `ℂ`-algebra homomorphisms `Γ(X, V) →ₐ[ULift ℂ] ULift ℂ` with the same kernel coincide! -/
theorem ComplexPoints.toSchemePoint_injective_of_smooth {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC] :
    Function.Injective (ComplexPoints.toSchemePoint (toSpecC := toSpecC)) := by
  intro x₁ x₂ hpt
  obtain ⟨U, hU, V, hV, hxV, hle, _⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := toSpecC)
      x₁.toSchemePoint
  have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
    have h : pt = toSpecC.base x₁.toSchemePoint := Subsingleton.elim pt _
    rw [h]; exact hle hxV
  subst hU_top
  have hx1_sub : Set.range x₁.val ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    have hs : s = default := Subsingleton.elim s default
    subst hs; exact hxV
  have hx2_sub : Set.range x₂.val ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    have hs : s = default := Subsingleton.elim s default
    subst hs
    change x₂.toSchemePoint ∈ (V : Set X)
    rw [← hpt]; exact hxV
  let f₁ : SpecComplex.{u} ⟶ V.toScheme := IsOpenImmersion.lift V.ι x₁.val hx1_sub
  let f₂ : SpecComplex.{u} ⟶ V.toScheme := IsOpenImmersion.lift V.ι x₂.val hx2_sub
  have hf₁ : f₁ ≫ V.ι = x₁.val := IsOpenImmersion.lift_fac V.ι x₁.val hx1_sub
  have hf₂ : f₂ ≫ V.ι = x₂.val := IsOpenImmersion.lift_fac V.ι x₂.val hx2_sub
  let g₁ : SpecComplex.{u} ⟶ Spec Γ(X, V) := f₁ ≫ hV.isoSpec.hom
  let g₂ : SpecComplex.{u} ⟶ Spec Γ(X, V) := f₂ ≫ hV.isoSpec.hom
  have hg₁_from : g₁ ≫ hV.fromSpec = x₁.val := by
    dsimp only [g₁, IsAffineOpen.fromSpec]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hf₁]
  have hg₂_from : g₂ ≫ hV.fromSpec = x₂.val := by
    dsimp only [g₂, IsAffineOpen.fromSpec]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hf₂]
  -- Extract the two ring homomorphisms `φ₁, φ₂ : Γ(X, V) →+* ULift ℂ`:
  let φ₁ : Γ(X, V) ⟶ CommRingCat.of (ULift.{u} ℂ) := Spec.preimage g₁
  let φ₂ : Γ(X, V) ⟶ CommRingCat.of (ULift.{u} ℂ) := Spec.preimage g₂
  have hφ₁_spec : Spec.map φ₁ = g₁ := Spec.map_preimage g₁
  have hφ₂_spec : Spec.map φ₂ = g₂ := Spec.map_preimage g₂
  -- Both `φ₁` and `φ₂` are sections of `eTop.inv ≫ toSpecC.appLE ⊤ V hle`:
  let alg : CommRingCat.of (ULift.{u} ℂ) ⟶ Γ(X, V) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ toSpecC.appLE ⊤ V hle
  have hsec : ∀ (g : SpecComplex.{u} ⟶ Spec Γ(X, V)) (x : ComplexPoints toSpecC),
      g ≫ hV.fromSpec = x.val → alg ≫ Spec.preimage g = 𝟙 (CommRingCat.of (ULift.{u} ℂ)) := by
    intro g x hg
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    have h1 : g ≫ hV.fromSpec ≫ toSpecC = 𝟙 SpecComplex.{u} := by
      rw [← Category.assoc, hg, x.property]
    have h2 : hV.fromSpec ≫ toSpecC = Spec.map alg := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec toSpecC hU hV hle,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rw [h2] at h1
    exact h1
  have hsec₁ := hsec g₁ x₁ hg₁_from
  have hsec₂ := hsec g₂ x₂ hg₂_from
  -- Since `x₁.toSchemePoint = x₂.toSchemePoint`, `g₁ default = g₂ default`, so `ker φ₁ = ker φ₂`:
  have hg_pt : g₁.base (default : SpecComplex.{u}) = g₂.base (default : SpecComplex.{u}) := by
    apply (show Function.Injective hV.fromSpec.base from hV.fromSpec.isOpenEmbedding.injective)
    change (g₁ ≫ hV.fromSpec).base default = (g₂ ≫ hV.fromSpec).base default
    rw [hg₁_from, hg₂_from]
    exact hpt
  have hker : RingHom.ker φ₁.hom = RingHom.ker φ₂.hom := by
    have h1 : (Spec.map φ₁).base (default : SpecComplex.{u}) =
        (Spec.map φ₂).base (default : SpecComplex.{u}) := by
      rw [hφ₁_spec, hφ₂_spec, hg_pt]
    ext a
    have ha : a ∈ ((Spec.map φ₁).base (default : SpecComplex.{u})).asIdeal ↔
        a ∈ ((Spec.map φ₂).base (default : SpecComplex.{u})).asIdeal := by rw [h1]
    have hdef : ((default : SpecComplex.{u})).asIdeal = ⊥ := by
      have h0 : (default : SpecComplex.{u}) =
          (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ULift.{u} ℂ)) := Subsingleton.elim _ _
      rw [h0]
    have hmem_iff : ∀ (φ : Γ(X, V) ⟶ CommRingCat.of (ULift.{u} ℂ)),
        a ∈ ((Spec.map φ).base (default : SpecComplex.{u})).asIdeal ↔ φ.hom a = 0 := fun φ ↦ by
      change φ.hom a ∈ ((default : SpecComplex.{u})).asIdeal ↔ φ.hom a = 0
      rw [hdef, Ideal.mem_bot]
    exact (hmem_iff φ₁).symm.trans (ha.trans (hmem_iff φ₂))
  -- Any two `ULift ℂ`-sections with the same kernel are equal:
  have hφ_eq : φ₁ = φ₂ := by
    apply CommRingCat.hom_ext; ext a
    have hmem₁ : a - alg.hom (φ₁.hom a) ∈ RingHom.ker φ₁.hom := by
      rw [RingHom.mem_ker, map_sub]
      have hc : φ₁.hom (alg.hom (φ₁.hom a)) = φ₁.hom a :=
        congrArg (fun f : CommRingCat.of (ULift.{u} ℂ) ⟶ CommRingCat.of (ULift.{u} ℂ) ↦
          f.hom (φ₁.hom a)) hsec₁
      rw [hc, sub_self]
    have hmem₂ : a - alg.hom (φ₁.hom a) ∈ RingHom.ker φ₂.hom := hker ▸ hmem₁
    rw [RingHom.mem_ker, map_sub] at hmem₂
    have hc2 : φ₂.hom (alg.hom (φ₁.hom a)) = φ₁.hom a :=
      congrArg (fun f : CommRingCat.of (ULift.{u} ℂ) ⟶ CommRingCat.of (ULift.{u} ℂ) ↦
        f.hom (φ₁.hom a)) hsec₂
    rw [hc2, sub_eq_zero] at hmem₂
    exact congrArg ULift.down hmem₂.symm
  apply ComplexPoints.ext
  rw [← hg₁_from, ← hg₂_from, ← hφ₁_spec, ← hφ₂_spec, hφ_eq]

/-- Every closed point `η : X` of codimension `d` (`Order.coheight η = d`) on a smooth projective
`d`-dimensional variety `X / Spec ℂ` corresponds to a UNIQUE `ℂ`-point `x₀ : ComplexPoints toSpecC`
with `x₀.toSchemePoint = η` and `subvarietySmoothComplexPoints η = {x₀}`! -/
theorem existsUnique_complexPoint_of_coheight_eq_dim {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (d : ℕ∞)) :
    ∃! x₀ : ComplexPoints toSpecC,
      x₀.toSchemePoint = η ∧
      subvarietySmoothComplexPoints (toSpecC := toSpecC) η = {x₀} := by
  obtain ⟨x₀, hx₀⟩ := subvarietySmoothComplexPoints_nonempty (d := d) (p := d)
    (toSpecC := toSpecC) η hη
  have hspec : ∀ x ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η,
      x.toSchemePoint = η := fun x hx ↦ by
    have hcl : x.toSchemePoint ∈ closure {η} := by
      have := hx.1; rwa [subvarietyComplexPoints_eq_preimage] at this
    have hsp : η ⤳ x.toSchemePoint := specializes_iff_mem_closure.mpr hcl
    by_contra hne
    have hlt : x.toSchemePoint < η :=
      lt_iff_le_not_ge.mpr ⟨hsp, fun h ↦ hne (hsp.antisymm h).eq.symm⟩
    have h1 : Order.coheight η + 1 ≤ Order.coheight x.toSchemePoint :=
      Order.coheight_add_one_le hlt
    have h2 : Order.coheight x.toSchemePoint ≤ (d : ℕ∞) :=
      coheight_le_dim_of_smooth (d := d) (toSpecC := toSpecC) x.toSchemePoint
    rw [hη] at h1
    have h3 : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := h1.trans h2
    have h4 : d + 1 ≤ d := WithTop.coe_le_coe.mp h3
    omega
  have hx₀_pt : x₀.toSchemePoint = η := hspec x₀ hx₀
  have hsing : subvarietySmoothComplexPoints (toSpecC := toSpecC) η = {x₀} := by
    ext x; constructor
    · intro hx
      exact ComplexPoints.toSchemePoint_injective_of_smooth (d := d)
        ((hspec x hx).trans hx₀_pt.symm)
    · rintro rfl; exact hx₀
  refine ⟨x₀, ⟨hx₀_pt, hsing⟩, fun x hx ↦ ?_⟩
  exact ComplexPoints.toSchemePoint_injective_of_smooth (d := d) (hx.1.trans hx₀_pt.symm)

/-- **TOP-DEGREE UNIT CALIBRATION**: for EVERY closed point `η : X` of codimension `d` on a smooth
projective `d`-dimensional variety `X / Spec ℂ`,
`smoothProjective_canonicalTraceTop (irreducibleCycleClass η hη) = 1`! -/
theorem smoothProjective_canonicalTraceTop_irreducibleCycleClass_top
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (η : X) (hη : Order.coheight η = (d : ℕ∞)) :
    smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
        (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη) = 1 := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d d toSpecC η hη
  let _ := subvarietySmoothIsManifold d d toSpecC η hη
  let _ := isManifold_real_infty (d - d) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let M := ComplexPoints toSpecC
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  obtain ⟨x₀, ⟨_, hZ_eq⟩, _⟩ := existsUnique_complexPoint_of_coheight_eq_dim
    (d := d) (toSpecC := toSpecC) η hη
  have hx₀_mem : x₀ ∈ Zreg := by dsimp only [Zreg]; rw [hZ_eq]; exact Set.mem_singleton x₀
  have _ : Unique Zreg :=
    { default := ⟨x₀, hx₀_mem⟩
      uniq := fun y ↦ Subtype.ext (by
        have hy : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := y.prop
        rw [hZ_eq] at hy; exact hy) }
  apply Rat.cast_injective (α := ℂ)
  rw [smoothProjective_canonicalTraceTop_cast (d := d) (toSpecC := toSpecC), Rat.cast_one]
  -- Test `irreducibleCycleClass_pairing_eq_integral` with the constant 0-form `1`:
  classical
  let one0 : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ)
  let f1_0 : CInfDifferentialForm d M 0 := (globalUnitZeroForm d M).toCInf 0
  let f1 : CInfDifferentialForm d M (2 * d - 2 * d) :=
    CInfDifferentialForm.castDeg (by omega : 0 = 2 * d - 2 * d) f1_0
  have hf1_0_d : cinfExtDeriv d M 0 f1_0 = 0 := by
    rw [← toCInf_globalExtDeriv, globalExtDeriv_unitZeroForm]
    apply CInfDifferentialForm.ext; intro e he w; rfl
  have hf1_d : cinfExtDeriv d M (2 * d - 2 * d) f1 = 0 := by
    dsimp only [f1]; rw [cinfExtDeriv_castDeg, hf1_0_d, map_zero]
  -- Show `deRhamPoincarePairing [cl_d([η])] [f1] = canonicalTraceTopC (1 ⊗ cl_d([η]))`:
  have hLHS : deRhamPoincarePairing d M (le_rfl : 2 * d ≤ 2 * d)
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)).symm
          (complexificationMap _ (irreducibleCycleClass (d := d) (p := d)
            (toSpecC := toSpecC) η hη)))
        (cinfDeRhamClass f1 hf1_d) =
      smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC)
        (complexificationMap _ (irreducibleCycleClass (d := d) (p := d)
          (toSpecC := toSpecC) η hη)) := by
    let x_dR := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)).symm
      (complexificationMap _ (irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη))
    obtain ⟨⟨η_top, hη_top⟩, hη_mk⟩ := Submodule.Quotient.mk_surjective _ x_dR
    have hη0 : cinfExtDeriv d M (2 * d) η_top = 0 := hη_top
    change deRhamPoincarePairing d M le_rfl x_dR (cinfDeRhamClass f1 hf1_d) =
      cinfDeRhamTraceTop d M x_dR
    rw [← hη_mk]
    change deRhamPoincarePairing d M le_rfl (cinfDeRhamClass η_top hη0)
        (cinfDeRhamClass f1 hf1_d) =
      cinfDeRhamTraceTop d M (cinfDeRhamClass η_top hη0)
    dsimp only [M]
    rw [deRhamPoincarePairing_cinfDeRhamClass le_rfl η_top hη0 f1 hf1_d,
      cinfDeRhamTraceTop_cinfDeRhamClass]
    congr 1
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · ext v
      rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, altDomCast_apply]
      have hf1_w : f1.inChart e he w =
          altDomCast (by omega : 0 = 2 * d - 2 * d) one0 := by
        dsimp only [f1, f1_0]
        rw [CInfDifferentialForm.inChart_castDeg]
        congr 1
        change (if w ∈ e.target then one0 else 0) = one0
        simp [hw]
      rw [hf1_w]
      have haux : ∀ {r : ℕ} (hr : 0 = r) (A : (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ)
          (u : Fin (2 * d) → (Fin d → ℂ)),
          altWedge A (altDomCast hr one0)
            (u ∘ finCongr (by omega : 2 * d + r = 2 * d)) = A u := by
        rintro _ rfl A u
        change (altWedge A one0) u = A u
        exact altWedge_constOfIsEmpty_one_right A u
      exact haux (by omega : 0 = 2 * d - 2 * d) (η_top.inChart e he w) v
    · rw [(CInfDifferentialForm.castDeg _ _).zero_outside e he w hw,
        η_top.zero_outside e he w hw]
  rw [← hLHS, irreducibleCycleClass_pairing_eq_integral (d := d) (p := d) (toSpecC := toSpecC) η hη
    f1 hf1_d]
  -- Evaluate the 0-dimensional integral on the singleton `Zreg = {x₀}` = `1`:
  let γ : RealCInfForm (Fin (d - d) → ℂ) Zreg (2 * (d - d)) :=
    subvarietySmoothPullbackForm η hη (2 * (d - d))
      (realCInfCastDeg (by omega : 2 * d - 2 * d = 2 * (d - d))
        (cinfFormEquivReal d M (2 * d - 2 * d) f1))
  let γ_c : CompactCInfForm (Fin (d - d) → ℂ) Zreg (2 * (d - d)) :=
    ⟨γ, Set.univ, isCompact_univ, fun _ h ↦ (h trivial).elim⟩
  change subvarietySmoothIntegral η hη γ_c.val = 1
  rw [subvarietySmoothIntegral_eq_compactManifoldIntegral η hη γ_c]
  let e0 := chartAt (Fin (d - d) → ℂ) (default : Zreg)
  have he0 : e0 ∈ atlas (Fin (d - d) → ℂ) Zreg := chart_mem_atlas _ _
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset he0 γ_c isCompact_univ
    (fun y _ ↦ by rw [Subsingleton.elim y default]; exact mem_chart_source _ _)
    (fun _ _ _ _ h ↦ (h trivial).elim)]
  dsimp only [chartIntegral]
  have htgt : e0.target = Set.univ := by
    ext w; simp only [Set.mem_univ, iff_true]
    have h0 := e0.map_source (mem_chart_source (Fin (d - d) → ℂ) (default : Zreg))
    have heq_w : e0 default = w := by
      ext j; exact (Nat.sub_self d ▸ j).elim0
    rwa [heq_w] at h0
  rw [htgt]
  have hfun : (fun w : Fin (d - d) → ℂ ↦
      ((cinfFormEquivReal (d - d) Zreg (2 * (d - d))).symm γ_c.val).inChart e0 he0 w
        (stdRealBasis (d - d))) = fun _ ↦ (1 : ℂ) := funext fun w ↦ by
    change γ.inChart e0 he0 w (stdRealBasis (d - d)) = 1
    let ιG := subvarietySmoothGlobalInclusion (d := d) (p := d) (toSpecC := toSpecC) η hη
    let eX := chartAt (Fin d → ℂ) (e0.symm w).val
    have heX : eX ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    have hyX : ιG.toFun (e0.symm w) ∈ eX.source := mem_chart_source _ _
    have hw : w ∈ e0.target := by rw [htgt]; trivial
    dsimp only [γ, subvarietySmoothPullbackForm]
    rw [realCInfPullbackForm_inChart_of_mem ιG _ he0 heX hw hyX, realCInfCastDeg_inChart]
    have hmt : eX (e0.symm w).val ∈ eX.target := eX.map_source hyX
    change (altDomCast (by omega : 2 * d - 2 * d = 2 * (d - d))
      (altDomCast (by omega : 0 = 2 * d - 2 * d)
        (if eX (e0.symm w).val ∈ eX.target then one0 else 0))) _ = 1
    simp only [hmt, ↓reduceIte, altDomCast_apply]
    simp [one0]
  rw [hfun, MeasureTheory.setIntegral_const]
  have huniv : (Set.univ : Set (Fin (d - d) → ℂ)) =
      Set.univ.pi (fun _ : Fin (d - d) ↦ (Set.univ : Set ℂ)) := by ext x; simp
  have hvol : volume (Set.univ : Set (Fin (d - d) → ℂ)) = 1 := by
    rw [huniv]
    change (Measure.pi fun _ : Fin (d - d) ↦ (volume : Measure ℂ))
      (Set.univ.pi fun _ : Fin (d - d) ↦ (Set.univ : Set ℂ)) = 1
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun j _ ↦ (Nat.sub_self d ▸ j).elim0
  rw [Measure.real, hvol, ENNReal.toReal_one, one_smul]

/-- **EXACT TOP-DEGREE CALIBRATION FOR ALL 0-CYCLES (`traceTop (cl_d(z)) = deg(z)`)**:
For EVERY smooth complex projective variety `X / Spec ℂ` of dimension `d` and EVERY rational
0-cycle `z ∈ Z^d(X)_ℚ`, `smoothProjective_canonicalTraceTop (cl_d(z))` equals Mathlib's
`AlgebraicCycle.degree toSpecC z.val`! -/
theorem smoothProjective_canonicalTraceTop_cycleClassMap
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    haveI : CompactSpace X := compactSpace_of_isProperToSpecC toSpecC
    ∀ z : RationalCodimCycle X d,
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
          (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) d z) =
        AlgebraicCycle.degree toSpecC z.val := by
  classical
  have _ : CompactSpace X := compactSpace_of_isProperToSpecC toSpecC
  intro z
  let S : Finset X := (algebraicCycle_support_finite_of_compact z.val).toFinset
  have hfin_eval : ∀ (T : Finset X) (f : X → AlgebraicCycle X ℚ) (x : X),
      (∑ η ∈ T, f η) x = ∑ η ∈ T, f η x := fun T f x ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a) x + (∑ η ∈ t, f η) x = _
      rw [ih]
  have hz_eq_sum : z.val = ∑ η ∈ S, Function.locallyFinsuppWithin.single η (z.val η) := by
    ext x
    rw [hfin_eval]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · simp [Function.locallyFinsuppWithin.single_apply]
      · intro y _ hyx; simp [Function.locallyFinsuppWithin.single_apply, hyx.symm]
      · intro hnot; exact (hnot hx).elim
    · have hx0 : z.val x = 0 := by
        by_contra hne
        exact hx ((algebraicCycle_support_finite_of_compact z.val).mem_toFinset.mpr hne)
      rw [hx0]
      refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [Function.locallyFinsuppWithin.single_apply, hyx.symm]
  have hdeg : AlgebraicCycle.degree toSpecC z.val = ∑ η ∈ S, z.val η := by
    conv_lhs => rw [hz_eq_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun η hηS ↦ ?_
    have hη_codim : Order.coheight η = (d : ℕ∞) :=
      WithTop.coe_inj.mp
        (z.prop ((algebraicCycle_support_finite_of_compact z.val).mem_toFinset.mp hηS))
    obtain ⟨x₀, ⟨hx₀, _⟩, _⟩ := existsUnique_complexPoint_of_coheight_eq_dim
      (d := d) (toSpecC := toSpecC) η hη_codim
    rw [AlgebraicCycle.degree_single, ← hx₀, x₀.residueDegree_toSchemePoint, one_smul]
  rw [hdeg]
  change smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
      (finsum fun η : X ↦
        if hη : Order.coheight η = (d : ℕ∞) then
          (z.val η) • irreducibleCycleClass (d := d) (p := d) (toSpecC := toSpecC) η hη
        else 0) = _
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun η hηs ↦ by
    dsimp only [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h0
    rw [Function.mem_support] at hηs
    apply hηs
    by_cases hη : Order.coheight η = (d : ℕ∞)
    · simp [hη, h0]
    · simp [hη])]
  rw [map_sum]
  refine Finset.sum_congr rfl fun η hηS ↦ ?_
  have hη_codim : Order.coheight η = (d : ℕ∞) :=
    WithTop.coe_inj.mp
      (z.prop ((algebraicCycle_support_finite_of_compact z.val).mem_toFinset.mp hηS))
  simp only [hη_codim, ↓reduceDIte, map_smul, smul_eq_mul,
    smoothProjective_canonicalTraceTop_irreducibleCycleClass_top (d := d) (toSpecC := toSpecC) η
      hη_codim, mul_one]

/-- **CODIMENSION-0 FUNDAMENTAL CLASS IDENTITY (`cl_0([X]) = 1`)**:
On every smooth complex projective variety `X / Spec ℂ` whose complex analytic space `X(ℂ)` is
connected, the canonical cycle class of any codimension-0 irreducible component `closure {η}`
(`Order.coheight η = 0`) equals `rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC))`! -/
theorem irreducibleCycleClass_zero_eq_cupUnit_of_connected
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    [ConnectedSpace (ComplexPoints toSpecC)] (η : X) (hη : Order.coheight η = (0 : ℕ∞)) :
    irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη =
      rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC)) := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Z_pts := subvarietyComplexPoints toSpecC η
  let x_X : CInfDeRhamCohomology d M 0 :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
      (complexificationMap _ (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη))
  obtain ⟨⟨f, hf_cl⟩, hf_mk⟩ := Submodule.Quotient.mk_surjective _ x_X
  -- Step 1: A closed `0`-form `f` on connected `M` is constant `f = c • 1`!
  let val : M → ℂ := fun x ↦
    f.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x) (chartAt (Fin d → ℂ) x x) Fin.elim0
  have hval_chart : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      {w : Fin d → ℂ}, w ∈ e.target → f.inChart e he w Fin.elim0 = val (e.symm w) := by
    intro e he w hw
    let x := e.symm w
    let e0 := chartAt (Fin d → ℂ) x
    have he0 : e0 ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
    have hw_src : w ∈ (e.symm.trans e0).source :=
      ⟨hw, show e.symm w ∈ e0.source from mem_chart_source _ x⟩
    have hcomp := congrArg (fun F ↦ F Fin.elim0) (f.pullback_compat e he e0 he0 w hw_src)
    rw [← hcomp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change f.inChart e0 he0 (e0 x) _ = f.inChart e0 he0 (e0 x) Fin.elim0
    congr 1; funext i; exact i.elim0
  have hval_loc : IsLocallyConstant val := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let e := chartAt (Fin d → ℂ) x
    have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
    have hx_tgt : e x ∈ e.target := e.map_source (mem_chart_source _ x)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) hx_tgt
    have hconst_ball : ∀ w ∈ Metric.ball (e x) r,
        f.inChart e he w Fin.elim0 = f.inChart e he (e x) Fin.elim0 := fun w hw ↦ by
      let g : (Fin d → ℂ) → ℂ := fun t ↦ f.inChart e he t Fin.elim0
      have hg_diff : ∀ t ∈ Metric.ball (e x) r,
          DifferentiableWithinAt ℝ g (Metric.ball (e x) r) t := fun t ht ↦
        ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (Fin.elim0 : Fin 0 → Fin d → ℂ)
          |>.contDiff.comp_contDiffOn (f.contDiffOn e he)).contDiffAt
          (e.open_target.mem_nhds (hr_sub ht))).differentiableAt (by simp) |>.differentiableWithinAt
      have hg_fderiv0 : ∀ t ∈ Metric.ball (e x) r,
          fderivWithin ℝ g (Metric.ball (e x) r) t = 0 := fun t ht ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball ht]
          ext u
          have hdf0 : (cinfExtDeriv d M 0 f).inChart e he t = 0 := by
            rw [hf_cl]; rfl
          rw [cinfExtDeriv_inChart_of_mem f e he (hr_sub ht)] at hdf0
          have h1 := congrArg (fun F ↦ F ![u]) hdf0
          dsimp only [extDeriv] at h1
          rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h1
          have hev_g : g = (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
              (Fin.elim0 : Fin 0 → Fin d → ℂ)) ∘ f.inChart e he := rfl
          have hfd_f : DifferentiableAt ℝ (f.inChart e he) t :=
            ((f.contDiffOn e he).contDiffAt (e.open_target.mem_nhds (hr_sub ht))).differentiableAt
              (by simp)
          have hfd_g : fderiv ℝ g t u = fderiv ℝ (f.inChart e he) t u Fin.elim0 := by
            rw [hev_g, fderiv_comp t (ContinuousLinearMap.differentiableAt _) hfd_f]
            simp
          rw [hfd_g]
          have h0 : (![] : Fin 0 → Fin d → ℂ) = Fin.elim0 := funext fun i ↦ i.elim0
          have h1' : fderiv ℝ (f.inChart e he) t u ![] = 0 := by simpa using h1
          rwa [h0] at h1'
      exact (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero hg_diff hg_fderiv0
        hw (Metric.mem_ball_self hr_pos)
    have hnbhd : e.source ∩ e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
      (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨mem_chart_source _ x, Metric.mem_ball_self hr_pos⟩
    filter_upwards [hnbhd] with y hy
    have h1 := hval_chart e he (e.map_source hy.1)
    rw [e.left_inv hy.1] at h1
    rw [← h1, hconst_ball (e y) hy.2]
  obtain ⟨x₀, hx₀⟩ := subvarietySmoothComplexPoints_nonempty (d := d) (p := 0)
    (toSpecC := toSpecC) η hη
  let c : ℂ := val x₀
  have hval_eq : ∀ x : M, val x = c := fun x ↦ hval_loc.apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
  have hf_const : f = c • (globalUnitZeroForm d M).toCInf 0 := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · ext v
      have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      subst hv
      rw [hval_chart e he hw, hval_eq (e.symm w)]
      change c = c * (if w ∈ e.target then
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0) Fin.elim0
      simp [hw]
    · rw [f.zero_outside e he w hw, (c • (globalUnitZeroForm d M).toCInf 0).zero_outside e he w hw]
  -- Step 2: Evaluate on a single chart-convex neighborhood `W` of `x₀ ∈ Z_reg(ℂ)` to prove `c = 1`!
  have hZ_open : IsOpen (Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
    obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := 0) η hη y.val hy_sm
    refine ⟨Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source, fun y' hy' ↦ ?_,
      Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal, Φ.mem_source⟩
    exact (Φ.mem_subvariety_iff y'.val hy').mpr (Subsingleton.elim _ _)
  let U_Z : Opens U₀ := ⟨Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts, hZ_open⟩
  let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
      continuous_subtypeVal⟩
  let indZ : U₀ → ℂ := fun y ↦ if y.val ∈ Z_pts then 1 else 0
  let const0 (a : ℂ) : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) a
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
  obtain ⟨r, B, hx₀W, hWU₀, hcc⟩ :=
    exists_finiteChartConvexUnion_of_isCompact_subset (d := d) (toSpecC := toSpecC)
      U₀ (isCompact_singleton (x := x₀)) (Set.singleton_subset_iff.mpr hx₀.2)
  let W : Opens M := Finset.univ.sup B
  have hgoodW : IsGoodCover (Fin d → ℂ) r (fun i : Fin r ↦
      (⟨Subtype.val ⁻¹' (B i : Set M), (B i).isOpen.preimage continuous_subtypeVal⟩ : Opens W)) :=
    isGoodCover_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
  have _ : SigmaCompactSpace W :=
    sigmaCompactSpace_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
  have hbijW := realCInfDeRhamToSmoothSingular_bijective_of_goodCover hgoodW 0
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
    have hEmpty : IsEmpty (U_Z ⊓ A₀ : Opens U₀) := ⟨fun q ↦ q.prop.2 q.prop.1⟩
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
            (subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη) = one_Z := by
      have hss : Subsingleton
          (((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀)) 0) :=
        ((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).relativeCohomology_subsingleton_isEmpty
          ℚ _ 0
      dsimp only [subvarietySmoothThomClass]
      exact ((contSimplexFamily U₀).relativeOpenMV_gluing ℚ hcov0 A₀ 0 (fun _ hm ↦ nomatch hm)
        one_Z 0 (Subsingleton.elim _ _)).choose_spec.1.1
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη)
    rw [← hz]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; funext σ
    let y : U₀ := (TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val)
      (simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩)
    have hagree : ∀ (t : Fin 0 → ℝ) (ht : t ∈ stdEuclideanSimplex 0),
        y = (TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val)
          (simplexEmbedToStd 0 ⟨t, ht⟩) := fun t ht ↦ by
      dsimp only [y]; congr 1; exact Subsingleton.elim _ _
    change realCInfSimplexIntegral (Fin d → ℂ) U₀ 0 σ χ_Z = ((z.val.val ⟨σ.val, trivial⟩ : ℚ) : ℂ)
    rw [realCInfSimplexIntegral_eq_of_ext σ isOpen_univ (Set.subset_univ _) continuousOn_const
      hagree (fun _ _ ↦ contDiffOn_const)]
    dsimp only [euclideanSimplexIntegral]
    rw [realPullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
      (fun _ _ ↦ contDiffOn_const) χ_Z (chart_mem_atlas _ y) (Set.mem_univ 0)
      (mem_chart_source _ y)]
    have hmem_t := (chartAt (Fin d → ℂ) y).map_source (mem_chart_source _ y)
    have hsym_y := (chartAt (Fin d → ℂ) y).left_inv (mem_chart_source _ y)
    change (if chartAt (Fin d → ℂ) y y ∈ (chartAt (Fin d → ℂ) y).target then
      const0 (indZ ((chartAt (Fin d → ℂ) y).symm (chartAt (Fin d → ℂ) y y))) else 0) _ = _
    simp only [hmem_t, ↓reduceIte, hsym_y, const0, ContinuousAlternatingMap.constOfIsEmpty_apply]
    by_cases hy : y.val ∈ Z_pts
    · have hσ_UZ : (contSimplexFamily U₀).simplexRange ⟨σ.val, trivial⟩ ⊆ (U_Z : Set U₀) := by
        rintro _ ⟨t, rfl⟩
        have ht : t = simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩ := Subsingleton.elim _ _
        rw [ht]; exact hy
      let σU : ((contSimplexFamily U₀).restrictOpens U_Z).Simplex 0 :=
        ⟨TopCat.toSSetObjEquiv (TopCat.of U_Z) (op ⦋0⦌) |>.symm
          ⟨fun t ↦ ⟨(TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val) t, hσ_UZ ⟨t, rfl⟩⟩,
           Continuous.subtype_mk
             (TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val).continuous _⟩, trivial⟩
      rw [← hz] at hspec
      have h0 := (Submodule.Quotient.eq _).mp hspec
      have h0' : (((contSimplexFamily U₀).openPullbackRelativeHom ℚ U_Z (A₀ : Set U₀)).f 0 z.val) -
          ⟨fun _ ↦ 1, fun τ hτ ↦ by
            let v := (TopCat.toSSetObjEquiv (TopCat.of U_Z) (op ⦋0⦌) τ.val)
              (simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩)
            exact (hEmpty.false ⟨v.val, v.prop, hτ ⟨_, rfl⟩⟩).elim⟩ = 0 := by
        have hbot : (((contSimplexFamily U₀).restrictOpens U_Z).relativeCochainComplex ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀))).B 0 = ⊥ := rfl
        rw [hbot, Submodule.mem_bot] at h0
        exact congrArg Subtype.val h0
      have hz1 : z.val.val ⟨σ.val, trivial⟩ = 1 := by
        have hv := congrArg (fun c ↦ c.val σU) (sub_eq_zero.mp h0')
        have hinc : (SimplexFamilyMap.ofContinuous (Subtype.val : U_Z → U₀)
            continuous_subtypeVal).mapSimplex σU = ⟨σ.val, trivial⟩ := by
          apply Subtype.ext; apply (TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌)).injective
          ext t; rfl
        change z.val.val ((SimplexFamilyMap.ofContinuous (Subtype.val : U_Z → U₀)
          continuous_subtypeVal).mapSimplex σU) = 1 at hv
        rwa [hinc] at hv
      rw [hz1, Rat.cast_one]; simp [indZ, hy]
    · have hσ_A₀ : (contSimplexFamily U₀).simplexRange ⟨σ.val, trivial⟩ ⊆ (A₀ : Set U₀) := by
        rintro _ ⟨t, rfl⟩
        have ht : t = simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩ := Subsingleton.elim _ _
        rw [ht]; exact hy
      have hz0 : z.val.val ⟨σ.val, trivial⟩ = 0 := z.val.prop ⟨σ.val, trivial⟩ hσ_A₀
      rw [hz0, Rat.cast_zero]; simp [indZ, hy]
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
  -- In degree 0, `RealCInfExactForms _ W 0 = ⊥`, so the pulled-back 0-forms agree at `x₀ ∈ W`!
  rw [← hf_mk] at hxW_eq
  have hforms_eq :
      realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W) 0
          (cinfFormEquivReal d M 0 f) =
        realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWU₀) 0 χ_Z := by
    have h0 := (Submodule.Quotient.eq _).mp hxW_eq
    rw [RealCInfExactForms, Submodule.mem_bot, sub_eq_zero] at h0
    exact congrArg Subtype.val h0
  let w₀ : W := ⟨x₀, hx₀W (Set.mem_singleton x₀)⟩
  let eW := chartAt (Fin d → ℂ) w₀
  have heW : eW ∈ atlas (Fin d → ℂ) W := chart_mem_atlas _ w₀
  have hpt_eq := congrArg (fun F ↦ F.inChart eW heW (eW w₀) Fin.elim0) hforms_eq
  have hLHS_c : (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W) 0
      (cinfFormEquivReal d M 0 f)).inChart eW heW (eW w₀) Fin.elim0 = c := by
    let eM := chartAt (Fin d → ℂ) x₀
    have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x₀
    rw [realCInfPullbackForm_inChart_of_mem _ _ heW heM (eW.map_source (mem_chart_source _ w₀))
      (by rw [eW.left_inv (mem_chart_source _ w₀)]; exact mem_chart_source _ x₀)]
    rw [eW.left_inv (mem_chart_source _ w₀), hf_const, map_smul,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hmemM := eM.map_source (mem_chart_source _ x₀)
    change c * (if eM x₀ ∈ eM.target then
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0) _ = c
    simp [hmemM]
  have hRHS_1 : (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWU₀) 0
      χ_Z).inChart eW heW (eW w₀) Fin.elim0 = 1 := by
    let u₀ : U₀ := ⟨x₀, hx₀.2⟩
    let eU := chartAt (Fin d → ℂ) u₀
    have heU : eU ∈ atlas (Fin d → ℂ) U₀ := chart_mem_atlas _ u₀
    rw [realCInfPullbackForm_inChart_of_mem _ _ heW heU (eW.map_source (mem_chart_source _ w₀))
      (by rw [eW.left_inv (mem_chart_source _ w₀)]; exact mem_chart_source _ u₀)]
    rw [eW.left_inv (mem_chart_source _ w₀), ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hmemU := eU.map_source (mem_chart_source _ u₀)
    have hsymU := eU.left_inv (mem_chart_source _ u₀)
    change (if eU u₀ ∈ eU.target then const0 (indZ (eU.symm (eU u₀))) else 0) _ = 1
    simp only [hmemU, ↓reduceIte, hsymU, indZ, const0,
      ContinuousAlternatingMap.constOfIsEmpty_apply]
    have hx₀Z : x₀ ∈ Z_pts := hx₀.1
    change (if x₀ ∈ Z_pts then (1 : ℂ) else 0) = 1
    simp [hx₀Z]
  have hc1 : c = 1 := hLHS_c.symm.trans (hpt_eq.trans hRHS_1)
  -- Step 3: Conclude `1 ⊗ cl_0([Z]) = 1 ⊗ rationalSingularCupUnit`, hence `cl_0([Z]) = 1`!
  have hunit_cl : cinfExtDeriv d M 0 ((globalUnitZeroForm d M).toCInf 0) = 0 := by
    rw [← toCInf_globalExtDeriv, globalExtDeriv_unitZeroForm, map_zero]
  have hunit_iso : (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
      (complexificationMap _ (rationalSingularCupUnit (TopCat.of M))) =
      cinfDeRhamClass ((globalUnitZeroForm d M).toCInf 0) hunit_cl := by
    apply (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).injective
    rw [LinearEquiv.apply_symm_apply]
    apply (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 0).1
    let u0 := cinfDeRhamClass ((globalUnitZeroForm d M).toCInf 0) hunit_cl
    have hL : singularToSmoothSingular d M 0
        (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0 u0) =
        cinfDeRhamToSmoothSingular d M 0 u0 := by
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc := (exists_goodCover_smoothProjective
        (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular d M 0)
        (singularToSmoothSingular_bijective_of_goodCover 0 hgc)).apply_symm_apply _
    change _ = singularToSmoothSingular d M 0
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0 u0)
    rw [hL]
    have hcomp := LinearMap.congr_fun (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham d M 0)
      (deRhamClass (globalUnitZeroForm d M) (globalExtDeriv_unitZeroForm d M))
    simp only [LinearMap.comp_apply] at hcomp
    have hu0 : u0 = deRhamToCInfDeRham d M 0
        (deRhamClass (globalUnitZeroForm d M) (globalExtDeriv_unitZeroForm d M)) := rfl
    rw [hu0, hcomp]
    change singularToSmoothSingular d M 0 (1 ⊗ₜ[ℚ] rationalSingularCupUnit (TopCat.of M)) = _
    rw [rationalSingularCupUnit, singularToSmoothSingular_mk, one_smul]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; funext σ
    change ((singularCochainOne (TopCat.of M) σ.val : ℚ) : ℂ) =
      simplexIntegral d M 0 σ (globalUnitZeroForm d M)
    obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := σ.prop
    rw [simplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd]
    dsimp only [euclideanSimplexIntegral, singularCochainOne]
    have h0Δ : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
    rw [pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd _ (chart_mem_atlas _ _) (hsub h0Δ)
      (mem_chart_source _ _), Rat.cast_one]
    have hmem := (chartAt (Fin d → ℂ) (g 0)).map_source (mem_chart_source _ _)
    change 1 = ((if chartAt (Fin d → ℂ) (g 0) (g 0) ∈ (chartAt (Fin d → ℂ) (g 0)).target then
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0)
        |>.compContinuousLinearMap _) Fin.elim0
    simp only [hmem, ↓reduceIte]; simp
  have hx_eq : x_X =
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
        (complexificationMap _ (rationalSingularCupUnit (TopCat.of M))) := by
    rw [hunit_iso, ← hf_mk]
    change Submodule.Quotient.mk (⟨f, hf_cl⟩ : CInfClosedForms d M 0) =
      Submodule.Quotient.mk
        (⟨(globalUnitZeroForm d M).toCInf 0, hunit_cl⟩ : CInfClosedForms d M 0)
    congr 1; apply Subtype.ext
    change f = (globalUnitZeroForm d M).toCInf 0
    rw [hf_const, hc1, one_smul]
  have hcx : complexificationMap _
      (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη) =
      complexificationMap _ (rationalSingularCupUnit (TopCat.of M)) :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm.injective hx_eq
  exact ccm_complexificationMap_injective hcx

end TopCalibrationAndZeroCodimension

end HodgeConjecture.Cohomology

-- === BÖLÜM 5: SmoothProjectiveHodgePackage Kanonik Döngü Sınıfı Sarmalayıcıları ===

namespace HodgeConjecture.Cycles.SmoothProjectiveHodgePackage

open HodgeConjecture.Cohomology

/-- Canonical zero-free-field rational cycle class map `X.canonicalCycleClassMap p` on EVERY
`SmoothProjectiveHodgePackage`! -/
def canonicalCycleClassMap (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalCodimCycle X.scheme p →ₗ[ℚ]
      RationalSingularCohomology X.analyticSpace (2 * p) :=
  smoothProjective_canonicalCycleClassMap (d := X.dim) (toSpecC := X.toSpecC) p

/-- Every canonical algebraic cycle class lies in the canonical Hodge classes `Hdg^p(X)`! -/
theorem canonicalCycleClassMap_mem_canonicalHodgeClasses (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (z : RationalCodimCycle X.scheme p) :
    X.canonicalCycleClassMap p z ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := X.dim) (toSpecC := X.toSpecC)
        p).hodgeClasses :=
  smoothProjective_canonicalCycleClassMap_mem_hodgeClasses (d := X.dim) (toSpecC := X.toSpecC) p z

/-- Exact top-degree calibration: `canonicalTraceTop (canonicalCycleClassMap dim z) = deg(z)`! -/
theorem canonicalTraceTop_canonicalCycleClassMap (X : SmoothProjectiveHodgePackage.{u})
    (z : RationalCodimCycle X.scheme X.dim) :
    X.canonicalTraceTop (X.canonicalCycleClassMap X.dim z) =
      AlgebraicCycle.degree X.toSpecC z.val :=
  smoothProjective_canonicalTraceTop_cycleClassMap (d := X.dim) (toSpecC := X.toSpecC) z

/-- Universal non-vanishing of every irreducible cycle class on `X`! -/
theorem canonicalIrreducibleCycleClass_ne_zero (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (η : X.scheme) (hη : Order.coheight η = (p : ℕ∞)) :
    irreducibleCycleClass (d := X.dim) (p := p) (toSpecC := X.toSpecC) η hη ≠ 0 :=
  irreducibleCycleClass_ne_zero (d := X.dim) (toSpecC := X.toSpecC) η hη

end HodgeConjecture.Cycles.SmoothProjectiveHodgePackage
