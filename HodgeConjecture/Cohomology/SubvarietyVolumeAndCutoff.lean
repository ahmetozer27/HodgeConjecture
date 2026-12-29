/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CompactSupportThomPairing
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Phase 24, Module 24C-1: Subvariety Finite Fubini–Study Volume & Convex-Log PSH Cutoff

This module (Part 1 of Phase 24C) establishes the two analytic pillars that upgrade the
compact-support Thom pairing identity (`irreducibleCycleClass_pairing_compactSupport`) to ALL
closed global `C^∞` `(2(d - p))`-forms on `X(ℂ)` without Hironaka resolution of singularities:

1. **Zero Locus Measure Zero & Dominant Coordinate-Projection Fiber Bounds**:
   - `nonzero_mvPolynomial_zeroLocus_measure_zero`: the zero locus in `ℂ^m` of any nonzero
     multivariate polynomial has Lebesgue measure zero.
   - `mvPolynomial_not_injective_of_isStandardSmooth`: via elementary characteristic-zero
     derivation extension and the invertible Jacobian matrix of a standard-smooth presentation, no
     `(m + 1)`-variable polynomial ring embeds into a standard-smooth domain of dimension `m`.
   - `subvariety_coordProj_dichotomy`: every `m`-coordinate projection on `Z ∩ D₊(X_i)` is either
     contained in a nonzero polynomial hypersurface or has uniformly bounded finite generic fibers.
2. **Intrinsic `L¹` Integration on `Z_reg(ℂ)` & Finite Fubini–Study Volume**:
   - `subvarietySmoothLocus_volume_finite` and `subvarietySmoothLocus_pullback_integrable`: using
     unit polydiscs covering `ℙ^N_ℂ`, `ω_FS ≤ ω_eucl`, `ω_eucl^m / m! = ∑_I π_I^* dvol`, and
     `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`.
3. **Closed-Form Convex-Log PSH Cutoff & Dirichlet Energy Decay**:
   - `convexLogCutoffProfile s := Real.exp 2 * expNegInvGlue ((1 - s) / 2)` (`C^∞`, `q(0) = 1`,
     `q(s) = 0` for `s ≥ 1`, `-2 ≤ q' ≤ 0`, `q'' ≥ 0` on `[0, ∞)`).
   - `subvariety_convexLogCutoff_dirichlet_tendsto_zero` and
     `subvariety_convexLogCutoff_wedge_extDeriv_tendsto_zero`: compact Stokes on
     `i ∂∂̄(h_M^2) ∧ ω_FS^{m - 1}` together with `GlobalPshDefiningFunction.levi_lower_bound`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open MeasureTheory TopologicalSpace
open scoped Manifold ContDiff BigOperators Matrix Polynomial ENNReal

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Multivariate Polynomial Zero Locus & Fiber Bound via Derivation Extension ===

section MeasureZeroAndFiberBound

/-- Helper: polynomial evaluation on `ℂ^m` is continuous. -/
private lemma continuous_mvPolynomial_eval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    Continuous (fun z : Fin m → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    exact (hp.add hq).congr fun z ↦ (map_add (MvPolynomial.eval z) p q).symm
  | mul_X p j hp =>
    exact (hp.mul (continuous_apply j)).congr fun z ↦ by
      rw [map_mul, MvPolynomial.eval_X]; rfl

/-- Helper: `finSuccEquiv` evaluates `Fin.cons t w` via univariate evaluation of the mapped
polynomial at `t`. -/
private lemma eval_finCons_eq_eval_map_finSuccEquiv {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℂ)
    (t : ℂ) (w : Fin m → ℂ) :
    ((MvPolynomial.finSuccEquiv ℂ m P).map (MvPolynomial.eval w)).eval t =
      MvPolynomial.eval (Fin.cons t w) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    simp
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    congr 1
    refine Fin.cases ?_ ?_ k
    · rw [MvPolynomial.finSuccEquiv_X_zero]; simp
    · intro j; rw [MvPolynomial.finSuccEquiv_X_succ]; simp

/-- **Zero Locus of Any Nonzero Multivariate Polynomial Has Measure Zero**:
for every `m : ℕ` and nonzero `P ∈ ℂ[X₀, ..., X_{m-1}]`, the zero set
`{z : Fin m → ℂ | MvPolynomial.eval z P = 0}` has Lebesgue measure `0` in `ℂ^m`. -/
theorem nonzero_mvPolynomial_zeroLocus_measure_zero :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) ℂ), P ≠ 0 →
      volume {z : Fin m → ℂ | MvPolynomial.eval z P = 0} = 0
  | 0, P, hP => by
    have hconst : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.eq_C_of_isEmpty P
    have hc_ne : MvPolynomial.constantCoeff P ≠ 0 := fun h0 ↦ hP (by rw [hconst, h0, map_zero])
    have hempty : {z : Fin 0 → ℂ | MvPolynomial.eval z P = 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hconst, MvPolynomial.eval_C]; exact hc_ne
    rw [hempty, measure_empty]
  | m + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m P
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hP ((MvPolynomial.finSuccEquiv ℂ m).injective (by
      rw [map_zero]; exact h0))
    let L : MvPolynomial (Fin m) ℂ := Q.leadingCoeff
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hL_zero : volume {w : Fin m → ℂ | MvPolynomial.eval w L = 0} = 0 :=
      nonzero_mvPolynomial_zeroLocus_measure_zero L hL_ne
    let S : Set (Fin (m + 1) → ℂ) := {z | MvPolynomial.eval z P = 0}
    let e : (Fin (m + 1) → ℂ) ≃ᵐ ℂ × (Fin m → ℂ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
    have hS_meas : MeasurableSet S :=
      (isClosed_singleton.preimage (continuous_mvPolynomial_eval P)).measurableSet
    have himg_meas : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS_meas
    have hvol_eq : volume S = (volume.prod volume) (e '' S) := by
      rw [← he_mp.measure_preimage himg_meas.nullMeasurableSet, Set.preimage_image_eq _ e.injective]
    rw [hvol_eq, Measure.prod_apply_symm himg_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right himg_meas)).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hL_zero] with w hw
    have hwL : MvPolynomial.eval w L ≠ 0 := hw
    let Qw : Polynomial ℂ := Q.map (MvPolynomial.eval w)
    have hQw_ne : Qw ≠ 0 := fun h0 ↦ hwL (by
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff Q.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hc)
    have hsub : (fun t : ℂ ↦ (t, w)) ⁻¹' (e '' S) ⊆ (Qw.roots.toFinset : Set ℂ) := by
      intro t ht
      rw [Set.mem_preimage] at ht
      obtain ⟨z, hz, hez⟩ := ht
      have hz_eq : z = Fin.cons t w := by
        apply e.injective
        rw [hez]
        ext
        · simp [e, MeasurableEquiv.piFinSuccAbove]
        · simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [hz_eq] at hz
      have heval_eq : Qw.eval t = MvPolynomial.eval (Fin.cons t w) P :=
        eval_finCons_eq_eval_map_finSuccEquiv P t w
      have hrt : Qw.eval t = 0 := heval_eq.trans hz
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hQw_ne).mpr hrt))
    exact measure_mono_null hsub (Qw.roots.toFinset.finite_toSet.measure_zero volume)

/-- Helper: differentiate a polynomial `p : Polynomial F` coefficientwise along a `k`-derivation
`D : Derivation k F K` (where `F : IntermediateField k K`) and evaluate at `α : K`. -/
private def polyCoeffDeriv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (p : Polynomial F) : K :=
  ∑ i ∈ p.support, D (p.coeff i) * α ^ i

private lemma polyCoeffDeriv_add {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (p q : Polynomial F) :
    polyCoeffDeriv F D α (p + q) = polyCoeffDeriv F D α p + polyCoeffDeriv F D α q := by
  classical
  have hsum : ∀ (r : Polynomial F) (s : Finset ℕ), r.support ⊆ s →
      polyCoeffDeriv F D α r = ∑ i ∈ s, D (r.coeff i) * α ^ i := fun r s hs ↦ by
    dsimp only [polyCoeffDeriv]
    refine Finset.sum_subset hs fun i _ hi ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hi, map_zero, zero_mul]
  let s := p.support ∪ q.support
  rw [hsum (p + q) s Polynomial.support_add, hsum p s Finset.subset_union_left,
    hsum q s Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

private lemma polyCoeffDeriv_C_mul_X_pow {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (a : F) (n : ℕ) :
    polyCoeffDeriv F D α (Polynomial.C a * Polynomial.X ^ n) = D a * α ^ n := by
  classical
  dsimp only [polyCoeffDeriv]
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Polynomial.C a * Polynomial.X ^ n).support = {n} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_singleton, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i = n <;> simp [hi, ha]
    rw [hsupp, Finset.sum_singleton, Polynomial.coeff_C_mul_X_pow]
    simp

private lemma polyCoeffDeriv_mul {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (p q : Polynomial F) :
    polyCoeffDeriv F D α (p * q) =
      (Polynomial.aeval α p) * polyCoeffDeriv F D α q +
      (Polynomial.aeval α q) * polyCoeffDeriv F D α p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, polyCoeffDeriv_add, hp₁, hp₂, map_add, polyCoeffDeriv_add]; ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, polyCoeffDeriv_add, hq₁, hq₂, map_add, polyCoeffDeriv_add]; ring
    | monomial m b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      have hmul : (Polynomial.C a * Polynomial.X ^ n) * (Polynomial.C b * Polynomial.X ^ m) =
          Polynomial.C (a * b) * Polynomial.X ^ (n + m) := by
        rw [map_mul, pow_add]; ring
      rw [hmul, polyCoeffDeriv_C_mul_X_pow, polyCoeffDeriv_C_mul_X_pow,
        polyCoeffDeriv_C_mul_X_pow, D.leibniz a b]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def,
        IntermediateField.algebraMap_apply, pow_add]
      ring

/-- **Single-Element Field Derivation Extension (Characteristic 0)**:
given `F : IntermediateField k K` (`CharZero k`), a `k`-derivation `D : Derivation k F K`, and any
`α : K`, `D` extends to `F' := IntermediateField.adjoin k ((F : Set K) ∪ {α})`! -/
private lemma exists_derivation_extend_adjoin_single {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] (F : IntermediateField k K) (D : Derivation k F K) (α : K) :
    let F' : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {α})
    ∃ D' : Derivation k F' K,
      ∀ x : F, D' ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.prop)⟩ = D x := by
  classical
  let F' : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {α})
  have hD_k : ∀ c : k, D (algebraMap k F c) = 0 := fun c ↦ D.map_algebraMap c
  by_cases halg : IsAlgebraic F α
  · -- Algebraic case: `F' = {aeval α p | p : Polynomial F}` and `μ'(α) ≠ 0` since `CharZero F`!
    let μ : Polynomial F := minpoly F α
    have hμ_int : IsIntegral F α := halg.isIntegral
    have hμ_irr : Irreducible μ := minpoly.irreducible hμ_int
    have hμ_aeval : Polynomial.aeval α μ = 0 := minpoly.aeval F α
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have hμ_deg : 0 < μ.natDegree := minpoly.natDegree_pos hμ_int
    have hμ'_ne : μ.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have hμ'_aeval_ne : Polynomial.aeval α μ.derivative ≠ 0 := by
      intro h0
      have hdvd : μ ∣ μ.derivative := minpoly.dvd F α h0
      have hle : μ.natDegree ≤ μ.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hμ'_ne
      have hlt : μ.derivative.natDegree < μ.natDegree :=
        Polynomial.natDegree_derivative_lt (by omega)
      omega
    let S_alg : IntermediateField k K :=
      { carrier := {x : K | ∃ p : Polynomial F, x = Polynomial.aeval α p}
        mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, (map_mul _ p q).symm⟩
        one_mem' := ⟨1, (map_one _).symm⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, (map_add _ p q).symm⟩
        zero_mem' := ⟨0, (map_zero _).symm⟩
        algebraMap_mem' := fun r ↦
          ⟨Polynomial.C (algebraMap k F r), by simp⟩
        inv_mem' := by
          rintro x ⟨p, rfl⟩
          by_cases h0 : Polynomial.aeval α p = 0
          · exact ⟨0, by rw [h0, inv_zero, map_zero]⟩
          · have hndvd : ¬ (μ ∣ p) := fun hd ↦ h0 (by
              rcases hd with ⟨q, rfl⟩; rw [map_mul, hμ_aeval, zero_mul])
            have hcop : IsCoprime μ p := hμ_irr.coprime_iff_not_dvd.mpr hndvd
            obtain ⟨a, b, hab⟩ := hcop
            refine ⟨b, ?_⟩
            have hev := congrArg (Polynomial.aeval α) hab
            rw [map_add, map_mul, map_mul, map_one, hμ_aeval, mul_zero, zero_add] at hev
            exact inv_eq_of_mul_eq_one_left hev }
    have hF'_le : F' ≤ S_alg := IntermediateField.adjoin_le_iff.mpr (by
      rintro x (hx | rfl)
      · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
      · exact ⟨Polynomial.X, by simp⟩)
    let c : K := -(polyCoeffDeriv F D α μ) / Polynomial.aeval α μ.derivative
    let Dp : Polynomial F → K := fun p ↦
      polyCoeffDeriv F D α p + c * Polynomial.aeval α p.derivative
    have hDp_add : ∀ p q, Dp (p + q) = Dp p + Dp q := fun p q ↦ by
      dsimp only [Dp]; rw [polyCoeffDeriv_add, Polynomial.derivative_add, map_add]; ring
    have hDp_mul : ∀ p q, Dp (p * q) = Polynomial.aeval α p * Dp q + Polynomial.aeval α q * Dp p :=
      fun p q ↦ by
        dsimp only [Dp]
        rw [polyCoeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul]; ring
    have hDp_μ : Dp μ = 0 := by
      dsimp only [Dp, c]
      rw [div_mul_cancel₀ _ hμ'_aeval_ne, add_neg_cancel]
    have hDp_zero : ∀ p : Polynomial F, Polynomial.aeval α p = 0 → Dp p = 0 := fun p hp ↦ by
      obtain ⟨q, rfl⟩ := minpoly.dvd F α hp
      rw [hDp_mul, hμ_aeval, hDp_μ, zero_mul, mul_zero, add_zero]
    have hDp_congr : ∀ p q : Polynomial F, Polynomial.aeval α p = Polynomial.aeval α q →
        Dp p = Dp q := fun p q hpq ↦ by
      have h0 : Polynomial.aeval α (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have hsub := hDp_zero (p - q) h0
      have heq : Dp (p - q) = Dp p - Dp q := by
        have h1 := hDp_add (p - q) q
        rw [sub_add_cancel] at h1
        exact eq_sub_of_add_eq h1.symm
      exact sub_eq_zero.mp (heq ▸ hsub)
    let f : F' → K := fun x ↦ Dp (hF'_le x.prop).choose
    have hf_eq : ∀ (x : F') (p : Polynomial F), x.val = Polynomial.aeval α p → f x = Dp p :=
      fun x p hp ↦ hDp_congr _ p ((hF'_le x.prop).choose_spec.symm.trans hp)
    refine ⟨{
      toFun := f
      map_add' := fun x y ↦ by
        obtain ⟨p, hp⟩ := hF'_le x.prop
        obtain ⟨q, hq⟩ := hF'_le y.prop
        rw [hf_eq (x + y) (p + q) (by change x.val + y.val = _; rw [map_add, hp, hq]),
          hDp_add, ← hf_eq x p hp, ← hf_eq y q hq]
      map_smul' := fun r x ↦ by
        obtain ⟨p, hp⟩ := hF'_le x.prop
        let rF : F := algebraMap k F r
        rw [hf_eq (r • x) (Polynomial.C rF * p) (by
          rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, Polynomial.aeval_C, hp]
          rfl), hDp_mul]
        have hDrF : Dp (Polynomial.C rF) = 0 := by
          dsimp only [Dp]
          have h1 : polyCoeffDeriv F D α (Polynomial.C rF) = D rF := by
            simpa using polyCoeffDeriv_C_mul_X_pow F D α rF 0
          rw [h1, hD_k r, Polynomial.derivative_C, map_zero, mul_zero, add_zero]
        rw [hDrF, mul_zero, add_zero, Polynomial.aeval_C, ← hf_eq x p hp, RingHom.id_apply,
          Algebra.smul_def]
        rfl
      map_one_eq_zero' := by
        change f 1 = 0
        rw [hf_eq 1 1 (by change (1 : K) = _; simp)]
        dsimp only [Dp]
        have h1 : polyCoeffDeriv F D α 1 = 0 := by
          have := polyCoeffDeriv_C_mul_X_pow F D α 1 0
          simpa using this
        rw [h1, Polynomial.derivative_one, map_zero, mul_zero, add_zero]
      leibniz' := fun x y ↦ by
        change f (x * y) = x • f y + y • f x
        obtain ⟨p, hp⟩ := hF'_le x.prop
        obtain ⟨q, hq⟩ := hF'_le y.prop
        rw [hf_eq (x * y) (p * q) (by change x.val * y.val = _; rw [map_mul, hp, hq]),
          hDp_mul, ← hf_eq x p hp, ← hf_eq y q hq, ← hp, ← hq]
        rfl }, fun x ↦ ?_⟩
    change f ⟨x.val, _⟩ = D x
    rw [hf_eq ⟨x.val, _⟩ (Polynomial.C x) (by simp)]
    dsimp only [Dp]
    have h1 : polyCoeffDeriv F D α (Polynomial.C x) = D x := by
      simpa using polyCoeffDeriv_C_mul_X_pow F D α x 0
    rw [h1, Polynomial.derivative_C, map_zero, mul_zero, add_zero]
  · -- Transcendental case: `aeval α : Polynomial F → K` is injective, extend by quotient rule!
    have haeval_inj : Function.Injective (Polynomial.aeval (R := F) α) := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      by_contra hne
      exact halg ⟨p, hne, hp⟩
    let S_tr : IntermediateField k K :=
      { carrier := {x : K | ∃ p q : Polynomial F, Polynomial.aeval α q ≠ 0 ∧
          x = Polynomial.aeval α p / Polynomial.aeval α q}
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
            by rw [map_mul, map_mul, div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
            by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        algebraMap_mem' := fun r ↦
          ⟨Polynomial.C (algebraMap k F r), 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : Polynomial.aeval α p = 0
          · exact ⟨0, 1, by simp, by rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
          · exact ⟨q, p, hp, by rw [inv_div]⟩ }
    have hF'_le : F' ≤ S_tr := IntermediateField.adjoin_le_iff.mpr (by
      rintro x (hx | rfl)
      · exact ⟨Polynomial.C ⟨x, hx⟩, 1, by simp, by simp⟩
      · exact ⟨Polynomial.X, 1, by simp, by simp⟩)
    let Qp : Polynomial F → Polynomial F → K := fun p q ↦
      (polyCoeffDeriv F D α p * Polynomial.aeval α q -
        Polynomial.aeval α p * polyCoeffDeriv F D α q) / (Polynomial.aeval α q) ^ 2
    have hQp_congr : ∀ {p₁ q₁ p₂ q₂ : Polynomial F},
        Polynomial.aeval α q₁ ≠ 0 → Polynomial.aeval α q₂ ≠ 0 →
        Polynomial.aeval α p₁ / Polynomial.aeval α q₁ =
          Polynomial.aeval α p₂ / Polynomial.aeval α q₂ →
        Qp p₁ q₁ = Qp p₂ q₂ := fun {p₁ q₁ p₂ q₂} hq₁ hq₂ heq ↦ by
      have hcross : Polynomial.aeval α (p₁ * q₂) = Polynomial.aeval α (p₂ * q₁) := by
        rw [map_mul, map_mul]; exact (div_eq_div_iff hq₁ hq₂).mp heq
      have hpoly : p₁ * q₂ = p₂ * q₁ := haeval_inj hcross
      have hder := congrArg (polyCoeffDeriv F D α) hpoly
      rw [polyCoeffDeriv_mul, polyCoeffDeriv_mul] at hder
      have hp1q2 : Polynomial.aeval α p₁ * Polynomial.aeval α q₂ =
          Polynomial.aeval α p₂ * Polynomial.aeval α q₁ := (div_eq_div_iff hq₁ hq₂).mp heq
      dsimp only [Qp]
      rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
      linear_combination
        (Polynomial.aeval α q₁ * Polynomial.aeval α q₂) * hder -
        (Polynomial.aeval α q₂ * polyCoeffDeriv F D α q₁ +
          Polynomial.aeval α q₁ * polyCoeffDeriv F D α q₂) * hp1q2
    let f : F' → K := fun x ↦ Qp (hF'_le x.prop).choose (hF'_le x.prop).choose_spec.choose
    have hf_eq : ∀ (x : F') (p q : Polynomial F), Polynomial.aeval α q ≠ 0 →
        x.val = Polynomial.aeval α p / Polynomial.aeval α q → f x = Qp p q :=
      fun x p q hq hpq ↦
        hQp_congr (hF'_le x.prop).choose_spec.choose_spec.1 hq
          ((hF'_le x.prop).choose_spec.choose_spec.2.symm.trans hpq)
    refine ⟨{
      toFun := f
      map_add' := fun x y ↦ by
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hF'_le x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hF'_le y.prop
        have hq12 : Polynomial.aeval α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf_eq (x + y) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) hq12 (by
            change x.val + y.val = _
            rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring),
          hf_eq x p₁ q₁ hq₁ hx, hf_eq y p₂ q₂ hq₂ hy]
        dsimp only [Qp]
        rw [polyCoeffDeriv_add, polyCoeffDeriv_mul, polyCoeffDeriv_mul, polyCoeffDeriv_mul,
          map_add, map_mul, map_mul, map_mul]
        field_simp [hq₁, hq₂]; ring
      map_smul' := fun r x ↦ by
        obtain ⟨p, q, hq, hx⟩ := hF'_le x.prop
        let rF : F := algebraMap k F r
        rw [hf_eq (r • x) (Polynomial.C rF * p) q hq (by
            rw [IntermediateField.coe_smul, Algebra.smul_def, hx, map_mul, Polynomial.aeval_C,
              mul_div_assoc]; rfl),
          hf_eq x p q hq hx]
        dsimp only [Qp]
        have hDrF : polyCoeffDeriv F D α (Polynomial.C rF) = 0 := by
          have h1 : polyCoeffDeriv F D α (Polynomial.C rF) = D rF := by
            simpa using polyCoeffDeriv_C_mul_X_pow F D α rF 0
          rw [h1, hD_k r]
        rw [polyCoeffDeriv_mul, hDrF, mul_zero, add_zero, map_mul, Polynomial.aeval_C,
          RingHom.id_apply, Algebra.smul_def]
        change (algebraMap k K r * polyCoeffDeriv F D α p * Polynomial.aeval α q -
          algebraMap k K r * Polynomial.aeval α p * polyCoeffDeriv F D α q) /
          Polynomial.aeval α q ^ 2 = algebraMap k K r * _
        field_simp [hq]
      map_one_eq_zero' := by
        change f 1 = 0
        rw [hf_eq 1 1 1 (by simp) (by change (1 : K) = _; simp)]
        dsimp only [Qp]
        have h1 : polyCoeffDeriv F D α 1 = 0 := by
          have := polyCoeffDeriv_C_mul_X_pow F D α 1 0
          simpa using this
        rw [h1]; simp
      leibniz' := fun x y ↦ by
        change f (x * y) = x • f y + y • f x
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hF'_le x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hF'_le y.prop
        have hq12 : Polynomial.aeval α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf_eq (x * y) (p₁ * p₂) (q₁ * q₂) hq12 (by
            change x.val * y.val = _
            rw [hx, hy, map_mul, map_mul, div_mul_div_comm]),
          hf_eq x p₁ q₁ hq₁ hx, hf_eq y p₂ q₂ hq₂ hy]
        change Qp (p₁ * p₂) (q₁ * q₂) = x.val * Qp p₂ q₂ + y.val * Qp p₁ q₁
        rw [hx, hy]
        dsimp only [Qp]
        rw [polyCoeffDeriv_mul, polyCoeffDeriv_mul, map_mul, map_mul]
        field_simp [hq₁, hq₂]; ring }, fun x ↦ ?_⟩
    change f ⟨x.val, _⟩ = D x
    rw [hf_eq ⟨x.val, _⟩ (Polynomial.C x) 1 (by simp) (by simp)]
    dsimp only [Qp]
    have h1 : polyCoeffDeriv F D α (Polynomial.C x) = D x := by
      simpa using polyCoeffDeriv_C_mul_X_pow F D α x 0
    have h1' : polyCoeffDeriv F D α 1 = 0 := by
      have := polyCoeffDeriv_C_mul_X_pow F D α 1 0
      simpa using this
    rw [h1, h1', map_one, one_pow, mul_one, mul_zero, sub_zero, div_one]

/-- Helper: inductive extension of a `k`-derivation across finitely many elements `L : List K`. -/
private lemma exists_derivation_extend_list {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] (L : List K) (F : IntermediateField k K) (D : Derivation k F K) :
    let F' : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {x | x ∈ L})
    ∃ D' : Derivation k F' K,
      ∀ x : F, D' ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.prop)⟩ = D x := by
  induction L generalizing F with
  | nil =>
    let F' : IntermediateField k K :=
      IntermediateField.adjoin k ((F : Set K) ∪ {x | x ∈ ([] : List K)})
    have hEq : F' = F := by
      apply le_antisymm
      · exact IntermediateField.adjoin_le_iff.mpr (by
          rintro x (hx | hx)
          · exact hx
          · exact (List.not_mem_nil hx).elim)
      · exact fun x hx ↦ IntermediateField.subset_adjoin k _ (Or.inl hx)
    refine ⟨{
      toFun := fun x ↦ D ⟨x.val, hEq.le x.prop⟩
      map_add' := fun x y ↦ D.map_add ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩
      map_smul' := fun c x ↦ D.map_smul c ⟨x.val, hEq.le x.prop⟩
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun x y ↦
        D.leibniz ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩ }, fun _ ↦ rfl⟩
  | cons a t ih =>
    let F₁ : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {a})
    obtain ⟨D₁, hD₁⟩ := exists_derivation_extend_adjoin_single F D a
    obtain ⟨D₂, hD₂⟩ := ih F₁ D₁
    let F₂ : IntermediateField k K := IntermediateField.adjoin k ((F₁ : Set K) ∪ {x | x ∈ t})
    let F' : IntermediateField k K :=
      IntermediateField.adjoin k ((F : Set K) ∪ {x | x ∈ (a :: t)})
    have hF₁_le : F₁ ≤ F' := IntermediateField.adjoin_le_iff.mpr (by
      rintro y (hy | rfl)
      · exact IntermediateField.subset_adjoin k _ (Or.inl hy)
      · exact IntermediateField.subset_adjoin k _ (Or.inr List.mem_cons_self))
    have hEq : F' = F₂ := by
      apply le_antisymm
      · refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro x (hx | hx)
        · exact IntermediateField.subset_adjoin k _
            (Or.inl (IntermediateField.subset_adjoin k _ (Or.inl hx)))
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact IntermediateField.subset_adjoin k _
              (Or.inl (IntermediateField.subset_adjoin k _ (Or.inr rfl)))
          · exact IntermediateField.subset_adjoin k _ (Or.inr hxt)
      · refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro x (hx | hx)
        · exact hF₁_le hx
        · exact IntermediateField.subset_adjoin k _ (Or.inr (List.mem_cons_of_mem a hx))
    refine ⟨{
      toFun := fun x ↦ D₂ ⟨x.val, hEq.le x.prop⟩
      map_add' := fun x y ↦ D₂.map_add ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩
      map_smul' := fun c x ↦ D₂.map_smul c ⟨x.val, hEq.le x.prop⟩
      map_one_eq_zero' := D₂.map_one_eq_zero
      leibniz' := fun x y ↦
        D₂.leibniz ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩ }, fun x ↦ ?_⟩
    exact (hD₂ ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.prop)⟩).trans (hD₁ x)

/-- **Derivation Construction from an Injective Polynomial Embedding**:
if `R` is a finitely generated integral domain over a char-`0` field `k`, `K := FractionRing R`,
and `φ : MvPolynomial (Fin r) k →ₐ[k] R` is injective, then for each `a : Fin r` there exists a
`k`-derivation `D : Derivation k R K` with `D (φ (X b)) = if a = b then 1 else 0`! -/
private lemma exists_derivation_of_mvPolynomial_injective {k R : Type u} [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [hft : Algebra.FiniteType k R]
    {r : ℕ} (φ : MvPolynomial (Fin r) k →ₐ[k] R) (hφ : Function.Injective φ) (a : Fin r) :
    ∃ D : Derivation k R (FractionRing R),
      ∀ b : Fin r, D (φ (MvPolynomial.X b)) = if a = b then 1 else 0 := by
  classical
  let K := FractionRing R
  let φK : MvPolynomial (Fin r) k →ₐ[k] K := (IsScalarTower.toAlgHom k R K).comp φ
  have hφK_inj : Function.Injective φK := (IsFractionRing.injective R K).comp hφ
  let F₀ : IntermediateField k K :=
    { carrier := {x : K | ∃ p q : MvPolynomial (Fin r) k, φK q ≠ 0 ∧ x = φK p / φK q}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
          by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
          by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨MvPolynomial.C c, 1, by simp, by simp [φK]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : φK p = 0
        · exact ⟨0, 1, by simp, by rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  let pd := MvPolynomial.pderiv (R := k) a
  let Qp : MvPolynomial (Fin r) k → MvPolynomial (Fin r) k → K := fun p q ↦
    (φK (pd p) * φK q - φK p * φK (pd q)) / (φK q) ^ 2
  have hQp_congr : ∀ {p₁ q₁ p₂ q₂ : MvPolynomial (Fin r) k}, φK q₁ ≠ 0 → φK q₂ ≠ 0 →
      φK p₁ / φK q₁ = φK p₂ / φK q₂ → Qp p₁ q₁ = Qp p₂ q₂ := fun {p₁ q₁ p₂ q₂} hq₁ hq₂ heq ↦ by
    have hpoly : p₁ * q₂ = p₂ * q₁ := hφK_inj (by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hq₁ hq₂).mp heq)
    have hder := congrArg (fun u ↦ φK (pd u)) hpoly
    rw [pd.leibniz, pd.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, map_mul, map_mul] at hder
    have hp1q2 : φK p₁ * φK q₂ = φK p₂ * φK q₁ := (div_eq_div_iff hq₁ hq₂).mp heq
    dsimp only [Qp]
    rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
    linear_combination
      (φK q₁ * φK q₂) * hder - (φK q₂ * φK (pd q₁) + φK q₁ * φK (pd q₂)) * hp1q2
  let f₀ : F₀ → K := fun x ↦ Qp x.prop.choose x.prop.choose_spec.choose
  have hf₀_eq : ∀ (x : F₀) (p q : MvPolynomial (Fin r) k), φK q ≠ 0 → x.val = φK p / φK q →
      f₀ x = Qp p q := fun x p q hq hpq ↦
    hQp_congr x.prop.choose_spec.choose_spec.1 hq (x.prop.choose_spec.choose_spec.2.symm.trans hpq)
  let D₀ : Derivation k F₀ K :=
    { toFun := f₀
      map_add' := fun x y ↦ by
        obtain ⟨p₁, q₁, hq₁, hx⟩ := x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := y.prop
        have hq12 : φK (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf₀_eq (x + y) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) hq12 (by
            change x.val + y.val = _
            rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring),
          hf₀_eq x p₁ q₁ hq₁ hx, hf₀_eq y p₂ q₂ hq₂ hy]
        dsimp only [Qp]
        simp only [map_add, map_mul, pd.leibniz, smul_eq_mul]
        field_simp [hq₁, hq₂]; ring
      map_smul' := fun c x ↦ by
        obtain ⟨p, q, hq, hx⟩ := x.prop
        have hC : φK (MvPolynomial.C c) = algebraMap k K c := AlgHom.commutes φK c
        rw [hf₀_eq (c • x) (MvPolynomial.C c * p) q hq (by
            rw [IntermediateField.coe_smul, Algebra.smul_def, hx, map_mul, hC, mul_div_assoc]),
          hf₀_eq x p q hq hx]
        dsimp only [Qp]
        rw [pd.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
          map_mul, map_mul, hC, RingHom.id_apply, Algebra.smul_def]
        field_simp [hq]
      map_one_eq_zero' := by
        change f₀ 1 = 0
        rw [hf₀_eq 1 1 1 (by simp) (by change (1 : K) = _; simp)]
        dsimp only [Qp]; simp
      leibniz' := fun x y ↦ by
        change f₀ (x * y) = x • f₀ y + y • f₀ x
        obtain ⟨p₁, q₁, hq₁, hx⟩ := x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := y.prop
        have hq12 : φK (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf₀_eq (x * y) (p₁ * p₂) (q₁ * q₂) hq12 (by
            change x.val * y.val = _
            rw [hx, hy, map_mul, map_mul, div_mul_div_comm]),
          hf₀_eq x p₁ q₁ hq₁ hx, hf₀_eq y p₂ q₂ hq₂ hy]
        change Qp (p₁ * p₂) (q₁ * q₂) = x.val * Qp p₂ q₂ + y.val * Qp p₁ q₁
        rw [hx, hy]
        dsimp only [Qp]
        rw [pd.leibniz, pd.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
        field_simp [hq₁, hq₂]; ring }
  obtain ⟨Sgen, hSgen⟩ := hft.out
  let Lgen : List K := Sgen.toList.map (algebraMap R K)
  let F_top : IntermediateField k K := IntermediateField.adjoin k ((F₀ : Set K) ∪ {x | x ∈ Lgen})
  obtain ⟨D_top, hD_top⟩ := exists_derivation_extend_list Lgen F₀ D₀
  have hR_mem : ∀ x : R, algebraMap R K x ∈ F_top := fun x ↦ by
    have hx : x ∈ Algebra.adjoin k (Sgen : Set R) := by rw [hSgen]; trivial
    refine Algebra.adjoin_induction ?_ (fun c ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ ?_) hx
    · intro g hg
      exact IntermediateField.subset_adjoin k _
        (Or.inr (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hg, rfl⟩))
    · rw [← IsScalarTower.algebraMap_apply k R K c]; exact F_top.algebraMap_mem c
    · rw [map_add]; exact F_top.add_mem h₁ h₂
    · rw [map_mul]; exact F_top.mul_mem h₁ h₂
  refine ⟨{
    toFun := fun x ↦ D_top ⟨algebraMap R K x, hR_mem x⟩
    map_add' := fun x y ↦ by
      have h1 : (⟨algebraMap R K (x + y), hR_mem (x + y)⟩ : F_top) =
          ⟨algebraMap R K x, hR_mem x⟩ + ⟨algebraMap R K y, hR_mem y⟩ :=
        Subtype.ext (map_add (algebraMap R K) x y)
      rw [h1, map_add]
    map_smul' := fun c x ↦ by
      have h1 : (⟨algebraMap R K (c • x), hR_mem (c • x)⟩ : F_top) =
          c • ⟨algebraMap R K x, hR_mem x⟩ := by
        apply Subtype.ext
        change algebraMap R K (c • x) = (c • (⟨algebraMap R K x, hR_mem x⟩ : F_top)).val
        rw [IntermediateField.coe_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply k R K c]
      rw [h1, D_top.map_smul]; rfl
    map_one_eq_zero' := by
      change D_top ⟨algebraMap R K 1, hR_mem 1⟩ = 0
      have h1 : (⟨algebraMap R K 1, hR_mem 1⟩ : F_top) = 1 := Subtype.ext (map_one _)
      rw [h1]; exact D_top.map_one_eq_zero
    leibniz' := fun x y ↦ by
      change D_top ⟨algebraMap R K (x * y), hR_mem (x * y)⟩ =
        x • D_top ⟨algebraMap R K y, hR_mem y⟩ + y • D_top ⟨algebraMap R K x, hR_mem x⟩
      have h1 : (⟨algebraMap R K (x * y), hR_mem (x * y)⟩ : F_top) =
          ⟨algebraMap R K x, hR_mem x⟩ * ⟨algebraMap R K y, hR_mem y⟩ :=
        Subtype.ext (map_mul (algebraMap R K) x y)
      rw [h1, D_top.leibniz, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def]; rfl }, fun b ↦ ?_⟩
  change D_top ⟨φK (MvPolynomial.X b), _⟩ = _
  have hmem0 : φK (MvPolynomial.X b) ∈ F₀ := ⟨MvPolynomial.X b, 1, by simp, by simp⟩
  have hEq := hD_top ⟨φK (MvPolynomial.X b), hmem0⟩
  rw [hEq]
  change f₀ ⟨φK (MvPolynomial.X b), hmem0⟩ = _
  rw [hf₀_eq ⟨φK (MvPolynomial.X b), hmem0⟩ (MvPolynomial.X b) 1 (by simp) (by simp)]
  dsimp only [Qp, pd]
  rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_one, map_one, map_zero, mul_one, mul_zero,
    sub_zero, one_pow, div_one]
  by_cases hab : a = b
  · subst hab; simp [Pi.single_eq_same]
  · simp [hab]

/-- **Transcendence-Degree Upper Bound for Standard-Smooth Domains (`mvPolynomial_not_injective`)**:
if `R` is an integral domain standard-smooth of relative dimension `m` over `ULift ℂ`, then NO
`(ULift ℂ)`-algebra homomorphism `MvPolynomial (Fin (m + 1)) (ULift ℂ) →ₐ R` is injective! -/
private lemma mvPolynomial_not_injective_of_isStandardSmooth {R : Type u} [CommRing R] [IsDomain R]
    [Algebra (ULift.{u} ℂ) R] {m : ℕ}
    (hsm : Algebra.IsStandardSmoothOfRelativeDimension m (ULift.{u} ℂ) R)
    (φ : MvPolynomial (Fin (m + 1)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] R) :
    ¬ Function.Injective φ := by
  classical
  intro hφ
  obtain ⟨ι, σ, hfinσ, hfinι, ⟨P, hdimP⟩⟩ := hsm.out
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  have : Algebra.FiniteType (ULift.{u} ℂ) R := P.toPresentation.finiteType
  have : CharZero (ULift.{u} ℂ) :=
    charZero_of_injective_algebraMap (ULift.ringEquiv (R := ℂ)).symm.injective
  let K := FractionRing R
  have hD_ex : ∀ a : Fin (m + 1), ∃ D : Derivation (ULift.{u} ℂ) R K,
      ∀ b : Fin (m + 1), D (φ (MvPolynomial.X b)) = if a = b then 1 else 0 :=
    fun a ↦ exists_derivation_of_mvPolynomial_injective φ hφ a
  choose D hD using hD_ex
  let splitVar := splitSubmersiveVars P hdimP
  let ev : Derivation (ULift.{u} ℂ) R K →ₗ[K] (Fin m → K) :=
    { toFun := fun δ k ↦ δ (P.val (splitVar (Sum.inl k)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    have hδ_free : ∀ k : Fin m, δ (P.val (splitVar (Sum.inl k))) = 0 := fun k ↦ congrFun hδ k
    let toK : MvPolynomial ι (ULift.{u} ℂ) →+* K :=
      (algebraMap R K).comp (MvPolynomial.aeval P.val).toRingHom
    let J : Matrix σ σ K := (toK.mapMatrix P.jacobiMatrix)ᵀ
    let v : σ → K := fun l ↦ δ (P.val (P.map l))
    have hchain : ∀ q : MvPolynomial ι (ULift.{u} ℂ),
        δ (MvPolynomial.aeval P.val q) =
          ∑ i : ι, toK (MvPolynomial.pderiv i q) * δ (P.val i) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C,
          map_zero, zero_mul, Finset.sum_const_zero]
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, add_mul, Finset.sum_add_distrib, hp₁, hp₂]
      | mul_X p a hp =>
        rw [map_mul, MvPolynomial.aeval_X, δ.leibniz, hp, Algebra.smul_def, Algebra.smul_def,
          Finset.mul_sum]
        have hterm : ∀ i : ι, toK (MvPolynomial.pderiv i (p * MvPolynomial.X a)) * δ (P.val i) =
            algebraMap R K (P.val a) * (toK (MvPolynomial.pderiv i p) * δ (P.val i)) +
            (if i = a then toK p * δ (P.val a) else 0) := by
          intro i
          rw [(MvPolynomial.pderiv i).leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul]
          have hXa : toK (MvPolynomial.X a) = algebraMap R K (P.val a) := by
            dsimp only [toK]; rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_X]
          rw [hXa]
          by_cases hia : i = a
          · subst hia; simp [Pi.single_eq_same]; ring
          · simp [hia]; ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact add_comm _ _
    have hJv : J *ᵥ v = 0 := by
      funext j
      have hrel : δ (MvPolynomial.aeval P.val (P.relation j)) = 0 := by
        rw [P.aeval_val_relation j, map_zero]
      rw [hchain (P.relation j)] at hrel
      have hsplit : ∑ i : ι, toK (MvPolynomial.pderiv i (P.relation j)) * δ (P.val i) =
          ∑ l : σ, J j l * v l := by
        rw [← Equiv.sum_comp splitVar, Fintype.sum_sum_type]
        have hzero_inl : ∑ k : Fin m,
            toK (MvPolynomial.pderiv (splitVar (Sum.inl k)) (P.relation j)) *
              δ (P.val (splitVar (Sum.inl k))) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hδ_free k, mul_zero]
        rw [hzero_inl, zero_add]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hmap : splitVar (Sum.inr l) = P.map l := splitSubmersiveVars_inr P hdimP l
        rw [hmap]
        dsimp only [J, v]
        rw [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
      rw [hsplit] at hrel
      exact hrel
    have hJ_unit : IsUnit J.det := by
      have hdet : J.det = algebraMap R K P.jacobian := by
        dsimp only [J]
        rw [Matrix.det_transpose, ← RingHom.map_det, P.jacobian_eq_jacobiMatrix_det,
          P.algebraMap_eq]
        rfl
      rw [hdet]
      exact P.jacobian_isUnit.map (algebraMap R K)
    have hv0 : v = 0 := by
      have h1 := congrArg (J⁻¹ *ᵥ ·) hJv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hδ_val : ∀ i : ι, δ (P.val i) = 0 := fun i ↦ by
      rcases hi : splitVar.symm i with k | l
      · have heq : i = splitVar (Sum.inl k) := by rw [← hi, splitVar.apply_symm_apply]
        rw [heq]; exact hδ_free k
      · have heq : i = P.map l := by
          rw [← splitSubmersiveVars_inr P hdimP l, ← hi, splitVar.apply_symm_apply]
        rw [heq]; exact congrFun hv0 l
    ext x
    rw [← P.aeval_val_σ x, hchain (P.σ x)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hδ_val i, mul_zero]
  have hli : LinearIndependent K (fun a : Fin (m + 1) ↦ ev (D a)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hzero : ∑ a : Fin (m + 1), c a • D a = 0 := hev_inj (by
      rw [map_sum, map_zero]; simpa only [map_smul] using hc)
    have hsum_apply : ∀ (s : Finset (Fin (m + 1))) (x : R),
        (∑ a ∈ s, c a • D a) x = ∑ a ∈ s, c a * D a x := fun s x ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    have heval := congrArg (fun δ : Derivation (ULift.{u} ℂ) R K ↦ δ (φ (MvPolynomial.X b))) hzero
    rw [hsum_apply, zero_apply] at heval
    simp_rw [hD] at heval
    rw [Finset.sum_eq_single b] at heval
    · simpa using heval
    · intro a _ hab; simp [hab]
    · intro hnot; exact (hnot (Finset.mem_univ b)).elim
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
  omega

/-- Helper: on an integral scheme `Z`, sections `Γ(Z, U)` over any nonempty open `U` form an
integral domain. -/
private lemma isDomain_sections_of_isIntegral {Z : Scheme.{u}} [IsIntegral Z]
    (U : Z.Opens) (hU : (U : Set Z).Nonempty) : IsDomain Γ(Z, U) := by
  have : Nonempty U.toScheme := let ⟨x, hx⟩ := hU; ⟨⟨x, hx⟩⟩
  have hirr : IrreducibleSpace U.toScheme := by
    have hopen : IsOpen (U : Set Z) := U.isOpen
    have h1 : IsPreirreducible (U : Set Z) :=
      (PreirreducibleSpace.isPreirreducible_univ (X := Z)).open_subset hopen (Set.subset_univ _)
    have h2 : IsPreirreducible (Set.univ : Set U.toScheme) := by
      intro s t hs ht hsu htu
      obtain ⟨u, hu⟩ := hsu
      obtain ⟨v, hv⟩ := htu
      have hs' : IsOpen (Subtype.val '' s : Set Z) := U.isOpen.isOpenMap_subtypeVal s hs
      have ht' : IsOpen (Subtype.val '' t : Set Z) := U.isOpen.isOpenMap_subtypeVal t ht
      obtain ⟨z, hzU, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ :=
        h1 _ _ hs' ht' ⟨u.val, u.prop, u, hu.2, rfl⟩ ⟨v.val, v.prop, v, hv.2, rfl⟩
      have heq : a = b := Subtype.ext hab.symm
      exact ⟨a, trivial, ha, heq ▸ hb⟩
    exact { isPreirreducible_univ := h2, toNonempty := inferInstance }
  have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hdom : IsDomain Γ(U.toScheme, ⊤) := inferInstance
  have hpre : U.ι ⁻¹ᵁ U = ⊤ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.prop⟩
  have hiso : IsIso (U.ι.appLE U ⊤ hpre.ge) := by
    have h1 : U.ι.appLE U ⊤ hpre.ge =
        U.ι.app U ≫ U.toScheme.presheaf.map (eqToHom hpre.symm).op := rfl
    rw [h1]
    have : IsIso (U.ι.app U) := U.ι.isIso_app U (by rintro x hx; exact ⟨⟨x, hx⟩, rfl⟩)
    infer_instance
  let eR : Γ(Z, U) ≃+* Γ(U.toScheme, ⊤) := (asIso (U.ι.appLE U ⊤ hpre.ge)).commRingCatIsoToRingEquiv
  have : Nontrivial Γ(Z, U) := eR.toRingHom.domain_nontrivial
  have : NoZeroDivisors Γ(Z, U) :=
    ⟨fun {a b} hab ↦ by
      have h1 : eR a * eR b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inl (eR.injective (h.trans (map_zero eR).symm))
      · exact Or.inr (eR.injective (h.trans (map_zero eR).symm))⟩
  exact NoZeroDivisors.to_isDomain Γ(Z, U)

/-- **Coordinate Projection Dichotomy on `Z ∩ D₊(X_i)` (`subvariety_coordProj_dichotomy`)**:
for any smooth projective `X / Spec ℂ` (`dim = d`), projective embedding `e : X ↪ ℙ^N_ℂ`,
codimension-`p` point `η : X` (`m = d - p`), affine chart `i : Fin (N + 1)`, and `m`-coordinate
projection `I : Fin m ↪ Fin N`, EITHER:
1. `(π_I)(Z ∩ D₊(X_i))` is contained in the zero locus of a nonzero polynomial `P ∈ ℂ[T₀..T_{m-1}]`,
2. OR outside the zero locus of a nonzero polynomial `L ∈ ℂ[T₀..T_{m-1}]`, every fiber of
   `π_I : Z(ℂ) ∩ D₊(X_i) → ℂ^m` has cardinality `≤ B`! -/
theorem subvariety_coordProj_dichotomy {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (i : Fin (e.ambientDim + 1)) (I : Fin (d - p) ↪ Fin e.ambientDim) :
    let N := e.ambientDim
    let Z_i : Set (Fin N → ℂ) :=
      {z | ∃ x ∈ subvarietyComplexPoints toSpecC η,
        (ComplexPoints.map e.hom e.comm x).toSchemePoint ∈ projBasicOpen.{u} N i ∧
        projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x) = z}
    (∃ P : MvPolynomial (Fin (d - p)) ℂ, P ≠ 0 ∧
      ∀ z ∈ Z_i, MvPolynomial.eval (fun r ↦ z (I r)) P = 0) ∨
    (∃ (L : MvPolynomial (Fin (d - p)) ℂ) (B : ℕ), L ≠ 0 ∧
      ∀ w : Fin (d - p) → ℂ, MvPolynomial.eval w L ≠ 0 →
        ({z ∈ Z_i | (fun r ↦ z (I r)) = w}).Finite ∧
        ({z ∈ Z_i | (fun r ↦ z (I r)) = w}).ncard ≤ B) := by
  classical
  intro N Z_i
  by_cases hZi_ne : Z_i.Nonempty
  · obtain ⟨z₀, x₀, hx₀Z, hx₀Ui, _⟩ := hZi_ne
    let Z := subvarietyScheme η
    let fZ : Z ⟶ ProjSpaceComplex.{u} N := subvarietyIncl η ≫ e.hom
    let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
    let UZ : Z.Opens := fZ ⁻¹ᵁ Ui
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
    have hUZ_aff : IsAffineOpen UZ := hUi_aff.preimage fZ
    obtain ⟨w₀, hw₀_eq⟩ := hx₀Z
    have hw₀_UZ : w₀.toSchemePoint ∈ UZ := by
      change fZ w₀.toSchemePoint ∈ Ui
      have : fZ w₀.toSchemePoint = (ComplexPoints.map e.hom e.comm x₀).toSchemePoint := by
        rw [← hw₀_eq]; rfl
      rw [this]; exact hx₀Ui
    have hgen_UZ : genericPoint Z ∈ UZ := by
      have hspec : genericPoint Z ⤳ w₀.toSchemePoint :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Z).symm ▸ Set.mem_univ _)
      exact hspec.mem_open UZ.isOpen hw₀_UZ
    let Zreg := subvarietySmoothLocus (toSpecC := toSpecC) η
    have hsm_reg : SmoothOfRelativeDimension (d - p) (Zreg.ι ≫ subvarietyToSpecC toSpecC η) :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).2.1
    let gReg : Zreg.toScheme := ⟨genericPoint Z, genericPoint_mem_subvarietySmoothLocus η⟩
    obtain ⟨S_op, _, V_reg, hVreg_aff, hg_Vreg, hVS, hsm_Vreg⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
        (f := Zreg.ι ≫ subvarietyToSpecC toSpecC η) (n := d - p) gReg
    have hS_top : S_op = ⊤ := by
      ext q; obtain rfl : q = default := Subsingleton.elim _ _
      have hEq : (Zreg.ι ≫ subvarietyToSpecC toSpecC η) gReg = default := Subsingleton.elim _ _
      exact ⟨fun _ ↦ trivial, fun _ ↦ hEq ▸ hVS hg_Vreg⟩
    have hsm_Vreg_top : RingHom.IsStandardSmoothOfRelativeDimension (d - p)
        ((Zreg.ι ≫ subvarietyToSpecC toSpecC η).appLE ⊤ V_reg (fun _ _ ↦ trivial)).hom := by
      revert hVS hsm_Vreg; rw [hS_top]; intro _ h; exact h
    let VZ : Z.Opens := Zreg.ι ''ᵁ V_reg
    have hVZ_aff : IsAffineOpen VZ := hVreg_aff.image_of_isOpenImmersion Zreg.ι
    have hgen_VZ : genericPoint Z ∈ VZ := ⟨gReg, hg_Vreg, rfl⟩
    obtain ⟨f₁, f₂, hWZ_eq, hgen_WZ⟩ :=
      exists_basicOpen_le_affine_inter hUZ_aff hVZ_aff (genericPoint Z) ⟨hgen_UZ, hgen_VZ⟩
    let WZ : Z.Opens := Z.basicOpen f₁
    have hWZ_le_UZ : WZ ≤ UZ := Z.basicOpen_le f₁
    have hWZ_le_VZ : WZ ≤ VZ := by
      have : Z.basicOpen f₁ ≤ VZ := hWZ_eq.symm ▸ Z.basicOpen_le f₂
      exact this
    have hWZ_ne : (WZ : Set Z).Nonempty := ⟨genericPoint Z, hgen_WZ⟩
    have hUZ_ne : (UZ : Set Z).Nonempty := ⟨genericPoint Z, hgen_UZ⟩
    have hUZ_dom : IsDomain Γ(Z, UZ) := isDomain_sections_of_isIntegral UZ hUZ_ne
    have hWZ_dom : IsDomain Γ(Z, WZ) := isDomain_sections_of_isIntegral WZ hWZ_ne
    let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let : Algebra (ULift.{u} ℂ) Γ(Z, UZ) := sectionComplexAlg (subvarietyToSpecC toSpecC η) UZ
    let : Algebra (ULift.{u} ℂ) Γ(Z, WZ) := sectionComplexAlg (subvarietyToSpecC toSpecC η) WZ
    let resUW : Γ(Z, UZ) →ₐ[ULift.{u} ℂ] Γ(Z, WZ) :=
      { toRingHom := (Z.presheaf.map (homOfLE hWZ_le_UZ).op).hom
        commutes' := fun c ↦ by
          change (eTop.inv ≫ (subvarietyToSpecC toSpecC η).appLE ⊤ UZ (fun _ _ ↦ trivial) ≫
            Z.presheaf.map (homOfLE hWZ_le_UZ).op).hom c =
            (eTop.inv ≫ (subvarietyToSpecC toSpecC η).appLE ⊤ WZ (fun _ _ ↦ trivial)).hom c
          congr 2; dsimp only [Z, Scheme.Hom.appLE]; simp only [Category.assoc, ← Functor.map_comp]
          rfl }
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      have : (WZ : Set Z) = ∅ := by dsimp only [WZ]; rw [h0, Scheme.basicOpen_zero]; rfl
      rw [this] at hWZ_ne; exact Set.not_nonempty_empty hWZ_ne
    have hresUW_inj : Function.Injective resUW := by
      let : Algebra Γ(Z, UZ) Γ(Z, WZ) := resUW.toRingHom.toAlgebra
      have : IsLocalization.Away f₁ Γ(Z, WZ) := hUZ_aff.isLocalization_basicOpen f₁
      exact IsLocalization.injective Γ(Z, WZ) (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero hf₁_ne))
    have hsm_WZ : Algebra.IsStandardSmoothOfRelativeDimension (d - p) (ULift.{u} ℂ) Γ(Z, WZ) := by
      have hpre_VZ : Zreg.ι ⁻¹ᵁ VZ = V_reg := by
        ext y; change Zreg.ι y ∈ VZ ↔ y ∈ V_reg
        exact ⟨fun ⟨y', hy', heq⟩ ↦ (Zreg.ι.isOpenEmbedding.injective heq) ▸ hy',
          fun hy ↦ ⟨y, hy, rfl⟩⟩
      have hiso : IsIso (Zreg.ι.appLE VZ V_reg hpre_VZ.ge) := by
        have h1 : Zreg.ι.appLE VZ V_reg hpre_VZ.ge =
            Zreg.ι.app VZ ≫ Zreg.toScheme.presheaf.map (eqToHom hpre_VZ.symm).op := rfl
        rw [h1]
        have : IsIso (Zreg.ι.app VZ) :=
          Zreg.ι.isIso_app VZ (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
        infer_instance
      let isoApp := asIso (Zreg.ι.appLE VZ V_reg hpre_VZ.ge)
      have hsm_VZ : RingHom.IsStandardSmoothOfRelativeDimension (d - p)
          ((subvarietyToSpecC toSpecC η).appLE ⊤ VZ (fun _ _ ↦ trivial)).hom := by
        have hfac : (Zreg.ι ≫ subvarietyToSpecC toSpecC η).appLE ⊤ V_reg (fun _ _ ↦ trivial) =
            (subvarietyToSpecC toSpecC η).appLE ⊤ VZ (fun _ _ ↦ trivial) ≫ isoApp.hom := by
          dsimp only [isoApp]
          rw [asIso_hom]
          dsimp only [Scheme.Hom.appLE, Scheme.Hom.comp_app]
          rw [Category.assoc, Zreg.ι.naturality_assoc, ← CategoryTheory.Functor.map_comp]
          rfl
        have hcomp : ((subvarietyToSpecC toSpecC η).appLE ⊤ VZ (fun _ _ ↦ trivial)).hom =
            isoApp.inv.hom.comp
              ((Zreg.ι ≫ subvarietyToSpecC toSpecC η).appLE ⊤ V_reg (fun _ _ ↦ trivial)).hom := by
          rw [← CommRingCat.hom_comp, hfac, Category.assoc, isoApp.hom_inv_id, Category.comp_id]
        rw [hcomp]
        exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
          isoApp.symm.commRingCatIsoToRingEquiv hsm_Vreg_top
      have hsm_res : RingHom.IsStandardSmoothOfRelativeDimension 0
          (Z.presheaf.map (homOfLE hWZ_le_VZ).op).hom := by
        let : Algebra Γ(Z, VZ) Γ(Z, WZ) := (Z.presheaf.map (homOfLE hWZ_le_VZ).op).hom.toAlgebra
        have : IsLocalization.Away f₂ Γ(Z, WZ) :=
          hVZ_aff.isLocalization_of_eq_basicOpen f₂ (homOfLE hWZ_le_VZ) hWZ_eq
        exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway f₂
      have hsm_WZ_top : RingHom.IsStandardSmoothOfRelativeDimension (d - p)
          ((subvarietyToSpecC toSpecC η).appLE ⊤ WZ (fun _ _ ↦ trivial)).hom := by
        have hfac : (subvarietyToSpecC toSpecC η).appLE ⊤ WZ (fun _ _ ↦ trivial) =
            (subvarietyToSpecC toSpecC η).appLE ⊤ VZ (fun _ _ ↦ trivial) ≫
              Z.presheaf.map (homOfLE hWZ_le_VZ).op := by
          dsimp only [Z, Scheme.Hom.appLE]; simp only [Category.assoc, ← Functor.map_comp]; rfl
        rw [hfac, CommRingCat.hom_comp, ← zero_add (d - p)]
        exact hsm_res.comp hsm_VZ
      change RingHom.IsStandardSmoothOfRelativeDimension (d - p)
        (eTop.inv ≫ (subvarietyToSpecC toSpecC η).appLE ⊤ WZ (fun _ _ ↦ trivial)).hom
      rw [CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
        eTop.symm.commRingCatIsoToRingEquiv hsm_WZ_top
    -- Pull back affine coordinates `A_i = (ℂ[X₀..X_N]_{X_i})₀` to `Γ(Z, UZ)` via `Proj.awayι`!
    let awayι := Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    have haway_rng : awayι.opensRange = Ui := Proj.opensRange_awayι _ _ _ _
    let A_i := HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i)
    have hpre_away : awayι ⁻¹ᵁ Ui = ⊤ := by
      rw [← haway_rng, Scheme.Hom.preimage_opensRange]
    have hiso_away : IsIso (awayι.appLE Ui ⊤ hpre_away.ge) := by
      have h1 : awayι.appLE Ui ⊤ hpre_away.ge =
          awayι.app Ui ≫ (Spec (CommRingCat.of A_i)).presheaf.map (eqToHom hpre_away.symm).op := rfl
      rw [h1]
      have : IsIso (awayι.app Ui) := awayι.isIso_app Ui haway_rng.ge
      infer_instance
    let isoA : Γ(ProjSpaceComplex.{u} N, Ui) ≅ CommRingCat.of A_i :=
      asIso (awayι.appLE Ui ⊤ hpre_away.ge) ≪≫ Scheme.ΓSpecIso (CommRingCat.of A_i)
    let toUZ : A_i →+* Γ(Z, UZ) := (isoA.inv ≫ fZ.app Ui).hom
    have htoUZ_alg : ∀ c : ULift.{u} ℂ,
        toUZ (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
          (.powers (MvPolynomial.X i)) (degZeroRingEquiv.{u} N c)) =
          algebraMap (ULift.{u} ℂ) Γ(Z, UZ) c := by
      intro c
      have hcomm : awayι ≫ projSpaceToSpecC.{u} N =
          Spec.map ((degZeroIsoComplex.{u} N).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
              (.powers (MvPolynomial.X i)))) := by
        dsimp only [awayι, projSpaceToSpecC]
        rw [Spec.map_comp, ← Proj.awayι_toSpecZero_assoc (projGrading.{u} N) (MvPolynomial.X i)
          (mem_projGrading_X N i) Nat.zero_lt_one]
      have hcomp_toSpec : fZ ≫ projSpaceToSpecC.{u} N = subvarietyToSpecC toSpecC η := by
        dsimp only [fZ, subvarietyToSpecC]; rw [Category.assoc, e.comm]
      have htop_fZ : (subvarietyToSpecC toSpecC η).appLE ⊤ UZ (fun _ _ ↦ trivial) =
          (projSpaceToSpecC.{u} N).appLE ⊤ Ui (fun _ _ ↦ trivial) ≫ fZ.app Ui := by
        rw [← hcomp_toSpec]
        dsimp only [Scheme.Hom.appLE, Scheme.Hom.comp_app]
        rw [Category.assoc, Category.assoc, fZ.naturality]
        rfl
      have haway_app : eTop.inv ≫ (projSpaceToSpecC.{u} N).appLE ⊤ Ui (fun _ _ ↦ trivial) ≫
          isoA.hom =
          (degZeroIsoComplex.{u} N).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
              (.powers (MvPolynomial.X i))) := by
        have h2 := congrArg (fun g : Spec (CommRingCat.of A_i) ⟶ SpecComplex.{u} ↦
          eTop.inv ≫ g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A_i)).hom) hcomm
        have hL : eTop.inv ≫ (awayι ≫ projSpaceToSpecC.{u} N).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of A_i)).hom =
            eTop.inv ≫ (projSpaceToSpecC.{u} N).appLE ⊤ Ui (fun _ _ ↦ trivial) ≫ isoA.hom := by
          dsimp only [isoA, Iso.trans_hom]
          rw [asIso_hom]
          dsimp only [Scheme.Hom.appTop, Scheme.Hom.appLE, Scheme.Hom.comp_app]
          simp only [Category.assoc]
          rw [awayι.naturality_assoc, ← CategoryTheory.Functor.map_comp_assoc]
          rfl
        rw [hL, Scheme.ΓSpecIso_naturality] at h2
        simpa only [eTop, Iso.inv_hom_id_assoc] using h2
      have h1 : eTop.inv ≫ (subvarietyToSpecC toSpecC η).appLE ⊤ UZ (fun _ _ ↦ trivial) =
          ((degZeroIsoComplex.{u} N).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
              (.powers (MvPolynomial.X i)))) ≫ isoA.inv ≫ fZ.app Ui := by
        rw [← haway_app, htop_fZ]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg (fun g : CommRingCat.of (ULift.{u} ℂ) ⟶ CommRingCat.of Γ(Z, UZ) ↦ g.hom c)
        h1.symm
    let ψ : MvPolynomial (Fin N) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] Γ(Z, UZ) :=
      MvPolynomial.aeval (fun k : Fin N ↦ toUZ (coordRatio.{u} N i (i.succAbove k)))
    have hψ_eval : ∀ (x : ComplexPoints toSpecC) (hxZ : x ∈ subvarietyComplexPoints toSpecC η)
        (hxUi : (ComplexPoints.map e.hom e.comm x).toSchemePoint ∈ Ui)
        (q : MvPolynomial (Fin N) (ULift.{u} ℂ)),
        ψ q = 0 →
        evalMvPolyC.{u} (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x)) q = 0 := by
      intro x hxZ hxUi q hq0
      obtain ⟨w, hw_eq⟩ := hxZ
      let yP : ComplexPoints (projSpaceToSpecC.{u} N) := ComplexPoints.map e.hom e.comm x
      have hyP_Ui : yP.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := hxUi
      have hw_UZ : w.toSchemePoint ∈ UZ := by
        change fZ w.toSchemePoint ∈ Ui
        have : fZ w.toSchemePoint = yP.toSchemePoint := by
          dsimp only [yP, fZ]; rw [← hw_eq]; rfl
        rw [this]; exact hxUi
      let hleW : ⊤ ≤ w.val ⁻¹ᵁ UZ := fun s _ ↦ by
        obtain rfl : s = default := Subsingleton.elim _ _; exact hw_UZ
      let evW : Γ(Z, UZ) →+* ULift.{u} ℂ := (w.val.appLE UZ ⊤ hleW ≫ eTop.hom).hom
      have hevW_comp : evW.comp toUZ = projPointChartRingHom yP i hyP_Ui := by
        have hfac_away : projPointChartLift yP i hyP_Ui ≫ awayι = w.val ≫ fZ := by
          dsimp only [awayι]
          rw [projPointChartLift_awayι]
          dsimp only [yP, fZ]; rw [← hw_eq]
          exact (Category.assoc w.val (subvarietyIncl η) e.hom).symm
        have hpre_pt : (projPointChartLift yP i hyP_Ui).appTop ≫ eTop.hom =
            (Scheme.ΓSpecIso (CommRingCat.of A_i)).hom ≫
              Spec.preimage (projPointChartLift yP i hyP_Ui) := by
          dsimp only [eTop]
          conv_lhs =>
            rw [← Spec.map_preimage (projPointChartLift yP i hyP_Ui), Scheme.ΓSpecIso_naturality]
        have heq_cat : isoA.inv ≫ fZ.app Ui ≫ w.val.appLE UZ ⊤ hleW ≫ eTop.hom =
            Spec.preimage (projPointChartLift yP i hyP_Ui) := by
          rw [Iso.inv_comp_eq]
          have hle_pt : ⊤ ≤ (projPointChartLift yP i hyP_Ui ≫ awayι) ⁻¹ᵁ Ui := fun s _ ↦ by
            obtain rfl : s = default := Subsingleton.elim _ _
            change (projPointChartLift yP i hyP_Ui ≫ awayι) default ∈ Ui
            rw [hfac_away]
            exact hw_UZ
          have hle_wf : ⊤ ≤ (w.val ≫ fZ) ⁻¹ᵁ Ui := fun s _ ↦ by
            obtain rfl : s = default := Subsingleton.elim _ _; exact hw_UZ
          have hcomp_app : (projPointChartLift yP i hyP_Ui ≫ awayι).appLE Ui ⊤ hle_pt ≫ eTop.hom =
              (w.val ≫ fZ).appLE Ui ⊤ hle_wf ≫ eTop.hom := by
            congr 1
            generalize hg : projPointChartLift yP i hyP_Ui ≫ awayι = g at hle_pt hfac_away
            subst hfac_away; rfl
          have hL : (projPointChartLift yP i hyP_Ui ≫ awayι).appLE Ui ⊤ hle_pt ≫ eTop.hom =
              isoA.hom ≫ Spec.preimage (projPointChartLift yP i hyP_Ui) := by
            dsimp only [isoA, Iso.trans_hom]
            rw [asIso_hom, Category.assoc, ← hpre_pt]
            have htop_le : ⊤ ≤ (projPointChartLift yP i hyP_Ui) ⁻¹ᵁ ⊤ := by intro _ _; trivial
            change _ = awayι.appLE Ui ⊤ hpre_away.ge ≫
              (projPointChartLift yP i hyP_Ui).appLE ⊤ ⊤ htop_le ≫ eTop.hom
            rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
          rw [← hL, hcomp_app]
          dsimp only [Scheme.Hom.appLE, Scheme.Hom.comp_app]
          simp only [Category.assoc]; rfl
        exact congrArg CommRingCat.Hom.hom heq_cat
      have hevW_ψ : ∀ r : MvPolynomial (Fin N) (ULift.{u} ℂ),
          (evW (ψ r)).down = evalMvPolyC.{u} (projSpaceOpenChart.{u} N i yP) r := fun r ↦ by
        induction r using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C, evalMvPolyC_C]
          have h1 : evW (algebraMap (ULift.{u} ℂ) Γ(Z, UZ) c) = c := by
            rw [← htoUZ_alg c]
            have h2 := RingHom.congr_fun hevW_comp
              (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
                (.powers (MvPolynomial.X i)) (degZeroRingEquiv.{u} N c))
            rw [RingHom.comp_apply, projPointChartRingHom_fromZero,
              (degZeroRingEquiv.{u} N).symm_apply_apply] at h2
            exact h2
          rw [h1]
        | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add, map_add, map_add, ULift.add_down, hp₁, hp₂]
        | mul_X p k hp =>
          rw [map_mul, MvPolynomial.aeval_X, map_mul, map_mul, evalMvPolyC_X, ULift.mul_down, hp]
          congr 1
          have hk := RingHom.congr_fun hevW_comp (coordRatio.{u} N i (i.succAbove k))
          rw [RingHom.comp_apply] at hk
          rw [hk]
          change projPointChartVec yP i hyP_Ui (i.succAbove k) =
            projSpaceOpenChart.{u} N i yP k
          have hyP_mem : yP ∈ {p : ComplexPoints (projSpaceToSpecC.{u} N) |
              p.toSchemePoint ∈ projBasicOpen.{u} N i} := hyP_Ui
          rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hyP_mem]
          rfl
      rw [← hevW_ψ q, hq0, map_zero]; rfl
    -- Run the dichotomy on `φ_I := ψ ∘ rename I : MvPolynomial (Fin (d - p)) (ULift ℂ) →ₐ Γ(Z, UZ)`
    let φ_I : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] Γ(Z, UZ) :=
      ψ.comp (MvPolynomial.rename I)
    let downPoly : ∀ {r : ℕ}, MvPolynomial (Fin r) (ULift.{u} ℂ) →+* MvPolynomial (Fin r) ℂ :=
      MvPolynomial.map ULift.ringEquiv.toRingHom
    have hdown_eval : ∀ {r : ℕ} (v : Fin r → ℂ) (P : MvPolynomial (Fin r) (ULift.{u} ℂ)),
        MvPolynomial.eval v (downPoly P) = evalMvPolyC.{u} v P := fun v P ↦ by
      dsimp only [downPoly, evalMvPolyC]
      rw [MvPolynomial.eval_map]; rfl
    have hdown_inj : ∀ {r : ℕ}, Function.Injective (downPoly (r := r)) := fun {r} ↦
      MvPolynomial.map_injective (ULift.ringEquiv (R := ℂ)).toRingHom
        (ULift.ringEquiv (R := ℂ)).injective
    by_cases hinj : Function.Injective φ_I
    · right
      have hdep : ∀ j : Fin N, ∃ Q : Polynomial (MvPolynomial (Fin (d - p)) ℂ),
          Q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
          ∀ z ∈ Z_i, (Q.map (MvPolynomial.eval (fun r ↦ z (I r)))).eval (z j) = 0 := fun j ↦ by
        let φ_j : MvPolynomial (Fin (d - p + 1)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] Γ(Z, UZ) :=
          MvPolynomial.aeval (Fin.cons (ψ (MvPolynomial.X j)) (fun r ↦ ψ (MvPolynomial.X (I r))))
        have hnot_inj : ¬ Function.Injective (resUW.comp φ_j) :=
          mvPolynomial_not_injective_of_isStandardSmooth hsm_WZ (resUW.comp φ_j)
        have hnot_inj' : ¬ Function.Injective φ_j := fun h ↦ hnot_inj (hresUW_inj.comp h)
        rw [injective_iff_map_eq_zero] at hnot_inj'
        push Not at hnot_inj'
        obtain ⟨P_u, hPu0, hPu_ne⟩ := hnot_inj'
        let Q_u := MvPolynomial.finSuccEquiv (ULift.{u} ℂ) (d - p) P_u
        have hQu_ne : Q_u ≠ 0 := fun h0 ↦ hPu_ne ((MvPolynomial.finSuccEquiv _ _).injective (by
          rw [map_zero]; exact h0))
        have hQu_deg : 1 ≤ Q_u.natDegree := by
          by_contra hlt
          have h0 : Q_u.natDegree = 0 := by omega
          have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
          let c0 : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ) := Q_u.coeff 0
          have hc0_ne : c0 ≠ 0 := fun hc ↦ hQu_ne (by
            rw [hC, show Q_u.coeff 0 = c0 from rfl, hc, map_zero])
          have hfin_rename : ∀ q : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ),
              MvPolynomial.finSuccEquiv (ULift.{u} ℂ) (d - p) (MvPolynomial.rename Fin.succ q) =
                Polynomial.C q := fun q ↦ by
            induction q using MvPolynomial.induction_on with
            | C c =>
              rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
              rfl
            | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
            | mul_X p r hp =>
              rw [map_mul, MvPolynomial.rename_X, map_mul, MvPolynomial.finSuccEquiv_X_succ,
                map_mul, hp]
          have hPu_eq : P_u = MvPolynomial.rename Fin.succ c0 := by
            apply (MvPolynomial.finSuccEquiv (ULift.{u} ℂ) (d - p)).injective
            change Q_u = _
            rw [hC, hfin_rename c0]
          have hφI0 : φ_I c0 = 0 := by
            have h1 : φ_j (MvPolynomial.rename Fin.succ c0) = φ_I c0 := by
              change MvPolynomial.aeval
                (Fin.cons (ψ (MvPolynomial.X j)) (fun r ↦ ψ (MvPolynomial.X (I r))))
                (MvPolynomial.rename Fin.succ c0) =
                MvPolynomial.aeval (fun k : Fin N ↦ toUZ (coordRatio.{u} N i (i.succAbove k)))
                  (MvPolynomial.rename I c0)
              rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
              congr 2; funext r; simp [ψ]
            rw [← h1, ← hPu_eq]; exact hPu0
          exact hc0_ne ((injective_iff_map_eq_zero φ_I).mp hinj c0 hφI0)
        let Q : Polynomial (MvPolynomial (Fin (d - p)) ℂ) := Q_u.map downPoly
        have hQ_ne : Q ≠ 0 := fun h0 ↦ hQu_ne (Polynomial.map_injective downPoly hdown_inj (by
          rw [Polynomial.map_zero]; exact h0))
        have hQ_deg : 1 ≤ Q.natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective hdown_inj]; exact hQu_deg
        refine ⟨Q, hQ_ne, hQ_deg, fun z hz ↦ ?_⟩
        obtain ⟨x, hxZ, hxUi, rfl⟩ := hz
        let P_N : MvPolynomial (Fin N) (ULift.{u} ℂ) :=
          MvPolynomial.aeval (Fin.cons (MvPolynomial.X j) (fun r ↦ MvPolynomial.X (I r))) P_u
        have hPN0 : ψ P_N = 0 := by
          have h1 : ∀ q : MvPolynomial (Fin (d - p + 1)) (ULift.{u} ℂ),
              ψ (MvPolynomial.aeval
                (Fin.cons (MvPolynomial.X j) (fun r ↦ MvPolynomial.X (I r))) q) = φ_j q :=
            fun q ↦ by
              induction q using MvPolynomial.induction_on with
              | C c => simp [φ_j]
              | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
              | mul_X p k hp =>
                rw [map_mul, map_mul, map_mul, hp]
                congr 1
                refine Fin.cases ?_ ?_ k <;> simp [φ_j]
          rw [h1 P_u]; exact hPu0
        have hev0 := hψ_eval x hxZ hxUi P_N hPN0
        have hev_Q : (Q.map (MvPolynomial.eval (fun r ↦
            projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x) (I r)))).eval
            (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x) j) =
            evalMvPolyC.{u} (projSpaceOpenChart.{u} N i
              (ComplexPoints.map e.hom e.comm x)) P_N := by
          let v := projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x)
          change ((Q_u.map downPoly).map (MvPolynomial.eval (fun r ↦ v (I r)))).eval (v j) =
            evalMvPolyC.{u} v P_N
          have hmap : ∀ q : MvPolynomial (Fin (d - p + 1)) (ULift.{u} ℂ),
              MvPolynomial.finSuccEquiv ℂ (d - p) (downPoly q) =
                (MvPolynomial.finSuccEquiv (ULift.{u} ℂ) (d - p) q).map downPoly := fun q ↦ by
            induction q using MvPolynomial.induction_on with
            | C c =>
              rw [MvPolynomial.map_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
                MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
              simp [downPoly]
            | add p₁ p₂ hp₁ hp₂ =>
              rw [map_add, map_add, map_add, Polynomial.map_add, hp₁, hp₂]
            | mul_X p k hp =>
              rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
              congr 1
              refine Fin.cases ?_ ?_ k
              · rw [MvPolynomial.map_X, MvPolynomial.finSuccEquiv_X_zero,
                  MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
              · intro r
                rw [MvPolynomial.map_X, MvPolynomial.finSuccEquiv_X_succ,
                  MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
                dsimp only [downPoly]; rw [MvPolynomial.map_X]
          rw [← hmap P_u, eval_finCons_eq_eval_map_finSuccEquiv, hdown_eval]
          have hev_aeval : ∀ q : MvPolynomial (Fin (d - p + 1)) (ULift.{u} ℂ),
              evalMvPolyC.{u} (Fin.cons (v j) (fun r ↦ v (I r))) q =
                evalMvPolyC.{u} v (MvPolynomial.aeval
                  (Fin.cons (MvPolynomial.X j) (fun r ↦ MvPolynomial.X (I r))) q) := fun q ↦ by
            induction q using MvPolynomial.induction_on with
            | C c => simp [evalMvPolyC]
            | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
            | mul_X p k hp =>
              rw [map_mul, map_mul, map_mul, hp]
              congr 1
              refine Fin.cases ?_ ?_ k <;> simp [evalMvPolyC]
          exact hev_aeval P_u
        rw [hev_Q]; exact hev0
      choose Q hQ_ne hQ_deg hQ_van using hdep
      let L : MvPolynomial (Fin (d - p)) ℂ := ∏ j : Fin N, (Q j).leadingCoeff
      have hL_ne : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Polynomial.leadingCoeff_ne_zero.mpr (hQ_ne j)
      let B : ℕ := ∏ j : Fin N, (Q j).natDegree
      refine ⟨L, B, hL_ne, fun w hw ↦ ?_⟩
      have hwj : ∀ j : Fin N, MvPolynomial.eval w (Q j).leadingCoeff ≠ 0 := fun j h0 ↦ hw (by
        dsimp only [L]; rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
      let R_fin : Fin N → Finset ℂ := fun j ↦ ((Q j).map (MvPolynomial.eval w)).roots.toFinset
      have hsub : {z ∈ Z_i | (fun r ↦ z (I r)) = w} ⊆
          (Fintype.piFinset R_fin : Set (Fin N → ℂ)) := by
        intro z ⟨hzZ, hzw⟩
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        have hQj_ne : (Q j).map (MvPolynomial.eval w) ≠ 0 := fun h0 ↦ hwj j (by
          have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (Q j).natDegree) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc; exact hc)
        have hroot : ((Q j).map (MvPolynomial.eval w)).eval (z j) = 0 := by
          rw [← hzw]; exact hQ_van j z hzZ
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQj_ne).mpr hroot)
      refine ⟨(Fintype.piFinset R_fin).finite_toSet.subset hsub, ?_⟩
      calc ({z ∈ Z_i | (fun r ↦ z (I r)) = w}).ncard
          ≤ (Fintype.piFinset R_fin : Set (Fin N → ℂ)).ncard :=
            Set.ncard_le_ncard hsub (Fintype.piFinset R_fin).finite_toSet
        _ = (Fintype.piFinset R_fin).card := Set.ncard_coe_finset _
        _ = ∏ j : Fin N, (R_fin j).card := Fintype.card_piFinset R_fin
        _ ≤ ∏ j : Fin N, (Q j).natDegree :=
            Finset.prod_le_prod fun j _ ↦
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                Polynomial.natDegree_map_le)
    · left
      rw [injective_iff_map_eq_zero] at hinj
      push Not at hinj
      obtain ⟨P_u, hPu0, hPu_ne⟩ := hinj
      refine ⟨downPoly P_u, fun h0 ↦ hPu_ne (hdown_inj (by rw [map_zero]; exact h0)), fun z hz ↦ ?_⟩
      obtain ⟨x, hxZ, hxUi, rfl⟩ := hz
      rw [hdown_eval]
      have hψ0 : ψ (MvPolynomial.rename I P_u) = 0 := hPu0
      have hev := hψ_eval x hxZ hxUi (MvPolynomial.rename I P_u) hψ0
      have heq : ∀ q : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ),
          evalMvPolyC.{u} (fun r ↦
            projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x) (I r)) q =
          evalMvPolyC.{u} (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x))
            (MvPolynomial.rename I q) := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C c => simp [evalMvPolyC]
        | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
        | mul_X p r hp => rw [map_mul, map_mul, map_mul, hp]; simp [evalMvPolyC]
      rw [heq P_u]; exact hev
  · right
    refine ⟨1, 0, one_ne_zero, fun w _ ↦ ?_⟩
    have hempty : {z ∈ Z_i | (fun r ↦ z (I r)) = w} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz, _⟩; exact hZi_ne ⟨z, hz⟩
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

end MeasureZeroAndFiberBound

-- === SECTION 2A: Pointwise Kähler Volume Domination and Z_reg Holomorphic Immersion ===

section PointwiseKahlerDomination

/-- Helper: Fubini–Study Kähler `(1, 1)`-form is pointwise bounded above by the standard Euclidean
Kähler form on `ℂ^N`: `(ω_FS(z)(u, i • u)).re ≤ (ω_std(u, i • u)).re`. -/
lemma fubiniStudyAltForm_kahler_le_stdKahler {N : ℕ} (z u : Fin N → ℂ) :
    (fubiniStudyAltForm z ![u, Complex.I • u]).re ≤
      (stdKahlerAltForm N ![u, Complex.I • u]).re := by
  rw [fubiniStudyAltForm_apply, stdKahlerAltForm_apply, Complex.ofReal_re]
  have hstd : (stdHermitianInner u (Complex.I • u)).im = ∑ k : Fin N, Complex.normSq (u k) := by
    rw [stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
  rw [hstd]
  have hfs_eq : fubiniStudyKahlerForm z u (Complex.I • u) = fubiniStudyForm z u u := by
    have h1 : fubiniStudyForm z u (Complex.I • u) = Complex.I * fubiniStudyForm z u u := by
      dsimp only [fubiniStudyForm]
      simp only [stdHermitianInner_smul_right]; ring
    have h2 : fubiniStudyForm z (Complex.I • u) u = (-Complex.I) * fubiniStudyForm z u u := by
      dsimp only [fubiniStudyForm]
      simp only [stdHermitianInner_smul_left, Complex.star_def, Complex.conj_I]; ring
    dsimp only [fubiniStudyKahlerForm]
    rw [h1, h2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -fubiniStudyForm z u u * hI2
  rw [hfs_eq]
  let Rz : ℝ := ∑ k : Fin N, Complex.normSq (z k)
  let Ru : ℝ := ∑ k : Fin N, Complex.normSq (u k)
  let Ruz : ℝ := Complex.normSq (stdHermitianInner u z)
  have hRz : 0 ≤ Rz := Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have hRu : 0 ≤ Ru := Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have hRuz : 0 ≤ Ruz := Complex.normSq_nonneg _
  have hreal_eq :
      fubiniStudyForm z u u = ((((1 + Rz) * Ru - Ruz) / (1 + Rz) ^ 2 : ℝ) : ℂ) := by
    dsimp only [fubiniStudyForm]
    have hzz : stdHermitianInner z z = (Rz : ℂ) := by
      rw [stdHermitianInner_self]; simp [Rz]
    have huu : stdHermitianInner u u = (Ru : ℂ) := by
      rw [stdHermitianInner_self]; simp [Ru]
    have huz : stdHermitianInner u z * stdHermitianInner z u = (Ruz : ℂ) := by
      rw [← stdHermitianInner_conj_symm u z, Complex.star_def, Complex.mul_conj]
    rw [hzz, huu, huz]; push_cast; rfl
  rw [hreal_eq, Complex.ofReal_re]
  change ((1 + Rz) * Ru - Ruz) / (1 + Rz) ^ 2 ≤ Ru
  have hden : 0 < (1 + Rz) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h1 : 0 ≤ Rz * Ru := mul_nonneg hRz hRu
  have h2 : 0 ≤ Rz ^ 2 * Ru := mul_nonneg (sq_nonneg Rz) hRu
  nlinarith

/-- Helper: quadratic form of `gramMatrix ω₀` equals `(ω₀ ![u, i • u]).re`. -/
private lemma gramMatrix_dotProduct_eq {m : ℕ} (ω₀ : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (x : Fin (2 * m) → ℝ) :
    let u : Fin m → ℂ := ∑ a : Fin (2 * m), x a • stdRealBasis m a
    dotProduct x (gramMatrix ω₀ *ᵥ x) = (ω₀ ![u, Complex.I • u]).re := by
  intro u
  have hI : Complex.I • u = ∑ b : Fin (2 * m), x b • (Complex.I • stdRealBasis m b) := by
    dsimp only [u]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ext k; change Complex.I * ((x b : ℂ) * stdRealBasis m b k) =
      (x b : ℂ) * (Complex.I * stdRealBasis m b k); ring
  have hbilin : ω₀ ![u, Complex.I • u] =
      ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        ((x a * x b : ℝ) : ℂ) * ω₀ ![stdRealBasis m a, Complex.I • stdRealBasis m b] := by
    rw [hI]
    let f₁ : (Fin m → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun v ↦ ω₀ ![v, ∑ b : Fin (2 * m), x b • (Complex.I • stdRealBasis m b)]
        map_add' := fun v₁ v₂ ↦ by
          have h1 : ![v₁ + v₂, ∑ b, x b • (Complex.I • stdRealBasis m b)] =
              Function.update ![v₁, ∑ b, x b • (Complex.I • stdRealBasis m b)] 0 (v₁ + v₂) := by
            funext k; fin_cases k <;> rfl
          rw [h1, ω₀.map_update_add]; congr 1 <;> (congr 1; funext k; fin_cases k <;> rfl)
        map_smul' := fun r v ↦ by
          have h1 : ![r • v, ∑ b, x b • (Complex.I • stdRealBasis m b)] =
              Function.update ![v, ∑ b, x b • (Complex.I • stdRealBasis m b)] 0 (r • v) := by
            funext k; fin_cases k <;> rfl
          rw [h1, ω₀.map_update_smul]; simp only [RingHom.id_apply]
          congr 2; funext k; fin_cases k <;> rfl }
    change f₁ (∑ a, x a • stdRealBasis m a) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
    let f₂ : (Fin m → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun w ↦ ω₀ ![stdRealBasis m a, w]
        map_add' := fun w₁ w₂ ↦ by
          have h1 : ![stdRealBasis m a, w₁ + w₂] =
              Function.update ![stdRealBasis m a, w₁] 1 (w₁ + w₂) := by
            funext k; fin_cases k <;> rfl
          rw [h1, ω₀.map_update_add]; congr 1 <;> (congr 1; funext k; fin_cases k <;> rfl)
        map_smul' := fun r w ↦ by
          have h1 : ![stdRealBasis m a, r • w] =
              Function.update ![stdRealBasis m a, w] 1 (r • w) := by
            funext k; fin_cases k <;> rfl
          rw [h1, ω₀.map_update_smul]; simp only [RingHom.id_apply]
          congr 2; funext k; fin_cases k <;> rfl }
    change x a • f₂ (∑ b, x b • (Complex.I • stdRealBasis m b)) = _
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
    change (x a : ℂ) * ((x b : ℂ) * ω₀ ![stdRealBasis m a, Complex.I • stdRealBasis m b]) = _
    ring
  rw [hbilin, Complex.re_sum]
  dsimp only [dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Helper: `gramMatrix ω₀` is real symmetric (`IsHermitian`) for any real `(1, 1)`-form `ω₀`. -/
private lemma gramMatrix_isHermitian {m : ℕ} (ω₀ : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v]) :
    (gramMatrix ω₀).IsHermitian := by
  ext i j
  change (gramMatrix ω₀ j i) = gramMatrix ω₀ i j
  dsimp only [gramMatrix, Matrix.of_apply]
  have h1 : ω₀ ![stdRealBasis m j, Complex.I • stdRealBasis m i] =
      ω₀ ![Complex.I • stdRealBasis m j, -(stdRealBasis m i)] := by
    rw [← hJ (stdRealBasis m j) (Complex.I • stdRealBasis m i)]
    have hI2 : Complex.I • (Complex.I • stdRealBasis m i) = -(stdRealBasis m i) := by
      ext k; change Complex.I * (Complex.I * stdRealBasis m i k) = -(stdRealBasis m i k)
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI2]
  have h2 : ω₀ ![Complex.I • stdRealBasis m j, -(stdRealBasis m i)] =
      -(ω₀ ![Complex.I • stdRealBasis m j, stdRealBasis m i]) := by
    have hneg : -(stdRealBasis m i) = (-1 : ℝ) • stdRealBasis m i := by simp
    rw [hneg]
    have hu : ![Complex.I • stdRealBasis m j, (-1 : ℝ) • stdRealBasis m i] =
        Function.update ![Complex.I • stdRealBasis m j, stdRealBasis m i] 1
          ((-1 : ℝ) • stdRealBasis m i) := by funext k; fin_cases k <;> rfl
    rw [hu, ω₀.map_update_smul]
    have hback : Function.update ![Complex.I • stdRealBasis m j, stdRealBasis m i] 1
        (stdRealBasis m i) = ![Complex.I • stdRealBasis m j, stdRealBasis m i] := by
      funext k; fin_cases k <;> rfl
    rw [hback]; simp
  have h3 : ω₀ ![Complex.I • stdRealBasis m j, stdRealBasis m i] =
      -(ω₀ ![stdRealBasis m i, Complex.I • stdRealBasis m j]) := by
    have hswap : ![Complex.I • stdRealBasis m j, stdRealBasis m i] =
        ![stdRealBasis m i, Complex.I • stdRealBasis m j] ∘ Equiv.swap 0 1 := by
      funext k; fin_cases k <;> rfl
    rw [hswap]
    exact ω₀.toAlternatingMap.map_swap ![stdRealBasis m i, Complex.I • stdRealBasis m j]
      (by decide : (0 : Fin 2) ≠ 1)
  rw [h1, h2, h3, neg_neg]

/-- **Pointwise Kähler Volume Monotonicity (`volVal_le_of_kahler_le`)**:
if `ω₁, ω₂` are real Kähler-positive `(1, 1)`-forms on `ℂ^m` with
`(ω₁ ![u, i • u]).re ≤ (ω₂ ![u, i • u]).re` for all `u`, then `volVal ω₁ ≤ volVal ω₂`! -/
theorem volVal_le_of_kahler_le {m : ℕ} (ω₁ ω₂ : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal₁ : ∀ u v, (ω₁ ![u, v]).im = 0)
    (hJ₁ : ∀ u v, ω₁ ![Complex.I • u, Complex.I • v] = ω₁ ![u, v])
    (hpos₁ : ∀ u ≠ 0, 0 < (ω₁ ![u, Complex.I • u]).re)
    (hreal₂ : ∀ u v, (ω₂ ![u, v]).im = 0)
    (hJ₂ : ∀ u v, ω₂ ![Complex.I • u, Complex.I • v] = ω₂ ![u, v])
    (hpos₂ : ∀ u ≠ 0, 0 < (ω₂ ![u, Complex.I • u]).re)
    (hle : ∀ u, (ω₁ ![u, Complex.I • u]).re ≤ (ω₂ ![u, Complex.I • u]).re) :
    volVal ω₁ ≤ volVal ω₂ := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₂ hreal₂ hJ₂ hpos₂
  let TR : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hTR_I : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  let ω₁' : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ := ω₁.compContinuousLinearMap TR
  have hreal₁' : ∀ u v, (ω₁' ![u, v]).im = 0 := fun u v ↦ by
    change (ω₁ (TR ∘ ![u, v])).im = 0
    have hcomp : TR ∘ ![u, v] = ![TR u, TR v] := by funext k; fin_cases k <;> rfl
    rw [hcomp]; exact hreal₁ (TR u) (TR v)
  have hJ₁' : ∀ u v, ω₁' ![Complex.I • u, Complex.I • v] = ω₁' ![u, v] := fun u v ↦ by
    change ω₁ (TR ∘ ![Complex.I • u, Complex.I • v]) = ω₁ (TR ∘ ![u, v])
    have h1 : TR ∘ ![Complex.I • u, Complex.I • v] = ![Complex.I • TR u, Complex.I • TR v] := by
      funext k; fin_cases k <;> simp [hTR_I]
    have h2 : TR ∘ ![u, v] = ![TR u, TR v] := by funext k; fin_cases k <;> rfl
    rw [h1, h2]; exact hJ₁ (TR u) (TR v)
  have hpos₁' : ∀ u ≠ 0, 0 < (ω₁' ![u, Complex.I • u]).re := fun u hu ↦ by
    change 0 < (ω₁ (TR ∘ ![u, Complex.I • u])).re
    have h1 : TR ∘ ![u, Complex.I • u] = ![TR u, Complex.I • TR u] := by
      funext k; fin_cases k <;> simp [hTR_I]
    rw [h1]
    exact hpos₁ (TR u) fun h0 ↦ hu (T.injective (h0.trans (map_zero T).symm))
  have hle' : ∀ u, (ω₁' ![u, Complex.I • u]).re ≤ (stdKahlerAltForm m ![u, Complex.I • u]).re :=
    fun u ↦ by
      rw [← hT]
      change (ω₁ (TR ∘ ![u, Complex.I • u])).re ≤ (ω₂ (TR ∘ ![u, Complex.I • u])).re
      have h1 : TR ∘ ![u, Complex.I • u] = ![TR u, Complex.I • TR u] := by
        funext k; fin_cases k <;> simp [hTR_I]
      rw [h1]; exact hle (TR u)
  let G : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := gramMatrix ω₁'
  have hG_herm : G.IsHermitian := gramMatrix_isHermitian ω₁' hJ₁'
  have heig_le : ∀ i : Fin (2 * m), 0 ≤ hG_herm.eigenvalues i ∧ hG_herm.eigenvalues i ≤ 1 := by
    intro i
    let x : Fin (2 * m) → ℝ := (hG_herm.eigenvectorBasis i : EuclideanSpace ℝ (Fin (2 * m)))
    have hx_norm : dotProduct x x = 1 := by
      have h1 : ‖hG_herm.eigenvectorBasis i‖ = 1 := hG_herm.eigenvectorBasis.orthonormal.1 i
      have h2 : inner ℝ (hG_herm.eigenvectorBasis i) (hG_herm.eigenvectorBasis i) = 1 := by
        rw [real_inner_self_eq_norm_sq, h1, one_pow]
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h2
    have hev : hG_herm.eigenvalues i = dotProduct x (G *ᵥ x) := by
      simpa only [RCLike.re_to_real, star_trivial] using hG_herm.eigenvalues_eq i
    rw [hev, gramMatrix_dotProduct_eq]
    let u : Fin m → ℂ := ∑ a : Fin (2 * m), x a • stdRealBasis m a
    change 0 ≤ (ω₁' ![u, Complex.I • u]).re ∧ (ω₁' ![u, Complex.I • u]).re ≤ 1
    constructor
    · by_cases hu : u = 0
      · rw [hu, smul_zero]
        have h0 : ω₁' ![0, 0] = 0 := ω₁'.map_eq_zero_of_eq ![0, 0] (i := 0) (j := 1) rfl (by decide)
        rw [h0, Complex.zero_re]
      · exact (hpos₁' u hu).le
    · calc (ω₁' ![u, Complex.I • u]).re
          ≤ (stdKahlerAltForm m ![u, Complex.I • u]).re := hle' u
        _ = dotProduct x (gramMatrix (stdKahlerAltForm m) *ᵥ x) :=
            (gramMatrix_dotProduct_eq (stdKahlerAltForm m) x).symm
        _ = dotProduct x x := by rw [gramMatrix_stdKahler, Matrix.one_mulVec]
        _ = 1 := hx_norm
  have hdet_le : G.det ≤ 1 := by
    rw [hG_herm.det_eq_prod_eigenvalues]
    have hprod_le : ∀ s : Finset (Fin (2 * m)),
        (∏ i ∈ s, hG_herm.eigenvalues i) ≤ 1 ∧ 0 ≤ ∏ i ∈ s, hG_herm.eigenvalues i := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact ⟨by nlinarith [(heig_le a).1, (heig_le a).2, ih.1, ih.2],
          mul_nonneg (heig_le a).1 ih.2⟩
    exact (hprod_le Finset.univ).1
  have hdet_eq : G.det = (volVal ω₁') ^ 2 :=
    (det_gramMatrix_eq_volVal_sq_and_pos ω₁' hreal₁' hJ₁' hpos₁').1
  have hvol₁'_pos : 0 < volVal ω₁' := (kahlerTwoForm_volume_pos ω₁' hreal₁' hJ₁' hpos₁').2
  have hvol₁'_le : volVal ω₁' ≤ 1 := by nlinarith
  have hvol_rel : ∀ ω₀ : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ,
      volVal (ω₀.compContinuousLinearMap TR) = LinearMap.det TR.toLinearMap * volVal ω₀ :=
    fun ω₀ ↦ by
      dsimp only [volVal]
      rw [volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        topAlt_compCLM_stdRealBasis]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hvol₂_eq : LinearMap.det TR.toLinearMap * volVal ω₂ = 1 := by
    have h1 := hvol_rel ω₂
    rw [hT] at h1
    have hstd1 : volVal (stdKahlerAltForm m) = 1 := by
      dsimp only [volVal]; rw [volForm_stdKahler_basis, Complex.one_re]
    rw [hstd1] at h1; exact h1.symm
  have hdetTR_pos : 0 < LinearMap.det TR.toLinearMap := by
    have hvol₂_pos : 0 < volVal ω₂ := (kahlerTwoForm_volume_pos ω₂ hreal₂ hJ₂ hpos₂).2
    nlinarith
  have hvol₁_eq : volVal ω₁' = LinearMap.det TR.toLinearMap * volVal ω₁ := hvol_rel ω₁
  nlinarith

/-- Helper: two alternating forms on `Fin N → ℂ` agree iff they agree on all tuples of
`stdRealBasis N`. -/
private lemma altMap_ext_stdRealBasis {N k : ℕ}
    {α β : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : ∀ v : Fin k → Fin (2 * N), α (stdRealBasis N ∘ v) = β (stdRealBasis N ∘ v)) :
    α = β := by
  ext u
  let b := stdRealBasis N
  have hu : u = fun r ↦ ∑ a : Fin (2 * N), b.repr (u r) a • b a :=
    funext fun r ↦ (b.sum_repr (u r)).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  change α.toMultilinearMap (fun r ↦ ∑ a : Fin (2 * N), b.repr (u r) a • b a) =
    β.toMultilinearMap (fun r ↦ ∑ a : Fin (2 * N), b.repr (u r) a • b a)
  rw [α.toMultilinearMap.map_sum_finset, β.toMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change α (fun r ↦ b.repr (u r) (v r) • b (v r)) = β (fun r ↦ b.repr (u r) (v r) • b (v r))
  rw [α.map_smul_univ, β.map_smul_univ]
  exact congrArg ((∏ r : Fin k, b.repr (u r) (v r)) • ·) (h v)

/-- Coordinate projection `π_I : (Fin N → ℂ) →L[ℝ] (Fin m → ℂ)` for `I : Fin m ↪o Fin N`. -/
def coordProjCLM {m N : ℕ} (I : Fin m ↪o Fin N) : (Fin N → ℂ) →L[ℝ] (Fin m → ℂ) :=
  (ContinuousLinearMap.pi fun r : Fin m ↦ ContinuousLinearMap.proj (R := ℂ) (I r)).restrictScalars ℝ

lemma coordProjCLM_apply {m N : ℕ} (I : Fin m ↪o Fin N) (z : Fin N → ℂ) (r : Fin m) :
    coordProjCLM I z r = z (I r) := rfl

lemma coordProjCLM_I_smul {m N : ℕ} (I : Fin m ↪o Fin N) (z : Fin N → ℂ) :
    coordProjCLM I (Complex.I • z) = Complex.I • coordProjCLM I z := rfl

/-- **Exact Euclidean Kähler Power Decomposition**
(`stdKahlerAltForm_power_div_fact_eq_sum_coordProj`):
`ω_std^m / m! = ∑_{I : Fin m ↪o Fin N} π_I^* (volForm ω_std_m)` on `ℂ^N`! -/
theorem stdKahlerAltForm_power_div_fact_eq_sum_coordProj (m N : ℕ) :
    ((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm N) m =
      ∑ I : Fin m ↪o Fin N,
        (volForm (stdKahlerAltForm m)).compContinuousLinearMap (coordProjCLM I) := by
  classical
  apply altMap_ext_stdRealBasis
  intro v
  have hproj_basis : ∀ (I : Fin m ↪o Fin N) (c : Fin (2 * N)),
      coordProjCLM I (stdRealBasis N c) =
        if h : ∃ r : Fin m, I r = ⟨c.val / 2, by omega⟩ then
          stdRealBasis m ⟨2 * h.choose.val + c.val % 2, by have := h.choose.isLt; omega⟩
        else 0 := fun I c ↦ by
    let jc : Fin N := ⟨c.val / 2, by omega⟩
    have hc_eq : stdRealBasis N c =
        if c.val % 2 = 0 then Pi.single jc (1 : ℂ) else Pi.single jc Complex.I := by
      by_cases hp : c.val % 2 = 0
      · simp only [hp, ↓reduceIte]
        have h1 : c = ⟨2 * jc.val, by omega⟩ := Fin.ext (by dsimp [jc]; omega)
        rw [h1, stdRealBasis_even]
      · simp only [hp, ↓reduceIte]
        have h1 : c = ⟨2 * jc.val + 1, by omega⟩ := Fin.ext (by dsimp [jc]; omega)
        rw [h1, stdRealBasis_odd]
    rw [hc_eq]
    split_ifs with h_par h_ex h_ex
    · have hr := h_ex.choose_spec
      have hstd : stdRealBasis m ⟨2 * h_ex.choose.val + c.val % 2,
          by have := h_ex.choose.isLt; omega⟩ = Pi.single h_ex.choose (1 : ℂ) := by
        have h1 : (⟨2 * h_ex.choose.val + c.val % 2, by have := h_ex.choose.isLt; omega⟩ :
            Fin (2 * m)) = ⟨2 * h_ex.choose.val, by have := h_ex.choose.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, stdRealBasis_even]
      rw [hstd]; funext r; rw [coordProjCLM_apply]
      by_cases hrr : r = h_ex.choose
      · subst hrr; simp [hr, jc]
      · have hne : I r ≠ jc := fun heq ↦ hrr (I.injective (heq.trans hr.symm))
        simp [hrr, hne]
    · funext r; rw [coordProjCLM_apply]
      have hne : I r ≠ jc := fun heq ↦ h_ex ⟨r, heq⟩
      simp [hne]
    · have hr := h_ex.choose_spec
      have hstd : stdRealBasis m ⟨2 * h_ex.choose.val + c.val % 2,
          by have := h_ex.choose.isLt; omega⟩ = Pi.single h_ex.choose Complex.I := by
        have h1 : (⟨2 * h_ex.choose.val + c.val % 2, by have := h_ex.choose.isLt; omega⟩ :
            Fin (2 * m)) = ⟨2 * h_ex.choose.val + 1, by have := h_ex.choose.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, stdRealBasis_odd]
      rw [hstd]; funext r; rw [coordProjCLM_apply]
      by_cases hrr : r = h_ex.choose
      · subst hrr; simp [hr, jc]
      · have hne : I r ≠ jc := fun heq ↦ hrr (I.injective (heq.trans hr.symm))
        simp [hrr, hne]
    · funext r; rw [coordProjCLM_apply]
      have hne : I r ≠ jc := fun heq ↦ h_ex ⟨r, heq⟩
      simp [hne]
  by_cases hinj : Function.Injective v
  · by_cases hpaired : ∀ a : Fin (2 * m), pairMate (v a) ∈ Set.range v
    · let S : Finset (Fin N) :=
        Finset.univ.image (fun a : Fin (2 * m) ↦ (⟨(v a).val / 2, by omega⟩ : Fin N))
      have hbij_card : 2 * S.card = 2 * m := by
        let T : Finset (Fin (2 * N)) :=
          Finset.univ.filter fun c ↦ (⟨c.val / 2, by omega⟩ : Fin N) ∈ S
        have hT_eq : T = Finset.univ.image v := by
          ext c; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S]
          constructor
          · rintro ⟨a, ha⟩
            by_cases hpar : c.val % 2 = (v a).val % 2
            · refine ⟨a, Fin.ext ?_⟩
              have hdiv : (v a).val / 2 = c.val / 2 := congrArg Fin.val ha
              omega
            · obtain ⟨b, hb⟩ := hpaired a
              refine ⟨b, ?_⟩
              rw [hb]; ext; dsimp only [pairMate]
              have hdiv : (v a).val / 2 = c.val / 2 := congrArg Fin.val ha
              omega
          · rintro ⟨a, ha⟩; exact ⟨a, Fin.ext (by dsimp; rw [ha])⟩
        have hT_card1 : T.card = 2 * m := by
          rw [hT_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hT_card2 : T.card = 2 * S.card := by
          let eT : Fin 2 × S ≃ T :=
            { toFun := fun ⟨k, ⟨j, hj⟩⟩ ↦
                ⟨⟨2 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩, by
                  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hdiv : (2 * j.val + k.val) / 2 = j.val := by have := k.isLt; omega
                  convert hj using 1; exact Fin.ext hdiv⟩
              invFun := fun ⟨c, hc⟩ ↦
                (⟨c.val % 2, Nat.mod_lt _ (by omega)⟩,
                  ⟨⟨c.val / 2, by omega⟩, (Finset.mem_filter.mp hc).2⟩)
              left_inv := fun ⟨k, ⟨j, hj⟩⟩ ↦ by
                ext
                · dsimp; have := k.isLt; omega
                · dsimp; have := k.isLt; omega
              right_inv := fun ⟨c, hc⟩ ↦ by ext; dsimp; omega }
          have hc := Fintype.card_congr eT
          simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hc
          exact hc.symm
        omega
      have hS_card : S.card = m := by omega
      let I₀ : Fin m ↪o Fin N := S.orderEmbOfFin hS_card
      let w₀ : Fin (2 * m) → Fin (2 * N) := fun i ↦
        ⟨2 * (I₀ ⟨i.val / 2, by omega⟩).val + i.val % 2,
          by have := (I₀ ⟨i.val / 2, by omega⟩).isLt; omega⟩
      have hw₀_inj : Function.Injective w₀ := fun a b hab ↦ by
        have hv := congrArg Fin.val hab
        dsimp only [w₀] at hv
        have hdiv : (I₀ ⟨a.val / 2, by omega⟩).val = (I₀ ⟨b.val / 2, by omega⟩).val := by omega
        have hmod : a.val % 2 = b.val % 2 := by omega
        have hidx := I₀.injective (Fin.ext hdiv)
        have hq : a.val / 2 = b.val / 2 := congrArg Fin.val hidx
        exact Fin.ext (by omega)
      have hmem_w₀ : ∀ a : Fin (2 * m), ∃ i : Fin (2 * m), w₀ i = v a := fun a ↦ by
        have hmemS : (⟨(v a).val / 2, by omega⟩ : Fin N) ∈ S :=
          Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        have hrng : (⟨(v a).val / 2, by omega⟩ : Fin N) ∈ Set.range I₀ := by
          rw [Finset.range_orderEmbOfFin]; exact hmemS
        obtain ⟨r, hr⟩ := hrng
        refine ⟨⟨2 * r.val + (v a).val % 2, by have := r.isLt; omega⟩, ?_⟩
        ext; dsimp only [w₀]
        have hdiv : (2 * r.val + (v a).val % 2) / 2 = r.val := by omega
        have hmod : (2 * r.val + (v a).val % 2) % 2 = (v a).val % 2 := by omega
        have hr' : I₀ ⟨(2 * r.val + (v a).val % 2) / 2, by omega⟩ = ⟨(v a).val / 2, by omega⟩ := by
          convert hr using 2; exact Fin.ext hdiv
        have hval := congrArg Fin.val hr'
        dsimp at hval; omega
      let f_inv : Fin (2 * m) → Fin (2 * m) := fun a ↦ (hmem_w₀ a).choose
      have hf_spec : ∀ a, w₀ (f_inv a) = v a := fun a ↦ (hmem_w₀ a).choose_spec
      have hf_inj : Function.Injective f_inv := fun a b hab ↦
        hinj (by rw [← hf_spec a, ← hf_spec b, hab])
      let σ : Equiv.Perm (Fin (2 * m)) :=
        Equiv.ofBijective f_inv (Finite.injective_iff_bijective.mp hf_inj)
      have hv_eq : stdRealBasis N ∘ v = (stdRealBasis N ∘ w₀) ∘ σ :=
        funext fun a ↦ congrArg (stdRealBasis N) (hf_spec a).symm
      rw [hv_eq]
      change ((((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm N) m).toAlternatingMap)
          ((stdRealBasis N ∘ w₀) ∘ σ) =
        ((∑ I : Fin m ↪o Fin N,
          (volForm (stdKahlerAltForm m)).compContinuousLinearMap (coordProjCLM I)).toAlternatingMap)
          ((stdRealBasis N ∘ w₀) ∘ σ)
      rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
      congr 1
      change (((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm N) m)
          (stdRealBasis N ∘ w₀) =
        (∑ I : Fin m ↪o Fin N,
          (volForm (stdKahlerAltForm m)).compContinuousLinearMap (coordProjCLM I))
          (stdRealBasis N ∘ w₀)
      have hpow_w₀ : altTwoFormPower (stdKahlerAltForm N) m (stdRealBasis N ∘ w₀) =
          (m.factorial : ℂ) := altTwoFormPower_stdKahler_basis I₀ I₀.injective
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hpow_w₀,
        inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m),
        ContinuousAlternatingMap.sum_apply]
      rw [Finset.sum_eq_single I₀]
      · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have harg : coordProjCLM I₀ ∘ (stdRealBasis N ∘ w₀) = stdRealBasis m := by
          funext i
          change coordProjCLM I₀ (stdRealBasis N (w₀ i)) = stdRealBasis m i
          rw [hproj_basis]
          have hex : ∃ r : Fin m, I₀ r = ⟨(w₀ i).val / 2, by omega⟩ := by
            refine ⟨⟨i.val / 2, by omega⟩, Fin.ext ?_⟩
            dsimp only [w₀]; omega
          simp only [hex, ↓reduceDIte]
          congr 1; apply Fin.ext
          have hr_eq : hex.choose = ⟨i.val / 2, by omega⟩ :=
            I₀.injective (hex.choose_spec.trans (Fin.ext (by dsimp only [w₀]; omega)))
          have hv := congrArg Fin.val hr_eq
          dsimp only [w₀] at hv ⊢
          omega
        rw [harg, volForm_stdKahler_basis]
      · intro I _ hne
        have hex : ∃ r : Fin m, I₀ r ∉ Set.range I := by
          by_contra hall
          push Not at hall
          have hsub : Set.range I₀ ⊆ Set.range I := by
            rintro _ ⟨r, rfl⟩; exact hall r
          have hfin : (Finset.univ.image I₀) ⊆ (Finset.univ.image I) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
            rcases hsub ⟨r, rfl⟩ with ⟨s, hs⟩
            exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
          have hcard : (Finset.univ.image I₀).card = (Finset.univ.image I).card := by
            rw [Finset.card_image_of_injective _ I₀.injective,
              Finset.card_image_of_injective _ I.injective]
          have heq_s : Finset.univ.image I₀ = Finset.univ.image I :=
            Finset.eq_of_subset_of_card_le hfin hcard.ge
          have heq_emb : I₀ = I := by
            have h1 : I₀ = (Finset.univ.image I₀).orderEmbOfFin
                (by rw [Finset.card_image_of_injective _ I₀.injective, Finset.card_univ,
                  Fintype.card_fin]) :=
              Finset.orderEmbOfFin_unique' _
                (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have h2 : I = (Finset.univ.image I).orderEmbOfFin
                (by rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ,
                  Fintype.card_fin]) :=
              Finset.orderEmbOfFin_unique' _
                (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            rw [h1, h2]; congr 1
          exact hne heq_emb.symm
        obtain ⟨r, hr⟩ := hex
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        let i₀ : Fin (2 * m) := ⟨2 * r.val, by have := r.isLt; omega⟩
        have hzero : (coordProjCLM I ∘ (stdRealBasis N ∘ w₀)) i₀ = 0 := by
          change coordProjCLM I (stdRealBasis N (w₀ i₀)) = 0
          rw [hproj_basis]
          have hno : ¬ ∃ s : Fin m, I s = ⟨(w₀ i₀).val / 2, by omega⟩ := by
            rintro ⟨s, hs⟩
            apply hr; refine ⟨s, hs.trans (Fin.ext ?_)⟩
            have hr2 : (⟨2 * r.val / 2, by have := r.isLt; omega⟩ : Fin m) = r :=
              Fin.ext (by dsimp; omega)
            dsimp only [w₀, i₀]; rw [hr2]; omega
          simp [hno]
        exact (volForm (stdKahlerAltForm m)).map_coord_zero i₀ hzero
      · intro hnot; exact (hnot (Finset.mem_univ I₀)).elim
    · push Not at hpaired
      obtain ⟨a₀, ha₀⟩ := hpaired
      rw [ContinuousAlternatingMap.smul_apply,
        altTwoFormPower_stdKahler_eq_zero_of_unpaired v a₀ ha₀, smul_zero,
        ContinuousAlternatingMap.sum_apply]
      symm; refine Finset.sum_eq_zero fun I _ ↦ ?_
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      by_cases hall : ∀ b : Fin (2 * m), ∃ r : Fin m, I r = ⟨(v b).val / 2, by omega⟩
      · exfalso
        let T : Finset (Fin (2 * N)) :=
          Finset.univ.filter fun c ↦ (⟨c.val / 2, by omega⟩ : Fin N) ∈ Set.range I
        have hsub : Finset.univ.image v ⊆ T := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨b, _, rfl⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hall b
        have hT_card : T.card = 2 * m := by
          let eT : Fin 2 × Fin m ≃ T :=
            { toFun := fun ⟨k, r⟩ ↦
                ⟨⟨2 * (I r).val + k.val, by have := (I r).isLt; have := k.isLt; omega⟩, by
                  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨r, Fin.ext ?_⟩; dsimp; have := k.isLt; omega⟩
              invFun := fun ⟨c, hc⟩ ↦
                (⟨c.val % 2, Nat.mod_lt _ (by omega)⟩, (Finset.mem_filter.mp hc).2.choose)
              left_inv := fun ⟨k, r⟩ ↦ by
                have hc_mem : (⟨2 * (I r).val + k.val,
                    by have := (I r).isLt; have := k.isLt; omega⟩ : Fin (2 * N)) ∈ T := by
                  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨r, Fin.ext ?_⟩; dsimp; have := k.isLt; omega
                ext
                · dsimp; have := k.isLt; omega
                · have hspec : I (Finset.mem_filter.mp hc_mem).2.choose =
                      ⟨(2 * (I r).val + k.val) / 2,
                        by have := (I r).isLt; have := k.isLt; omega⟩ :=
                    (Finset.mem_filter.mp hc_mem).2.choose_spec
                  have hdiv : (⟨(2 * (I r).val + k.val) / 2,
                      by have := (I r).isLt; have := k.isLt; omega⟩ : Fin N) = I r :=
                    Fin.ext (by dsimp; have := k.isLt; omega)
                  exact congrArg Fin.val (I.injective (hspec.trans hdiv))
              right_inv := fun ⟨c, hc⟩ ↦ by
                ext; dsimp
                have hspec := (Finset.mem_filter.mp hc).2.choose_spec
                have hv := congrArg Fin.val hspec
                dsimp at hv; omega }
          have hc := Fintype.card_congr eT
          simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hc
          exact hc.symm
        have himg_card : (Finset.univ.image v).card = 2 * m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have heq : Finset.univ.image v = T :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hpm_T : pairMate (v a₀) ∈ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨r, hr⟩ := hall a₀
          refine ⟨r, hr.trans (Fin.ext ?_)⟩
          exact (pairMate_div_two (v a₀)).symm
        rw [← heq, Finset.mem_image] at hpm_T
        obtain ⟨b, -, hb⟩ := hpm_T
        exact ha₀ ⟨b, hb⟩
      · push Not at hall
        obtain ⟨b₀, hb₀⟩ := hall
        have hzero : (coordProjCLM I ∘ (stdRealBasis N ∘ v)) b₀ = 0 := by
          change coordProjCLM I (stdRealBasis N (v b₀)) = 0
          rw [hproj_basis]
          have hno : ¬ ∃ r : Fin m, I r = ⟨(v b₀).val / 2, by omega⟩ := by
            rintro ⟨r, hr⟩; exact hb₀ r hr
          simp [hno]
        exact (volForm (stdKahlerAltForm m)).map_coord_zero b₀ hzero
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hEq : (stdRealBasis N ∘ v) a = (stdRealBasis N ∘ v) b := congrArg (stdRealBasis N) hab
    rw [ContinuousAlternatingMap.map_eq_zero_of_eq _ (stdRealBasis N ∘ v) hEq hne,
      ContinuousAlternatingMap.map_eq_zero_of_eq _ (stdRealBasis N ∘ v) hEq hne]

/-- **Pullback Volume Formula for the Euclidean Kähler Form**:
for any `ℂ`-linear map `L : ℂ^m →L[ℝ] ℂ^N`,
`volVal (L^* ω_std_N) = ∑_{I : Fin m ↪o Fin N} |det_ℝ (π_I ∘ L)|`! -/
theorem volVal_stdKahler_pullback_eq_sum_coordProj {m N : ℕ}
    (L : (Fin m → ℂ) →L[ℝ] (Fin N → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    volVal ((stdKahlerAltForm N).compContinuousLinearMap L) =
      ∑ I : Fin m ↪o Fin N, |LinearMap.det ((coordProjCLM I).comp L).toLinearMap| := by
  dsimp only [volVal, volForm]
  rw [← altTwoFormPower_compCLM]
  change ((((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm N) m).compContinuousLinearMap
    L (stdRealBasis m)).re = _
  rw [stdKahlerAltForm_power_div_fact_eq_sum_coordProj]
  have hsum_clm :
      (∑ I : Fin m ↪o Fin N,
        (volForm (stdKahlerAltForm m)).compContinuousLinearMap (coordProjCLM I)
        ).compContinuousLinearMap L (stdRealBasis m) =
      ∑ I : Fin m ↪o Fin N,
        (volForm (stdKahlerAltForm m)).compContinuousLinearMap ((coordProjCLM I).comp L)
          (stdRealBasis m) := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun I _ ↦ rfl
  rw [hsum_clm, Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, topAlt_compCLM_stdRealBasis,
    volForm_stdKahler_basis, mul_one, Complex.ofReal_re]
  let A : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v ↦ (coordProjCLM I).comp L v
      map_add' := fun u v ↦ map_add ((coordProjCLM I).comp L) u v
      map_smul' := fun c v ↦ by
        have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
          ext k; change c * v k = (c.re : ℂ) * v k + (c.im : ℂ) * (Complex.I * v k)
          conv_lhs => rw [(Complex.re_add_im c).symm]
          ring
        rw [hc, map_add, map_smul, map_smul]
        change (c.re : ℝ) • coordProjCLM I (L v) + (c.im : ℝ) • coordProjCLM I (L (Complex.I • v)) =
          c • coordProjCLM I (L v)
        rw [hL_I, coordProjCLM_I_smul]
        ext k
        change (c.re : ℂ) * coordProjCLM I (L v) k +
          (c.im : ℂ) * (Complex.I * coordProjCLM I (L v) k) = c * coordProjCLM I (L v) k
        conv_rhs => rw [(Complex.re_add_im c).symm]
        ring }
  have hdet_nn : 0 ≤ LinearMap.det ((coordProjCLM I).comp L).toLinearMap :=
    det_restrictScalars_complex_nonneg A
  exact (abs_of_nonneg hdet_nn).symm

/-- **Master Pointwise Fubini–Study Volume Upper Bound**:
for any injective `ℂ`-linear map `L : ℂ^m →L[ℝ] ℂ^N` and any `z : Fin N → ℂ`,
`volVal (L^* ω_FS(z)) ≤ ∑_{I : Fin m ↪o Fin N} |det_ℝ (π_I ∘ L)|`! -/
theorem volVal_fubiniStudy_pullback_le_sum_coordProj {m N : ℕ}
    (z : Fin N → ℂ) (L : (Fin m → ℂ) →L[ℝ] (Fin N → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v)
    (hL_inj : Function.Injective L) :
    volVal ((fubiniStudyAltForm z).compContinuousLinearMap L) ≤
      ∑ I : Fin m ↪o Fin N, |LinearMap.det ((coordProjCLM I).comp L).toLinearMap| := by
  rw [← volVal_stdKahler_pullback_eq_sum_coordProj L hL_I]
  have hcomp : ∀ u v, L ∘ ![u, v] = ![L u, L v] := fun u v ↦ by funext k; fin_cases k <;> rfl
  refine volVal_le_of_kahler_le _ _
    (fun u v ↦ by
      change (fubiniStudyAltForm z (L ∘ ![u, v])).im = 0
      rw [hcomp, fubiniStudyAltForm_apply]; exact fubiniStudyKahlerForm_im_eq_zero _ _ _)
    (fun u v ↦ by
      change fubiniStudyAltForm z (L ∘ ![Complex.I • u, Complex.I • v]) =
        fubiniStudyAltForm z (L ∘ ![u, v])
      rw [hcomp, hcomp, hL_I, hL_I, fubiniStudyAltForm_apply, fubiniStudyAltForm_apply]
      exact (fubiniStudyKahlerForm_properties z (L u) (L v)).2.1)
    (fun u hu ↦ by
      change 0 < (fubiniStudyAltForm z (L ∘ ![u, Complex.I • u])).re
      rw [hcomp, hL_I, fubiniStudyAltForm_apply]
      exact (fubiniStudyKahlerForm_properties z (L u) (L u)).2.2
        fun h0 ↦ hu (hL_inj (h0.trans (map_zero L).symm)))
    (fun u v ↦ by
      change (stdKahlerAltForm N (L ∘ ![u, v])).im = 0
      rw [hcomp, stdKahlerAltForm_apply, Complex.ofReal_im])
    (fun u v ↦ by
      change stdKahlerAltForm N (L ∘ ![Complex.I • u, Complex.I • v]) =
        stdKahlerAltForm N (L ∘ ![u, v])
      rw [hcomp, hcomp, hL_I, hL_I, stdKahlerAltForm_apply, stdKahlerAltForm_apply,
        stdHermitianInner_smul_left, stdHermitianInner_smul_right, Complex.star_def,
        Complex.conj_I]
      have hI : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [← mul_assoc, hI, one_mul])
    (fun u hu ↦ by
      change 0 < (stdKahlerAltForm N (L ∘ ![u, Complex.I • u])).re
      rw [hcomp, hL_I, stdKahlerAltForm_apply, Complex.ofReal_re,
        stdHermitianInner_smul_right, stdHermitianInner_self]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      rw [Complex.re_sum]
      have hne : L u ≠ 0 := fun h0 ↦ hu (hL_inj (h0.trans (map_zero L).symm))
      have hex : ∃ k : Fin N, L u k ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex
      have hpos : 0 < Complex.normSq (L u k₀) := Complex.normSq_pos.mpr hk₀
      calc (0 : ℝ) < Complex.normSq (L u k₀) := hpos
        _ ≤ ∑ k : Fin N, Complex.normSq (L u k) :=
            Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k₀)
        _ = ∑ k : Fin N, ((Complex.normSq (L u k) : ℂ)).re :=
            Finset.sum_congr rfl fun k _ ↦ (Complex.ofReal_re _).symm)
    (fun u ↦ by
      change (fubiniStudyAltForm z (L ∘ ![u, Complex.I • u])).re ≤
        (stdKahlerAltForm N (L ∘ ![u, Complex.I • u])).re
      rw [hcomp, hL_I]
      exact fubiniStudyAltForm_kahler_le_stdKahler z (L u))

/-- **Universal Pointwise Cauchy–Schwarz Bound for Pullbacks Along `ℂ`-Linear Immersions**:
given real Kähler-positive `ω_X` on `ℂ^d`, an injective `ℂ`-linear `L : ℂ^m → ℂ^d`, and ANY
`k`-form `α` on `ℂ^d`, if `S : ℂ^m ≃ₗ[ℂ] ℂ^m` unitarily diagonalizes `L^* ω_X`, then on every
basis tuple `σ : Fin k → Fin (2 * m)`:
`‖(S^* (L^* α)) (stdRealBasis m ∘ σ)‖^2 ≤ (k!) * (altInner ω_X k α (conjAltForm α)).re`! -/
theorem pullback_altForm_norm_sq_le_altInner {m d k : ℕ}
    (ωX : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ωX ![u, v]).im = 0)
    (hJ : ∀ u v, ωX ![Complex.I • u, Complex.I • v] = ωX ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ωX ![u, Complex.I • u]).re)
    (L : (Fin m → ℂ) →L[ℝ] (Fin d → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v)
    (S : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))
    (hS : (ωX.compContinuousLinearMap L).compContinuousLinearMap
        (S.toLinearMap.restrictScalars ℝ).toContinuousLinearMap = stdKahlerAltForm m)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (σ : Fin k → Fin (2 * m)) :
    let SR : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
      (S.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    ‖(α.compContinuousLinearMap (L.comp SR)) (stdRealBasis m ∘ σ)‖ ^ 2 ≤
      (k.factorial : ℝ) * (altInner ωX k α (conjAltForm α)).re := by
  intro SR
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ωX hreal hJ hpos
  let TR : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let TRinv : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (T.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hTR_I : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := by
    have h1 : LinearMap.det TR.toLinearMap = Complex.normSq (LinearMap.det T.toLinearMap) :=
      det_restrictScalars_complex T.toLinearMap
    rw [h1]
    have hT_ne : LinearMap.det T.toLinearMap ≠ 0 := by
      intro h0
      have hcomp_id : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ T.symm_apply_apply v
      have hmul := congrArg LinearMap.det hcomp_id
      rw [LinearMap.det_comp, LinearMap.det_id, h0, mul_zero] at hmul
      exact zero_ne_one hmul
    exact (Complex.normSq_pos.mpr hT_ne).ne'
  let α' : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := α.compContinuousLinearMap TR
  let U : (Fin m → ℂ) →L[ℝ] (Fin d → ℂ) := TRinv.comp (L.comp SR)
  have hU_I : ∀ v, U (Complex.I • v) = Complex.I • U v := fun v ↦ by
    change T.symm (L (S (Complex.I • v))) = Complex.I • T.symm (L (S v))
    rw [S.map_smul, hL_I, T.symm.map_smul]
  have hTU : TR.comp U = L.comp SR := by
    apply ContinuousLinearMap.ext; intro v
    change T (T.symm (L (S v))) = L (S v); exact T.apply_symm_apply _
  have hU_kahler : (stdKahlerAltForm d).compContinuousLinearMap U = stdKahlerAltForm m := by
    rw [← hT]
    ext v
    change ωX (TR ∘ (U ∘ v)) = stdKahlerAltForm m v
    have hc : TR ∘ (U ∘ v) = (L.comp SR) ∘ v := by
      funext r; change (TR.comp U) (v r) = (L.comp SR) (v r); rw [hTU]
    rw [hc, ← hS]; rfl
  let bd := stdRealBasis d
  let A : Fin (2 * d) → Fin (2 * m) → ℝ := fun a b ↦ bd.repr (U (stdRealBasis m b)) a
  have hcol : ∀ b : Fin (2 * m), ∑ a : Fin (2 * d), (A a b) ^ 2 = 1 := fun b ↦ by
    have hu : U (stdRealBasis m b) = ∑ a : Fin (2 * d), A a b • bd a :=
      (bd.sum_repr (U (stdRealBasis m b))).symm
    have h1 := gramMatrix_dotProduct_eq (stdKahlerAltForm d) (fun a ↦ A a b)
    rw [gramMatrix_stdKahler, Matrix.one_mulVec] at h1
    have hdot : dotProduct (fun a ↦ A a b) (fun a ↦ A a b) = ∑ a : Fin (2 * d), (A a b) ^ 2 := by
      dsimp only [dotProduct]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hdot, ← hu] at h1
    rw [h1]
    have h2 : (stdKahlerAltForm d ![U (stdRealBasis m b), Complex.I • U (stdRealBasis m b)]).re =
        (stdKahlerAltForm m ![stdRealBasis m b, Complex.I • stdRealBasis m b]).re := by
      rw [← hU_kahler]
      change _ = (stdKahlerAltForm d (U ∘ ![stdRealBasis m b, Complex.I • stdRealBasis m b])).re
      have hc : U ∘ ![stdRealBasis m b, Complex.I • stdRealBasis m b] =
          ![U (stdRealBasis m b), Complex.I • U (stdRealBasis m b)] := by
        funext r; fin_cases r <;> simp [hU_I]
      rw [hc]
    rw [h2]
    have h3 : (stdKahlerAltForm m ![stdRealBasis m b, Complex.I • stdRealBasis m b]).re =
        gramMatrix (stdKahlerAltForm m) b b := rfl
    rw [h3, gramMatrix_stdKahler, Matrix.one_apply_eq]
  have hexp : (α.compContinuousLinearMap (L.comp SR)) (stdRealBasis m ∘ σ) =
      ∑ τ : Fin k → Fin (2 * d),
        ((∏ r : Fin k, A (τ r) (σ r) : ℝ) : ℂ) * α' (bd ∘ τ) := by
    have h1 : (α.compContinuousLinearMap (L.comp SR)) (stdRealBasis m ∘ σ) =
        α' (U ∘ (stdRealBasis m ∘ σ)) := by
      change α ((L.comp SR) ∘ (stdRealBasis m ∘ σ)) = α (TR ∘ (U ∘ (stdRealBasis m ∘ σ)))
      congr 1; funext r; change (L.comp SR) _ = (TR.comp U) _; rw [hTU]
    rw [h1]
    have hu : U ∘ (stdRealBasis m ∘ σ) = fun r ↦ ∑ a : Fin (2 * d), A a (σ r) • bd a :=
      funext fun r ↦ (bd.sum_repr (U (stdRealBasis m (σ r)))).symm
    conv_lhs => rw [hu]
    change α'.toMultilinearMap (fun r ↦ ∑ a : Fin (2 * d), A a (σ r) • bd a) = _
    rw [α'.toMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change α' (fun r ↦ A (τ r) (σ r) • bd (τ r)) = _
    rw [α'.map_smul_univ, Complex.real_smul]; rfl
  have hnorm_le : ‖(α.compContinuousLinearMap (L.comp SR)) (stdRealBasis m ∘ σ)‖ ≤
      ∑ τ : Fin k → Fin (2 * d), |∏ r : Fin k, A (τ r) (σ r)| * ‖α' (bd ∘ τ)‖ := by
    rw [hexp]
    calc ‖∑ τ : Fin k → Fin (2 * d), ((∏ r : Fin k, A (τ r) (σ r) : ℝ) : ℂ) * α' (bd ∘ τ)‖
        ≤ ∑ τ : Fin k → Fin (2 * d), ‖((∏ r : Fin k, A (τ r) (σ r) : ℝ) : ℂ) * α' (bd ∘ τ)‖ :=
          norm_sum_le _ _
      _ = ∑ τ : Fin k → Fin (2 * d), |∏ r : Fin k, A (τ r) (σ r)| * ‖α' (bd ∘ τ)‖ := by
          refine Finset.sum_congr rfl fun τ _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun τ : Fin k → Fin (2 * d) ↦ |∏ r : Fin k, A (τ r) (σ r)|)
    (fun τ : Fin k → Fin (2 * d) ↦ ‖α' (bd ∘ τ)‖)
  have hsumA : ∑ τ : Fin k → Fin (2 * d), |∏ r : Fin k, A (τ r) (σ r)| ^ 2 = 1 := by
    have hsq : ∀ τ : Fin k → Fin (2 * d),
        |∏ r : Fin k, A (τ r) (σ r)| ^ 2 = ∏ r : Fin k, (A (τ r) (σ r)) ^ 2 := fun τ ↦ by
      rw [sq_abs, Finset.prod_pow]
    simp_rw [hsq]
    rw [← Fintype.prod_sum (fun r a ↦ (A a (σ r)) ^ 2)]
    simp_rw [hcol]
    exact Finset.prod_const_one
  have hsumα : ∑ τ : Fin k → Fin (2 * d), ‖α' (bd ∘ τ)‖ ^ 2 =
      (k.factorial : ℝ) * (altInner ωX k α (conjAltForm α)).re := by
    have hinv : altInner ωX k α (conjAltForm α) =
        altInner (stdKahlerAltForm d) k α' (conjAltForm α') := by
      have hconj : conjAltForm α' = (conjAltForm α).compContinuousLinearMap TR := by
        ext v; rfl
      rw [hconj, ← hT]
      exact (altInner_compCLM ωX (det_gramMatrix_pos ωX hreal hJ hpos).ne' TR hTR_I hTR_det
        α (conjAltForm α)).symm
    rw [hinv, altInner_stdKahler]
    have hmul : ((k.factorial : ℂ)⁻¹ *
        ∑ τ : Fin k → Fin (2 * d), α' (bd ∘ τ) * conjAltForm α' (bd ∘ τ)).re =
        (k.factorial : ℝ)⁻¹ * ∑ τ : Fin k → Fin (2 * d), ‖α' (bd ∘ τ)‖ ^ 2 := by
      have hterm : ∀ τ : Fin k → Fin (2 * d),
          α' (bd ∘ τ) * conjAltForm α' (bd ∘ τ) = ((‖α' (bd ∘ τ)‖ ^ 2 : ℝ) : ℂ) := fun τ ↦ by
        change α' (bd ∘ τ) * star (α' (bd ∘ τ)) = _
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hmul]
    have hfact_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hfact_ne]
  rw [hsumA, one_mul, hsumα] at hcs
  have hnn : 0 ≤ ‖(α.compContinuousLinearMap (L.comp SR)) (stdRealBasis m ∘ σ)‖ := norm_nonneg _
  exact (sq_le_sq₀ hnn (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr
    hnorm_le |>.trans hcs

/-- **Holomorphic Immersion `Z_reg(ℂ) ↪ X(ℂ)`** (`subvarietySmoothHolomorphicInclusion`):
canonical complex-analytic (`C^ω`) immersion of the smooth locus `Z_reg(ℂ)` of an irreducible
codimension-`p` subvariety `Z = closure {η}` into `X(ℂ)`! -/
def subvarietySmoothHolomorphicInclusion {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    HolomorphicImmersion (d - p) d
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (ComplexPoints toSpecC) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  have hcontMD : ContMDiff (𝓘(ℂ, Fin (d - p) → ℂ)) (𝓘(ℂ, Fin d → ℂ)) ω
      (Subtype.val : subvarietySmoothComplexPoints (toSpecC := toSpecC) η →
        ComplexPoints toSpecC) := by
    intro z
    rw [contMDiffAt_iff]
    refine ⟨continuous_subtypeVal.continuousAt, ?_⟩
    let Φ := Classical.choice
      (exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p) η hη z.val z.prop)
    let eZ := subvarietySmoothTangentialChart z.prop Φ
    let eM := chartAt (Fin d → ℂ) z.val
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id,
      contDiffWithinAt_univ]
    change ContDiffAt ℂ ω (eM ∘ Subtype.val ∘ eZ.symm) (eZ z)
    have h0_tgt : ((0 : Fin (d - p) → ℂ), (0 : Fin p → ℂ)) ∈
        Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩
    have hz_eq : eZ z = 0 := by
      change (Φ.toOpenPartialHomeomorph z.val).1 = 0; rw [Φ.map_base]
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
    have hcd_slice : ContDiffAt ℂ ω
        (fun w : Fin (d - p) → ℂ ↦
          eM (Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin p → ℂ)))) (eZ z) :=
      ContDiffAt.comp (g := eM ∘ Φ.toOpenPartialHomeomorph.symm)
        (f := fun w : Fin (d - p) → ℂ ↦ (w, (0 : Fin p → ℂ))) (eZ z) hcd_inv
        (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : Fin p → ℂ))))
    have hez_ball : eZ z ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ := by
      rw [hz_eq]; exact Metric.mem_ball_self Φ.hr₁
    have hev : (eM ∘ Subtype.val ∘ eZ.symm) =ᶠ[𝓝 (eZ z)]
        (fun w ↦ eM (Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin p → ℂ)))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hez_ball] with w hw
      change eM ((eZ.symm w).val) = _
      rw [subvarietySmoothTangentialChart_symm_val z.prop Φ hw]
    exact hcd_slice.congr_of_eventuallyEq hev
  let hmap : HolomorphicMap (d - p) d
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (ComplexPoints toSpecC) :=
    ⟨Subtype.val, hcontMD⟩
  refine ⟨hmap, fun e₁ he₁ e₂ he₂ w hw hf2 ↦ ?_⟩
  rcases he₁ with ⟨z₀, Φ, rfl⟩
  let F : (Fin (d - p) → ℂ) → (Fin d → ℂ) := e₂ ∘ Subtype.val ∘
    (subvarietySmoothTangentialChart z₀.prop Φ).symm
  have hF_open : IsOpen ((subvarietySmoothTangentialChart z₀.prop Φ).target ∩
      (subvarietySmoothTangentialChart z₀.prop Φ).symm ⁻¹' (Subtype.val ⁻¹' e₂.source)) :=
    (subvarietySmoothTangentialChart z₀.prop Φ).isOpen_inter_preimage_symm
      (e₂.open_source.preimage continuous_subtypeVal)
  have hF_diff : DifferentiableAt ℝ F w :=
    (((hmap.contDiffOn_inCharts ⟨z₀, Φ, rfl⟩ he₂).contDiffAt
      (hF_open.mem_nhds ⟨hw, hf2⟩)).restrict_scalars ℝ).differentiableAt (by simp)
  let L_left : (Fin d → ℂ) → (Fin (d - p) → ℂ) :=
    fun v ↦ (Φ.toOpenPartialHomeomorph (e₂.symm v)).1
  have hFw_src : F w ∈ e₂.target := e₂.map_source hf2
  have hFw_Φ : e₂.symm (F w) ∈ Φ.toOpenPartialHomeomorph.source := by
    have h1 : e₂.symm (F w) = ((subvarietySmoothTangentialChart z₀.prop Φ).symm w).val :=
      e₂.left_inv hf2
    rw [h1]
    exact (subvarietySmoothTangentialChart z₀.prop Φ).map_target hw
  have hL_cd : ContDiffAt ℂ ω L_left (F w) := by
    have hmd_Φ : ContMDiffAt (𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) ω Φ.toOpenPartialHomeomorph (e₂.symm (F w)) :=
      Φ.contMDiffOn_toFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_source.mem_nhds hFw_Φ)
    let eM := chartAt (Fin d → ℂ) (e₂.symm (F w))
    have hcd_M : ContDiffAt ℂ ω (Φ.toOpenPartialHomeomorph ∘ eM.symm) (eM (e₂.symm (F w))) := by
      have h1 := (contMDiffAt_iff.mp hmd_Φ).2
      simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
        id_eq, contDiffWithinAt_univ] using h1
    have htr : ContDiffAt ℂ ω (e₂.symm.trans eM) (F w) := by
      have hmem : F w ∈ (e₂.symm.trans eM).source :=
        ⟨hFw_src, show e₂.symm (F w) ∈ eM.source from mem_chart_source _ _⟩
      have hcomp : ContDiffOn ℂ ω (e₂.symm.trans eM) (e₂.symm.trans eM).source := by
        have h1 := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₂
          (chart_mem_atlas (Fin d → ℂ) (e₂.symm (F w)))).1
        simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          Set.preimage_id, Set.range_id, Set.inter_univ, Function.id_comp, Function.comp_id]
          using h1
      exact hcomp.contDiffAt ((e₂.symm.trans eM).open_source.mem_nhds hmem)
    have hcomp_cd : ContDiffAt ℂ ω
        (fun v ↦ ((Φ.toOpenPartialHomeomorph ∘ eM.symm) ((e₂.symm.trans eM) v)).1) (F w) :=
      contDiffAt_fst.comp (F w)
        (ContDiffAt.comp (g := Φ.toOpenPartialHomeomorph ∘ eM.symm) (f := e₂.symm.trans eM)
          (F w) hcd_M htr)
    have hev_L : L_left =ᶠ[𝓝 (F w)]
        fun v ↦ ((Φ.toOpenPartialHomeomorph ∘ eM.symm) ((e₂.symm.trans eM) v)).1 := by
      filter_upwards [(e₂.symm.trans eM).open_source.mem_nhds
        ⟨hFw_src, show e₂.symm (F w) ∈ eM.source from mem_chart_source _ _⟩] with v hv
      change (Φ.toOpenPartialHomeomorph (e₂.symm v)).1 =
        (Φ.toOpenPartialHomeomorph (eM.symm (eM (e₂.symm v)))).1
      rw [eM.left_inv (show e₂.symm v ∈ eM.source from hv.2)]
    exact hcomp_cd.congr_of_eventuallyEq hev_L
  have hL_diff : DifferentiableAt ℝ L_left (F w) :=
    (hL_cd.restrict_scalars ℝ).differentiableAt (by simp)
  have hev : L_left ∘ F =ᶠ[𝓝 w] id := by
    filter_upwards [hF_open.mem_nhds ⟨hw, hf2⟩] with t ht
    change (Φ.toOpenPartialHomeomorph
      (e₂.symm (e₂ ((subvarietySmoothTangentialChart z₀.prop Φ).symm t).val))).1 = t
    rw [e₂.left_inv ht.2, subvarietySmoothTangentialChart_symm_val z₀.prop Φ ht.1]
    have htgt : (t, (0 : Fin p → ℂ)) ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact ⟨ht.1, Metric.mem_ball_self Φ.hr₂⟩
    rw [Φ.toOpenPartialHomeomorph.right_inv htgt]
  have hcomp : (fderiv ℝ L_left (F w)).comp (fderiv ℝ F w) =
      ContinuousLinearMap.id ℝ (Fin (d - p) → ℂ) := by
    rw [← fderiv_comp w hL_diff hF_diff, hev.fderiv_eq, fderiv_id]
  intro u v huv
  have h1 := congrArg (fderiv ℝ L_left (F w)) huv
  have hu := congrArg (fun M : (Fin (d - p) → ℂ) →L[ℝ] (Fin (d - p) → ℂ) ↦ M u) hcomp
  have hv := congrArg (fun M : (Fin (d - p) → ℂ) →L[ℝ] (Fin (d - p) → ℂ) ↦ M v) hcomp
  exact hu.symm.trans (h1.trans hv)

/-- **Holomorphic Projective Immersion `Z_reg(ℂ) ↪ ℙ^N_ℂ(ℂ)`** (`subvarietySmoothProjImmersion`):
composition of `Z_reg(ℂ) ↪ X(ℂ)` with a projective embedding `e : X ↪ ℙ^N_ℂ`. -/
def subvarietySmoothProjImmersion {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    HolomorphicImmersion (d - p) e.ambientDim
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  let ιe := projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e
  refine ⟨⟨ιe.toFun ∘ ιZ.toFun, ιe.contMDiff.comp ιZ.contMDiff⟩, fun e₁ he₁ e₂ he₂ w hw hf2 ↦ ?_⟩
  let eX := chartAt (Fin d → ℂ) (ιZ.toFun (e₁.symm w))
  have heX : eX ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ _
  have hx_src : ιZ.toFun (e₁.symm w) ∈ eX.source := mem_chart_source _ _
  let F₁ : (Fin (d - p) → ℂ) → (Fin d → ℂ) := eX ∘ ιZ.toFun ∘ e₁.symm
  let F₂ : (Fin d → ℂ) → (Fin e.ambientDim → ℂ) := e₂ ∘ ιe.toFun ∘ eX.symm
  have hopen₁ : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (ιZ.toFun ⁻¹' eX.source)) :=
    e₁.isOpen_inter_preimage_symm (eX.open_source.preimage ιZ.contMDiff.continuous)
  have hopen₂ : IsOpen (eX.target ∩ eX.symm ⁻¹' (ιe.toFun ⁻¹' e₂.source)) :=
    eX.isOpen_inter_preimage_symm (e₂.open_source.preimage ιe.contMDiff.continuous)
  have hF₁_diff : DifferentiableAt ℝ F₁ w :=
    (((ιZ.toHolomorphicMap.contDiffOn_inCharts he₁ heX).contDiffAt
      (hopen₁.mem_nhds ⟨hw, hx_src⟩)).restrict_scalars ℝ).differentiableAt (by simp)
  have hF₁w_mem : F₁ w ∈ eX.target ∩ eX.symm ⁻¹' (ιe.toFun ⁻¹' e₂.source) :=
    ⟨eX.map_source hx_src, by
      change ιe.toFun (eX.symm (eX (ιZ.toFun (e₁.symm w)))) ∈ e₂.source
      rw [eX.left_inv hx_src]; exact hf2⟩
  have hF₂_diff : DifferentiableAt ℝ F₂ (F₁ w) :=
    (((ιe.toHolomorphicMap.contDiffOn_inCharts heX he₂).contDiffAt
      (hopen₂.mem_nhds hF₁w_mem)).restrict_scalars ℝ).differentiableAt (by simp)
  have hev : (e₂ ∘ (ιe.toFun ∘ ιZ.toFun) ∘ e₁.symm) =ᶠ[𝓝 w] F₂ ∘ F₁ := by
    filter_upwards [hopen₁.mem_nhds ⟨hw, hx_src⟩] with t ht
    change e₂ (ιe.toFun (ιZ.toFun (e₁.symm t))) =
      e₂ (ιe.toFun (eX.symm (eX (ιZ.toFun (e₁.symm t)))))
    rw [eX.left_inv ht.2]
  rw [hev.fderiv_eq, fderiv_comp w hF₂_diff hF₁_diff]
  exact (ιe.fderiv_injective eX heX e₂ he₂ (F₁ w) hF₁w_mem.1 hF₁w_mem.2).comp
    (ιZ.fderiv_injective e₁ he₁ eX heX w hw hx_src)

/-- Global real `C^∞` inclusion `Z_reg(ℂ) ↪ X(ℂ)` (full target `X(ℂ)`). -/
def subvarietySmoothGlobalInclusion {X : Scheme.{u}} {d p : ℕ}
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
      (ComplexPoints toSpecC) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  RealSmoothMap.ofLocalChart ιZ.toFun ιZ.contMDiff.continuous fun z ↦ by
    let eZ := chartAt (Fin (d - p) → ℂ) z
    let eM := chartAt (Fin d → ℂ) (ιZ.toFun z)
    have hopen : IsOpen (eZ.target ∩ eZ.symm ⁻¹' (ιZ.toFun ⁻¹' eM.source)) :=
      eZ.isOpen_inter_preimage_symm (eM.open_source.preimage ιZ.contMDiff.continuous)
    have hmem : eZ z ∈ eZ.target ∩ eZ.symm ⁻¹' (ιZ.toFun ⁻¹' eM.source) :=
      ⟨eZ.map_source (mem_chart_source _ _), by
        change ιZ.toFun (eZ.symm (eZ z)) ∈ eM.source
        rw [eZ.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _⟩
    have hcd_loc : ContDiffAt ℂ ω (eM ∘ ιZ.toFun ∘ eZ.symm) (eZ z) :=
      (ιZ.toHolomorphicMap.contDiffOn_inCharts (chart_mem_atlas _ _) (chart_mem_atlas _ _))
        |>.contDiffAt (hopen.mem_nhds hmem)
    exact ⟨eZ, chart_mem_atlas _ _, eM, chart_mem_atlas _ _, mem_chart_source _ _,
      mem_chart_source _ _, (hcd_loc.restrict_scalars ℝ).of_le (by simp)⟩

/-- **Global `C^∞` Form Pullback to `Z_reg(ℂ)`** (`subvarietySmoothPullbackForm`):
pulls back any global `C^∞` `k`-form on `X(ℂ)` to a `C^∞` `k`-form on `Z_reg(ℂ)`. -/
def subvarietySmoothPullbackForm {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    RealCInfForm (Fin d → ℂ) (ComplexPoints toSpecC) k →ₗ[ℂ]
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) k :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  realCInfPullbackForm (subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη)
    k

/-- **Uniform Pointwise `altInner` Bound on Compact `X(ℂ)`**:
for every global `C^∞` `k`-form `α` on `X(ℂ)` and projective embedding `e : X ↪ ℙ^N_ℂ`, there exists
`C ≥ 0` such that `(altInner (g_e.kahlerForm at x) k (α at x) (conj α at x)).re ≤ C` everywhere on
`X(ℂ)`! -/
theorem smoothProjective_altInner_bounded {X : Scheme.{u}} {d k : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) (ComplexPoints toSpecC) k) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let gX := HolomorphicImmersion.inducedKahlerMetric
      (projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin d → ℂ))
        (hc : c ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC))
        {w : Fin d → ℂ}, w ∈ c.target →
        (altInner (gX.kahlerForm.inChart c hc w) k (α.inChart c hc w)
          (conjAltForm (α.inChart c hc w))).re ≤ C := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  let gX := HolomorphicImmersion.inducedKahlerMetric
    (projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e)
  -- For each `x : M`, pick a compact ball `K_x ⊆ (chartAt x).source` whose interior contains `x`.
  have hloc : ∀ x : M, ∃ r > 0, Metric.closedBall (chartAt (Fin d → ℂ) x x) r ⊆
      (chartAt (Fin d → ℂ) x).target := fun x ↦
    Metric.isOpen_iff.mp (chartAt (Fin d → ℂ) x).open_target _
      ((chartAt (Fin d → ℂ) x).map_source (mem_chart_source _ x)) |> fun ⟨ε, hε, hsub⟩ ↦
      ⟨ε / 2, half_pos hε, Metric.closedBall_subset_ball (half_lt_self hε) |>.trans hsub⟩
  choose rad hrad_pos hrad_sub using hloc
  let Uopen : M → Set M := fun x ↦
    (chartAt (Fin d → ℂ) x).source ∩
      (chartAt (Fin d → ℂ) x) ⁻¹' Metric.ball (chartAt (Fin d → ℂ) x x) (rad x)
  have hU_open : ∀ x : M, IsOpen (Uopen x) := fun x ↦
    (chartAt (Fin d → ℂ) x).isOpen_inter_preimage Metric.isOpen_ball
  have hU_cov : (Set.univ : Set M) ⊆ ⋃ x : M, Uopen x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hrad_pos x)⟩
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover Uopen hU_open hU_cov
  have hchart_bd : ∀ x : M, ∃ C_x : ℝ, 0 ≤ C_x ∧
      ∀ w ∈ Metric.closedBall (chartAt (Fin d → ℂ) x x) (rad x),
        (altInner (gX.kahlerForm.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x) w) k
          (α.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x) w)
          (conjAltForm (α.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x) w))).re ≤ C_x := by
    intro x
    let cx := chartAt (Fin d → ℂ) x
    have hcx : cx ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
    let fn : (Fin d → ℂ) → ℝ := fun w ↦
      (altInner (gX.kahlerForm.inChart cx hcx w) k (α.inChart cx hcx w)
        (conjAltForm (α.inChart cx hcx w))).re
    have hcont : ContinuousOn fn cx.target := by
      have hGinv : ∀ a b : Fin (2 * d), ContinuousOn
          (fun w ↦ (gramMatrix (gX.kahlerForm.inChart cx hcx w))⁻¹ a b) cx.target := fun a b ↦
        (contDiffOn_gramMatrix_inv_entry (gX.kahlerForm.contDiffOn cx hcx)
          (fun w hw ↦ (det_gramMatrix_pos _ (gX.real cx hcx w) (gX.oneOne cx hcx w)
            (fun u hu ↦ gX.pos cx hcx hw u hu)).ne') a b).continuousOn
      have hα_cont : ∀ I : Fin k → Fin (2 * d), ContinuousOn
          (fun w ↦ α.inChart cx hcx w (stdRealBasis d ∘ I)) cx.target := fun I ↦
        Continuous.comp_continuousOn
          (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (stdRealBasis d ∘ I)).continuous
          (α.contDiffOn cx hcx).continuousOn
      have hfnC : ContinuousOn (fun w ↦ altInner (gX.kahlerForm.inChart cx hcx w) k
          (α.inChart cx hcx w) (conjAltForm (α.inChart cx hcx w))) cx.target := by
        dsimp only [altInner]
        have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin d → ℂ) → ℂ),
            (∀ a ∈ s, ContinuousOn (f a) cx.target) →
            ContinuousOn (fun w ↦ ∑ a ∈ s, f a w) cx.target := fun s f hf ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp [continuousOn_const]
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self _ _)).add
              (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        have hprod_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin d → ℂ) → ℝ),
            (∀ a ∈ s, ContinuousOn (f a) cx.target) →
            ContinuousOn (fun w ↦ ∏ a ∈ s, f a w) cx.target := fun s f hf ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp [continuousOn_const]
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hf a (Finset.mem_insert_self _ _)).mul
              (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        refine continuousOn_const.mul (hsum_cont Finset.univ _ fun I _ ↦
          hsum_cont Finset.univ _ fun J _ ↦ ?_)
        have hprod : ContinuousOn (fun w ↦
            ((∏ r : Fin k,
              (gramMatrix (gX.kahlerForm.inChart cx hcx w))⁻¹ (I r) (J r) : ℝ) : ℂ)) cx.target :=
          Complex.continuous_ofReal.comp_continuousOn
            (hprod_cont Finset.univ _ fun r _ ↦ hGinv (I r) (J r))
        have hconj : ContinuousOn (fun w ↦ conjAltForm (α.inChart cx hcx w) (stdRealBasis d ∘ J))
            cx.target :=
          Complex.conjCLE.continuous.comp_continuousOn (hα_cont J)
        exact (hprod.mul (hα_cont I)).mul hconj
      exact Complex.continuous_re.comp_continuousOn hfnC
    have hcomp : IsCompact (Metric.closedBall (cx x) (rad x)) := isCompact_closedBall _ _
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono (hrad_sub x))
    refine ⟨max B 0, le_max_right _ _, fun w hw ↦ ?_⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB w hw).trans (le_max_left _ _))
  choose C_x hCx_nn hCx_bd using hchart_bd
  let C : ℝ := ∑ x ∈ F, C_x x
  refine ⟨C, Finset.sum_nonneg fun x _ ↦ hCx_nn x, fun c hc w hw ↦ ?_⟩
  let y : M := c.symm w
  obtain ⟨x, hxF, hy_src, hy_ball⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y))
  let cx := chartAt (Fin d → ℂ) x
  have hcx : cx ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
  have htr_mem : w ∈ (c.symm.trans cx).source := ⟨hw, hy_src⟩
  let L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (c.symm.trans cx) w
  have htr_cd : ContDiffAt ℂ ω (c.symm.trans cx) w := by
    have h1 : ContDiffOn ℂ ω (c.symm.trans cx) (c.symm.trans cx).source := by
      have h0 := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible hc hcx).1
      simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.preimage_id, Set.range_id, Set.inter_univ, Function.id_comp, Function.comp_id]
        using h0
    exact h1.contDiffAt ((c.symm.trans cx).open_source.mem_nhds htr_mem)
  have hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v := fun v ↦ by
    have hd : HasFDerivAt (c.symm.trans cx) (fderiv ℂ (c.symm.trans cx) w) w :=
      (htr_cd.differentiableAt (by simp)).hasFDerivAt
    have hR : fderiv ℝ (c.symm.trans cx) w =
        (fderiv ℂ (c.symm.trans cx) w).restrictScalars ℝ := (hd.restrictScalars ℝ).fderiv
    dsimp only [L]; rw [hR]
    exact (fderiv ℂ (c.symm.trans cx) w).map_smul Complex.I v
  have hL_det : LinearMap.det L.toLinearMap ≠ 0 := (det_chartTransition_pos hc hcx htr_mem).ne'
  have hω_pull : (gX.kahlerForm.inChart cx hcx (cx y)).compContinuousLinearMap L =
      gX.kahlerForm.inChart c hc w := gX.kahlerForm.pullback_compat c hc cx hcx w htr_mem
  have hα_pull : (α.inChart cx hcx (cx y)).compContinuousLinearMap L = α.inChart c hc w :=
    α.pullback_compat c hc cx hcx w htr_mem
  have hconj_pull : (conjAltForm (α.inChart cx hcx (cx y))).compContinuousLinearMap L =
      conjAltForm (α.inChart c hc w) := by
    rw [← hα_pull]; ext v; rfl
  have heq : altInner (gX.kahlerForm.inChart c hc w) k (α.inChart c hc w)
        (conjAltForm (α.inChart c hc w)) =
      altInner (gX.kahlerForm.inChart cx hcx (cx y)) k (α.inChart cx hcx (cx y))
        (conjAltForm (α.inChart cx hcx (cx y))) := by
    rw [← hconj_pull, ← hω_pull, ← hα_pull]
    exact altInner_compCLM _ (det_gramMatrix_pos _ (gX.real cx hcx (cx y))
      (gX.oneOne cx hcx (cx y)) (fun u hu ↦ gX.pos cx hcx (cx.map_source hy_src) u hu)).ne'
      L hL_I hL_det _ _
  rw [heq]
  have hle_Cx := hCx_bd x (cx y) (Metric.ball_subset_closedBall hy_ball)
  exact hle_Cx.trans (Finset.single_le_sum (fun z _ ↦ hCx_nn z) hxF)

/-- **Pointwise Domination of Pulled-Back `(2(d - p))`-Forms by the Induced Fubini–Study Volume**:
for EVERY global `C^∞` `(2(d - p))`-form `α` on `X(ℂ)` and projective embedding `e : X ↪ ℙ^N_ℂ`,
there exists `C ≥ 0` such that on every chart `c` of `Z_reg(ℂ)` and every `w ∈ c.target`,
`‖(ι^* α).inChart c hc w (stdRealBasis (d - p))‖ ≤ C * volVal (ω_Z.inChart c hc w)`! -/
theorem subvarietySmooth_pullback_pointwise_bound {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) (ComplexPoints toSpecC) (2 * (d - p))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : OpenPartialHomeomorph (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          (Fin (d - p) → ℂ))
        (hc : c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η))
        {w : Fin (d - p) → ℂ}, w ∈ c.target →
        ‖(subvarietySmoothPullbackForm η hη (2 * (d - p)) α).inChart c hc w
            (stdRealBasis (d - p))‖ ≤
          C * volVal (ιeZ.inducedKahlerForm.inChart c hc w) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  let ιe := projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let gX := ιe.inducedKahlerMetric
  let gZ := ιeZ.inducedKahlerMetric
  obtain ⟨B, hB_nn, hB⟩ := smoothProjective_altInner_bounded (d := d) (k := 2 * m) e α
  let C : ℝ := Real.sqrt (((2 * m).factorial : ℝ) * B)
  refine ⟨C, Real.sqrt_nonneg _, fun c hc w hw ↦ ?_⟩
  let y : Zreg := c.symm w
  let eX := chartAt (Fin d → ℂ) y.val
  have heX : eX ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ _
  have hy_eX : y.val ∈ eX.source := mem_chart_source _ _
  let L : (Fin m → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (eX ∘ Subtype.val ∘ c.symm) w
  have hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v :=
    ιZ.toHolomorphicMap.fderiv_real_I_smul hc heX hw
      (show ιZ.toFun (c.symm w) ∈ eX.source from hy_eX)
  have hα_in : (subvarietySmoothPullbackForm η hη (2 * m) α).inChart c hc w =
      (α.inChart eX heX (eX y.val)).compContinuousLinearMap L :=
    realCInfPullbackForm_inChart_of_mem
      (subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη) α
      hc heX hw (show (subvarietySmoothGlobalInclusion (d := d) (p := p)
        (toSpecC := toSpecC) η hη).toFun (c.symm w) ∈ eX.source from hy_eX)
  have hω_in : ιeZ.inducedKahlerForm.inChart c hc w =
      (gX.kahlerForm.inChart eX heX (eX y.val)).compContinuousLinearMap L := by
    let eP := chartAt (Fin e.ambientDim → ℂ) (ιe.toFun y.val)
    have heP : eP ∈ atlas (Fin e.ambientDim → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) := chart_mem_atlas _ _
    have hy_eP : ιe.toFun y.val ∈ eP.source := mem_chart_source _ _
    dsimp only [gX, HolomorphicImmersion.inducedKahlerMetric,
      HolomorphicImmersion.inducedKahlerForm]
    rw [pullbackForm_inChart_of_mem ιeZ.toHolomorphicMap _ hc heP hw
        (show ιeZ.toFun (c.symm w) ∈ eP.source from hy_eP),
      pullbackForm_inChart_of_mem ιe.toHolomorphicMap _ heX heP (eX.map_source hy_eX)
        (show ιe.toFun (eX.symm (eX y.val)) ∈ eP.source by rw [eX.left_inv hy_eX]; exact hy_eP)]
    have hF₁_open : IsOpen (c.target ∩ c.symm ⁻¹' (ιZ.toFun ⁻¹' eX.source)) :=
      c.isOpen_inter_preimage_symm (eX.open_source.preimage ιZ.contMDiff.continuous)
    have hF₂_open : IsOpen (eX.target ∩ eX.symm ⁻¹' (ιe.toFun ⁻¹' eP.source)) :=
      eX.isOpen_inter_preimage_symm (eP.open_source.preimage ιe.contMDiff.continuous)
    have hF₁_diff : DifferentiableAt ℝ (eX ∘ ιZ.toFun ∘ c.symm) w :=
      (((ιZ.toHolomorphicMap.contDiffOn_inCharts hc heX).contDiffAt
        (hF₁_open.mem_nhds ⟨hw, hy_eX⟩)).restrict_scalars ℝ).differentiableAt (by simp)
    have hF₂_cd : ContDiffAt ℂ ω (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val) :=
      (ιe.toHolomorphicMap.contDiffOn_inCharts heX heP).contDiffAt
        (hF₂_open.mem_nhds ⟨eX.map_source hy_eX, by
          change ιe.toFun (eX.symm (eX y.val)) ∈ eP.source; rw [eX.left_inv hy_eX]; exact hy_eP⟩)
    have hF₂_diff : DifferentiableAt ℝ (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val) :=
      (hF₂_cd.restrict_scalars ℝ).differentiableAt (by simp)
    have hev : (eP ∘ ιeZ.toFun ∘ c.symm) =ᶠ[𝓝 w] (eP ∘ ιe.toFun ∘ eX.symm) ∘
        (eX ∘ ιZ.toFun ∘ c.symm) := by
      filter_upwards [hF₁_open.mem_nhds ⟨hw, hy_eX⟩] with t ht
      change eP (ιe.toFun (ιZ.toFun (c.symm t))) =
        eP (ιe.toFun (eX.symm (eX (ιZ.toFun (c.symm t)))))
      rw [eX.left_inv ht.2]
    have hchain : fderiv ℝ (eP ∘ ιeZ.toFun ∘ c.symm) w =
        (fderiv ℝ (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val)).comp L := by
      rw [hev.fderiv_eq]; exact fderiv_comp w hF₂_diff hF₁_diff
    rw [hchain, eX.left_inv hy_eX]
    ext v; rfl
  let ωZ_w := ιeZ.inducedKahlerForm.inChart c hc w
  obtain ⟨S, hS⟩ := exists_kahler_unitary_diag ωZ_w (gZ.real c hc w) (gZ.oneOne c hc w)
    (fun u hu ↦ gZ.pos c hc hw u hu)
  let SR : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    (S.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hS' : ((gX.kahlerForm.inChart eX heX (eX y.val)).compContinuousLinearMap L
      ).compContinuousLinearMap SR = stdKahlerAltForm m := by
    rw [← hω_in]; exact hS
  have hsq := pullback_altForm_norm_sq_le_altInner
    (gX.kahlerForm.inChart eX heX (eX y.val)) (gX.real eX heX (eX y.val))
    (gX.oneOne eX heX (eX y.val)) (fun u hu ↦ gX.pos eX heX (eX.map_source hy_eX) u hu)
    L hL_I S hS' (α.inChart eX heX (eX y.val)) id
  have hbd_B := hB eX heX (eX.map_source hy_eX)
  have hnorm_S : ‖((α.inChart eX heX (eX y.val)).compContinuousLinearMap (L.comp SR))
      (stdRealBasis m)‖ ≤ C := by
    have hsq_le : ‖((α.inChart eX heX (eX y.val)).compContinuousLinearMap (L.comp SR))
        (stdRealBasis m)‖ ^ 2 ≤ ((2 * m).factorial : ℝ) * B :=
      hsq.trans (mul_le_mul_of_nonneg_left hbd_B (Nat.cast_nonneg _))
    exact Real.le_sqrt_of_sq_le hsq_le
  have hdet_S : LinearMap.det SR.toLinearMap * volVal ωZ_w = 1 := by
    have h1 : volVal (ωZ_w.compContinuousLinearMap SR) =
        LinearMap.det SR.toLinearMap * volVal ωZ_w := by
      dsimp only [volVal]
      rw [volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        topAlt_compCLM_stdRealBasis]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hS] at h1
    have hstd1 : volVal (stdKahlerAltForm m) = 1 := by
      dsimp only [volVal]; rw [volForm_stdKahler_basis, Complex.one_re]
    rw [hstd1] at h1; exact h1.symm
  have hvol_pos : 0 < volVal ωZ_w :=
    (kahlerTwoForm_volume_pos ωZ_w (gZ.real c hc w) (gZ.oneOne c hc w)
      (fun u hu ↦ gZ.pos c hc hw u hu)).2
  have hdet_pos : 0 < LinearMap.det SR.toLinearMap := by nlinarith
  have htop : ((α.inChart eX heX (eX y.val)).compContinuousLinearMap (L.comp SR))
        (stdRealBasis m) =
      ((LinearMap.det SR.toLinearMap : ℝ) : ℂ) *
        ((subvarietySmoothPullbackForm η hη (2 * m) α).inChart c hc w (stdRealBasis m)) := by
    rw [hα_in]
    exact topAlt_compCLM_stdRealBasis ((α.inChart eX heX (eX y.val)).compContinuousLinearMap L) SR
  have hnorm_eq : LinearMap.det SR.toLinearMap *
      ‖(subvarietySmoothPullbackForm η hη (2 * m) α).inChart c hc w (stdRealBasis m)‖ =
      ‖((α.inChart eX heX (eX y.val)).compContinuousLinearMap (L.comp SR)) (stdRealBasis m)‖ := by
    rw [htop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdet_pos]
  have hmul_le : LinearMap.det SR.toLinearMap *
      ‖(subvarietySmoothPullbackForm η hη (2 * m) α).inChart c hc w (stdRealBasis m)‖ ≤
      LinearMap.det SR.toLinearMap * (C * volVal ωZ_w) := by
    calc LinearMap.det SR.toLinearMap *
          ‖(subvarietySmoothPullbackForm η hη (2 * m) α).inChart c hc w (stdRealBasis m)‖
        = ‖((α.inChart eX heX (eX y.val)).compContinuousLinearMap (L.comp SR)) (stdRealBasis m)‖ :=
          hnorm_eq
      _ ≤ C := hnorm_S
      _ = C * 1 := (mul_one C).symm
      _ = C * (LinearMap.det SR.toLinearMap * volVal ωZ_w) := by rw [hdet_S]
      _ = LinearMap.det SR.toLinearMap * (C * volVal ωZ_w) := by ring
  exact le_of_mul_le_mul_left hmul_le hdet_pos

end PointwiseKahlerDomination

-- === SECTION 2B: Intrinsic L¹ Integral, Dominated Convergence and Finite Fubini–Study Volume ===

section IntrinsicL1IntegralAndFiniteVolume

/-- `ℙ^N_ℂ(ℂ)` is second-countable (covered by `N + 1` affine charts homeomorphic to `ℂ^N`). -/
lemma secondCountableTopology_projSpace (N : ℕ) :
    SecondCountableTopology (ComplexPoints (projSpaceToSpecC.{u} N)) := by
  let b : Set (Set (ComplexPoints (projSpaceToSpecC.{u} N))) :=
    ⋃ i : Fin (N + 1),
      (fun U : Set (Fin N → ℂ) ↦ (projSpaceOpenChart.{u} N i).symm '' U) ''
        TopologicalSpace.countableBasis (Fin N → ℂ)
  have hb_cnt : b.Countable :=
    Set.countable_iUnion fun i ↦
      (TopologicalSpace.countable_countableBasis (Fin N → ℂ)).image _
  have hb_basis : TopologicalSpace.IsTopologicalBasis b := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro V hV
      rcases Set.mem_iUnion.mp hV with ⟨i, hVi⟩
      rcases hVi with ⟨U, hU, rfl⟩
      have hU_open : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hU
      have hEq : (projSpaceOpenChart.{u} N i).symm '' U =
          (projSpaceOpenChart.{u} N i).source ∩ (projSpaceOpenChart.{u} N i) ⁻¹' U := by
        ext x; constructor
        · rintro ⟨w, hwU, rfl⟩
          refine ⟨(projSpaceOpenChart.{u} N i).map_target (Set.mem_univ w), ?_⟩
          rw [Set.mem_preimage, (projSpaceOpenChart.{u} N i).right_inv (Set.mem_univ w)]
          exact hwU
        · rintro ⟨hx, hxU⟩
          exact ⟨projSpaceOpenChart.{u} N i x, hxU, (projSpaceOpenChart.{u} N i).left_inv hx⟩
      dsimp only
      rw [hEq]
      exact (projSpaceOpenChart.{u} N i).isOpen_inter_preimage hU_open
    · intro x W hxW hW_open
      obtain ⟨i, hi⟩ := exists_chart_projComplexPoint x
      have hx_src : x ∈ (projSpaceOpenChart.{u} N i).source := hi
      let U₀ : Set (Fin N → ℂ) := (projSpaceOpenChart.{u} N i).symm ⁻¹' W
      have hU₀_open : IsOpen U₀ := by
        have hcont : Continuous (projSpaceOpenChart.{u} N i).symm :=
          continuousOn_univ.mp (projSpaceOpenChart.{u} N i).continuousOn_symm
        exact hW_open.preimage hcont
      have hmem_U₀ : projSpaceOpenChart.{u} N i x ∈ U₀ := by
        rw [Set.mem_preimage, (projSpaceOpenChart.{u} N i).left_inv hx_src]; exact hxW
      obtain ⟨U, hU_b, hxU, hUU₀⟩ :=
        (TopologicalSpace.isBasis_countableBasis (Fin N → ℂ)).exists_subset_of_mem_open hmem_U₀
          hU₀_open
      refine ⟨(projSpaceOpenChart.{u} N i).symm '' U, ?_, ?_, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨i, ⟨U, hU_b, rfl⟩⟩
      · exact ⟨projSpaceOpenChart.{u} N i x, hxU, (projSpaceOpenChart.{u} N i).left_inv hx_src⟩
      · rintro _ ⟨w, hwU, rfl⟩; exact hUU₀ hwU
  exact hb_basis.secondCountableTopology hb_cnt

/-- Every complex projective variety `X(ℂ)` is second-countable! -/
lemma secondCountableTopology_complexPoints {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [hproj : IsProjectiveOverSpecC toSpecC] :
    SecondCountableTopology (ComplexPoints toSpecC) := by
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  have : SecondCountableTopology (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) :=
    secondCountableTopology_projSpace e.ambientDim
  exact (isClosedEmbedding_map_of_isClosedImmersion e.hom e.comm).isInducing.secondCountableTopology

/-- Every point of `ℙ^N_ℂ(ℂ)` lies in at least one closed unit polydisc `‖z_k‖ ≤ 1` in one of the
`N + 1` standard affine charts! -/
lemma exists_unitPolydisc_chart {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    ∃ i : Fin (N + 1),
      x.toSchemePoint ∈ projBasicOpen.{u} N i ∧
      ∀ k : Fin N, ‖projSpaceOpenChart.{u} N i x k‖ ≤ 1 := by
  let y := projComplexPointsEquiv.{u} N x
  let v : Fin (N + 1) → ℂ := y.rep
  have hv_ne : v ≠ 0 := y.rep_ne_zero
  obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1)))
    (fun j ↦ ‖v j‖) Finset.univ_nonempty
  have hvi_ne : v i ≠ 0 := by
    intro h0
    apply hv_ne; funext j
    have hle : ‖v j‖ ≤ ‖v i‖ := hi_max j (Finset.mem_univ j)
    rw [h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let w : Fin N → ℂ := fun k ↦ v (i.succAbove k) / v i
  have hvec_eq : Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w = (v i)⁻¹ • v := by
    funext m
    refine Fin.succAboveCases i ?_ ?_ m
    · simp [inv_mul_cancel₀ hvi_ne]
    · intro k; simp [w, div_eq_inv_mul]
  have hmk_eq : Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) (by
      intro h0; have := congrFun h0 i; simp at this) = y := by
    have h1 : Projectivization.mk ℂ ((v i)⁻¹ • v) (smul_ne_zero (inv_ne_zero hvi_ne) hv_ne) =
        Projectivization.mk ℂ v hv_ne :=
      (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 (v i)⁻¹ (inv_ne_zero hvi_ne), rfl⟩
    have h2 : Projectivization.mk ℂ v hv_ne = y := Projectivization.mk_rep y
    rw [← h2, ← h1]
    congr 1
  have hsym_eq : (projSpaceOpenChart.{u} N i).symm w = x := by
    rw [projSpaceOpenChart_symm_apply, hmk_eq]
    exact (projComplexPointsEquiv.{u} N).symm_apply_apply x
  have hx_src : x ∈ (projSpaceOpenChart.{u} N i).source := by
    rw [← hsym_eq]; exact (projSpaceOpenChart.{u} N i).map_target (Set.mem_univ w)
  have hchart_eq : projSpaceOpenChart.{u} N i x = w := by
    rw [← hsym_eq, (projSpaceOpenChart.{u} N i).right_inv (Set.mem_univ w)]
  refine ⟨i, hx_src, fun k ↦ ?_⟩
  rw [hchart_eq]; dsimp only [w]
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr hvi_ne)).mpr (hi_max (i.succAbove k) (Finset.mem_univ _))

/-- Countable chart cover + subordinate `C^∞` partition of unity on `Z_reg(ℂ)`. -/
structure SubvarietyChartPartition {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) where
  idx : Type u
  countable : Countable idx
  chart : idx → OpenPartialHomeomorph (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (Fin (d - p) → ℂ)
  chart_mem :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    ∀ j : idx, chart j ∈ atlas (Fin (d - p) → ℂ)
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  pou :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    SmoothPartitionOfUnity idx (𝓘(ℝ, Fin (d - p) → ℂ))
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) Set.univ
  subord :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    pou.IsSubordinate (fun j ↦ (chart j).source)

/-- Existence of a countable chart cover and subordinate `C^∞` partition of unity on `Z_reg(ℂ)`. -/
theorem exists_subvarietyChartPartition {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    Nonempty (SubvarietyChartPartition d p toSpecC η hη) := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  have : SecondCountableTopology (ComplexPoints toSpecC) := secondCountableTopology_complexPoints
  have : SecondCountableTopology Zreg := Subtype.secondCountableTopology _
  have : LocallyCompactSpace Zreg := ChartedSpace.locallyCompactSpace (Fin (d - p) → ℂ) Zreg
  have : SigmaCompactSpace Zreg := inferInstance
  obtain ⟨S, hS_cnt, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : Zreg ↦ (chartAt (Fin (d - p) → ℂ) z).source)
    (fun z ↦ (chartAt (Fin (d - p) → ℂ) z).open_source)
  have hcov : (Set.univ : Set Zreg) ⊆ ⋃ j : S, (chartAt (Fin (d - p) → ℂ) j.val).source := by
    intro y _
    have hy : y ∈ ⋃ z : Zreg, (chartAt (Fin (d - p) → ℂ) z).source :=
      Set.mem_iUnion.mpr ⟨y, mem_chart_source _ y⟩
    rw [← hS_cov] at hy
    rcases Set.mem_iUnion₂.mp hy with ⟨z, hzS, hyz⟩
    exact Set.mem_iUnion.mpr ⟨⟨z, hzS⟩, hyz⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Fin (d - p) → ℂ))
    isClosed_univ (fun j : S ↦ (chartAt (Fin (d - p) → ℂ) j.val).source)
    (fun j ↦ (chartAt (Fin (d - p) → ℂ) j.val).open_source) hcov
  exact ⟨{
    idx := S
    countable := hS_cnt.to_subtype
    chart := fun j ↦ chartAt (Fin (d - p) → ℂ) j.val
    chart_mem := fun j ↦ chart_mem_atlas _ j.val
    pou := ρ
    subord := hρ_sub }⟩

/-- Canonical chosen countable chart partition on `Z_reg(ℂ)`. -/
def canonicalSubvarietyChartPartition {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    SubvarietyChartPartition d p toSpecC η hη :=
  Classical.choice (exists_subvarietyChartPartition d p toSpecC η hη)

/-- Unsigned `L¹` chart contribution `∫⁻_{e_j.target} ρ_j · ‖γ(e_1, ..., e_{2m})‖` for a top form
`γ` on `Z_reg(ℂ)`. -/
def subvarietyChartTermNorm {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {hη : Order.coheight η = (p : ℕ∞)}
    (P : SubvarietyChartPartition d p toSpecC η hη) (j : P.idx)
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) : ℝ≥0∞ :=
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  ∫⁻ w in (P.chart j).target,
    ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
      ‖γ.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis (d - p))‖)

/-- Signed chart contribution `∫_{e_j.target} ρ_j · γ(e_1, ..., e_{2m})` for a top form `γ` on
`Z_reg(ℂ)`. -/
def subvarietyChartTermInt {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {hη : Order.coheight η = (p : ℕ∞)}
    (P : SubvarietyChartPartition d p toSpecC η hη) (j : P.idx)
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) : ℂ :=
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  ∫ w in (P.chart j).target,
    ((P.pou j ((P.chart j).symm w) : ℂ) *
      γ.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis (d - p)))

/-- Total unsigned `L¹` norm `∑' j, ∫⁻ ρ_j · ‖γ‖` of a top form `γ` on `Z_reg(ℂ)`. -/
def subvarietySmoothIntegralNorm {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) : ℝ≥0∞ :=
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  ∑' j : P.idx, subvarietyChartTermNorm P j γ

/-- **`L¹`-Integrability Predicate** on `Z_reg(ℂ)`. -/
def subvarietySmoothFormIntegrable {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) : Prop :=
  subvarietySmoothIntegralNorm η hη γ < ⊤

/-- **Intrinsic `L¹` Top-Form Integral on `Z_reg(ℂ)` (`subvarietySmoothIntegral`)**:
`∫_{Z_reg} γ := ∑' j, ∫_{e_j.target} ρ_j · γ`! -/
def subvarietySmoothIntegral {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) : ℂ :=
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  ∑' j : P.idx, subvarietyChartTermInt P j γ

/-- Helper: `ContDiffOn ℝ ∞ (P.pou j ∘ c.symm) c.target` for every chart `c` of `Z_reg(ℂ)`. -/
lemma subvarietyChartPartition_pou_contDiffOn {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {hη : Order.coheight η = (p : ℕ∞)}
    (P : SubvarietyChartPartition d p toSpecC η hη) (j : P.idx) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    ∀ (c : OpenPartialHomeomorph (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (Fin (d - p) → ℂ)),
      c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) →
      ContDiffOn ℝ ∞ (P.pou j ∘ c.symm) c.target := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro c hc w hw
  have hmd : ContMDiffAt (𝓘(ℝ, Fin (d - p) → ℂ)) 𝓘(ℝ) ∞ (P.pou j) (c.symm w) :=
    (P.pou j).contMDiff.contMDiffAt
  let c₀ := chartAt (Fin (d - p) → ℂ) (c.symm w)
  have hc₀ : c₀ ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) :=
    chart_mem_atlas _ _
  have hcd₀ : ContDiffAt ℝ ∞ ((P.pou j) ∘ c₀.symm) (c₀ (c.symm w)) := by
    have h1 := (contMDiffAt_iff.mp hmd).2
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
      id_eq, contDiffWithinAt_univ] using h1
  have htr_mem : w ∈ (c.symm.trans c₀).source :=
    ⟨hw, show c.symm w ∈ c₀.source from mem_chart_source _ _⟩
  have htr : ContDiffAt ℝ ∞ (c.symm.trans c₀) w :=
    ((chartTransition_contDiffOn_real hc hc₀).of_le (by simp)).contDiffAt
      ((c.symm.trans c₀).open_source.mem_nhds htr_mem)
  have hcomp : ContDiffAt ℝ ∞ (((P.pou j) ∘ c₀.symm) ∘ (c.symm.trans c₀)) w :=
    ContDiffAt.comp (g := (P.pou j) ∘ c₀.symm) (f := c.symm.trans c₀) w hcd₀ htr
  have hev : ((P.pou j) ∘ c.symm) =ᶠ[𝓝 w] ((P.pou j) ∘ c₀.symm) ∘ (c.symm.trans c₀) := by
    filter_upwards [(c.symm.trans c₀).open_source.mem_nhds htr_mem] with t ht
    change P.pou j (c.symm t) = P.pou j (c₀.symm (c₀ (c.symm t)))
    rw [c₀.left_inv (show c.symm t ∈ c₀.source from ht.2)]
  exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Exact Agreement of `subvarietySmoothIntegral` with `compactManifoldIntegral`** on ALL
compactly supported `C^∞` top-forms on `Z_reg(ℂ)`! -/
theorem subvarietySmoothIntegral_eq_compactManifoldIntegral {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      CompactCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothIntegral η hη γ.val =
      compactManifoldIntegral (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) γ := by
  classical
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  obtain ⟨K, hK, hγK⟩ := γ.prop
  -- By local finiteness of `P.pou`, only finitely many `j` have `tsupport (P.pou j) ∩ K ≠ ∅`.
  have hfin_set : {j : P.idx | (tsupport (P.pou j) ∩ K).Nonempty}.Finite := by
    have hloc : ∀ y ∈ K, ∃ U : Set Zreg, IsOpen U ∧ y ∈ U ∧
        {j : P.idx | (tsupport (P.pou j) ∩ U).Nonempty}.Finite := fun y _ ↦ by
      obtain ⟨V, hVy, hVfin⟩ := P.pou.locallyFinite.closure y
      obtain ⟨U, hUV, hUopen, hyU⟩ := mem_nhds_iff.mp hVy
      refine ⟨U, hUopen, hyU, hVfin.subset fun j hj ↦ ?_⟩
      rcases hj with ⟨z, hz1, hz2⟩
      exact ⟨z, hz1, hUV hz2⟩
    choose U hU_open hyU hU_fin using hloc
    have hcov : K ⊆ ⋃ y : K, U y.val y.prop := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU y hy⟩
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ U y.val y.prop)
      (fun y ↦ hU_open y.val y.prop) hcov
    refine (F.finite_toSet.biUnion fun y _ ↦ hU_fin y.val y.prop).subset ?_
    rintro j ⟨z, hzt, hzK⟩
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hF_cov hzK)
    exact Set.mem_iUnion₂.mpr ⟨y, hyF, ⟨z, hzt, hzy⟩⟩
  let F : Finset P.idx := hfin_set.toFinset
  have hzero_out : ∀ j ∉ F, subvarietyChartTermInt P j γ.val = 0 := fun j hj ↦ by
    have hdisj : ¬ (tsupport (P.pou j) ∩ K).Nonempty := fun hne ↦
      hj (hfin_set.mem_toFinset.mpr hne)
    dsimp only [subvarietyChartTermInt]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    by_cases hyK : (P.chart j).symm w ∈ K
    · have hnot_t : (P.chart j).symm w ∉ tsupport (P.pou j) := fun ht ↦ hdisj ⟨_, ht, hyK⟩
      have h0 : P.pou j ((P.chart j).symm w) = 0 := image_eq_zero_of_notMem_tsupport hnot_t
      rw [h0, Complex.ofReal_zero, zero_mul]
    · have h0 : γ.val.inChart (P.chart j) (P.chart_mem j) w = 0 :=
        CompactCInfForm.vanish_inChart hγK (P.chart j) (P.chart_mem j) hw hyK
      simp [h0]
  let termForm : P.idx → CompactCInfForm (Fin m → ℂ) Zreg (2 * m) := fun j ↦
    ⟨realCInfSmulFun (P.pou j) (subvarietyChartPartition_pou_contDiffOn P j) γ.val, by
      refine ⟨tsupport (P.pou j) ∩ K, hK.inter_left isClosed_closure, fun y hy c hc hyc ↦ ?_⟩
      rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc]
      by_cases hyK : y ∈ K
      · have hnot_t : y ∉ tsupport (P.pou j) := fun ht ↦ hy ⟨ht, hyK⟩
        rw [image_eq_zero_of_notMem_tsupport hnot_t, Complex.ofReal_zero, zero_smul]
      · rw [hγK y hyK c hc hyc, smul_zero]⟩
  have hterm_eq : ∀ j : P.idx, subvarietyChartTermInt P j γ.val =
      compactManifoldIntegral m Zreg (termForm j) := fun j ↦ by
    have hKj_comp : IsCompact (tsupport (P.pou j) ∩ K) := hK.inter_left isClosed_closure
    have hKj_sub : tsupport (P.pou j) ∩ K ⊆ (P.chart j).source :=
      Set.inter_subset_left.trans (P.subord j)
    have hvan : ∀ (e' : OpenPartialHomeomorph Zreg (Fin m → ℂ))
        (he' : e' ∈ atlas (Fin m → ℂ) Zreg) (w : Fin m → ℂ),
        w ∈ e'.target → e'.symm w ∉ tsupport (P.pou j) ∩ K →
        (termForm j).val.inChart e' he' w = 0 := fun e' he' w hw hnot ↦ by
      rw [realCInfSmulFun_inChart_of_mem _ _ e' he' hw]
      by_cases hyK : e'.symm w ∈ K
      · have hnot_t : e'.symm w ∉ tsupport (P.pou j) := fun ht ↦ hnot ⟨ht, hyK⟩
        rw [image_eq_zero_of_notMem_tsupport hnot_t, Complex.ofReal_zero, zero_smul]
      · rw [CompactCInfForm.vanish_inChart hγK e' he' hw hyK, smul_zero]
    rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset (P.chart_mem j) (termForm j)
      hKj_comp hKj_sub hvan]
    dsimp only [subvarietyChartTermInt, chartIntegral]
    refine MeasureTheory.setIntegral_congr_fun (P.chart j).open_target.measurableSet fun w hw ↦ ?_
    change ((P.pou j ((P.chart j).symm w) : ℂ) * _) =
      ((termForm j).val.inChart (P.chart j) (P.chart_mem j) w) (stdRealBasis m)
    rw [realCInfSmulFun_inChart_of_mem _ _ (P.chart j) (P.chart_mem j) hw,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hsum_eq : ∑ j ∈ F, termForm j = γ := by
    apply Subtype.ext; apply RealCInfForm.ext; intro c hc w
    have hfin_apply : ∀ (s : Finset P.idx),
        (∑ j ∈ s, termForm j).val.inChart c hc w =
          ∑ j ∈ s, (termForm j).val.inChart c hc w := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (termForm a).val.inChart c hc w + (∑ j ∈ s, termForm j).val.inChart c hc w = _
        rw [ih]
    rw [hfin_apply]
    by_cases hw : w ∈ c.target
    · by_cases hyK : c.symm w ∈ K
      · dsimp only [termForm]
        simp_rw [realCInfSmulFun_inChart_of_mem _ _ c hc hw]
        rw [← Finset.sum_smul, ← Complex.ofReal_sum]
        have hsum1 : ∑ j ∈ F, P.pou j (c.symm w) = 1 := by
          have h1 := P.pou.sum_eq_one (Set.mem_univ (c.symm w))
          rw [finsum_eq_sum_of_support_subset (s := F)] at h1
          · exact h1
          · intro j hj
            rw [Function.mem_support] at hj
            exact hfin_set.mem_toFinset.mpr ⟨c.symm w, subset_tsupport _ hj, hyK⟩
        rw [hsum1, Complex.ofReal_one, one_smul]
      · have h0 : γ.val.inChart c hc w = 0 := CompactCInfForm.vanish_inChart hγK c hc hw hyK
        rw [h0]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [realCInfSmulFun_inChart_of_mem _ _ c hc hw, h0, smul_zero]
    · rw [γ.val.zero_outside c hc w hw]
      refine Finset.sum_eq_zero fun j _ ↦ (termForm j).val.zero_outside c hc w hw
  dsimp only [subvarietySmoothIntegral]
  rw [tsum_eq_sum hzero_out]
  simp_rw [hterm_eq]
  rw [← map_sum, hsum_eq]

/-- **Dominated Convergence Theorem on `Z_reg(ℂ)` (`subvarietySmoothIntegral_tendsto_of_cutoff`)**:
if `γ` is `L¹`-integrable on `Z_reg(ℂ)` and `h_k : Z_reg → ℝ` are compactly supported `C^∞` cutoff
functions with `0 ≤ h_k ≤ 1` converging pointwise to `1`, then
`compactManifoldIntegral (d - p) Z_reg (h_k • γ) → subvarietySmoothIntegral η hη γ`! -/
theorem subvarietySmoothIntegral_tendsto_of_cutoff {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p)))
    (hγ_int : subvarietySmoothFormIntegrable η hη γ)
    (h : ℕ → subvarietySmoothComplexPoints (toSpecC := toSpecC) η → ℝ)
    (hh_cd : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      ∀ k, ∀ c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η),
        ContDiffOn ℝ ∞ (h k ∘ c.symm) c.target)
    (hh_bd : ∀ k y, 0 ≤ h k y ∧ h k y ≤ 1)
    (hh_lim : ∀ y, Tendsto (fun k ↦ h k y) atTop (𝓝 1))
    (hh_comp : ∀ k, ∃ K : Set (subvarietySmoothComplexPoints (toSpecC := toSpecC) η),
      IsCompact K ∧ ∀ y ∉ K, h k y = 0) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    Tendsto (fun k ↦ compactManifoldIntegral (d - p)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        ⟨realCInfSmulFun (h k) (hh_cd k) γ, by
          obtain ⟨K, hK, hK0⟩ := hh_comp k
          refine ⟨K, hK, fun y hy c hc hyc ↦ ?_⟩
          rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc,
            hK0 y hy, Complex.ofReal_zero, zero_smul]⟩)
      atTop (𝓝 (subvarietySmoothIntegral η hη γ)) := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  have hterm_lt : ∀ j : P.idx, subvarietyChartTermNorm P j γ < ⊤ := fun j ↦
    lt_of_le_of_lt (le_tsum (fun i ↦ subvarietyChartTermNorm P i γ) j) hγ_int
  let bound : P.idx → ℝ := fun j ↦ (subvarietyChartTermNorm P j γ).toReal
  have hbound_sum : Summable bound :=
    ENNReal.summable_toReal hγ_int.ne
  have heq_tsum : ∀ k, compactManifoldIntegral m Zreg
      ⟨realCInfSmulFun (h k) (hh_cd k) γ, by
        obtain ⟨K, hK, hK0⟩ := hh_comp k
        refine ⟨K, hK, fun y hy c hc hyc ↦ ?_⟩
        rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc,
          hK0 y hy, Complex.ofReal_zero, zero_smul]⟩ =
      ∑' j : P.idx, subvarietyChartTermInt P j (realCInfSmulFun (h k) (hh_cd k) γ) := fun k ↦
    (subvarietySmoothIntegral_eq_compactManifoldIntegral η hη _).symm
  refine (?_ : Tendsto (fun k ↦ ∑' j : P.idx,
      subvarietyChartTermInt P j (realCInfSmulFun (h k) (hh_cd k) γ))
    atTop (𝓝 (subvarietySmoothIntegral η hη γ))).congr fun k ↦ (heq_tsum k).symm
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun j ↦ ?_)
    (Eventually.of_forall fun k j ↦ ?_)
  · let cj := P.chart j
    have hcj := P.chart_mem j
    let f_lim : (Fin m → ℂ) → ℂ := fun w ↦
      (P.pou j (cj.symm w) : ℂ) * γ.inChart cj hcj w (stdRealBasis m)
    let F_k : ℕ → (Fin m → ℂ) → ℂ := fun k w ↦
      (P.pou j (cj.symm w) : ℂ) * ((h k (cj.symm w) : ℂ) * γ.inChart cj hcj w (stdRealBasis m))
    let b_j : (Fin m → ℂ) → ℝ := fun w ↦
      P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖
    have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
      (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hcont_γ : ContinuousOn (fun w ↦ γ.inChart cj hcj w (stdRealBasis m)) cj.target :=
      Continuous.comp_continuousOn
        (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
        (γ.contDiffOn cj hcj).continuousOn
    have hmeas_F : ∀ k, AEStronglyMeasurable (F_k k) (volume.restrict cj.target) := fun k ↦ by
      have hcont_h : ContinuousOn (fun w ↦ (h k (cj.symm w) : ℂ)) cj.target :=
        Complex.continuous_ofReal.comp_continuousOn (hh_cd k cj hcj).continuousOn
      have hcont_F : ContinuousOn (F_k k) cj.target :=
        (Complex.continuous_ofReal.comp_continuousOn hcont_pou).mul (hcont_h.mul hcont_γ)
      exact hcont_F.aestronglyMeasurable cj.open_target.measurableSet
    have hbj_int : Integrable b_j (volume.restrict cj.target) := by
      refine ⟨(hcont_pou.mul (continuous_norm.comp_continuousOn hcont_γ)).aestronglyMeasurable
        cj.open_target.measurableSet, ?_⟩
      have hnn : ∀ w, (‖b_j w‖ₑ) = ENNReal.ofReal (b_j w) := fun w ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (P.pou.nonneg j _) (norm_nonneg _))]
      simp_rw [HasFiniteIntegral, hnn]
      exact hterm_lt j
    have hF_bd : ∀ k, ∀ᵐ w ∂(volume.restrict cj.target), ‖F_k k w‖ ≤ b_j w := fun k ↦
      ae_of_all _ fun w ↦ by
        dsimp only [F_k, b_j]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (P.pou.nonneg j _), abs_of_nonneg (hh_bd k _).1]
        have h1 : h k (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖ ≤
            1 * ‖γ.inChart cj hcj w (stdRealBasis m)‖ :=
          mul_le_mul_of_nonneg_right (hh_bd k _).2 (norm_nonneg _)
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (P.pou.nonneg j _)
    have hF_lim :
        ∀ᵐ w ∂(volume.restrict cj.target), Tendsto (fun k ↦ F_k k w) atTop (𝓝 (f_lim w)) :=
      ae_of_all _ fun w ↦ by
        have h1 : Tendsto (fun k ↦ (h k (cj.symm w) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
          Complex.ofReal_one ▸ (Complex.continuous_ofReal.tendsto 1).comp (hh_lim (cj.symm w))
        simpa only [F_k, f_lim, one_mul] using
          tendsto_const_nhds.mul (h1.mul tendsto_const_nhds)
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence b_j hmeas_F hbj_int
      hF_bd hF_lim
    refine hlim.congr fun k ↦ ?_
    dsimp only [subvarietyChartTermInt]
    refine MeasureTheory.setIntegral_congr_fun cj.open_target.measurableSet fun w hw ↦ ?_
    rw [realCInfSmulFun_inChart_of_mem _ _ cj hcj hw, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
  · let cj := P.chart j
    have hcj := P.chart_mem j
    dsimp only [subvarietyChartTermInt, bound, subvarietyChartTermNorm]
    have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
      (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hcont_γ : ContinuousOn (fun w ↦ γ.inChart cj hcj w (stdRealBasis m)) cj.target :=
      Continuous.comp_continuousOn
        (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
        (γ.contDiffOn cj hcj).continuousOn
    let b_j : (Fin m → ℂ) → ℝ := fun w ↦
      P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖
    have hbj_int : Integrable b_j (volume.restrict cj.target) := by
      refine ⟨(hcont_pou.mul (continuous_norm.comp_continuousOn hcont_γ)).aestronglyMeasurable
        cj.open_target.measurableSet, ?_⟩
      have hnn : ∀ w, ‖b_j w‖ₑ = ENNReal.ofReal (b_j w) := fun w ↦
        Real.eNorm_eq_ofReal (mul_nonneg (P.pou.nonneg j _) (norm_nonneg _))
      simp_rw [HasFiniteIntegral, hnn]
      exact hterm_lt j
    calc ‖∫ w in cj.target, (P.pou j (cj.symm w) : ℂ) *
            (realCInfSmulFun (h k) (hh_cd k) γ).inChart cj hcj w (stdRealBasis m)‖
        ≤ ∫ w in cj.target, ‖(P.pou j (cj.symm w) : ℂ) *
            (realCInfSmulFun (h k) (hh_cd k) γ).inChart cj hcj w (stdRealBasis m)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ w in cj.target, b_j w := by
          refine MeasureTheory.setIntegral_mono_on ?_ hbj_int
            cj.open_target.measurableSet fun w hw ↦ ?_
          · have hcont_h : ContinuousOn (fun w ↦ (h k (cj.symm w) : ℂ)) cj.target :=
              Complex.continuous_ofReal.comp_continuousOn (hh_cd k cj hcj).continuousOn
            have hcont_f : ContinuousOn (fun w ↦ ‖(P.pou j (cj.symm w) : ℂ) *
                (realCInfSmulFun (h k) (hh_cd k) γ).inChart cj hcj w (stdRealBasis m)‖)
                cj.target := by
              refine continuous_norm.comp_continuousOn
                ((Complex.continuous_ofReal.comp_continuousOn hcont_pou).mul ?_)
              exact (hcont_h.mul hcont_γ).congr fun w hw' ↦ by
                rw [realCInfSmulFun_inChart_of_mem _ _ cj hcj hw',
                  ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rfl
            refine Integrable.mono' hbj_int
              (hcont_f.aestronglyMeasurable cj.open_target.measurableSet)
              ((ae_restrict_iff' cj.open_target.measurableSet).mpr (ae_of_all _ fun w hw' ↦ ?_))
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
              realCInfSmulFun_inChart_of_mem _ _ cj hcj hw',
              ContinuousAlternatingMap.smul_apply, smul_eq_mul, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (P.pou.nonneg j _), abs_of_nonneg (hh_bd k _).1]
            dsimp only [b_j]
            have h1 : h k (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖ ≤
                1 * ‖γ.inChart cj hcj w (stdRealBasis m)‖ :=
              mul_le_mul_of_nonneg_right (hh_bd k _).2 (norm_nonneg _)
            rw [one_mul] at h1
            exact mul_le_mul_of_nonneg_left h1 (P.pou.nonneg j _)
          · rw [realCInfSmulFun_inChart_of_mem _ _ cj hcj hw,
              ContinuousAlternatingMap.smul_apply, smul_eq_mul, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (P.pou.nonneg j _), abs_of_nonneg (hh_bd k _).1]
            dsimp only [b_j]
            have h1 : h k (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖ ≤
                1 * ‖γ.inChart cj hcj w (stdRealBasis m)‖ :=
              mul_le_mul_of_nonneg_right (hh_bd k _).2 (norm_nonneg _)
            rw [one_mul] at h1
            exact mul_le_mul_of_nonneg_left h1 (P.pou.nonneg j _)
      _ = (∫⁻ w in cj.target, ENNReal.ofReal (b_j w)).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun w ↦ mul_nonneg (P.pou.nonneg j _) (norm_nonneg _))
            hbj_int.aestronglyMeasurable

/-- Helper: build a `ContinuousLinearEquiv` from a real linear endomorphism of `Fin m → ℂ` with
nonzero determinant. -/
private def cleOfDetNeZero {m : ℕ} (L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : (Fin m → ℂ) ≃L[ℝ] (Fin m → ℂ) := by
  let b := stdRealBasis m
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hM_unit : IsUnit M.det := by
    rw [LinearMap.det_toMatrix]; exact Ne.isUnit hdet
  let Linv : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    (Matrix.toLin b b M⁻¹).toContinuousLinearMap
  refine ContinuousLinearEquiv.ofContinuousLinearMap L Linv ?_ ?_
  · apply ContinuousLinearMap.ext; intro v
    have hcomp : L.toLinearMap.comp (Matrix.toLin b b M⁻¹) = LinearMap.id := by
      apply b.ext; intro i
      have h1 : LinearMap.toMatrix b b (L.toLinearMap.comp (Matrix.toLin b b M⁻¹)) = 1 := by
        rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin,
          Matrix.mul_nonsing_inv M hM_unit]
      have h2 := congrArg (Matrix.toLin b b) h1
      rw [Matrix.toLin_toMatrix, Matrix.toLin_one] at h2
      exact congrArg (fun f : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) ↦ f (b i)) h2
    exact congrArg (fun f : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) ↦ f v) hcomp
  · apply ContinuousLinearMap.ext; intro v
    have hcomp : (Matrix.toLin b b M⁻¹).comp L.toLinearMap = LinearMap.id := by
      apply b.ext; intro i
      have h1 : LinearMap.toMatrix b b ((Matrix.toLin b b M⁻¹).comp L.toLinearMap) = 1 := by
        rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin,
          Matrix.nonsing_inv_mul M hM_unit]
      have h2 := congrArg (Matrix.toLin b b) h1
      rw [Matrix.toLin_toMatrix, Matrix.toLin_one] at h2
      exact congrArg (fun f : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) ↦ f (b i)) h2
    exact congrArg (fun f : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) ↦ f v) hcomp

/-- Helper: the real determinant `L ↦ LinearMap.det L.toLinearMap` is continuous on
`((Fin m → ℂ) →L[ℝ] (Fin m → ℂ))`. -/
private lemma continuous_det_clm (m : ℕ) :
    Continuous (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) ↦ LinearMap.det L.toLinearMap) := by
  let b := stdRealBasis m
  have hM : ∀ a c : Fin (2 * m),
      Continuous (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) ↦
        LinearMap.toMatrix b b L.toLinearMap a c) := fun a c ↦ by
    have hfun : (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) ↦
        LinearMap.toMatrix b b L.toLinearMap a c) =
        (b.coord a) ∘ (ContinuousLinearMap.apply ℝ (Fin m → ℂ) (b c)) :=
      funext fun L ↦ LinearMap.toMatrix_apply b b L.toLinearMap a c
    rw [hfun]
    exact (b.coord a).continuous_of_finiteDimensional.comp
      (ContinuousLinearMap.apply ℝ (Fin m → ℂ) (b c)).continuous
  have hmat : Continuous (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) ↦
      LinearMap.toMatrix b b L.toLinearMap) :=
    continuous_pi fun a ↦ continuous_pi fun c ↦ hM a c
  have hEq : (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) ↦ LinearMap.det L.toLinearMap) =
      fun L ↦ (LinearMap.toMatrix b b L.toLinearMap).det :=
    funext fun L ↦ (LinearMap.det_toMatrix b L.toLinearMap).symm
  rw [hEq]
  exact hmat.matrix_det

/-- Helper: finite-sum interchange for `ENNReal` `tsum`. -/
private lemma tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

/-- Helper: on a single affine chart `U_i ⊆ ℙ^N_ℂ`, the unit-polydisc slice `S j` in chart `j`
is measurable. -/
private lemma subvarietySmooth_ballSlice_measurableSet {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (i : Fin (e.ambientDim + 1))
    (j : (letI := subvarietySmoothChartedSpace d p toSpecC η hη
          letI := subvarietySmoothIsManifold d p toSpecC η hη
          letI := isManifold_real_infty (d - p)
            (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          canonicalSubvarietyChartPartition d p toSpecC η hη).idx) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let N := e.ambientDim
    let P := canonicalSubvarietyChartPartition d p toSpecC η hη
    let Z_i_ball : Set (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) :=
      {y | (ComplexPoints.map e.hom e.comm y.val).toSchemePoint ∈ projBasicOpen.{u} N i ∧
        ∀ k : Fin N,
          ‖projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y.val) k‖ ≤ 1}
    MeasurableSet ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_i_ball) := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let N := e.ambientDim
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let chP := projSpaceOpenChart.{u} N i
  have hchP_mem : chP ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
  let U := (P.chart j).target ∩ (P.chart j).symm ⁻¹' (ιeZ.toFun ⁻¹' chP.source)
  have hU_open : IsOpen U :=
    (P.chart j).isOpen_inter_preimage_symm (chP.open_source.preimage ιeZ.contMDiff.continuous)
  dsimp only
  have hEq : (P.chart j).target ∩ (P.chart j).symm ⁻¹'
      {y | (ComplexPoints.map e.hom e.comm y.val).toSchemePoint ∈ projBasicOpen.{u} N i ∧
        ∀ k : Fin N, ‖chP (ComplexPoints.map e.hom e.comm y.val) k‖ ≤ 1} =
      U ∩ ⋂ k : Fin N, {w ∈ U | ‖(chP ∘ ιeZ.toFun ∘ (P.chart j).symm) w k‖ ≤ 1} := by
    ext w; constructor
    · rintro ⟨hw, hy1, hy2⟩
      exact ⟨⟨hw, hy1⟩, Set.mem_iInter.mpr fun k ↦ ⟨⟨hw, hy1⟩, hy2 k⟩⟩
    · rintro ⟨⟨hw, hy1⟩, h2⟩
      exact ⟨hw, hy1, fun k ↦ (Set.mem_iInter.mp h2 k).2⟩
  rw [hEq]
  refine hU_open.measurableSet.inter (MeasurableSet.iInter fun k ↦ ?_)
  have hcont_k : ContinuousOn (fun w ↦ ‖(chP ∘ ιeZ.toFun ∘ (P.chart j).symm) w k‖) U :=
    continuous_norm.comp_continuousOn ((continuous_apply k).comp_continuousOn
      ((ιeZ.toHolomorphicMap.contDiffOn_inCharts (P.chart_mem j) hchP_mem).continuousOn))
  have hclosed_in : IsClosed {w : U | ‖(chP ∘ ιeZ.toFun ∘ (P.chart j).symm) w.val k‖ ≤ 1} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp hcont_k) continuous_const
  have hmeas_sub : MeasurableSet (Subtype.val ''
      {w : U | ‖(chP ∘ ιeZ.toFun ∘ (P.chart j).symm) w.val k‖ ≤ 1}) :=
    (MeasurableEmbedding.subtypeVal hU_open.measurableSet).measurableSet_image.mpr
      hclosed_in.measurableSet
  convert hmeas_sub using 1
  ext w; simp [Set.mem_image]; tauto

/-- Helper: on an affine chart `U_i ⊆ ℙ^N_ℂ` and projection `I : Fin m ↪o Fin N`,
the weighted Jacobian integral of `π_I` over `Z_reg ∩ e⁻¹(P_i)` is finite! -/
private lemma subvarietySmooth_coordProj_lintegral_lt_top {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (i : Fin (e.ambientDim + 1)) (I : Fin (d - p) ↪o Fin e.ambientDim) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let N := e.ambientDim
    let P := canonicalSubvarietyChartPartition d p toSpecC η hη
    let Z_i_ball : Set (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) :=
      {y | (ComplexPoints.map e.hom e.comm y.val).toSchemePoint ∈ projBasicOpen.{u} N i ∧
        ∀ k : Fin N,
          ‖projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y.val) k‖ ≤ 1}
    (∑' j : P.idx,
      ∫⁻ w in (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_i_ball,
        ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          |LinearMap.det (fderiv ℝ (fun t ↦ coordProjCLM I (projSpaceOpenChart.{u} N i
            (ComplexPoints.map e.hom e.comm
              ((P.chart j).symm t).val))) w).toLinearMap|)) < ⊤ := by
  classical
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  let N := e.ambientDim
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let chP := projSpaceOpenChart.{u} N i
  have hchP_mem : chP ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
  let Z_i_ball : Set Zreg :=
    {y | (ComplexPoints.map e.hom e.comm y.val).toSchemePoint ∈ projBasicOpen.{u} N i ∧
      ∀ k : Fin N, ‖chP (ComplexPoints.map e.hom e.comm y.val) k‖ ≤ 1}
  let polydisc : Set (Fin m → ℂ) := {u | ∀ r : Fin m, ‖u r‖ ≤ 1}
  have hpoly_comp : IsCompact polydisc := by
    have hEq : polydisc = Set.pi Set.univ (fun _ : Fin m ↦ Metric.closedBall (0 : ℂ) 1) := by
      ext u; simp [polydisc, Metric.mem_closedBall]
    rw [hEq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hpoly_meas : MeasurableSet polydisc := hpoly_comp.isClosed.measurableSet
  -- Define `F_j := π_I ∘ chP ∘ ιeZ ∘ (P.chart j).symm` and open domain `U_j` where `F_j` is `C^∞`.
  let F : P.idx → (Fin m → ℂ) → (Fin m → ℂ) := fun j t ↦
    coordProjCLM I (chP (ιeZ.toFun ((P.chart j).symm t)))
  let U : P.idx → Set (Fin m → ℂ) := fun j ↦
    (P.chart j).target ∩ (P.chart j).symm ⁻¹' (ιeZ.toFun ⁻¹' chP.source)
  have hU_open : ∀ j, IsOpen (U j) := fun j ↦
    (P.chart j).isOpen_inter_preimage_symm (chP.open_source.preimage ιeZ.contMDiff.continuous)
  have hF_cd : ∀ j, ContDiffOn ℝ ∞ (F j) (U j) := fun j ↦
    (coordProjCLM I).contDiff.comp_contDiffOn
      (ContDiffOn.of_le
        ((ιeZ.toHolomorphicMap.contDiffOn_inCharts (P.chart_mem j) hchP_mem).restrict_scalars ℝ)
        (by simp))
  let S : P.idx → Set (Fin m → ℂ) := fun j ↦
    (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_i_ball
  have hS_sub_U : ∀ j, S j ⊆ U j := fun j w ⟨hw, hy⟩ ↦ ⟨hw, hy.1⟩
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
    subvarietySmooth_ballSlice_measurableSet e η hη i j
  -- Split `S j` into regular locus `R j` (`det ≠ 0`) and critical locus (`det = 0`, integral `0`).
  let R : P.idx → Set (Fin m → ℂ) := fun j ↦
    {w ∈ S j | LinearMap.det (fderiv ℝ (F j) w).toLinearMap ≠ 0}
  have hdet_cont : ∀ j,
      ContinuousOn (fun w ↦ LinearMap.det (fderiv ℝ (F j) w).toLinearMap) (U j) := fun j ↦ by
    have hfd_cont : ContinuousOn (fderiv ℝ (F j)) (U j) :=
      ((hF_cd j).continuousOn_fderivWithin (hU_open j).uniqueDiffOn (by simp)).congr fun w hw ↦
        (fderivWithin_of_isOpen (hU_open j) hw).symm
    exact (continuous_det_clm m).comp_continuousOn hfd_cont
  have hR_meas : ∀ j, MeasurableSet (R j) := fun j ↦ by
    have hopen_in : IsOpen {w : U j | LinearMap.det (fderiv ℝ (F j) w.val).toLinearMap ≠ 0} :=
      isOpen_ne_fun (continuousOn_iff_continuous_domRestrict.mp (hdet_cont j)) continuous_const
    have hopen_U : IsOpen (Subtype.val ''
        {w : U j | LinearMap.det (fderiv ℝ (F j) w.val).toLinearMap ≠ 0}) :=
      (hU_open j).isOpenMap_subtypeVal _ hopen_in
    have hEq : R j = S j ∩ Subtype.val ''
        {w : U j | LinearMap.det (fderiv ℝ (F j) w.val).toLinearMap ≠ 0} := by
      ext w; constructor
      · rintro ⟨hwS, hne⟩; exact ⟨hwS, ⟨⟨w, hS_sub_U j hwS⟩, hne, rfl⟩⟩
      · rintro ⟨hwS, ⟨⟨w', _⟩, hne, rfl⟩⟩; exact ⟨hwS, hne⟩
    rw [hEq]
    exact (hS_meas j).inter hopen_U.measurableSet
  -- For each `j`, cover `R j` by countably many pairwise-disjoint measurable `A j k` on which `F j`
  -- is injective (`InjOn (F j) (A j k)`), via the Inverse Function Theorem!
  have hdecomp : ∀ j : P.idx, ∃ A : ℕ → Set (Fin m → ℂ),
      (∀ k, MeasurableSet (A k)) ∧
      (∀ k, A k ⊆ R j) ∧
      (Pairwise (Disjoint on A)) ∧
      (⋃ k, A k = R j) ∧
      (∀ k, Set.InjOn (F j) (A k)) := fun j ↦ by
    have hloc_inj : ∀ w : R j, ∃ V : Set (Fin m → ℂ),
        IsOpen V ∧ w.val ∈ V ∧ V ⊆ U j ∧ Set.InjOn (F j) V := fun w ↦ by
      have hwU : w.val ∈ U j := hS_sub_U j w.prop.1
      have hcd_w : ContDiffAt ℝ ∞ (F j) w.val := (hF_cd j).contDiffAt ((hU_open j).mem_nhds hwU)
      let e_w := cleOfDetNeZero (fderiv ℝ (F j) w.val) w.prop.2
      have hstrict : HasStrictFDerivAt (F j) (e_w : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) w.val :=
        hcd_w.hasStrictFDerivAt (hcd_w.differentiableAt (by simp)).hasFDerivAt (by simp)
      let φ := hstrict.toOpenPartialHomeomorph (F j)
      refine ⟨φ.source ∩ U j, φ.open_source.inter (hU_open j),
        ⟨hstrict.mem_toOpenPartialHomeomorph_source, hwU⟩, Set.inter_subset_right,
        fun x hx y hy hxy ↦ ?_⟩
      have h1 : φ x = φ y := hxy
      rw [← φ.left_inv hx.1, ← φ.left_inv hy.1, h1]
    choose V hV_open hwV hVU hV_inj using hloc_inj
    obtain ⟨T, hT_cnt, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
    by_cases hT_ne : T.Nonempty
    · have : Nonempty T := hT_ne.to_subtype
      have : Countable T := hT_cnt.to_subtype
      obtain ⟨enum, henum_surj⟩ := exists_surjective_nat T
      let W : ℕ → Set (Fin m → ℂ) := fun k ↦ V (enum k).val
      let A : ℕ → Set (Fin m → ℂ) := fun k ↦ (R j ∩ W k) \ ⋃ r < k, W r
      refine ⟨A, fun k ↦ ((hR_meas j).inter (hV_open _).measurableSet).diff
          (MeasurableSet.biUnion (Set.to_countable _) fun r _ ↦ (hV_open _).measurableSet),
        fun k _ hx ↦ hx.1.1, fun k₁ k₂ hne ↦ ?_, ?_,
        fun k ↦ (hV_inj (enum k).val).mono fun _ hx ↦ hx.1.2⟩
      · change Disjoint (A k₁) (A k₂)
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hx2.2 (Set.mem_iUnion₂.mpr ⟨k₁, hlt, hx1.1.2⟩)
        · exact hx1.2 (Set.mem_iUnion₂.mpr ⟨k₂, hgt, hx2.1.2⟩)
      · ext x; constructor
        · rintro hx; rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩; exact hxk.1.1
        · intro hx
          have hmem : x ∈ ⋃ w : R j, V w := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hwV ⟨x, hx⟩⟩
          rw [← hT_cov] at hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨w, hwT, hxVw⟩
          obtain ⟨k₀, hk₀⟩ := henum_surj ⟨w, hwT⟩
          have hex : ∃ k : ℕ, x ∈ W k := ⟨k₀, by dsimp only [W]; rw [hk₀]; exact hxVw⟩
          let kmin := Nat.find hex
          refine Set.mem_iUnion.mpr ⟨kmin, ⟨hx, Nat.find_spec hex⟩, ?_⟩
          intro hprev
          rcases Set.mem_iUnion₂.mp hprev with ⟨r, hr_lt, hxr⟩
          exact Nat.find_min hex hr_lt hxr
    · rw [Set.not_nonempty_iff_eq_empty] at hT_ne
      have hR_empty : R j = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hmem : x ∈ ⋃ w : R j, V w := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hwV ⟨x, hx⟩⟩
        rw [← hT_cov, hT_ne] at hmem
        simp at hmem
      refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ ↦ Set.empty_subset _,
        fun _ _ _ ↦ disjoint_empty _, by simp [hR_empty], fun _ ↦ Set.injOn_empty _⟩
  choose A hA_meas hA_sub hA_disj hA_union hA_inj using hdecomp
  -- Rewrite each chart term using `R j` and change of variables on each `A j k`!
  let g : P.idx → ℕ → (Fin m → ℂ) → ℝ≥0∞ := fun j k u ↦
    if hu : u ∈ F j '' A j k then
      ENNReal.ofReal (P.pou j ((P.chart j).symm hu.choose))
    else 0
  have hg_meas : ∀ j k, Measurable (g j k) := fun j k ↦ by
    have hcont_pou : ContinuousOn (fun w ↦ ENNReal.ofReal (P.pou j ((P.chart j).symm w)))
        (P.chart j).target :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (subvarietyChartPartition_pou_contDiffOn P j (P.chart j) (P.chart_mem j)).continuousOn
    have hfd : ∀ w ∈ A j k, HasFDerivWithinAt (F j) (fderiv ℝ (F j) w) (A j k) w := fun w hw ↦
      (ContDiffAt.differentiableAt
        ((hF_cd j).contDiffAt ((hU_open j).mem_nhds (hS_sub_U j (hA_sub j k hw).1)))
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hme := MeasureTheory.measurableEmbedding_of_fderivWithin (hA_meas j k) hfd (hA_inj j k)
    have hinj_dom : Function.Injective ((A j k).domRestrict (F j)) := fun a b hab ↦
      Subtype.ext (hA_inj j k a.prop b.prop hab)
    have hfun_eq : g j k = Function.extend ((A j k).domRestrict (F j))
        (fun w : A j k ↦ ENNReal.ofReal (P.pou j ((P.chart j).symm w.val))) (fun _ ↦ 0) := by
      funext u
      by_cases hu : u ∈ F j '' A j k
      · dsimp only [g]; simp only [hu, ↓reduceDIte]
        have heq_u : (A j k).domRestrict (F j) ⟨hu.choose, hu.choose_spec.1⟩ = u :=
          hu.choose_spec.2
        conv_rhs => rw [← heq_u, hinj_dom.extend_apply]
      · dsimp only [g]; simp only [hu, ↓reduceDIte]
        have hnot_rng : ¬ ∃ w : A j k, (A j k).domRestrict (F j) w = u := by
          rintro ⟨⟨w, hw⟩, rfl⟩; exact hu ⟨w, hw, rfl⟩
        rw [Function.extend_apply' _ _ _ hnot_rng]
    rw [hfun_eq]
    have hmeas_dom :
        Measurable (fun w : A j k ↦ ENNReal.ofReal (P.pou j ((P.chart j).symm w.val))) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (hcont_pou.mono fun w hw ↦ (hA_sub j k hw).1.1)).measurable
    exact hme.measurable_extend hmeas_dom measurable_const
  have hchart_eq : ∀ j : P.idx,
      ∫⁻ w in S j, ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          |LinearMap.det (fderiv ℝ (F j) w).toLinearMap|) =
        ∑' k : ℕ, ∫⁻ u in polydisc, g j k u := fun j ↦ by
    have hsplit : ∫⁻ w in S j, ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          |LinearMap.det (fderiv ℝ (F j) w).toLinearMap|) =
        ∫⁻ w in R j, ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          |LinearMap.det (fderiv ℝ (F j) w).toLinearMap|) := by
      have hR_sub_S : R j ⊆ S j := fun _ hx ↦ hx.1
      have hU_eq : S j = R j ∪ (S j \ R j) := (Set.union_sdiff_cancel hR_sub_S).symm
      rw [hU_eq, MeasureTheory.lintegral_union ((hS_meas j).diff (hR_meas j))
        disjoint_sdiff_self_right]
      have hcrit0 : ∫⁻ w in S j \ R j, ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          |LinearMap.det (fderiv ℝ (F j) w).toLinearMap|) = 0 := by
        refine MeasureTheory.setLIntegral_eq_zero ((hS_meas j).diff (hR_meas j)) fun w hw ↦ ?_
        have hdet0 : LinearMap.det (fderiv ℝ (F j) w).toLinearMap = 0 := by
          by_contra hne; exact hw.2 ⟨hw.1, hne⟩
        simp [hdet0]
      rw [hcrit0, add_zero]
    rw [hsplit, ← hA_union j, MeasureTheory.lintegral_iUnion (hA_meas j) (hA_disj j)]
    refine tsum_congr fun k ↦ ?_
    have hfd : ∀ w ∈ A j k, HasFDerivWithinAt (F j) (fderiv ℝ (F j) w) (A j k) w := fun w hw ↦
      (ContDiffAt.differentiableAt
        ((hF_cd j).contDiffAt ((hU_open j).mem_nhds (hS_sub_U j (hA_sub j k hw).1)))
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
      (hA_meas j k) hfd (hA_inj j k) (g j k)
    have hsub_poly : F j '' A j k ⊆ polydisc := by
      rintro _ ⟨w, hw, rfl⟩ r
      exact (hA_sub j k hw).1.2.2 (I r)
    have hlhs : ∫⁻ w in A j k, ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          |LinearMap.det (fderiv ℝ (F j) w).toLinearMap|) =
        ∫⁻ w in A j k, ENNReal.ofReal |(fderiv ℝ (F j) w).det| * g j k (F j w) := by
      refine MeasureTheory.setLIntegral_congr_fun (hA_meas j k) fun w hw ↦ ?_
      have hmem : F j w ∈ F j '' A j k := ⟨w, hw, rfl⟩
      dsimp only [g]; simp only [hmem, ↓reduceDIte]
      have hw_eq : hmem.choose = w := hA_inj j k hmem.choose_spec.1 hw hmem.choose_spec.2
      rw [hw_eq, ENNReal.ofReal_mul (P.pou.nonneg j _), mul_comm]
    have hrhs : ∫⁻ u in F j '' A j k, g j k u = ∫⁻ u in polydisc, g j k u := by
      have hme := MeasureTheory.measurableEmbedding_of_fderivWithin (hA_meas j k) hfd (hA_inj j k)
      have himg_meas : MeasurableSet (F j '' A j k) := by
        rw [← Set.range_domRestrict]; exact hme.measurableSet_range
      rw [← MeasureTheory.lintegral_indicator himg_meas,
        ← MeasureTheory.lintegral_indicator hpoly_meas]
      congr 1; funext u
      by_cases hu : u ∈ F j '' A j k
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hsub_poly hu)]
      · rw [Set.indicator_of_notMem hu]
        by_cases hup : u ∈ polydisc
        · rw [Set.indicator_of_mem hup]; dsimp only [g]; simp only [hu, ↓reduceDIte]
        · rw [Set.indicator_of_notMem hup]
    rw [hlhs, ← hchg, hrhs]
  -- Swap `∑' j, ∑' k` with `∫⁻ u in polydisc` using `lintegral_tsum`!
  have : Countable P.idx := P.countable
  change (∑' j : P.idx, ∫⁻ w in S j, ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
      |LinearMap.det (fderiv ℝ (F j) w).toLinearMap|)) < ⊤
  simp_rw [hchart_eq]
  have hswap1 : ∀ j : P.idx, ∑' k : ℕ, ∫⁻ u in polydisc, g j k u =
      ∫⁻ u in polydisc, ∑' k : ℕ, g j k u := fun j ↦
    (MeasureTheory.lintegral_tsum fun k ↦ (hg_meas j k).aemeasurable).symm
  simp_rw [hswap1]
  have hswap2 : ∑' j : P.idx, ∫⁻ u in polydisc, ∑' k : ℕ, g j k u =
      ∫⁻ u in polydisc, ∑' j : P.idx, ∑' k : ℕ, g j k u := by
    have hmeas_sum : ∀ j : P.idx, Measurable (fun u ↦ ∑' k : ℕ, g j k u) := fun j ↦ by
      have hEq : (fun u ↦ ∑' k : ℕ, g j k u) = fun u ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n, g j k u :=
        funext fun u ↦ ENNReal.tsum_eq_iSup_nat
      rw [hEq]
      exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦ hg_meas j k
    exact (MeasureTheory.lintegral_tsum fun j ↦ (hmeas_sum j).aemeasurable).symm
  rw [hswap2]
  -- Now bound the integrand `∑' j, ∑' k, g j k u` pointwise by the fiber cardinality in `Z_i`!
  let Z_i : Set (Fin N → ℂ) :=
    {z | ∃ x ∈ subvarietyComplexPoints toSpecC η,
      (ComplexPoints.map e.hom e.comm x).toSchemePoint ∈ projBasicOpen.{u} N i ∧
      projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x) = z}
  have hpt_bd : ∀ (u : Fin m → ℂ) (B : ℕ),
      ({z ∈ Z_i | (fun r ↦ z (I r)) = u}).Finite →
      ({z ∈ Z_i | (fun r ↦ z (I r)) = u}).ncard ≤ B →
      (∑' j : P.idx, ∑' k : ℕ, g j k u) ≤ (B : ℝ≥0∞) := fun u B hfib_fin hcard ↦ by
    -- Every `(j, k)` with `g j k u ≠ 0` determines a unique `z ∈ Z_i` with `π_I z = u`!
    let fibZ : Set (Fin N → ℂ) := {z ∈ Z_i | (fun r ↦ z (I r)) = u}
    let Fz : Finset (Fin N → ℂ) := hfib_fin.toFinset
    have hFz_card : Fz.card ≤ B := by
      rwa [← Set.ncard_coe_finset, hfib_fin.coe_toFinset]
    have hterm_le : ∀ j : P.idx, (∑' k : ℕ, g j k u) ≤
        ∑ z ∈ Fz, (if h : ∃ y : Zreg, ιeZ.toFun y ∈ chP.source ∧ chP (ιeZ.toFun y) = z then
          ENNReal.ofReal (P.pou j h.choose) else 0) := fun j ↦ by
      -- For fixed `j`, `A j k` are pairwise disjoint, and if `u ∈ F j '' A j k`, its unique
      -- preimage `w ∈ A j k` maps to `z_k := chP (ιeZ.toFun ((P.chart j).symm w)) ∈ Fz`!
      let toZ : ℕ → Option (Fin N → ℂ) := fun k ↦
        if hu : u ∈ F j '' A j k then
          some (chP (ιeZ.toFun ((P.chart j).symm hu.choose)))
        else none
      have htoZ_inj : ∀ k₁ k₂ z, toZ k₁ = some z → toZ k₂ = some z → k₁ = k₂ := by
        intro k₁ k₂ z h1 h2
        dsimp only [toZ] at h1 h2
        by_cases hu1 : u ∈ F j '' A j k₁
        · by_cases hu2 : u ∈ F j '' A j k₂
          · simp only [hu1, ↓reduceDIte] at h1
            simp only [hu2, ↓reduceDIte] at h2
            have hz_eq : chP (ιeZ.toFun ((P.chart j).symm hu1.choose)) =
                chP (ιeZ.toFun ((P.chart j).symm hu2.choose)) :=
              (Option.some.inj h1).trans (Option.some.inj h2).symm
            have hy1_src : ιeZ.toFun ((P.chart j).symm hu1.choose) ∈ chP.source :=
              (hA_sub j k₁ hu1.choose_spec.1).1.2.1
            have hy2_src : ιeZ.toFun ((P.chart j).symm hu2.choose) ∈ chP.source :=
              (hA_sub j k₂ hu2.choose_spec.1).1.2.1
            have hP_eq : ιeZ.toFun ((P.chart j).symm hu1.choose) =
                ιeZ.toFun ((P.chart j).symm hu2.choose) := by
              rw [← chP.left_inv hy1_src, ← chP.left_inv hy2_src, hz_eq]
            have hy_eq : (P.chart j).symm hu1.choose = (P.chart j).symm hu2.choose :=
              Subtype.ext (ComplexPoints.map_injective_of_mono e.hom e.comm hP_eq)
            have hw_eq : hu1.choose = hu2.choose := by
              have h1t : hu1.choose ∈ (P.chart j).target := (hA_sub j k₁ hu1.choose_spec.1).1.1
              have h2t : hu2.choose ∈ (P.chart j).target := (hA_sub j k₂ hu2.choose_spec.1).1.1
              rw [← (P.chart j).right_inv h1t, ← (P.chart j).right_inv h2t, hy_eq]
            by_contra hne
            exact Set.disjoint_left.mp (hA_disj j hne) hu1.choose_spec.1
              (hw_eq ▸ hu2.choose_spec.1)
          · simp only [hu2, ↓reduceDIte] at h2; cases h2
        · simp only [hu1, ↓reduceDIte] at h1; cases h1
      -- Split `∑' k, g j k u` by which `z ∈ Fz` it hits!
      have hsum_part : ∑' k : ℕ, g j k u ≤
          ∑ z ∈ Fz, ∑' k : ℕ, (if toZ k = some z then g j k u else 0) := by
        rw [← tsum_finset_sum_ennreal]
        refine tsum_le_tsum fun k ↦ ?_
        by_cases hu : u ∈ F j '' A j k
        · let z := chP (ιeZ.toFun ((P.chart j).symm hu.choose))
          have hz_mem : z ∈ Fz := by
            rw [hfib_fin.mem_toFinset]
            refine ⟨⟨((P.chart j).symm hu.choose).val, ((P.chart j).symm hu.choose).prop.1,
              (hA_sub j k hu.choose_spec.1).1.2.1, rfl⟩, ?_⟩
            exact hu.choose_spec.2
          have htoZ_k : toZ k = some z := by dsimp only [toZ]; simp only [hu, ↓reduceDIte]; rfl
          calc g j k u = (if toZ k = some z then g j k u else 0) := by
                simp only [htoZ_k, ↓reduceIte]
            _ ≤ ∑ z' ∈ Fz, (if toZ k = some z' then g j k u else 0) :=
                Finset.single_le_sum_of_canonicallyOrdered
                  (f := fun z' ↦ if toZ k = some z' then g j k u else 0) hz_mem
        · dsimp only [g]; simp only [hu, ↓reduceDIte]; exact zero_le
      refine hsum_part.trans (Finset.sum_le_sum fun z _ ↦ ?_)
      by_cases hex_k : ∃ k : ℕ, toZ k = some z
      · obtain ⟨k₀, hk₀⟩ := hex_k
        rw [tsum_eq_single k₀ fun k hne ↦ by
          have hne_z : ¬ toZ k = some z := fun hk ↦ hne (htoZ_inj k k₀ z hk hk₀)
          simp only [hne_z, ↓reduceIte]]
        simp only [hk₀, ↓reduceIte]
        dsimp only [toZ] at hk₀
        by_cases hu0 : u ∈ F j '' A j k₀
        · simp only [hu0, ↓reduceDIte] at hk₀
          have hz_eq : chP (ιeZ.toFun ((P.chart j).symm hu0.choose)) = z := Option.some.inj hk₀
          have hy1_src : ιeZ.toFun ((P.chart j).symm hu0.choose) ∈ chP.source :=
            (hA_sub j k₀ hu0.choose_spec.1).1.2.1
          have hex_y : ∃ y : Zreg, ιeZ.toFun y ∈ chP.source ∧ chP (ιeZ.toFun y) = z :=
            ⟨(P.chart j).symm hu0.choose, hy1_src, hz_eq⟩
          dsimp only [g]; simp only [hu0, hex_y, ↓reduceDIte]
          have hy_eq : (P.chart j).symm hu0.choose = hex_y.choose :=
            Subtype.ext (ComplexPoints.map_injective_of_mono e.hom e.comm (by
              change ιeZ.toFun ((P.chart j).symm hu0.choose) = ιeZ.toFun hex_y.choose
              rw [← chP.left_inv hy1_src, ← chP.left_inv hex_y.choose_spec.1,
                hz_eq, hex_y.choose_spec.2]))
          rw [hy_eq]
        · simp only [hu0, ↓reduceDIte] at hk₀; cases hk₀
      · push Not at hex_k
        simp [hex_k]
    calc (∑' j : P.idx, ∑' k : ℕ, g j k u)
        ≤ ∑' j : P.idx, ∑ z ∈ Fz, (if h : ∃ y : Zreg,
            ιeZ.toFun y ∈ chP.source ∧ chP (ιeZ.toFun y) = z then
            ENNReal.ofReal (P.pou j h.choose) else 0) := tsum_le_tsum hterm_le
      _ = ∑ z ∈ Fz, ∑' j : P.idx, (if h : ∃ y : Zreg,
            ιeZ.toFun y ∈ chP.source ∧ chP (ιeZ.toFun y) = z then
            ENNReal.ofReal (P.pou j h.choose) else 0) := tsum_finset_sum_ennreal Fz _
      _ ≤ ∑ _z ∈ Fz, (1 : ℝ≥0∞) := Finset.sum_le_sum fun z _ ↦ by
          by_cases h : ∃ y : Zreg, ιeZ.toFun y ∈ chP.source ∧ chP (ιeZ.toFun y) = z
          · simp only [h, ↓reduceDIte]
            have hfin_supp : (Function.support (fun j : P.idx ↦ P.pou j h.choose)).Finite :=
              P.pou.locallyFinite.point_finite h.choose
            have hsum1 : ∑' j : P.idx, ENNReal.ofReal (P.pou j h.choose) = 1 := by
              rw [tsum_eq_sum (s := hfin_supp.toFinset) (fun j hj ↦ by
                have h0 : P.pou j h.choose = 0 := by
                  by_contra hne; exact hj (hfin_supp.mem_toFinset.mpr hne)
                rw [h0, ENNReal.ofReal_zero])]
              rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ P.pou.nonneg j _)]
              have h1 := P.pou.sum_eq_one (Set.mem_univ h.choose)
              have h1' : ∑ i ∈ hfin_supp.toFinset, P.pou i h.choose = 1 := by
                rw [finsum_eq_sum_of_support_subset (s := hfin_supp.toFinset)] at h1
                · exact h1
                · intro j hj; exact hfin_supp.mem_toFinset.mpr hj
              rw [h1', ENNReal.ofReal_one]
            exact hsum1.le
          · simp [h]
      _ = (Fz.card : ℝ≥0∞) := by simp
      _ ≤ (B : ℝ≥0∞) := Nat.cast_le.mpr hFz_card
  -- Apply `subvariety_coordProj_dichotomy` from Section 1!
  rcases subvariety_coordProj_dichotomy e η hη i I.toEmbedding with
    ⟨P₀, hP₀_ne, hP₀_van⟩ | ⟨L₀, B, hL₀_ne, hL₀_bd⟩
  · have hzero_ae : ∀ᵐ u ∂(volume.restrict polydisc),
        (∑' j : P.idx, ∑' k : ℕ, g j k u) = 0 := by
      have hnull : volume {u : Fin m → ℂ | MvPolynomial.eval u P₀ = 0} = 0 :=
        nonzero_mvPolynomial_zeroLocus_measure_zero P₀ hP₀_ne
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with u hu
      have hempty : {z ∈ Z_i | (fun r ↦ z (I r)) = u} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hz, rfl⟩; exact hu (hP₀_van z hz)
      have hle0 := hpt_bd u 0 (hempty ▸ Set.finite_empty) (by rw [hempty, Set.ncard_empty])
      exact le_antisymm (by simpa using hle0) zero_le
    rw [MeasureTheory.lintegral_congr_ae hzero_ae, MeasureTheory.lintegral_zero]
    exact ENNReal.zero_lt_top
  · have hnull : volume {u : Fin m → ℂ | MvPolynomial.eval u L₀ = 0} = 0 :=
      nonzero_mvPolynomial_zeroLocus_measure_zero L₀ hL₀_ne
    have hbd_ae : ∀ᵐ u ∂(volume.restrict polydisc),
        (∑' j : P.idx, ∑' k : ℕ, g j k u) ≤ (B : ℝ≥0∞) := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with u hu
      exact hpt_bd u B (hL₀_bd u hu).1 (hL₀_bd u hu).2
    calc ∫⁻ u in polydisc, ∑' j : P.idx, ∑' k : ℕ, g j k u
        ≤ ∫⁻ _u in polydisc, (B : ℝ≥0∞) := MeasureTheory.lintegral_mono_ae hbd_ae
      _ = (B : ℝ≥0∞) * volume polydisc := by simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top B) hpoly_comp.measure_lt_top

/-- **Finite Fubini–Study Volume of `Z_reg(ℂ)` (`subvarietySmoothLocus_volume_finite`)**:
for EVERY irreducible closed subvariety `Z = closure {η}` of codimension `p` in a smooth complex
projective variety `X / Spec ℂ` (`dim = d`) and EVERY projective embedding `e : X ↪ ℙ^N_ℂ`,
the total induced Fubini–Study volume `∫_{Z_reg} ω_FS^{d-p} / (d-p)!` is FINITE! -/
theorem subvarietySmoothLocus_volume_finite {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let P := canonicalSubvarietyChartPartition d p toSpecC η hη
    let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
    (∑' j : P.idx,
      ∫⁻ w in (P.chart j).target,
        ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w))) < ⊤ := by
  classical
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  let N := e.ambientDim
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let Z_ball : Fin (N + 1) → Set Zreg := fun i ↦
    {y | (ComplexPoints.map e.hom e.comm y.val).toSchemePoint ∈ projBasicOpen.{u} N i ∧
      ∀ k : Fin N, ‖projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y.val) k‖ ≤ 1}
  have hcov : ∀ j : P.idx, (P.chart j).target ⊆
      ⋃ i : Fin (N + 1), ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i) := fun j w hw ↦ by
    obtain ⟨i, hi1, hi2⟩ := exists_unitPolydisc_chart (ComplexPoints.map e.hom e.comm
      ((P.chart j).symm w).val)
    exact Set.mem_iUnion.mpr ⟨i, hw, hi1, hi2⟩
  have hterm_le : ∀ j : P.idx,
      ∫⁻ w in (P.chart j).target,
          ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) ≤
        ∑ i : Fin (N + 1), ∑ I : Fin m ↪o Fin N,
          ∫⁻ w in (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i,
            ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
              |LinearMap.det (fderiv ℝ (fun t ↦ coordProjCLM I (projSpaceOpenChart.{u} N i
                (ComplexPoints.map e.hom e.comm ((P.chart j).symm t).val))) w).toLinearMap|) := by
    intro j
    calc ∫⁻ w in (P.chart j).target, _
        ≤ ∫⁻ w in ⋃ i ∈ (Finset.univ : Finset (Fin (N + 1))),
            ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i), _ :=
          MeasureTheory.lintegral_mono_set fun w hw ↦ by
            rcases Set.mem_iUnion.mp (hcov j hw) with ⟨i, hi⟩
            exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
      _ ≤ ∑ i : Fin (N + 1),
          ∫⁻ w in (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i,
            ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) := by
          have hfin_uni : ∀ (s : Finset (Fin (N + 1))),
              ∫⁻ w in ⋃ i ∈ s, ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i),
                ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
                  volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) ≤
              ∑ i ∈ s, ∫⁻ w in (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i,
                ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
                  volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (MeasureTheory.lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
          exact hfin_uni Finset.univ
      _ ≤ ∑ i : Fin (N + 1), ∑ I : Fin m ↪o Fin N, _ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hS_meas : MeasurableSet ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i) :=
            subvarietySmooth_ballSlice_measurableSet e η hη i j
          have hsum_lint : ∀ (s : Finset (Fin m ↪o Fin N))
              (f : (Fin m ↪o Fin N) → (Fin m → ℂ) → ℝ≥0∞),
              (∀ I ∈ s, AEMeasurable (f I)
                (volume.restrict ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i))) →
              ∫⁻ w in (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i, ∑ I ∈ s, f I w =
              ∑ I ∈ s, ∫⁻ w in (P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i, f I w := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              rw [MeasureTheory.lintegral_add_left' (hf a (Finset.mem_insert_self _ _)),
                ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]
          rw [← hsum_lint Finset.univ _]
          · refine MeasureTheory.setLIntegral_mono_ae' hS_meas (ae_of_all _ fun w hw ↦ ?_)
            have hchP : projSpaceOpenChart.{u} N i ∈
                atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
            have hpull : ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w =
                ContinuousAlternatingMap.compContinuousLinearMap
                  (fubiniStudyAltForm (projSpaceOpenChart.{u} N i (ιeZ.toFun ((P.chart j).symm w))))
                  (fderiv ℝ (projSpaceOpenChart.{u} N i ∘ ιeZ.toFun ∘ (P.chart j).symm) w) :=
              pullbackForm_inChart_of_mem ιeZ.toHolomorphicMap (fubiniStudyGlobalForm.{u} N)
                (P.chart_mem j) hchP hw.1 (show ιeZ.toFun ((P.chart j).symm w) ∈ _ from hw.2.1)
            rw [hpull]
            have hL_I := ιeZ.toHolomorphicMap.fderiv_real_I_smul (P.chart_mem j) hchP hw.1
              (show ιeZ.toFun ((P.chart j).symm w) ∈ _ from hw.2.1)
            have hL_inj := ιeZ.fderiv_injective (P.chart j) (P.chart_mem j)
              (projSpaceOpenChart.{u} N i) hchP w hw.1
              (show ιeZ.toFun ((P.chart j).symm w) ∈ _ from hw.2.1)
            have hvol_le := volVal_fubiniStudy_pullback_le_sum_coordProj
              (projSpaceOpenChart.{u} N i (ιeZ.toFun ((P.chart j).symm w))) _ hL_I hL_inj
            have hfd_eq : ∀ I : Fin m ↪o Fin N,
                (coordProjCLM I).comp
                  (fderiv ℝ (projSpaceOpenChart.{u} N i ∘ ιeZ.toFun ∘ (P.chart j).symm) w) =
                fderiv ℝ (fun t ↦ coordProjCLM I (projSpaceOpenChart.{u} N i
                  (ComplexPoints.map e.hom e.comm ((P.chart j).symm t).val))) w := fun I ↦ by
              have hopen : IsOpen ((P.chart j).target ∩
                  (P.chart j).symm ⁻¹' (ιeZ.toFun ⁻¹' (projSpaceOpenChart.{u} N i).source)) :=
                (P.chart j).isOpen_inter_preimage_symm
                  ((projSpaceOpenChart.{u} N i).open_source.preimage ιeZ.contMDiff.continuous)
              have hdiff : DifferentiableAt ℝ
                  (projSpaceOpenChart.{u} N i ∘ ιeZ.toFun ∘ (P.chart j).symm) w :=
                (((ιeZ.toHolomorphicMap.contDiffOn_inCharts (P.chart_mem j) hchP).contDiffAt
                  (hopen.mem_nhds ⟨hw.1, hw.2.1⟩)).restrict_scalars ℝ).differentiableAt (by simp)
              exact ((coordProjCLM I).hasFDerivAt.comp w hdiff.hasFDerivAt).fderiv.symm
            simp_rw [hfd_eq] at hvol_le
            rw [← ENNReal.ofReal_sum_of_nonneg
              (fun I _ ↦ mul_nonneg (P.pou.nonneg j _) (abs_nonneg _))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left hvol_le (P.pou.nonneg j _)
          · intro I _
            have hchP : projSpaceOpenChart.{u} N i ∈
                atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
            let U := (P.chart j).target ∩
              (P.chart j).symm ⁻¹' (ιeZ.toFun ⁻¹' (projSpaceOpenChart.{u} N i).source)
            have hU_open : IsOpen U :=
              (P.chart j).isOpen_inter_preimage_symm
                ((projSpaceOpenChart.{u} N i).open_source.preimage ιeZ.contMDiff.continuous)
            have hF_cd : ContDiffOn ℝ ∞ (fun t ↦ coordProjCLM I (projSpaceOpenChart.{u} N i
                (ComplexPoints.map e.hom e.comm ((P.chart j).symm t).val))) U :=
              (coordProjCLM I).contDiff.comp_contDiffOn
                (ContDiffOn.of_le
                  (ContDiffOn.restrict_scalars ℝ
                    (ιeZ.toHolomorphicMap.contDiffOn_inCharts (P.chart_mem j) hchP)) (by simp))
            have hfd_cont : ContinuousOn (fderiv ℝ (fun t ↦ coordProjCLM I
                (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm
                  ((P.chart j).symm t).val)))) U :=
              (hF_cd.continuousOn_fderivWithin hU_open.uniqueDiffOn (by simp)).congr fun w hw ↦
                (fderivWithin_of_isOpen hU_open hw).symm
            have hdet_cont : ContinuousOn (fun w ↦ |LinearMap.det (fderiv ℝ (fun t ↦
                coordProjCLM I (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm
                  ((P.chart j).symm t).val))) w).toLinearMap|) U :=
              continuous_abs.comp_continuousOn ((continuous_det_clm m).comp_continuousOn hfd_cont)
            have hpou_cont : ContinuousOn (fun w ↦ P.pou j ((P.chart j).symm w)) U :=
              ContinuousOn.mono
                (ContDiffOn.continuousOn
                  (subvarietyChartPartition_pou_contDiffOn P j (P.chart j) (P.chart_mem j)))
                Set.inter_subset_left
            have hprod_cont : ContinuousOn (fun w ↦ ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
                |LinearMap.det (fderiv ℝ (fun t ↦ coordProjCLM I (projSpaceOpenChart.{u} N i
                  (ComplexPoints.map e.hom e.comm ((P.chart j).symm t).val))) w).toLinearMap|))
                ((P.chart j).target ∩ (P.chart j).symm ⁻¹' Z_ball i) :=
              (ENNReal.continuous_ofReal.comp_continuousOn (hpou_cont.mul hdet_cont)).mono
                fun w hw ↦ ⟨hw.1, hw.2.1⟩
            exact hprod_cont.aemeasurable hS_meas
  calc (∑' j : P.idx, _)
      ≤ ∑' j : P.idx, ∑ i : Fin (N + 1), ∑ I : Fin m ↪o Fin N, _ := tsum_le_tsum hterm_le
    _ = ∑ i : Fin (N + 1), ∑ I : Fin m ↪o Fin N, ∑' j : P.idx, _ := by
        rw [tsum_finset_sum_ennreal]
        refine Finset.sum_congr rfl fun i _ ↦ tsum_finset_sum_ennreal _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun I _ ↦
        subvarietySmooth_coordProj_lintegral_lt_top e η hη i I

/-- **Integrability of ALL Pulled-Back Global `C^∞` `(2(d - p))`-Forms on `Z_reg(ℂ)`**
(`subvarietySmoothLocus_pullback_integrable`):
for EVERY global `C^∞` `(2(d - p))`-form `α` on `X(ℂ)`, its pullback `ι_{Z_reg}^* α` is
`L¹`-integrable on `Z_reg(ℂ)`! -/
theorem subvarietySmoothLocus_pullback_integrable {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) (ComplexPoints toSpecC) (2 * (d - p))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothFormIntegrable η hη (subvarietySmoothPullbackForm η hη (2 * (d - p)) α) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  obtain ⟨C, hC_nn, hC_bd⟩ := subvarietySmooth_pullback_pointwise_bound (d := d) (p := p) e η hη α
  have hvol := subvarietySmoothLocus_volume_finite (d := d) (p := p) e η hη
  dsimp only [subvarietySmoothFormIntegrable, subvarietySmoothIntegralNorm]
  calc ∑' j : P.idx, subvarietyChartTermNorm P j (subvarietySmoothPullbackForm η hη (2 * (d - p)) α)
      ≤ ∑' j : P.idx, ENNReal.ofReal C *
          ∫⁻ w in (P.chart j).target,
            ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.setLIntegral_mono_ae' (P.chart j).open_target.measurableSet
          (ae_of_all _ fun w hw ↦ ?_)
        rw [← ENNReal.ofReal_mul hC_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hC_bd (P.chart j) (P.chart_mem j) hw
        have h2 := mul_le_mul_of_nonneg_left h1 (P.pou.nonneg j ((P.chart j).symm w))
        linarith
    _ = ENNReal.ofReal C * ∑' j : P.idx, _ := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

/-- Linearity (addition) of `subvarietySmoothIntegral` on `L¹`-integrable forms on `Z_reg(ℂ)`. -/
theorem subvarietySmoothIntegral_add {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ₁ γ₂ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p)))
    (h₁ : subvarietySmoothFormIntegrable η hη γ₁)
    (h₂ : subvarietySmoothFormIntegrable η hη γ₂) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothIntegral η hη (γ₁ + γ₂) =
      subvarietySmoothIntegral η hη γ₁ + subvarietySmoothIntegral η hη γ₂ := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  have hint_ch : ∀ (γ : RealCInfForm (Fin m → ℂ)
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (2 * m)),
      subvarietySmoothFormIntegrable η hη γ →
      ∀ j : P.idx, Integrable (fun w ↦ (P.pou j ((P.chart j).symm w) : ℂ) *
        γ.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis m))
        (volume.restrict (P.chart j).target) := fun γ hγ j ↦ by
    let cj := P.chart j
    have hcj := P.chart_mem j
    have hcont_pou : ContinuousOn (fun w ↦ (P.pou j (cj.symm w) : ℂ)) cj.target :=
      Complex.continuous_ofReal.comp_continuousOn
        (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hcont_γ : ContinuousOn (fun w ↦ γ.inChart cj hcj w (stdRealBasis m)) cj.target :=
      Continuous.comp_continuousOn
        (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
        (γ.contDiffOn cj hcj).continuousOn
    let b_j : (Fin m → ℂ) → ℝ := fun w ↦
      P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖
    have hcont_pouR : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
      (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hlt : subvarietyChartTermNorm P j γ < ⊤ :=
      lt_of_le_of_lt (le_tsum (fun i ↦ subvarietyChartTermNorm P i γ) j) hγ
    have hbj_int : Integrable b_j (volume.restrict cj.target) := by
      refine ⟨(hcont_pouR.mul (continuous_norm.comp_continuousOn hcont_γ)).aestronglyMeasurable
        cj.open_target.measurableSet, ?_⟩
      have hnn : ∀ w, ‖b_j w‖ₑ = ENNReal.ofReal (b_j w) := fun w ↦
        Real.eNorm_eq_ofReal (mul_nonneg (P.pou.nonneg j _) (norm_nonneg _))
      dsimp only [HasFiniteIntegral]
      simp_rw [hnn]
      exact hlt
    refine hbj_int.mono' ((hcont_pou.mul hcont_γ).aestronglyMeasurable
      cj.open_target.measurableSet) (ae_of_all _ fun w ↦ ?_)
    dsimp only [b_j]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.pou.nonneg j _)]
  have hsum : ∀ (γ : RealCInfForm (Fin m → ℂ)
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (2 * m)),
      subvarietySmoothFormIntegrable η hη γ →
      Summable (fun j : P.idx ↦ subvarietyChartTermInt P j γ) := fun γ hγ ↦ by
    have hbd : Summable (fun j : P.idx ↦ (subvarietyChartTermNorm P j γ).toReal) :=
      ENNReal.summable_toReal hγ.ne
    refine Summable.of_norm_bounded hbd fun j ↦ ?_
    let cj := P.chart j
    have hcj := P.chart_mem j
    have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
      (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
    have hcont_γ : ContinuousOn (fun w ↦ γ.inChart cj hcj w (stdRealBasis m)) cj.target :=
      Continuous.comp_continuousOn
        (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
        (γ.contDiffOn cj hcj).continuousOn
    have hmeas_b : AEStronglyMeasurable
        (fun w ↦ P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖)
        (volume.restrict cj.target) :=
      (hcont_pou.mul (continuous_norm.comp_continuousOn hcont_γ)).aestronglyMeasurable
        cj.open_target.measurableSet
    calc ‖subvarietyChartTermInt P j γ‖
        ≤ ∫ w in cj.target,
            ‖(P.pou j (cj.symm w) : ℂ) * γ.inChart cj hcj w (stdRealBasis m)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ w in cj.target, P.pou j (cj.symm w) * ‖γ.inChart cj hcj w (stdRealBasis m)‖ := by
          refine MeasureTheory.setIntegral_congr_fun cj.open_target.measurableSet fun w _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.pou.nonneg j _)]
      _ = (subvarietyChartTermNorm P j γ).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun w ↦ mul_nonneg (P.pou.nonneg j _) (norm_nonneg _)) hmeas_b
  have hterm : ∀ j : P.idx, subvarietyChartTermInt P j (γ₁ + γ₂) =
      subvarietyChartTermInt P j γ₁ + subvarietyChartTermInt P j γ₂ := fun j ↦ by
    dsimp only [subvarietyChartTermInt]
    have hfun : (fun w ↦ (P.pou j ((P.chart j).symm w) : ℂ) *
          (γ₁ + γ₂).inChart (P.chart j) (P.chart_mem j) w (stdRealBasis m)) =
        (fun w ↦ (P.pou j ((P.chart j).symm w) : ℂ) *
            γ₁.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis m) +
          (P.pou j ((P.chart j).symm w) : ℂ) *
            γ₂.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis m)) := by
      funext w; change _ * (γ₁.inChart _ _ w (stdRealBasis m) +
        γ₂.inChart _ _ w (stdRealBasis m)) = _; ring
    rw [hfun, MeasureTheory.integral_add (hint_ch γ₁ h₁ j) (hint_ch γ₂ h₂ j)]
  change ∑' j : P.idx, subvarietyChartTermInt P j (γ₁ + γ₂) =
    (∑' j : P.idx, subvarietyChartTermInt P j γ₁) +
    (∑' j : P.idx, subvarietyChartTermInt P j γ₂)
  simp_rw [hterm]
  exact (hsum γ₁ h₁).tsum_add (hsum γ₂ h₂)

/-- Linearity (negation) of `subvarietySmoothIntegral` on `Z_reg(ℂ)`. -/
theorem subvarietySmoothIntegral_neg {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p))) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothIntegral η hη (-γ) = -subvarietySmoothIntegral η hη γ := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  have hterm : ∀ j : P.idx, subvarietyChartTermInt P j (-γ) = -subvarietyChartTermInt P j γ :=
    fun j ↦ by
      dsimp only [subvarietyChartTermInt]
      have hfun : (fun w ↦ (P.pou j ((P.chart j).symm w) : ℂ) *
            (-γ).inChart (P.chart j) (P.chart_mem j) w (stdRealBasis (d - p))) =
          fun w ↦ -((P.pou j ((P.chart j).symm w) : ℂ) *
            γ.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis (d - p))) := by
        funext w; change _ * -(γ.inChart _ _ w (stdRealBasis (d - p))) = _; ring
      rw [hfun, MeasureTheory.integral_neg]
  change ∑' j : P.idx, subvarietyChartTermInt P j (-γ) =
    -(∑' j : P.idx, subvarietyChartTermInt P j γ)
  simp_rw [hterm]
  exact tsum_neg

/-- Linearity (subtraction) of `subvarietySmoothIntegral` on `L¹`-integrable forms on `Z_reg(ℂ)`. -/
theorem subvarietySmoothIntegral_sub {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (γ₁ γ₂ : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      letI := subvarietySmoothIsManifold d p toSpecC η hη
      letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      RealCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (2 * (d - p)))
    (h₁ : subvarietySmoothFormIntegrable η hη γ₁)
    (h₂ : subvarietySmoothFormIntegrable η hη γ₂) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothIntegral η hη (γ₁ - γ₂) =
      subvarietySmoothIntegral η hη γ₁ - subvarietySmoothIntegral η hη γ₂ := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  have hneg_int : subvarietySmoothFormIntegrable η hη (-γ₂) := by
    have hnorm_eq : subvarietySmoothIntegralNorm η hη (-γ₂) =
        subvarietySmoothIntegralNorm η hη γ₂ := by
      dsimp only [subvarietySmoothIntegralNorm, subvarietyChartTermNorm]
      refine tsum_congr fun j ↦ MeasureTheory.setLIntegral_congr_fun
        (canonicalSubvarietyChartPartition d p toSpecC η hη |>.chart j).open_target.measurableSet
        fun w _ ↦ by
          congr 2
          change ‖-(γ₂.inChart _ _ w (stdRealBasis (d - p)))‖ = _
          exact norm_neg _
    simpa only [subvarietySmoothFormIntegrable, hnorm_eq] using h₂
  rw [sub_eq_add_neg, subvarietySmoothIntegral_add η hη γ₁ (-γ₂) h₁ hneg_int,
    subvarietySmoothIntegral_neg η hη γ₂, sub_eq_add_neg]

end IntrinsicL1IntegralAndFiniteVolume

-- === SECTION 3: Convex-Logarithmic PSH Cutoff, Stokes Energy Bound and Vanishing of dξ ===

section ConvexLogCutoffAndDirichletDecay

/-- **Closed-Form Convex-Log Cutoff Profile (`convexLogCutoffProfile`)**:
`q(s) := exp 2 · expNegInvGlue ((1 - s) / 2)`.
It is globally `C^∞`, satisfies `q(0) = 1`, `q(s) = 0` for `s ≥ 1`, `0 ≤ q(s) ≤ 1`,
`-2 ≤ q'(s) ≤ 0`, and `q''(s) ≥ 0` (convex!) for all `s ≥ 0`. -/
def convexLogCutoffProfile (s : ℝ) : ℝ :=
  Real.exp 2 * expNegInvGlue ((1 - s) / 2)

lemma convexLogCutoffProfile_contDiff : ContDiff ℝ ∞ convexLogCutoffProfile :=
  contDiff_const.mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2))

lemma convexLogCutoffProfile_zero : convexLogCutoffProfile 0 = 1 := by
  dsimp only [convexLogCutoffProfile]
  have hhalf : (0 : ℝ) < (1 - 0) / 2 := by norm_num
  simp only [expNegInvGlue, not_le.mpr hhalf, ↓reduceIte]
  norm_num [← Real.exp_add]

lemma convexLogCutoffProfile_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    convexLogCutoffProfile s = 0 := by
  dsimp only [convexLogCutoffProfile]
  rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

lemma convexLogCutoffProfile_nonneg (s : ℝ) : 0 ≤ convexLogCutoffProfile s :=
  mul_nonneg (Real.exp_pos 2).le (expNegInvGlue.nonneg _)

lemma convexLogCutoffProfile_le_one {s : ℝ} (hs : 0 ≤ s) : convexLogCutoffProfile s ≤ 1 := by
  dsimp only [convexLogCutoffProfile]
  by_cases hs1 : 1 ≤ s
  · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]; linarith
  · push Not at hs1
    have hx_pos : 0 < (1 - s) / 2 := by linarith
    simp only [expNegInvGlue, not_le.mpr hx_pos, ↓reduceIte]
    rw [← Real.exp_add]
    have hinv : (2 : ℝ) ≤ ((1 - s) / 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hx_pos]; linarith
    calc Real.exp (2 + -((1 - s) / 2)⁻¹)
        ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

/-- Explicit first derivative of `convexLogCutoffProfile` everywhere on `ℝ`. -/
lemma convexLogCutoffProfile_hasDerivAt (s : ℝ) :
    HasDerivAt convexLogCutoffProfile
      (-(Real.exp 2 / 2) * (((1 - s) / 2)⁻¹) ^ 2 * expNegInvGlue ((1 - s) / 2)) s := by
  have h1 : HasDerivAt (fun x ↦ (1 : ℝ[X]).eval x⁻¹ * expNegInvGlue x)
      ((Polynomial.X ^ 2 * ((1 : ℝ[X]) - Polynomial.derivative (R := ℝ) 1)).eval ((1 - s) / 2)⁻¹ *
        expNegInvGlue ((1 - s) / 2)) ((1 - s) / 2) :=
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 ((1 - s) / 2)
  have h1' : HasDerivAt expNegInvGlue
      ((((1 - s) / 2)⁻¹) ^ 2 * expNegInvGlue ((1 - s) / 2)) ((1 - s) / 2) := by
    have hfun : (fun x ↦ (1 : ℝ[X]).eval x⁻¹ * expNegInvGlue x) = expNegInvGlue := by
      funext x; simp
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    simp
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2 : ℝ)) s := by
    have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const 2
    exact h.congr_deriv (by ring)
  have hcomp := (h1'.comp s hlin).const_mul (Real.exp 2)
  exact hcomp.congr_deriv (by ring)

/-- Explicit second derivative of `convexLogCutoffProfile` everywhere on `ℝ`. -/
lemma convexLogCutoffProfile_hasDerivAt_deriv (s : ℝ) :
    HasDerivAt (deriv convexLogCutoffProfile)
      ((Real.exp 2 / 4) * (((1 - s) / 2)⁻¹) ^ 3 * (((1 - s) / 2)⁻¹ - 2) *
        expNegInvGlue ((1 - s) / 2)) s := by
  have hEq : deriv convexLogCutoffProfile =
      fun t ↦ -(Real.exp 2 / 2) *
        ((Polynomial.X ^ 2 : ℝ[X]).eval ((1 - t) / 2)⁻¹ * expNegInvGlue ((1 - t) / 2)) := by
    funext t
    rw [(convexLogCutoffProfile_hasDerivAt t).deriv]
    simp [mul_assoc]
  rw [hEq]
  have h2 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) ((1 - s) / 2)
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2 : ℝ)) s := by
    have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const 2
    exact h.congr_deriv (by ring)
  have hcomp := (h2.comp s hlin).const_mul (-(Real.exp 2 / 2))
  refine hcomp.congr_deriv ?_
  simp [Polynomial.eval_pow, Polynomial.eval_X]
  ring

lemma convexLogCutoffProfile_deriv_bounds {s : ℝ} (hs : 0 ≤ s) :
    -2 ≤ deriv convexLogCutoffProfile s ∧ deriv convexLogCutoffProfile s ≤ 0 := by
  rw [(convexLogCutoffProfile_hasDerivAt s).deriv]
  by_cases hs1 : 1 ≤ s
  · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
    exact ⟨by norm_num, le_rfl⟩
  · push Not at hs1
    have hx_pos : 0 < (1 - s) / 2 := by linarith
    simp only [expNegInvGlue, not_le.mpr hx_pos, ↓reduceIte]
    let t : ℝ := ((1 - s) / 2)⁻¹
    have ht_ge : 2 ≤ t := by
      dsimp only [t]; rw [le_inv_comm₀ (by norm_num) hx_pos]; linarith
    have hle0 : -(Real.exp 2 / 2) * t ^ 2 * Real.exp (-t) ≤ 0 := by
      have : 0 ≤ (Real.exp 2 / 2) * t ^ 2 * Real.exp (-t) := by positivity
      linarith
    have hexp_ge : t ^ 2 / 4 ≤ Real.exp (t - 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t - 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, div_one] at hsum
      nlinarith [sq_nonneg (t / 2 - 1)]
    have hmul_exp : t ^ 2 * Real.exp (-t) ≤ 4 * Real.exp (-2) := by
      have h1 : (t ^ 2 / 4) * (4 * Real.exp (-t)) ≤ Real.exp (t - 2) * (4 * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      have h2 : Real.exp (t - 2) * Real.exp (-t) = Real.exp (-2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hmul_e2 : Real.exp 2 * (t ^ 2 * Real.exp (-t)) ≤ 4 := by
      calc Real.exp 2 * (t ^ 2 * Real.exp (-t))
          ≤ Real.exp 2 * (4 * Real.exp (-2)) :=
            mul_le_mul_of_nonneg_left hmul_exp (Real.exp_pos 2).le
        _ = 4 * (Real.exp 2 * Real.exp (-2)) := by ring
        _ = 4 := by rw [← Real.exp_add]; norm_num
    exact ⟨by nlinarith, hle0⟩

lemma convexLogCutoffProfile_deriv2_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv (deriv convexLogCutoffProfile) s := by
  rw [(convexLogCutoffProfile_hasDerivAt_deriv s).deriv]
  by_cases hs1 : 1 ≤ s
  · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
  · push Not at hs1
    have hx_pos : 0 < (1 - s) / 2 := by linarith
    have ht_ge : 2 ≤ ((1 - s) / 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hx_pos]; linarith
    have h1 : 0 ≤ (Real.exp 2 / 4) * (((1 - s) / 2)⁻¹) ^ 3 := by positivity
    have h2 : 0 ≤ ((1 - s) / 2)⁻¹ - 2 := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) (expNegInvGlue.nonneg _)

/-- Helper: every permutation of `Fin (r + 1) × Fin 2` acting identically on the `Fin 2` factor is
even (a product of two conjugate copies of `σ`). -/
private lemma sign_prodCongr_refl_fin2 (r : ℕ) (σ : Equiv.Perm (Fin (r + 1))) :
    Equiv.Perm.sign (Equiv.prodCongr σ (Equiv.refl (Fin 2))) = 1 := by
  let copy₀ : Equiv.Perm (Fin (r + 1) × Fin 2) :=
    { toFun := fun p ↦ if p.2 = 0 then (σ p.1, 0) else p
      invFun := fun p ↦ if p.2 = 0 then (σ.symm p.1, 0) else p
      left_inv := fun ⟨k, b⟩ ↦ by by_cases hb : b = 0 <;> simp [hb]
      right_inv := fun ⟨k, b⟩ ↦ by by_cases hb : b = 0 <;> simp [hb] }
  let copy₁ : Equiv.Perm (Fin (r + 1) × Fin 2) :=
    { toFun := fun p ↦ if p.2 = 1 then (σ p.1, 1) else p
      invFun := fun p ↦ if p.2 = 1 then (σ.symm p.1, 1) else p
      left_inv := fun ⟨k, b⟩ ↦ by by_cases hb : b = 1 <;> simp [hb]
      right_inv := fun ⟨k, b⟩ ↦ by by_cases hb : b = 1 <;> simp [hb] }
  let sw : Equiv.Perm (Fin (r + 1) × Fin 2) :=
    Equiv.prodCongr (Equiv.refl (Fin (r + 1))) (Equiv.swap (0 : Fin 2) 1)
  have hprod : Equiv.prodCongr σ (Equiv.refl (Fin 2)) = copy₀ * copy₁ := by
    ext ⟨k, b⟩ <;> fin_cases b <;> simp [copy₀, copy₁]
  have hconj : copy₁ = sw * copy₀ * sw⁻¹ := by
    ext ⟨k, b⟩ <;> fin_cases b <;> simp [copy₀, copy₁, sw]
  rw [hprod, map_mul, hconj, map_mul, map_mul, map_inv]
  have hsq : Equiv.Perm.sign copy₀ * Equiv.Perm.sign copy₀ = 1 := Int.units_mul_self _
  have hsw : Equiv.Perm.sign sw * (Equiv.Perm.sign sw)⁻¹ = 1 := mul_inv_cancel _
  rw [mul_assoc, mul_left_comm (Equiv.Perm.sign sw), ← mul_assoc, hsq, one_mul, hsw]

/-- **Exact Contraction of a `2`-Form against `ω_std^{m - 1}` on `stdRealBasis m`**:
`(α ∧ ω_std^{m - 1})(stdRealBasis m) = (m - 1)! · ∑_{j : Fin m} α(e_{2j}, e_{2j+1})`. -/
private lemma altWedge_twoForm_stdKahlerPower_basis_succ (r : ℕ)
    (α : (Fin (r + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 + 2 * r = 2 * (r + 1))
        (altWedge α (altTwoFormPower (stdKahlerAltForm (r + 1)) r)) (stdRealBasis (r + 1)) =
      (r.factorial : ℂ) *
        ∑ j : Fin (r + 1), α ![stdRealBasis (r + 1) ⟨2 * j.val, by omega⟩,
          stdRealBasis (r + 1) ⟨2 * j.val + 1, by omega⟩] := by
  rw [altDomCast_apply]
  have hden : (((2 : ℕ).factorial * (2 * r).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 2) (Nat.factorial_ne_zero (2 * r))
  apply mul_left_cancel₀ hden
  rw [altWedge_eq_perm_sum]
  let eCast : Fin (2 + 2 * r) ≃ Fin (2 * (r + 1)) := finCongr (by omega)
  let b := stdRealBasis (r + 1)
  -- Reindex permutations from `Fin (2 + 2 * r)` to `Fin (2 * (r + 1))`:
  have hreidx :
      ∑ τ : Equiv.Perm (Fin (2 + 2 * r)),
          (Equiv.Perm.sign τ : ℤ) •
            (α (fun i : Fin 2 ↦ (b ∘ eCast) (τ (Fin.castAdd (2 * r) i))) *
              altTwoFormPower (stdKahlerAltForm (r + 1)) r
                (fun s : Fin (2 * r) ↦ (b ∘ eCast) (τ (Fin.natAdd 2 s)))) =
      ∑ τ : Equiv.Perm (Fin (2 * (r + 1))),
          (Equiv.Perm.sign τ : ℤ) •
            (α ![b (τ ⟨0, by omega⟩), b (τ ⟨1, by omega⟩)] *
              altTwoFormPower (stdKahlerAltForm (r + 1)) r
                (fun s : Fin (2 * r) ↦ b (τ ⟨2 + s.val, by omega⟩))) := by
    refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    refine congrArg ((Equiv.Perm.sign τ : ℤ) • ·) (congrArg₂ (· * ·) ?_ ?_)
    · congr 1; funext i; fin_cases i <;> (change b _ = b _; congr 2)
    · rfl
  rw [hreidx]
  -- Every `τ` with `τ 1 ≠ pairMate (τ 0)` contributes `0` by unpaired vanishing of `ω_std^r`:
  let paired : Finset (Equiv.Perm (Fin (2 * (r + 1)))) :=
    Finset.univ.filter fun τ ↦ τ ⟨1, by omega⟩ = pairMate (τ ⟨0, by omega⟩)
  have hfilt :
      ∑ τ : Equiv.Perm (Fin (2 * (r + 1))),
          (Equiv.Perm.sign τ : ℤ) •
            (α ![b (τ ⟨0, by omega⟩), b (τ ⟨1, by omega⟩)] *
              altTwoFormPower (stdKahlerAltForm (r + 1)) r
                (fun s : Fin (2 * r) ↦ b (τ ⟨2 + s.val, by omega⟩))) =
      ∑ τ ∈ paired,
          (Equiv.Perm.sign τ : ℤ) •
            (α ![b (τ ⟨0, by omega⟩), b (τ ⟨1, by omega⟩)] *
              altTwoFormPower (stdKahlerAltForm (r + 1)) r
                (fun s : Fin (2 * r) ↦ b (τ ⟨2 + s.val, by omega⟩))) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hτ ↦ ?_
    simp only [paired, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    -- Since `τ 1 ≠ pairMate (τ 0)` and `pairMate (τ 0) ≠ τ 0`, `pairMate (τ 0)` lies in
    -- `{τ (2 + s) | s : Fin (2 * r)}`, while its mate `τ 0` does NOT!
    let v : Fin (2 * r) → Fin (2 * (r + 1)) := fun s ↦ τ ⟨2 + s.val, by omega⟩
    let pm : Fin (2 * (r + 1)) := pairMate (τ ⟨0, by omega⟩)
    have hpm_ne : pm ≠ τ ⟨0, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only [pm, pairMate] at hv
      omega
    have hpre_ge : 2 ≤ (τ.symm pm).val := by
      by_contra hlt; push Not at hlt
      have h01 : τ.symm pm = ⟨0, by omega⟩ ∨ τ.symm pm = ⟨1, by omega⟩ := by
        rcases (by omega : (τ.symm pm).val = 0 ∨ (τ.symm pm).val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases h01 with h0 | h1
      · have := congrArg τ h0; simp only [Equiv.apply_symm_apply] at this
        exact hpm_ne this
      · have := congrArg τ h1; simp only [Equiv.apply_symm_apply] at this
        exact hτ this.symm
    let a : Fin (2 * r) := ⟨(τ.symm pm).val - 2, by have := (τ.symm pm).isLt; omega⟩
    have hva : v a = pm := by
      dsimp only [v, a]
      have hidx : (⟨2 + ((τ.symm pm).val - 2), by omega⟩ : Fin (2 * (r + 1))) = τ.symm pm :=
        Fin.ext (by dsimp; omega)
      rw [hidx, Equiv.apply_symm_apply]
    have hnot_rng : pairMate (v a) ∉ Set.range v := by
      rw [hva]; dsimp only [pm]; rw [pairMate_involutive]
      rintro ⟨s, hs⟩
      have hidx := τ.injective hs
      have hv := congrArg Fin.val hidx; dsimp at hv; omega
    have h0 := altTwoFormPower_stdKahler_eq_zero_of_unpaired v a hnot_rng
    change (Equiv.Perm.sign τ : ℤ) •
      (α ![b (τ ⟨0, by omega⟩), b (τ ⟨1, by omega⟩)] *
        altTwoFormPower (stdKahlerAltForm (r + 1)) r (b ∘ v)) = 0
    rw [h0, mul_zero, smul_zero]
  rw [hfilt]
  -- Partition `paired` by `j : Fin (r + 1)` where `τ 0 ∈ {2j, 2j+1}` via an explicit equivalence
  -- `Fin (r + 1) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * r)) ≃ paired`!
  let ePair : Fin (2 * (r + 1)) ≃ Fin (r + 1) × Fin 2 :=
    { toFun := fun c ↦ (⟨c.val / 2, by omega⟩, ⟨c.val % 2, Nat.mod_lt _ (by omega)⟩)
      invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      left_inv := fun c ↦ Fin.ext (by dsimp; omega)
      right_inv := fun ⟨k, c⟩ ↦ Prod.ext (Fin.ext (by dsimp; have := c.isLt; omega))
        (Fin.ext (by dsimp; have := c.isLt; omega)) }
  let σ_j (j : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) :=
    Equiv.ofBijective (Fin.cases j j.succAbove)
      ((Finite.injective_iff_bijective).mp fun a ↦
        Fin.cases
          (fun b ↦ Fin.cases (fun _ ↦ rfl) (fun b' h ↦ absurd h.symm (j.succAbove_ne b')) b)
          (fun a' b ↦ Fin.cases (fun h ↦ absurd h (j.succAbove_ne a'))
            (fun b' h ↦ congrArg Fin.succ (j.succAbove_right_injective h)) b) a)
  let e_j (j : Fin (r + 1)) : Equiv.Perm (Fin (2 * (r + 1))) :=
    Equiv.permCongr ePair.symm (Equiv.prodCongr (σ_j j) (Equiv.refl (Fin 2)))
  have hej_sign : ∀ j : Fin (r + 1), Equiv.Perm.sign (e_j j) = 1 := fun j ↦ by
    dsimp only [e_j]
    rw [Equiv.Perm.sign_permCongr, sign_prodCongr_refl_fin2]
  have hej_0 : ∀ j : Fin (r + 1), e_j j ⟨0, by omega⟩ = ⟨2 * j.val, by omega⟩ := fun j ↦ by
    apply Fin.ext; simp [e_j, ePair, σ_j]
  have hej_1 : ∀ j : Fin (r + 1), e_j j ⟨1, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := fun j ↦ by
    apply Fin.ext
    change 2 * (σ_j j ⟨1 / 2, by omega⟩).val + 1 % 2 = 2 * j.val + 1
    have h0 : (⟨1 / 2, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
    rw [h0]; simp [σ_j]
  have hej_add2 : ∀ (j : Fin (r + 1)) (s : Fin (2 * r)),
      e_j j ⟨2 + s.val, by omega⟩ =
        ⟨2 * (j.succAbove ⟨s.val / 2, by omega⟩).val + s.val % 2,
          by have := (j.succAbove ⟨s.val / 2, by omega⟩).isLt; omega⟩ := fun j s ↦ by
    apply Fin.ext
    have hdiv : (⟨(2 + s.val) / 2, by omega⟩ : Fin (r + 1)) =
        Fin.succ ⟨s.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hmod : (2 + s.val) % 2 = s.val % 2 := by omega
    change 2 * (σ_j j ⟨(2 + s.val) / 2, by omega⟩).val + (2 + s.val) % 2 = _
    rw [hdiv, hmod]
    change 2 * (j.succAbove ⟨s.val / 2, by omega⟩).val + s.val % 2 = _
    rfl
  let eSplit : Fin (2 * (r + 1)) ≃ Fin 2 ⊕ Fin (2 * r) :=
    { toFun := fun c ↦ if h : c.val < 2 then Sum.inl ⟨c.val, h⟩
        else Sum.inr ⟨c.val - 2, by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr k => ⟨2 + k.val, by omega⟩
      left_inv := fun c ↦ by
        by_cases h : c.val < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.isLt]
        | inr k =>
          have hnot : ¬ 2 + k.val < 2 := by omega
          simp [hnot] }
  let blk (π₀ : Equiv.Perm (Fin 2)) (π₁ : Equiv.Perm (Fin (2 * r))) :
      Equiv.Perm (Fin (2 * (r + 1))) :=
    Equiv.permCongr eSplit.symm (Equiv.sumCongr π₀ π₁)
  have hblk_sign : ∀ π₀ π₁,
      Equiv.Perm.sign (blk π₀ π₁) = Equiv.Perm.sign π₀ * Equiv.Perm.sign π₁ := fun π₀ π₁ ↦ by
    dsimp only [blk]
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  have hblk_lt2 : ∀ π₀ π₁ (k : ℕ) (hk : k < 2),
      blk π₀ π₁ ⟨k, by omega⟩ = ⟨(π₀ ⟨k, hk⟩).val, by omega⟩ := fun π₀ π₁ k hk ↦ by
    apply Fin.ext
    change (eSplit.symm (Equiv.sumCongr π₀ π₁
      (if h : k < 2 then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k - 2, by omega⟩))).val = _
    simp only [hk, ↓reduceDIte]; rfl
  have hblk_add2 : ∀ π₀ π₁ (s : Fin (2 * r)),
      blk π₀ π₁ ⟨2 + s.val, by omega⟩ = ⟨2 + (π₁ s).val, by omega⟩ := fun π₀ π₁ s ↦ by
    apply Fin.ext
    have hnot : ¬ 2 + s.val < 2 := by omega
    change (eSplit.symm (Equiv.sumCongr π₀ π₁
      (if h : 2 + s.val < 2 then Sum.inl ⟨2 + s.val, h⟩
       else Sum.inr ⟨2 + s.val - 2, by omega⟩))).val = _
    simp only [hnot, ↓reduceDIte]
    have hs : (⟨2 + s.val - 2, by omega⟩ : Fin (2 * r)) = s := Fin.ext (by dsimp; omega)
    rw [Equiv.sumCongr_apply, Sum.map_inr, hs]; rfl
  -- Bijection `Fin (r + 1) × Perm (Fin 2) × Perm (Fin (2 * r)) → paired`:
  have hbij :
      ∑ τ ∈ paired,
          (Equiv.Perm.sign τ : ℤ) •
            (α ![b (τ ⟨0, by omega⟩), b (τ ⟨1, by omega⟩)] *
              altTwoFormPower (stdKahlerAltForm (r + 1)) r
                (fun s : Fin (2 * r) ↦ b (τ ⟨2 + s.val, by omega⟩))) =
      ∑ p : Fin (r + 1) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * r)),
          (Equiv.Perm.sign (e_j p.1 * blk p.2.1 p.2.2) : ℤ) •
            (α ![b ((e_j p.1 * blk p.2.1 p.2.2) ⟨0, by omega⟩),
                  b ((e_j p.1 * blk p.2.1 p.2.2) ⟨1, by omega⟩)] *
              altTwoFormPower (stdKahlerAltForm (r + 1)) r
                (fun s : Fin (2 * r) ↦
                  b ((e_j p.1 * blk p.2.1 p.2.2) ⟨2 + s.val, by omega⟩))) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ e_j p.1 * blk p.2.1 p.2.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨j, π₀, π₁⟩ _
      simp only [paired, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
        Function.comp_apply]
      rw [hblk_lt2 π₀ π₁ 0 (by omega), hblk_lt2 π₀ π₁ 1 (by omega)]
      have h01 : (π₀ 0 = 0 ∧ π₀ 1 = 1) ∨ (π₀ 0 = 1 ∧ π₀ 1 = 0) := by
        have hne : π₀ 0 ≠ π₀ 1 := fun h ↦ absurd (π₀.injective h) (by decide)
        generalize h0 : π₀ 0 = a0 at hne ⊢
        generalize h1 : π₀ 1 = a1 at hne ⊢
        fin_cases a0 <;> fin_cases a1 <;> simp_all
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hv0 : (⟨(π₀ 0).val, by omega⟩ : Fin (2 * (r + 1))) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [h0])
        have hv1 : (⟨(π₀ 1).val, by omega⟩ : Fin (2 * (r + 1))) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [h1])
        change e_j j ⟨(π₀ 1).val, by omega⟩ = pairMate (e_j j ⟨(π₀ 0).val, by omega⟩)
        rw [hv0, hv1, hej_0, hej_1]; apply Fin.ext; simp [pairMate]
      · have hv0 : (⟨(π₀ 0).val, by omega⟩ : Fin (2 * (r + 1))) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [h0])
        have hv1 : (⟨(π₀ 1).val, by omega⟩ : Fin (2 * (r + 1))) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [h1])
        change e_j j ⟨(π₀ 1).val, by omega⟩ = pairMate (e_j j ⟨(π₀ 0).val, by omega⟩)
        rw [hv0, hv1, hej_0, hej_1]; apply Fin.ext; simp [pairMate]; omega
    · rintro ⟨j₁, π₀₁, π₁₁⟩ _ ⟨j₂, π₀₂, π₁₂⟩ _ hEq
      have h0_eq : (e_j j₁ * blk π₀₁ π₁₁) ⟨0, by omega⟩ =
          (e_j j₂ * blk π₀₂ π₁₂) ⟨0, by omega⟩ := congrArg (fun f ↦ f ⟨0, by omega⟩) hEq
      simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h0_eq
      rw [hblk_lt2 π₀₁ π₁₁ 0 (by omega), hblk_lt2 π₀₂ π₁₂ 0 (by omega)] at h0_eq
      have hdiv : ∀ (j : Fin (r + 1)) (a : Fin 2), (e_j j ⟨a.val, by omega⟩).val / 2 = j.val :=
        fun j a ↦ by
          fin_cases a
          · rw [hej_0]; dsimp; omega
          · rw [hej_1]; dsimp; omega
      have hj : j₁ = j₂ := Fin.ext ((hdiv j₁ (π₀₁ 0)).symm.trans
        ((congrArg (fun x : Fin (2 * (r + 1)) ↦ x.val / 2) h0_eq).trans (hdiv j₂ (π₀₂ 0))))
      subst hj
      have hblk_eq : blk π₀₁ π₁₁ = blk π₀₂ π₁₂ := mul_left_cancel hEq
      have hπ₀ : π₀₁ = π₀₂ := by
        ext i
        have h := congrArg (fun f : Equiv.Perm (Fin (2 * (r + 1))) ↦ f ⟨i.val, by omega⟩)
          hblk_eq
        rw [hblk_lt2 π₀₁ π₁₁ i.val i.isLt, hblk_lt2 π₀₂ π₁₂ i.val i.isLt] at h
        simpa [Fin.eta] using congrArg Fin.val h
      have hπ₁ : π₁₁ = π₁₂ := by
        ext s
        have h := congrArg (fun f : Equiv.Perm (Fin (2 * (r + 1))) ↦ f ⟨2 + s.val, by omega⟩)
          hblk_eq
        rw [hblk_add2, hblk_add2] at h
        have hv := congrArg Fin.val h; dsimp at hv; omega
      subst hπ₀; subst hπ₁; rfl
    · intro τ hτ
      simp only [paired, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      let x0 : ℕ := (τ ⟨0, by omega⟩).val
      have hx0_lt : x0 < 2 * (r + 1) := (τ ⟨0, by omega⟩).isLt
      let j : Fin (r + 1) := ⟨x0 / 2, by omega⟩
      let ρ : Equiv.Perm (Fin (2 * (r + 1))) := (e_j j)⁻¹ * τ
      let r0 : ℕ := x0 % 2
      have hρ0_lt : (ρ ⟨0, by omega⟩).val < 2 := by
        have hmem : τ ⟨0, by omega⟩ = e_j j ⟨r0, by omega⟩ := by
          by_cases hev : r0 = 0
          · simp only [hev, hej_0]; exact Fin.ext (by change x0 = 2 * (x0 / 2); omega)
          · have hodd : r0 = 1 := by omega
            simp only [hodd, hej_1]; exact Fin.ext (by change x0 = 2 * (x0 / 2) + 1; omega)
        have hρ0 : ρ ⟨0, by omega⟩ = ⟨r0, by omega⟩ := by
          dsimp only [ρ]; rw [Equiv.Perm.mul_apply, hmem]; exact Equiv.symm_apply_apply (e_j j) _
        rw [hρ0]; dsimp; omega
      have hρ1_lt : (ρ ⟨1, by omega⟩).val < 2 := by
        have h1_pair : τ ⟨1, by omega⟩ = e_j j ⟨1 - r0, by omega⟩ := by
          rw [hτ]
          by_cases hev : r0 = 0
          · simp only [hev, Nat.sub_zero, hej_1]
            apply Fin.ext; change 2 * (x0 / 2) + (1 - x0 % 2) = 2 * (x0 / 2) + 1; omega
          · have hodd : r0 = 1 := by omega
            simp only [hodd, Nat.sub_self, hej_0]
            apply Fin.ext; change 2 * (x0 / 2) + (1 - x0 % 2) = 2 * (x0 / 2); omega
        have hρ1 : ρ ⟨1, by omega⟩ = ⟨1 - r0, by omega⟩ := by
          dsimp only [ρ]; rw [Equiv.Perm.mul_apply, h1_pair]
          exact Equiv.symm_apply_apply (e_j j) _
        rw [hρ1]; dsimp; omega
      have hρ_lt2 : ∀ c : Fin (2 * (r + 1)), c.val < 2 → (ρ c).val < 2 := fun c hc ↦ by
        rcases (by omega : c.val = 0 ∨ c.val = 1) with h0 | h1
        · have : c = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hρ0_lt
        · have : c = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact hρ1_lt
      have hρ_ge2 : ∀ c : Fin (2 * (r + 1)), 2 ≤ c.val → 2 ≤ (ρ c).val := fun c hc ↦ by
        by_contra hlt; push Not at hlt
        have h01 : ρ c = ρ ⟨0, by omega⟩ ∨ ρ c = ρ ⟨1, by omega⟩ := by
          have hne : ρ ⟨0, by omega⟩ ≠ ρ ⟨1, by omega⟩ := fun h ↦ by
            have hval := congrArg Fin.val (ρ.injective h)
            simp at hval
          have hv0 := hρ0_lt; have hv1 := hρ1_lt
          by_cases h0 : (ρ c).val = (ρ ⟨0, by omega⟩).val
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by
              have hne_v : (ρ ⟨0, by omega⟩).val ≠ (ρ ⟨1, by omega⟩).val :=
                fun hv ↦ hne (Fin.ext hv)
              omega))
        rcases h01 with h0 | h1
        · have hv := congrArg Fin.val (ρ.injective h0); simp only at hv; omega
        · have hv := congrArg Fin.val (ρ.injective h1); simp only at hv; omega
      let π₀ : Equiv.Perm (Fin 2) :=
        Equiv.ofBijective (fun i : Fin 2 ↦ ⟨(ρ ⟨i.val, by omega⟩).val, hρ_lt2 _ i.isLt⟩)
          ((Finite.injective_iff_bijective).mp fun a b hab ↦ by
            have hval := congrArg Fin.val hab; dsimp at hval
            have h := ρ.injective (Fin.ext hval)
            exact Fin.ext (by simpa using congrArg Fin.val h))
      let π₁ : Equiv.Perm (Fin (2 * r)) :=
        Equiv.ofBijective (fun s : Fin (2 * r) ↦
          ⟨(ρ ⟨2 + s.val, by have := s.isLt; omega⟩).val - 2, by
            have := (ρ ⟨2 + s.val, by have := s.isLt; omega⟩).isLt
            have := hρ_ge2 ⟨2 + s.val, by have := s.isLt; omega⟩ (by dsimp; omega)
            omega⟩)
          ((Finite.injective_iff_bijective).mp fun a b hab ↦ by
            have hval := congrArg Fin.val hab; dsimp at hval
            have ha := a.isLt; have hb := b.isLt
            have hge_a := hρ_ge2 ⟨2 + a.val, by omega⟩ (by dsimp; omega)
            have hge_b := hρ_ge2 ⟨2 + b.val, by omega⟩ (by dsimp; omega)
            have h := ρ.injective (Fin.ext (by omega : (ρ ⟨2 + a.val, by omega⟩).val =
              (ρ ⟨2 + b.val, by omega⟩).val))
            have hv := congrArg Fin.val h; simp only at hv; exact Fin.ext (by omega))
      refine ⟨(j, π₀, π₁), Finset.mem_univ _, ?_⟩
      have hρ_eq : blk π₀ π₁ = ρ := by
        ext c
        by_cases hc : c.val < 2
        · have h1 : c = ⟨c.val, by omega⟩ := Fin.ext rfl
          rw [h1, hblk_lt2 π₀ π₁ c.val hc]; rfl
        · have hlt_c := c.isLt
          have h1 : c = ⟨2 + (⟨c.val - 2, by omega⟩ : Fin (2 * r)).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, hblk_add2]
          have hge := hρ_ge2 ⟨2 + (c.val - 2), by omega⟩ (by dsimp; omega)
          change 2 + ((ρ ⟨2 + (c.val - 2), by omega⟩).val - 2) = _
          have h2 : (⟨2 + (c.val - 2), by omega⟩ : Fin (2 * (r + 1))) = c :=
            Fin.ext (by dsimp; omega)
          rw [h2] at hge ⊢; omega
      rw [hρ_eq, mul_inv_cancel_left]
  rw [hbij]
  -- Evaluate each term `(j, π₀, π₁)`:
  have hterm : ∀ (p : Fin (r + 1) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * r))),
      (Equiv.Perm.sign (e_j p.1 * blk p.2.1 p.2.2) : ℤ) •
        (α ![b ((e_j p.1 * blk p.2.1 p.2.2) ⟨0, by omega⟩),
              b ((e_j p.1 * blk p.2.1 p.2.2) ⟨1, by omega⟩)] *
          altTwoFormPower (stdKahlerAltForm (r + 1)) r
            (fun s : Fin (2 * r) ↦ b ((e_j p.1 * blk p.2.1 p.2.2) ⟨2 + s.val, by omega⟩))) =
      (r.factorial : ℂ) * α ![b ⟨2 * p.1.val, by omega⟩, b ⟨2 * p.1.val + 1, by omega⟩] := by
    rintro ⟨j, π₀, π₁⟩
    rw [map_mul, hej_sign, one_mul, hblk_sign, Units.val_mul]
    have hα_val : α ![b ((e_j j * blk π₀ π₁) ⟨0, by omega⟩),
        b ((e_j j * blk π₀ π₁) ⟨1, by omega⟩)] =
        (Equiv.Perm.sign π₀ : ℤ) • α ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] := by
      have hej_lt2 : ∀ a : Fin 2, b (e_j j ⟨a.val, by omega⟩) =
          ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] a := fun a ↦ by
        fin_cases a
        · exact congrArg b (hej_0 j)
        · exact congrArg b (hej_1 j)
      have hv : ![b ((e_j j * blk π₀ π₁) ⟨0, by omega⟩),
          b ((e_j j * blk π₀ π₁) ⟨1, by omega⟩)] =
          (![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩]) ∘ π₀ := by
        funext i
        fin_cases i
        · change b (e_j j (blk π₀ π₁ ⟨0, by omega⟩)) = _
          rw [hblk_lt2 π₀ π₁ 0 (by omega)]; exact hej_lt2 (π₀ 0)
        · change b (e_j j (blk π₀ π₁ ⟨1, by omega⟩)) = _
          rw [hblk_lt2 π₀ π₁ 1 (by omega)]; exact hej_lt2 (π₀ 1)
      rw [hv]
      exact α.toAlternatingMap.map_perm _ π₀
    have hω_val : altTwoFormPower (stdKahlerAltForm (r + 1)) r
          (fun s : Fin (2 * r) ↦ b ((e_j j * blk π₀ π₁) ⟨2 + s.val, by omega⟩)) =
        (Equiv.Perm.sign π₁ : ℤ) • (r.factorial : ℂ) := by
      let w : Fin (2 * r) → Fin (r + 1) → ℂ := fun s ↦
        b ⟨2 * (j.succAbove ⟨s.val / 2, by omega⟩).val + s.val % 2,
          by have := (j.succAbove ⟨s.val / 2, by omega⟩).isLt; omega⟩
      have hv : (fun s : Fin (2 * r) ↦ b ((e_j j * blk π₀ π₁) ⟨2 + s.val, by omega⟩)) =
          w ∘ π₁ := by
        funext s
        change b (e_j j (blk π₀ π₁ ⟨2 + s.val, by omega⟩)) = _
        rw [hblk_add2, hej_add2]; rfl
      rw [hv]
      change (altTwoFormPower (stdKahlerAltForm (r + 1)) r).toAlternatingMap (w ∘ π₁) = _
      rw [(altTwoFormPower (stdKahlerAltForm (r + 1)) r).toAlternatingMap.map_perm w π₁]
      change (Equiv.Perm.sign π₁ : ℤ) • altTwoFormPower (stdKahlerAltForm (r + 1)) r w = _
      rw [altTwoFormPower_stdKahler_basis j.succAbove j.succAbove_right_injective]
    rw [hα_val, hω_val]
    simp only [zsmul_eq_mul, Int.cast_mul]
    have hs0 : ((Equiv.Perm.sign π₀ : ℤ) : ℂ) * ((Equiv.Perm.sign π₀ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with h | h <;> simp [h]
    have hs1 : ((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₁ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
    linear_combination
      ((Equiv.Perm.sign π₁ : ℤ) : ℂ) ^ 2 *
        α ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] * (r.factorial : ℂ) * hs0 +
      α ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] * (r.factorial : ℂ) * hs1
  simp_rw [hterm]
  have hsum_split :
      (∑ p : Fin (r + 1) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * r)),
        (r.factorial : ℂ) * α ![b ⟨2 * p.1.val, by omega⟩, b ⟨2 * p.1.val + 1, by omega⟩]) =
      ∑ j : Fin (r + 1), ∑ _π₀ : Equiv.Perm (Fin 2), ∑ _π₁ : Equiv.Perm (Fin (2 * r)),
        (r.factorial : ℂ) * α ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Fintype.sum_prod_type _
  rw [hsum_split]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  dsimp only [b]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast; ring

/-- **Exact Contraction of a `2`-Form against `ω_std^{m - 1}` on `stdRealBasis m`**:
`(α ∧ ω_std^{m - 1})(stdRealBasis m) = (m - 1)! · ∑_{j : Fin m} α(e_{2j}, e_{2j+1})`. -/
lemma altWedge_twoForm_stdKahlerPower_basis {m : ℕ} (hm : 1 ≤ m)
    (α : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 + 2 * (m - 1) = 2 * m)
        (altWedge α (altTwoFormPower (stdKahlerAltForm m) (m - 1))) (stdRealBasis m) =
      ((m - 1).factorial : ℂ) *
        ∑ j : Fin m, α ![stdRealBasis m ⟨2 * j.val, by omega⟩,
          stdRealBasis m ⟨2 * j.val + 1, by omega⟩] := by
  cases m with
  | zero => omega
  | succ r => exact altWedge_twoForm_stdKahlerPower_basis_succ r α

/-- **Pointwise Norm Bound for `1`-Form Wedged with `(2m - 1)`-Form on `stdRealBasis m`**:
if `‖β (stdRealBasis m ∘ σ)‖ ≤ B` for every `σ : Fin (2m - 1) → Fin (2m)`, then
`‖(α ∧ β)(stdRealBasis m)‖ ≤ B · ∑ r : Fin (2 * m), ‖α ![e_r]‖`. -/
lemma altWedge_one_left_norm_le {m : ℕ} (hm : 1 ≤ m)
    (α : (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin m → ℂ) [⋀^Fin (2 * m - 1)]→L[ℝ] ℂ)
    {B : ℝ} (hB : ∀ σ : Fin (2 * m - 1) → Fin (2 * m), ‖β (stdRealBasis m ∘ σ)‖ ≤ B) :
    ‖altDomCast (by omega : 1 + (2 * m - 1) = 2 * m) (altWedge α β) (stdRealBasis m)‖ ≤
      B * ∑ r : Fin (2 * m), ‖α ![stdRealBasis m r]‖ := by
  let k := 2 * m - 1
  have hden_pos : (0 : ℝ) < ((1 : ℕ).factorial * k.factorial : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos 1) (Nat.factorial_pos k)
  refine le_of_mul_le_mul_left ?_ hden_pos
  have hden_eq : ((((1 : ℕ).factorial * k.factorial : ℕ) : ℝ)) *
      ‖altDomCast (by omega : 1 + k = 2 * m) (altWedge α β) (stdRealBasis m)‖ =
      ‖(((1 : ℕ).factorial * k.factorial : ℕ) : ℂ) *
        altWedge α β (stdRealBasis m ∘ finCongr (by omega : 1 + k = 2 * m))‖ := by
    rw [altDomCast_apply, norm_mul, Complex.norm_natCast]
  rw [hden_eq, altWedge_eq_perm_sum]
  let eC : Fin (1 + k) ≃ Fin (2 * m) := finCongr (by omega)
  let b := stdRealBasis m
  have hreidx :
      ∑ τ : Equiv.Perm (Fin (1 + k)),
          (Equiv.Perm.sign τ : ℤ) •
            (α (fun i : Fin 1 ↦ (b ∘ eC) (τ (Fin.castAdd k i))) *
              β (fun s : Fin k ↦ (b ∘ eC) (τ (Fin.natAdd 1 s)))) =
      ∑ τ : Equiv.Perm (Fin (2 * m)),
          (Equiv.Perm.sign τ : ℤ) •
            (α ![b (τ ⟨0, by omega⟩)] *
              β (fun s : Fin k ↦ b (τ ⟨1 + s.val, by omega⟩))) := by
    refine Fintype.sum_equiv (Equiv.permCongr eC) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    refine congrArg ((Equiv.Perm.sign τ : ℤ) • ·) (congrArg₂ (· * ·) ?_ ?_)
    · congr 1; funext i; fin_cases i; change b _ = b _; congr 2
    · rfl
  rw [hreidx]
  have htri :
      ‖∑ τ : Equiv.Perm (Fin (2 * m)),
          (Equiv.Perm.sign τ : ℤ) •
            (α ![b (τ ⟨0, by omega⟩)] *
              β (fun s : Fin k ↦ b (τ ⟨1 + s.val, by omega⟩)))‖ ≤
      ∑ τ : Equiv.Perm (Fin (2 * m)), B * ‖α ![b (τ ⟨0, by omega⟩)]‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
    rw [zsmul_eq_mul, norm_mul, norm_mul]
    have hsign1 : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hsign1, one_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (hB (fun s : Fin k ↦ τ ⟨1 + s.val, by omega⟩)) (norm_nonneg _)
  -- Partition `Perm (Fin (2 * m))` by `r := τ 0` (each fiber has cardinality `k!`):
  have hfib_card : ∀ r : Fin (2 * m),
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (2 * m)) ↦ τ ⟨0, by omega⟩ = r).card =
        k.factorial := fun r ↦ by
    let sw := Equiv.swap (⟨0, by omega⟩ : Fin (2 * m)) r
    let e0 : {τ : Equiv.Perm (Fin (2 * m)) // τ ⟨0, by omega⟩ = r} ≃
        Equiv.Perm {c : Fin (2 * m) // c ≠ ⟨0, by omega⟩} :=
      { toFun := fun ⟨τ, hτ⟩ ↦
          { toFun := fun ⟨c, hc⟩ ↦ ⟨(sw * τ) c, fun h0 ↦ hc (by
              have h1 : τ c = r := by
                have := congrArg sw h0
                simpa [sw, Equiv.Perm.mul_apply] using this
              exact τ.injective (h1.trans hτ.symm))⟩
            invFun := fun ⟨c, hc⟩ ↦ ⟨(sw * τ)⁻¹ c, fun h0 ↦ hc (by
              have h1 : (sw * τ) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
                simp [sw, Equiv.Perm.mul_apply, hτ]
              have h2 := congrArg (sw * τ) h0
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h2
              exact h2.trans h1)⟩
            left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply (sw * τ) c)
            right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply (sw * τ) c) }
        invFun := fun ρ ↦
          let f_ρ : Equiv.Perm (Fin (2 * m)) :=
            { toFun := fun c ↦ if h : c = ⟨0, by omega⟩ then ⟨0, by omega⟩ else (ρ ⟨c, h⟩).val
              invFun := fun c ↦ if h : c = ⟨0, by omega⟩ then ⟨0, by omega⟩
                else (ρ.symm ⟨c, h⟩).val
              left_inv := fun c ↦ by
                by_cases h : c = ⟨0, by omega⟩
                · simp [h]
                · simp only [h, ↓reduceDIte, (ρ ⟨c, h⟩).prop]
                  exact congrArg Subtype.val (ρ.symm_apply_apply ⟨c, h⟩)
              right_inv := fun c ↦ by
                by_cases h : c = ⟨0, by omega⟩
                · simp [h]
                · simp only [h, ↓reduceDIte, (ρ.symm ⟨c, h⟩).prop]
                  exact congrArg Subtype.val (ρ.apply_symm_apply ⟨c, h⟩) }
          ⟨sw * f_ρ, by simp [sw, f_ρ, Equiv.Perm.mul_apply]⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ by
          apply Subtype.ext; ext c
          by_cases h : c = ⟨0, by omega⟩
          · subst h; simp [sw, Equiv.Perm.mul_apply, hτ]
          · simp [sw, Equiv.Perm.mul_apply, h]
        right_inv := fun ρ ↦ by
          ext ⟨c, hc⟩
          simp [sw, hc] }
    have hcard_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (2 * m)) ↦
          τ ⟨0, by omega⟩ = r).card =
        Fintype.card (Equiv.Perm {c : Fin (2 * m) // c ≠ ⟨0, by omega⟩}) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ((Equiv.subtypeEquivRight fun τ ↦ by simp).trans e0)
    rw [hcard_eq, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  have hsum_fib :
      ∑ τ : Equiv.Perm (Fin (2 * m)), B * ‖α ![b (τ ⟨0, by omega⟩)]‖ =
      (((1 : ℕ).factorial * k.factorial : ℕ) : ℝ) * (B * ∑ r : Fin (2 * m), ‖α ![b r]‖) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun τ : Equiv.Perm (Fin (2 * m)) ↦ τ ⟨0, by omega⟩) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hinner : ∀ r : Fin (2 * m),
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) ↦ τ ⟨0, by omega⟩ = r),
          B * ‖α ![b (τ ⟨0, by omega⟩)]‖ =
        (k.factorial : ℝ) * (B * ‖α ![b r]‖) := fun r ↦ by
      have hcongr : ∑ τ ∈ Finset.univ.filter
            (fun τ : Equiv.Perm (Fin (2 * m)) ↦ τ ⟨0, by omega⟩ = r),
            B * ‖α ![b (τ ⟨0, by omega⟩)]‖ =
          ∑ _τ ∈ Finset.univ.filter
            (fun τ : Equiv.Perm (Fin (2 * m)) ↦ τ ⟨0, by omega⟩ = r),
            B * ‖α ![b r]‖ :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          rw [(Finset.mem_filter.mp hτ).2]
      rw [hcongr, Finset.sum_const, hfib_card r, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    push_cast; ring
  exact htri.trans_eq hsum_fib

/-- On `stdKahlerAltForm m`, for a real-valued `1`-form `α`,
`(altInner (stdKahlerAltForm m) 1 α α).re = ∑ r : Fin (2 * m), ((α ![stdRealBasis m r]).re) ^ 2`. -/
lemma altInner_one_stdKahler_real {m : ℕ} (α : (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (hreal : ∀ v, (α v).im = 0) :
    (altInner (stdKahlerAltForm m) 1 α α).re =
      ∑ r : Fin (2 * m), ((α ![stdRealBasis m r]).re) ^ 2 := by
  rw [altInner_stdKahler]
  have h1 : ((1 : ℕ).factorial : ℂ)⁻¹ = 1 := by simp
  rw [h1, one_mul]
  let e1 : (Fin 1 → Fin (2 * m)) ≃ Fin (2 * m) := Equiv.funUnique (Fin 1) (Fin (2 * m))
  have hsum : (∑ I : Fin 1 → Fin (2 * m), α (stdRealBasis m ∘ I) * α (stdRealBasis m ∘ I)) =
      ∑ r : Fin (2 * m), α ![stdRealBasis m r] * α ![stdRealBasis m r] := by
    refine Fintype.sum_equiv e1 _ _ fun I ↦ ?_
    have hI : stdRealBasis m ∘ I = ![stdRealBasis m (I 0)] := by
      funext i; fin_cases i; rfl
    rw [hI]; rfl
  rw [hsum, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.mul_re, hreal ![stdRealBasis m r], mul_zero, sub_zero, sq]

/-- Global `C^∞` `0`-form on a complex `m`-manifold `M` associated to a smooth real function `f`. -/
def cinfZeroFormOfRealFun {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M] [IsManifold (𝓘(ℂ, Fin m → ℂ)) ω M]
    (f : M → ℝ)
    (hf : ∀ c ∈ atlas (Fin m → ℂ) M, ContDiffOn ℝ ∞ (f ∘ c.symm) c.target) :
    CInfDifferentialForm m M 0 where
  inChart c _ w :=
    letI := Classical.propDecidable (w ∈ c.target)
    if w ∈ c.target then
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) (f (c.symm w) : ℂ)
    else 0
  zero_outside _ _ _ hw := by classical simp [hw]
  contDiffOn c hc := by
    classical
    let hconst : ℂ →L[ℝ] ((Fin m → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      { toFun := fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) z
        map_add' := fun a b ↦ by ext v; rfl
        map_smul' := fun r a ↦ by ext v; rfl
        cont := by
          let L : ℂ →ₗ[ℝ] ((Fin m → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
            { toFun := fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) z
              map_add' := fun a b ↦ by ext v; rfl
              map_smul' := fun r a ↦ by ext v; rfl }
          exact L.continuous_of_finiteDimensional }
    have hcd : ContDiffOn ℝ ∞ (fun w ↦ hconst (Complex.ofRealCLM ((f ∘ c.symm) w))) c.target :=
      (hconst.comp Complex.ofRealCLM).contDiff.comp_contDiffOn (hf c hc)
    exact hcd.congr fun w hw ↦ by simp [hw, hconst]
  pullback_compat c₁ hc₁ c₂ hc₂ w hw := by
    classical
    have h1 : w ∈ c₁.target := hw.1
    have h2 : (c₁.symm.trans c₂) w ∈ c₂.target := c₂.map_source hw.2
    simp only [h1, h2, ↓reduceIte]
    ext v
    change (f (c₂.symm (c₂ (c₁.symm w))) : ℂ) = (f (c₁.symm w) : ℂ)
    rw [c₂.left_inv (show c₁.symm w ∈ c₂.source from hw.2)]

lemma cinfZeroFormOfRealFun_inChart_of_mem {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M] [IsManifold (𝓘(ℂ, Fin m → ℂ)) ω M]
    {f : M → ℝ} (hf : ∀ c ∈ atlas (Fin m → ℂ) M, ContDiffOn ℝ ∞ (f ∘ c.symm) c.target)
    {c : OpenPartialHomeomorph M (Fin m → ℂ)} (hc : c ∈ atlas (Fin m → ℂ) M)
    {w : Fin m → ℂ} (hw : w ∈ c.target) :
    (cinfZeroFormOfRealFun f hf).inChart c hc w =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) (f (c.symm w) : ℂ) := by
  classical
  change (if w ∈ c.target then _ else 0) = _
  simp [hw]

/-- `RealCInfForm` `0`-form corresponding to a smooth real function `f`. -/
def realCInfZeroFormOfRealFun {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M] [IsManifold (𝓘(ℂ, Fin m → ℂ)) ω M]
    (f : M → ℝ)
    (hf : ∀ c ∈ atlas (Fin m → ℂ) M, ContDiffOn ℝ ∞ (f ∘ c.symm) c.target) :
    letI := isManifold_real_infty m M
    RealCInfForm (Fin m → ℂ) M 0 :=
  letI := isManifold_real_infty m M
  cinfFormEquivReal m M 0 (cinfZeroFormOfRealFun f hf)

/-- Chart formula for `d f` on a smooth real function `f : M → ℝ`:
`(d f)(w) ![v] = (fderiv ℝ (f ∘ c.symm) w v : ℂ)`. -/
lemma cinfExtDeriv_zeroForm_inChart_of_mem {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M] [IsManifold (𝓘(ℂ, Fin m → ℂ)) ω M]
    {f : M → ℝ} (hf : ∀ c ∈ atlas (Fin m → ℂ) M, ContDiffOn ℝ ∞ (f ∘ c.symm) c.target)
    {c : OpenPartialHomeomorph M (Fin m → ℂ)} (hc : c ∈ atlas (Fin m → ℂ) M)
    {w : Fin m → ℂ} (hw : w ∈ c.target) (v : Fin m → ℂ) :
    (cinfExtDeriv m M 0 (cinfZeroFormOfRealFun f hf)).inChart c hc w ![v] =
      (fderiv ℝ (f ∘ c.symm) w v : ℂ) := by
  rw [cinfExtDeriv_inChart_of_mem _ c hc hw]
  have hdiff : DifferentiableAt ℝ ((cinfZeroFormOfRealFun f hf).inChart c hc) w :=
    (((cinfZeroFormOfRealFun f hf).contDiffOn c hc).contDiffAt
      (c.open_target.mem_nhds hw)).differentiableAt (by simp)
  rw [extDeriv_apply hdiff, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  have hev :
      (fun y ↦ (cinfZeroFormOfRealFun f hf).inChart c hc y ((0 : Fin 1).removeNth ![v])) =ᶠ[𝓝 w]
      (fun y ↦ Complex.ofRealCLM ((f ∘ c.symm) y)) := by
    filter_upwards [c.open_target.mem_nhds hw] with y hy
    rw [cinfZeroFormOfRealFun_inChart_of_mem hf hc hy]; rfl
  have hf_diff : DifferentiableAt ℝ (f ∘ c.symm) w :=
    ((hf c hc).contDiffAt (c.open_target.mem_nhds hw)).differentiableAt (by simp)
  rw [hev.fderiv_eq]
  change (fderiv ℝ (Complex.ofRealCLM ∘ (f ∘ c.symm)) w) v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp w hf_diff.hasFDerivAt).fderiv]
  rfl

/-- **Product Rule for `realCInfSmulFun`**:
`d(f • ξ) = castDeg (df ∧ ξ) + f • dξ`! -/
theorem realCInfExtDeriv_smulFun {m k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M] [IsManifold (𝓘(ℂ, Fin m → ℂ)) ω M]
    (f : M → ℝ)
    (hf : ∀ c ∈ atlas (Fin m → ℂ) M, ContDiffOn ℝ ∞ (f ∘ c.symm) c.target)
    (ξ : letI := isManifold_real_infty m M; RealCInfForm (Fin m → ℂ) M k) :
    letI := isManifold_real_infty m M
    realCInfExtDeriv (Fin m → ℂ) M k (realCInfSmulFun f hf ξ) =
      realCInfCastDeg (Nat.one_add k)
        (realCInfWedge m M 1 k
          (realCInfExtDeriv (Fin m → ℂ) M 0 (realCInfZeroFormOfRealFun f hf)) ξ) +
      realCInfSmulFun f hf (realCInfExtDeriv (Fin m → ℂ) M k ξ) := by
  let _ := isManifold_real_infty m M
  have hwedge_eq : ∀ {r : ℕ} (η : RealCInfForm (Fin m → ℂ) M r),
      realCInfWedge m M 0 r (realCInfZeroFormOfRealFun f hf) η =
        realCInfCastDeg (Nat.zero_add r).symm (realCInfSmulFun f hf η) := fun {r} η ↦ by
    apply RealCInfForm.ext; intro c hc w
    by_cases hw : w ∈ c.target
    · rw [realCInfWedge_inChart, realCInfCastDeg_inChart,
        realCInfSmulFun_inChart_of_mem hf η c hc hw]
      ext v
      have hden : (((0 : ℕ).factorial * r.factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 0) (Nat.factorial_ne_zero r)
      apply mul_left_cancel₀ hden
      rw [altWedge_eq_perm_sum, altDomCast_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have h0_eq : (realCInfZeroFormOfRealFun f hf).inChart c hc w =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) (f (c.symm w) : ℂ) :=
        cinfZeroFormOfRealFun_inChart_of_mem hf hc hw
      have hterm : ∀ τ : Equiv.Perm (Fin (0 + r)),
          (Equiv.Perm.sign τ : ℤ) •
            (((realCInfZeroFormOfRealFun f hf).inChart c hc w)
                (fun i : Fin 0 ↦ v (τ (Fin.castAdd r i))) *
              η.inChart c hc w (fun j : Fin r ↦ v (τ (Fin.natAdd 0 j)))) =
          (f (c.symm w) : ℂ) * η.inChart c hc w (v ∘ finCongr (Nat.zero_add r).symm) := fun τ ↦ by
        rw [h0_eq]
        change (Equiv.Perm.sign τ : ℤ) • ((f (c.symm w) : ℂ) *
          η.inChart c hc w (fun j : Fin r ↦ v (τ (Fin.natAdd 0 j)))) = _
        let τr : Equiv.Perm (Fin r) := Equiv.permCongr (finCongr (Nat.zero_add r)) τ
        have hcomp : (fun j : Fin r ↦ v (τ (Fin.natAdd 0 j))) =
            (v ∘ finCongr (Nat.zero_add r).symm) ∘ τr := by
          funext j; change v (τ (Fin.natAdd 0 j)) =
            v ((finCongr (Nat.zero_add r).symm) (finCongr (Nat.zero_add r)
              (τ (finCongr (Nat.zero_add r).symm j))))
          simp
        rw [hcomp]
        change (Equiv.Perm.sign τ : ℤ) • ((f (c.symm w) : ℂ) *
          (η.inChart c hc w).toAlternatingMap ((v ∘ finCongr (Nat.zero_add r).symm) ∘ τr)) = _
        rw [(η.inChart c hc w).toAlternatingMap.map_perm _ τr, Equiv.Perm.sign_permCongr]
        simp only [Units.smul_def, zsmul_eq_mul]
        have hs : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        change ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((f (c.symm w) : ℂ) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) *
            η.inChart c hc w (v ∘ finCongr (Nat.zero_add r).symm))) = _
        linear_combination (f (c.symm w) : ℂ) *
          η.inChart c hc w (v ∘ finCongr (Nat.zero_add r).symm) * hs
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      simp
    · rw [realCInfWedge_inChart, realCInfCastDeg_inChart,
        (realCInfZeroFormOfRealFun f hf).zero_outside c hc w hw,
        (realCInfSmulFun f hf η).zero_outside c hc w hw, altWedge_zero_left_form, map_zero]
  have h1 := realCInfExtDeriv_wedge (realCInfZeroFormOfRealFun f hf) ξ
  rw [hwedge_eq ξ, hwedge_eq (realCInfExtDeriv (Fin m → ℂ) M k ξ), realCInfExtDeriv_castDeg] at h1
  have h2 := congrArg (realCInfCastDeg (congrArg (· + 1) (Nat.zero_add k))) h1
  rw [realCInfCastDeg_trans, realCInfCastDeg_rfl, map_add, realCInfCastDeg_trans, map_smul,
    pow_zero, one_smul, realCInfCastDeg_trans, realCInfCastDeg_rfl] at h2
  exact h2

/-- **Exact `i • d(∂̄ g)` Formula on a Real `C^∞` Function `g : (Fin m → ℂ) → ℝ`**:
`((i • d(∂̄ g))(w)) ![u, i • u] = (1 / 2) · (D_u² g + D_{i•u}² g)`! -/
lemma complexI_smul_extDeriv_dbar_zeroForm_apply {m : ℕ}
    {g : (Fin m → ℂ) → ℝ} {w : Fin m → ℂ} (hg : ContDiffAt ℝ ∞ g w) (u : Fin m → ℂ) :
    let G : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
      fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) (g z : ℂ)
    let β : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
      fun y ↦ pointwiseBidegreeProj m 1 0 (extDeriv G y)
    ((Complex.I : ℂ) • extDeriv β w) ![u, Complex.I • u] =
      (((1 / 2 : ℝ) *
        (deriv (deriv (fun t : ℝ ↦ g (w + t • u))) 0 +
         deriv (deriv (fun s : ℝ ↦ g (w + s • (Complex.I • u)))) 0)) : ℂ) := by
  intro G β
  -- Extract open neighborhood `U` of `w` where `g` is `C^2`:
  obtain ⟨U, hUw, hU_open, hg_U⟩ :
      ∃ U : Set (Fin m → ℂ), w ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ 2 g U := by
    obtain ⟨U, hU_nhds, hU_cd⟩ :=
      (hg.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn
        (m := (2 : WithTop ℕ∞)) (by simp) (by simp)
    obtain ⟨V, hVU, hV_open, hwV⟩ := mem_nhds_iff.mp hU_nhds
    exact ⟨V, hwV, hV_open, hU_cd.mono hVU⟩
  let constRealCLM : ℝ →L[ℝ] ((Fin m → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
    { toFun := fun r ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) (r : ℂ)
      map_add' := fun a b ↦ by ext z; simp
      map_smul' := fun r a ↦ by ext z; simp [Complex.real_smul]
      cont := by
        let L₀ : ℝ →ₗ[ℝ] ((Fin m → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
          { toFun := fun r ↦
              ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0) (r : ℂ)
            map_add' := fun a b ↦ by ext z; simp
            map_smul' := fun r a ↦ by ext z; simp [Complex.real_smul] }
        exact L₀.continuous_of_finiteDimensional }
  have hβ_val : ∀ y ∈ U, ∀ v : Fin m → ℂ,
      β y ![v] = (2 : ℂ)⁻¹ *
        ((fderiv ℝ g y v : ℂ) + Complex.I * (fderiv ℝ g y (Complex.I • v) : ℂ)) := fun y hy v ↦ by
    have hgy : ContDiffAt ℝ 2 g y := hg_U.contDiffAt (hU_open.mem_nhds hy)
    have hG_cd : ContDiffAt ℝ 2 G y := constRealCLM.contDiff.contDiffAt.comp y hgy
    have hextG : ∀ x : Fin m → ℂ, extDeriv G y ![x] = (fderiv ℝ g y x : ℂ) := fun x ↦ by
      rw [extDeriv_apply (hG_cd.differentiableAt (by simp)), Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_zsmul]
      have hfun : (fun z ↦ G z ((0 : Fin 1).removeNth ![x])) = Complex.ofRealCLM ∘ g := rfl
      have hgy_diff : DifferentiableAt ℝ g y := hgy.differentiableAt (by simp)
      rw [hfun, (Complex.ofRealCLM.hasFDerivAt.comp y hgy_diff.hasFDerivAt).fderiv]
      rfl
    have hβ_slot : β y ![v] = slotProjVal (∅ : Finset (Fin 1)) (extDeriv G y) ![v] := by
      change (∑ S ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 1)),
        slotProjVal S (extDeriv G y)) ![v] = _
      rw [Finset.powersetCard_zero, Finset.sum_singleton]
    rw [hβ_slot]
    dsimp only [slotProjVal]
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [huniv, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
    have hsc0 : slotScale (∅ : Finset (Fin 1)) ∅ = 1 := by simp [slotScale]
    have hsc1 : slotScale (∅ : Finset (Fin 1)) {0} = Complex.I := by simp [slotScale]
    have hv0 : vecMulOn (∅ : Finset (Fin 1)) ![v] = ![v] := by
      funext i; fin_cases i; simp [vecMulOn]
    have hv1 : vecMulOn ({0} : Finset (Fin 1)) ![v] = ![Complex.I • v] := by
      funext i; fin_cases i; simp [vecMulOn]
    rw [hsc0, hsc1, hv0, hv1, one_mul, pow_one, hextG v, hextG (Complex.I • v)]
  -- Differentiability of `β` at `w`:
  have hβ_diff : DifferentiableAt ℝ β w := by
    have hG_cd : ContDiffOn ℝ 2 G U := constRealCLM.contDiff.comp_contDiffOn hg_U
    have hextG_cd : ContDiffAt ℝ 1 (extDeriv G) w := by
      have hcd_fderiv : ContDiffOn ℝ 1 (fderiv ℝ G) U :=
        (hG_cd.fderivWithin hU_open.uniqueDiffOn (by norm_num)).congr fun y hy ↦
          (fderivWithin_of_isOpen hU_open hy).symm
      let altCLM := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin m → ℂ) ℂ (n := 0)
      have hext_eq : extDeriv G = altCLM ∘ fderiv ℝ G := by funext y; rfl
      rw [hext_eq]
      exact altCLM.contDiff.contDiffAt.comp w (hcd_fderiv.contDiffAt (hU_open.mem_nhds hUw))
    exact ((pointwiseBidegreeProj m 1 0).contDiff.contDiffAt.comp w hextG_cd).differentiableAt
      (by simp)
  -- Directional second derivative identity `D_a D_b g = fderiv (fderiv g) w a b`:
  have hg_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) w := by
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
      (hg_U.fderivWithin hU_open.uniqueDiffOn (by norm_num)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU_open hy).symm
    exact (hcd1.contDiffAt (hU_open.mem_nhds hUw)).differentiableAt (by simp)
  have hD2 : ∀ a b : Fin m → ℂ,
      fderiv ℝ (fun y ↦ (fderiv ℝ g y b : ℂ)) w a =
        ((fderiv ℝ (fderiv ℝ g) w a b : ℝ) : ℂ) := fun a b ↦ by
    let evb : ((Fin m → ℂ) →L[ℝ] ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ b)
    have hfun : (fun y ↦ (fderiv ℝ g y b : ℂ)) = evb ∘ fderiv ℝ g := rfl
    rw [hfun, (evb.hasFDerivAt.comp w hg_fderiv_diff.hasFDerivAt).fderiv]
    rfl
  have hsymm : fderiv ℝ (fderiv ℝ g) w u (Complex.I • u) =
      fderiv ℝ (fderiv ℝ g) w (Complex.I • u) u :=
    (hg.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).isSymmSndFDerivAt
      (by simp) u (Complex.I • u)
  -- Relate `fderiv (fderiv g) w v v` to `deriv (deriv (fun t ↦ g (w + t • v))) 0`:
  have hline : ∀ v : Fin m → ℂ,
      deriv (deriv (fun t : ℝ ↦ g (w + t • v))) 0 = fderiv ℝ (fderiv ℝ g) w v v := fun v ↦ by
    have h1 : deriv (fun s : ℝ ↦ g (w + s • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ fderiv ℝ g (w + t • v) v := by
      have hcont : Continuous (fun t : ℝ ↦ w + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre : (fun t : ℝ ↦ w + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hUw)
      filter_upwards [hpre] with t ht
      have hgt : DifferentiableAt ℝ g (w + t • v) :=
        (hg_U.contDiffAt (hU_open.mem_nhds ht)).differentiableAt (by simp)
      have hlin : HasDerivAt (fun s : ℝ ↦ w + s • v) v t :=
        (((hasDerivAt_id t).smul_const v).const_add w).congr_deriv (one_smul ℝ v)
      exact (hgt.hasFDerivAt.comp_hasDerivAt t hlin).deriv
    rw [h1.deriv_eq]
    have hlin0 : HasDerivAt (fun t : ℝ ↦ w + t • v) v (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w).congr_deriv (one_smul ℝ v)
    have h0_eq : w + (0 : ℝ) • v = w := by simp
    have hev_diff : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) w)) (w + (0 : ℝ) • v) := by
      rw [h0_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w hg_fderiv_diff.hasFDerivAt
    have hcomp := hev_diff.comp_hasDerivAt (0 : ℝ) hlin0
    exact hcomp.deriv
  -- Compute `(I • extDeriv β w) ![u, I • u]`:
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, extDeriv_apply hβ_diff, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrem0 : (0 : Fin 2).removeNth ![u, Complex.I • u] = ![Complex.I • u] := by
    funext i; fin_cases i; rfl
  have hrem1 : (1 : Fin 2).removeNth ![u, Complex.I • u] = ![u] := by
    funext i; fin_cases i; rfl
  rw [hrem0, hrem1]
  have hev0 : (fun y ↦ β y ![Complex.I • u]) =ᶠ[𝓝 w]
      fun y ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ g y (Complex.I • u) : ℂ) +
        Complex.I * (-(fderiv ℝ g y u : ℂ))) := by
    filter_upwards [hU_open.mem_nhds hUw] with y hy
    rw [hβ_val y hy (Complex.I • u)]
    have hI2 : Complex.I • (Complex.I • u) = -u := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hI2, map_neg, Complex.ofReal_neg]
  have hev1 : (fun y ↦ β y ![u]) =ᶠ[𝓝 w]
      fun y ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ g y u : ℂ) +
        Complex.I * (fderiv ℝ g y (Complex.I • u) : ℂ)) := by
    filter_upwards [hU_open.mem_nhds hUw] with y hy
    exact hβ_val y hy u
  have hd_term : ∀ b : Fin m → ℂ, DifferentiableAt ℝ (fun y ↦ (fderiv ℝ g y b : ℂ)) w := fun b ↦
    (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ b)).differentiableAt.comp
      w hg_fderiv_diff
  have hterm0 : fderiv ℝ (fun y ↦ β y ![Complex.I • u]) w u =
      (2 : ℂ)⁻¹ * (((fderiv ℝ (fderiv ℝ g) w u (Complex.I • u) : ℝ) : ℂ) +
        Complex.I * (-((fderiv ℝ (fderiv ℝ g) w u u : ℝ) : ℂ))) := by
    rw [hev0.fderiv_eq]
    have h1 : HasFDerivAt
        (fun y ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ g y (Complex.I • u) : ℂ) +
          Complex.I * -(fderiv ℝ g y u : ℂ)))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun y ↦ (fderiv ℝ g y (Complex.I • u) : ℂ)) w +
          Complex.I • -(fderiv ℝ (fun y ↦ (fderiv ℝ g y u : ℂ)) w))) w :=
      ((hd_term (Complex.I • u)).hasFDerivAt.add
        ((hd_term u).hasFDerivAt.neg.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    rw [h1.fderiv]
    simp only [smul_apply, add_apply, neg_apply, smul_eq_mul, hD2]
  have hterm1 : fderiv ℝ (fun y ↦ β y ![u]) w (Complex.I • u) =
      (2 : ℂ)⁻¹ * (((fderiv ℝ (fderiv ℝ g) w (Complex.I • u) u : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (fderiv ℝ g) w (Complex.I • u) (Complex.I • u) : ℝ) : ℂ)) := by
    rw [hev1.fderiv_eq]
    have h1 : HasFDerivAt
        (fun y ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ g y u : ℂ) +
          Complex.I * (fderiv ℝ g y (Complex.I • u) : ℂ)))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun y ↦ (fderiv ℝ g y u : ℂ)) w +
          Complex.I • fderiv ℝ (fun y ↦ (fderiv ℝ g y (Complex.I • u) : ℂ)) w)) w :=
      ((hd_term u).hasFDerivAt.add
        ((hd_term (Complex.I • u)).hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    rw [h1.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, hD2]
  rw [hterm0, hterm1, hsymm, hline u, hline (Complex.I • u)]
  push_cast
  linear_combination
    (2 : ℂ)⁻¹ * (-((fderiv ℝ (fderiv ℝ g) w u u : ℝ) : ℂ) -
      ((fderiv ℝ (fderiv ℝ g) w (Complex.I • u) (Complex.I • u) : ℝ) : ℂ)) * Complex.I_mul_I

/-- **1D Chain Rule for `(q (g t / R)) ^ 2`**: explicit second derivative at `0`. -/
private lemma deriv_deriv_sq_comp_div {q g : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hg : ContDiffAt ℝ ∞ g 0) {R : ℝ} :
    deriv (deriv (fun t : ℝ ↦ (q (g t / R)) ^ 2)) 0 =
      2 * (deriv (fun t : ℝ ↦ q (g t / R)) 0) ^ 2 +
      2 * q (g 0 / R) *
        (deriv (deriv q) (g 0 / R) * (deriv g 0 / R) ^ 2 +
          deriv q (g 0 / R) * (deriv (deriv g) 0 / R)) := by
  obtain ⟨U, hU0, hU_open, hg_U⟩ : ∃ U : Set ℝ, (0 : ℝ) ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ 2 g U := by
    obtain ⟨U, hU_nhds, hU_cd⟩ :=
      (hg.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn
        (m := (2 : WithTop ℕ∞)) (by simp) (by simp)
    obtain ⟨V, hVU, hV_open, h0V⟩ := mem_nhds_iff.mp hU_nhds
    exact ⟨V, h0V, hV_open, hU_cd.mono hVU⟩
  have hq_diff : ∀ x : ℝ, DifferentiableAt ℝ q x := fun x ↦
    (hq.differentiable (by simp)).differentiableAt
  have hq'_cd : ContDiff ℝ ∞ (deriv q) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ q) :=
      hq.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
    have heq : deriv q = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ q := by
      funext x
      change deriv q x = fderiv ℝ q x 1
      rw [(hq_diff x).hasDerivAt.hasFDerivAt.fderiv]; simp
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
  have hq'_diff : ∀ x : ℝ, DifferentiableAt ℝ (deriv q) x := fun x ↦
    (hq'_cd.differentiable (by simp)).differentiableAt
  have hg'_diff : DifferentiableAt ℝ (deriv g) 0 := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
      (hg_U.fderivWithin hU_open.uniqueDiffOn (by norm_num)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU_open hy).symm
    have hev_dg : deriv g =ᶠ[𝓝 (0 : ℝ)] (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g := by
      filter_upwards [hU_open.mem_nhds hU0] with x hx
      have hgx : DifferentiableAt ℝ g x :=
        (hg_U.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      change deriv g x = fderiv ℝ g x 1
      rw [hgx.hasDerivAt.hasFDerivAt.fderiv]; simp
    have hdiff_rhs : DifferentiableAt ℝ
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd).contDiffAt
        (hU_open.mem_nhds hU0) |>.differentiableAt (by simp)
    exact hdiff_rhs.congr_of_eventuallyEq hev_dg
  have hf_at : ∀ t ∈ U,
      HasDerivAt (fun s : ℝ ↦ q (g s / R)) (deriv q (g t / R) * (deriv g t / R)) t := fun t ht ↦ by
    have hgt : HasDerivAt g (deriv g t) t :=
      ((hg_U.contDiffAt (hU_open.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hdiv : HasDerivAt (fun s : ℝ ↦ g s / R) (deriv g t / R) t := hgt.div_const R
    exact (hq_diff (g t / R)).hasDerivAt.comp t hdiv
  have hev : deriv (fun s : ℝ ↦ (q (g s / R)) ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ 2 * q (g t / R) * (deriv q (g t / R) * (deriv g t / R)) := by
    filter_upwards [hU_open.mem_nhds hU0] with t ht
    have hsq : HasDerivAt (fun s : ℝ ↦ (q (g s / R)) ^ 2)
        (2 * q (g t / R) * (deriv q (g t / R) * (deriv g t / R))) t :=
      ((hf_at t ht).pow 2).congr_deriv (by ring)
    exact hsq.deriv
  rw [hev.deriv_eq, (hf_at 0 hU0).deriv]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * q (g t / R))
      (2 * (deriv q (g 0 / R) * (deriv g 0 / R))) 0 := (hf_at 0 hU0).const_mul 2
  have hg0 : HasDerivAt (fun t : ℝ ↦ g t / R) (deriv g 0 / R) (0 : ℝ) :=
    (((hg_U.contDiffAt (hU_open.mem_nhds hU0)).differentiableAt (by simp)).hasDerivAt).div_const R
  have h2a : HasDerivAt (fun t : ℝ ↦ deriv q (g t / R))
      (deriv (deriv q) (g 0 / R) * (deriv g 0 / R)) (0 : ℝ) :=
    HasDerivAt.comp (h₂ := deriv q) (h := fun t : ℝ ↦ g t / R) (0 : ℝ)
      (hq'_diff (g 0 / R)).hasDerivAt hg0
  have h2b : HasDerivAt (fun t : ℝ ↦ deriv g t / R) (deriv (deriv g) 0 / R) (0 : ℝ) :=
    hg'_diff.hasDerivAt.div_const R
  have h2 : HasDerivAt (fun t : ℝ ↦ deriv q (g t / R) * (deriv g t / R))
      (deriv (deriv q) (g 0 / R) * (deriv g 0 / R) * (deriv g 0 / R) +
        deriv q (g 0 / R) * (deriv (deriv g) 0 / R)) (0 : ℝ) := h2a.mul h2b
  have hprod : HasDerivAt (fun t : ℝ ↦ 2 * q (g t / R) * (deriv q (g t / R) * (deriv g t / R)))
      (2 * (deriv q (g 0 / R) * (deriv g 0 / R)) * (deriv q (g 0 / R) * (deriv g 0 / R)) +
        2 * q (g 0 / R) *
          (deriv (deriv q) (g 0 / R) * (deriv g 0 / R) * (deriv g 0 / R) +
            deriv q (g 0 / R) * (deriv (deriv g) 0 / R))) (0 : ℝ) := h1.mul h2
  rw [hprod.deriv]; ring

/-- Elementary Peter–Paul inequality `√a ≤ ε + a / (4ε)` for `a ≥ 0` and `ε > 0`. -/
private lemma sqrt_le_peter_paul {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    Real.sqrt a ≤ ε + a / (4 * ε) := by
  have hsq : 0 ≤ (2 * ε - Real.sqrt a) ^ 2 := sq_nonneg _
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h4 : 0 < 4 * ε := by positivity
  have h1 : Real.sqrt a - ε ≤ a / (4 * ε) := by rw [le_div_iff₀ h4]; nlinarith
  linarith

/-- Smoothness (`C^∞`) of any `GlobalPshDefiningFunction.toFun` restricted to `Z_reg(ℂ)`. -/
private lemma subvariety_psh_contDiffOn {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    {Y : Set X} (φ : GlobalPshDefiningFunction (d := d) toSpecC Y) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    ∀ c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η),
      ContDiffOn ℝ ∞ (fun w ↦ φ.toFun (c.symm w).val) c.target := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  intro c hc w hw
  let x := (c.symm w).val
  let eX := chartAt (Fin d → ℂ) x
  have heX : eX ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ _
  have hx_src : x ∈ eX.source := mem_chart_source _ _
  have hφ_md : ContMDiffAt (𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ)) ∞ φ.toFun x := φ.contMDiff_toFun x
  rw [contMDiffAt_iff] at hφ_md
  have hφ_cdAt : ContDiffAt ℝ ∞ (φ.toFun ∘ eX.symm) (eX x) :=
    contDiffWithinAt_univ.mp (by simpa [eX, Function.comp_def] using hφ_md.2)
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (ιZ.toFun ⁻¹' eX.source)) :=
    c.isOpen_inter_preimage_symm (eX.open_source.preimage ιZ.contMDiff.continuous)
  have hF_cdAt : ContDiffAt ℝ ∞ (eX ∘ ιZ.toFun ∘ c.symm) w :=
    (((ιZ.toHolomorphicMap.contDiffOn_inCharts hc heX).contDiffAt
      (hopen.mem_nhds ⟨hw, hx_src⟩)).restrict_scalars ℝ).of_le (by simp)
  have hcomp : ContDiffAt ℝ ∞ ((φ.toFun ∘ eX.symm) ∘ (eX ∘ ιZ.toFun ∘ c.symm)) w :=
    hφ_cdAt.comp w hF_cdAt
  have hev : (fun t ↦ φ.toFun (c.symm t).val) =ᶠ[𝓝 w]
      ((φ.toFun ∘ eX.symm) ∘ (eX ∘ ιZ.toFun ∘ c.symm)) := by
    filter_upwards [hopen.mem_nhds ⟨hw, hx_src⟩] with t ht
    change φ.toFun (ιZ.toFun (c.symm t)) = φ.toFun (eX.symm (eX (ιZ.toFun (c.symm t))))
    rw [eX.left_inv ht.2]
  exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Pointwise Levi Upper Bound on `v = C₀ + 1 - log φ` along `Z_reg(ℂ)`**:
`(1/4) (D_u² v + D_{i•u}² v) ≤ D · (ω_Z(u, i • u)).re`! -/
private lemma subvariety_psh_log_levi_upper {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (φ : GlobalPshDefiningFunction (d := d) toSpecC (subvarietySingSet (toSpecC := toSpecC) η))
    (C₀ : ℝ)
    (c : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      OpenPartialHomeomorph (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (Fin (d - p) → ℂ))
    (hc : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η))
    {w : Fin (d - p) → ℂ} (hw : w ∈ c.target) (u : Fin (d - p) → ℂ) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    (1 / 4 : ℝ) *
      (deriv (deriv (fun t : ℝ ↦ C₀ + 1 - Real.log (φ.toFun (c.symm (w + t • u)).val))) 0 +
       deriv (deriv (fun s : ℝ ↦
         C₀ + 1 - Real.log (φ.toFun (c.symm (w + s • (Complex.I • u))).val))) 0) ≤
      (φ.ambientDeg : ℝ) *
        ((subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
          φ.embedding η hη).inducedKahlerForm.inChart c hc w ![u, Complex.I • u]).re := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let m := d - p
  let N := φ.embedding.ambientDim
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
    φ.embedding η hη
  let v : subvarietySmoothComplexPoints (toSpecC := toSpecC) η → ℝ :=
    fun y ↦ C₀ + 1 - Real.log (φ.toFun y.val)
  obtain ⟨i, hi_src, _⟩ := exists_unitPolydisc_chart (ιeZ.toFun (c.symm w))
  have hchP : projSpaceOpenChart.{u} N i ∈
      atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
  let G : (Fin m → ℂ) → (Fin N → ℂ) := projSpaceOpenChart.{u} N i ∘ ιeZ.toFun ∘ c.symm
  let F : ℂ → (Fin N → ℂ) := fun ζ ↦ G (w + ζ • u)
  let U_c : Set (Fin m → ℂ) :=
    c.target ∩ c.symm ⁻¹' (ιeZ.toFun ⁻¹' (projSpaceOpenChart.{u} N i).source)
  have hUc_open : IsOpen U_c :=
    c.isOpen_inter_preimage_symm
      ((projSpaceOpenChart.{u} N i).open_source.preimage ιeZ.contMDiff.continuous)
  have hw_Uc : w ∈ U_c := ⟨hw, hi_src⟩
  have hG_cdAt : ContDiffAt ℂ ω G w :=
    (ιeZ.toHolomorphicMap.contDiffOn_inCharts hc hchP).contDiffAt (hUc_open.mem_nhds hw_Uc)
  have hlin_cd : ContDiff ℂ ω (fun ζ : ℂ ↦ w + ζ • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hF_cdAt : ContDiffAt ℂ ω F 0 := by
    have h0 : w + (0 : ℂ) • u = w := by simp
    change ContDiffAt ℂ ω (G ∘ fun ζ : ℂ ↦ w + ζ • u) 0
    exact (h0 ▸ hG_cdAt).comp 0 hlin_cd.contDiffAt
  -- Positivity of numerator sum at `F 0`:
  have hφ_pos : 0 < φ.toFun (c.symm w).val := by
    refine lt_of_le_of_ne (φ.nonneg _) fun h0 ↦ (c.symm w).prop.2 ?_
    exact (φ.eq_zero_iff (c.symm w).val).mp h0.symm
  have hform_w := φ.chart_formula i (c.symm w).val hi_src
  have hF0_eq : F 0 = projSpaceOpenChart.{u} N i
      (ComplexPoints.map φ.embedding.hom φ.embedding.comm (c.symm w).val) := by
    dsimp only [F, G]; simp [ιeZ, subvarietySmoothProjImmersion,
      subvarietySmoothHolomorphicInclusion, projectiveEmbedding_holomorphicImmersion]
  have hden_pos : 0 < (1 + ∑ k : Fin N, Complex.normSq (F 0 k)) ^ φ.ambientDeg := by
    refine pow_pos ?_ _
    have hsum_nn : 0 ≤ ∑ k : Fin N, Complex.normSq (F 0 k) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    linarith
  have hnum_pos : 0 < ∑ ℓ : Fin φ.numCount,
      Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) (F 0)) (φ.numPoly ℓ)) := by
    rw [hF0_eq] at hden_pos ⊢
    rw [hform_w] at hφ_pos
    exact (div_pos_iff_of_pos_right hden_pos).mp hφ_pos
  have hlevi := φ.levi_lower_bound i F hF_cdAt hnum_pos
  -- Relate `v` along `t ↦ w + t • u` and `s ↦ w + s • (I • u)` to `-log (φc (F _))`:
  let φc : (Fin N → ℂ) → ℝ := fun z ↦
    (∑ ℓ : Fin φ.numCount,
      Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) z) (φ.numPoly ℓ))) /
    (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ φ.ambientDeg
  have hcont_re : Continuous (fun t : ℝ ↦ w + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_im : Continuous (fun s : ℝ ↦ w + s • (Complex.I • u)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_re : (fun t : ℝ ↦ v (c.symm (w + t • u))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ C₀ + 1 - Real.log (φc (F (t : ℂ))) := by
    have hpre : (fun t : ℝ ↦ w + t • u) ⁻¹' U_c ∈ 𝓝 (0 : ℝ) :=
      hcont_re.continuousAt.preimage_mem_nhds (by simpa using hUc_open.mem_nhds hw_Uc)
    filter_upwards [hpre] with t ht
    have hform := φ.chart_formula i (c.symm (w + t • u)).val ht.2
    have hFt : F (t : ℂ) = projSpaceOpenChart.{u} N i
        (ComplexPoints.map φ.embedding.hom φ.embedding.comm (c.symm (w + t • u)).val) := by
      have hsm : (t : ℂ) • u = t • u := by ext k; simp [Complex.real_smul]
      change projSpaceOpenChart.{u} N i (ComplexPoints.map φ.embedding.hom φ.embedding.comm
        (c.symm (w + (t : ℂ) • u)).val) = _
      rw [hsm]
    dsimp only [v, φc]; rw [hform, hFt]
  have hev_im : (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u)))) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ C₀ + 1 - Real.log (φc (F ((s : ℂ) * Complex.I))) := by
    have hpre : (fun s : ℝ ↦ w + s • (Complex.I • u)) ⁻¹' U_c ∈ 𝓝 (0 : ℝ) :=
      hcont_im.continuousAt.preimage_mem_nhds (by simpa using hUc_open.mem_nhds hw_Uc)
    filter_upwards [hpre] with s hs
    have hform := φ.chart_formula i (c.symm (w + s • (Complex.I • u))).val hs.2
    have hFs : F ((s : ℂ) * Complex.I) = projSpaceOpenChart.{u} N i
        (ComplexPoints.map φ.embedding.hom φ.embedding.comm
          (c.symm (w + s • (Complex.I • u))).val) := by
      have hsm : ((s : ℂ) * Complex.I) • u = s • (Complex.I • u) := by
        ext k; simp [Complex.real_smul, mul_assoc]
      change projSpaceOpenChart.{u} N i (ComplexPoints.map φ.embedding.hom φ.embedding.comm
        (c.symm (w + ((s : ℂ) * Complex.I) • u)).val) = _
      rw [hsm]
    dsimp only [v, φc]; rw [hform, hFs]
  have hderiv2_const_sub : ∀ f : ℝ → ℝ,
      deriv (deriv (fun t : ℝ ↦ C₀ + 1 - f t)) 0 = -deriv (deriv f) 0 := fun f ↦ by
    have h1 : deriv (fun t : ℝ ↦ C₀ + 1 - f t) = fun t ↦ -deriv f t := by
      funext t
      have hsub : (fun s : ℝ ↦ C₀ + 1 - f s) = fun s ↦ (C₀ + 1) + (-f s) := by
        funext s; ring
      rw [hsub, deriv_const_add]
      change deriv (-f) t = -deriv f t
      exact deriv.neg
    rw [h1]
    change deriv (-deriv f) 0 = -deriv (deriv f) 0
    exact deriv.neg
  have hd_re : deriv (deriv (fun t : ℝ ↦ v (c.symm (w + t • u)))) 0 =
      -deriv (deriv (fun x : ℝ ↦ Real.log (φc (F (x : ℂ))))) 0 := by
    have h1 : deriv (fun t : ℝ ↦ v (c.symm (w + t • u))) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun t : ℝ ↦ C₀ + 1 - Real.log (φc (F (t : ℂ)))) := hev_re.deriv
    rw [h1.deriv_eq, hderiv2_const_sub]
  have hd_im : deriv (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u))))) 0 =
      -deriv (deriv (fun y : ℝ ↦ Real.log (φc (F ((y : ℂ) * Complex.I))))) 0 := by
    have h1 : deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u)))) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun s : ℝ ↦ C₀ + 1 - Real.log (φc (F ((s : ℂ) * Complex.I)))) := hev_im.deriv
    rw [h1.deriv_eq, hderiv2_const_sub]
  -- Identify `deriv F 0` with `fderiv ℝ G w u`:
  have hderivF : deriv F 0 = fderiv ℝ G w u := by
    have hF_hd : HasDerivAt F (deriv F 0) 0 :=
      (hF_cdAt.differentiableAt (by simp)).hasDerivAt
    have hF_fdR : HasFDerivAt F
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F 0)).restrictScalars ℝ) (0 : ℂ) :=
      (hF_hd.hasFDerivAt).restrictScalars ℝ
    have hlin_fdR : HasFDerivAt (fun ζ : ℂ ↦ w + ζ • u)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ) (0 : ℂ) := by
      have hC : HasDerivAt (fun ζ : ℂ ↦ w + ζ • u) u (0 : ℂ) :=
        (((hasDerivAt_id (0 : ℂ)).smul_const u).const_add w).congr_deriv (one_smul ℂ u)
      exact hC.hasFDerivAt.restrictScalars ℝ
    have hG_fdR : HasFDerivAt G (fderiv ℝ G w) (w + (0 : ℂ) • u) := by
      rw [show w + (0 : ℂ) • u = w by simp]
      exact ((hG_cdAt.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have hF_fdR2 : HasFDerivAt F
        ((fderiv ℝ G w).comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ))
        (0 : ℂ) := hG_fdR.comp (0 : ℂ) hlin_fdR
    have heq := hF_fdR.unique hF_fdR2
    have h1 := congrArg (fun M : ℂ →L[ℝ] (Fin N → ℂ) ↦ M (1 : ℂ)) heq
    simpa using h1
  -- Identify `(fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re` with `(ωZ ![u, I • u]).re`:
  have hfs_eq : (fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re =
      (ιeZ.inducedKahlerForm.inChart c hc w ![u, Complex.I • u]).re := by
    have hpull : ιeZ.inducedKahlerForm.inChart c hc w =
        (fubiniStudyAltForm (F 0)).compContinuousLinearMap (fderiv ℝ G w) := by
      have h := pullbackForm_inChart_of_mem ιeZ.toHolomorphicMap (fubiniStudyGlobalForm.{u} N)
        hc hchP hw hi_src
      have hF0' : F 0 = projSpaceOpenChart.{u} N i (ιeZ.toFun (c.symm w)) := by
        dsimp only [F, G]; simp
      rw [hF0']; exact h
    have hGI : fderiv ℝ G w (Complex.I • u) = Complex.I • fderiv ℝ G w u :=
      ιeZ.toHolomorphicMap.fderiv_real_I_smul hc hchP hw hi_src u
    rw [hpull, hderivF]
    change (fubiniStudyForm (F 0) (fderiv ℝ G w u) (fderiv ℝ G w u)).re =
      (fubiniStudyAltForm (F 0) (fderiv ℝ G w ∘ ![u, Complex.I • u])).re
    have hcomp : fderiv ℝ G w ∘ ![u, Complex.I • u] =
        ![fderiv ℝ G w u, Complex.I • fderiv ℝ G w u] := by
      funext k; fin_cases k
      · rfl
      · exact hGI
    rw [hcomp, fubiniStudyAltForm_apply]
    have h1 : fubiniStudyForm (F 0) (fderiv ℝ G w u) (Complex.I • fderiv ℝ G w u) =
        Complex.I * fubiniStudyForm (F 0) (fderiv ℝ G w u) (fderiv ℝ G w u) := by
      dsimp only [fubiniStudyForm]; simp only [stdHermitianInner_smul_right]; ring
    have h2 : fubiniStudyForm (F 0) (Complex.I • fderiv ℝ G w u) (fderiv ℝ G w u) =
        -Complex.I * fubiniStudyForm (F 0) (fderiv ℝ G w u) (fderiv ℝ G w u) := by
      dsimp only [fubiniStudyForm]
      simp only [stdHermitianInner_smul_left, Complex.star_def, Complex.conj_I]; ring
    have hEq : fubiniStudyKahlerForm (F 0) (fderiv ℝ G w u) (Complex.I • fderiv ℝ G w u) =
        fubiniStudyForm (F 0) (fderiv ℝ G w u) (fderiv ℝ G w u) := by
      dsimp only [fubiniStudyKahlerForm]; rw [h1, h2]
      linear_combination -fubiniStudyForm (F 0) (fderiv ℝ G w u) (fderiv ℝ G w u) * Complex.I_mul_I
    rw [hEq]
  rw [hd_re, hd_im, ← hfs_eq]
  dsimp only at hlevi
  linarith

/-- **Pointwise Stokes Dirichlet Lower Bound on `Z_reg(ℂ)`**:
at every point `w ∈ c.target`,
`(m - 1)! · |∇ h_M|_{ω_Z}^2 · volVal(ω_Z) ≤ Re((i • d(∂̄(h_M²)) ∧ ω_Z^{m-1})(stdRealBasis m)) +
(m - 1)! · (8 m D / (M + 1)) · volVal(ω_Z)`! -/
private lemma subvariety_convexLogCutoff_pointwise_stokes {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) (hp : p < d)
    (φ : GlobalPshDefiningFunction (d := d) toSpecC (subvarietySingSet (toSpecC := toSpecC) η))
    (C₀ : ℝ)
    (hB_le : ∀ x : ComplexPoints toSpecC, φ.toFun x ≤ Real.exp C₀) (M : ℕ)
    (hhM_cd : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      ∀ c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η),
        ContDiffOn ℝ ∞
          ((fun y : subvarietySmoothComplexPoints (toSpecC := toSpecC) η ↦
              convexLogCutoffProfile ((C₀ + 1 - Real.log (φ.toFun y.val)) / ((M : ℝ) + 1))) ∘
            c.symm) c.target)
    (hgM_cd : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      ∀ c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η),
        ContDiffOn ℝ ∞
          ((fun y : subvarietySmoothComplexPoints (toSpecC := toSpecC) η ↦
              (convexLogCutoffProfile ((C₀ + 1 - Real.log (φ.toFun y.val)) / ((M : ℝ) + 1))) ^ 2) ∘
            c.symm) c.target)
    (c : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      OpenPartialHomeomorph (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (Fin (d - p) → ℂ))
    (hc : letI := subvarietySmoothChartedSpace d p toSpecC η hη
      c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η))
    {w : Fin (d - p) → ℂ} (hw : w ∈ c.target) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    ((d - p - 1).factorial : ℝ) *
      ((altInner
          ((subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
            φ.embedding η hη).inducedKahlerForm.inChart c hc w) 1
          ((cinfExtDeriv (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) 0
            (cinfZeroFormOfRealFun _ hhM_cd)).inChart c hc w)
          ((cinfExtDeriv (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) 0
            (cinfZeroFormOfRealFun _ hhM_cd)).inChart c hc w)).re *
        volVal ((subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
          φ.embedding η hη).inducedKahlerForm.inChart c hc w)) ≤
      (altDomCast (by omega : 2 + 2 * (d - p - 1) = 2 * (d - p))
        (altWedge ((Complex.I : ℂ) •
          (cinfExtDeriv (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) 1
            (cinfBidegreeProj (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) 1 0
              (cinfExtDeriv (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) 0
                (cinfZeroFormOfRealFun _ hgM_cd)))).inChart c hc w)
          (altTwoFormPower ((subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
            φ.embedding η hη).inducedKahlerForm.inChart c hc w) (d - p - 1)))
        (stdRealBasis (d - p))).re +
        ((d - p - 1).factorial : ℝ) *
          (8 * ((d - p : ℕ) : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) *
          volVal ((subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
            φ.embedding η hη).inducedKahlerForm.inChart c hc w) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let m := d - p
  have hm : 1 ≤ m := by omega
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC)
    φ.embedding η hη
  let gZ := ιeZ.inducedKahlerMetric
  let v : Zreg → ℝ := fun y ↦ C₀ + 1 - Real.log (φ.toFun y.val)
  let hM : Zreg → ℝ := fun y ↦ convexLogCutoffProfile (v y / ((M : ℝ) + 1))
  let gM : Zreg → ℝ := fun y ↦ (hM y) ^ 2
  let ωZ_w := ιeZ.inducedKahlerForm.inChart c hc w
  let dhM_w := (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun hM hhM_cd)).inChart c hc w
  let dbarG := cinfBidegreeProj m Zreg 1 0
    (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun gM hgM_cd))
  let dη_w := altDomCast (by omega : 2 + 2 * (m - 1) = 2 * m)
    (altWedge ((Complex.I : ℂ) • (cinfExtDeriv m Zreg 1 dbarG).inChart c hc w)
      (altTwoFormPower ωZ_w (m - 1)))
  -- Smoothness of `v ∘ c.symm` at `w`:
  have hv_cdAt : ContDiffAt ℝ ∞ (v ∘ c.symm) w := by
    have hφ_cdAt : ContDiffAt ℝ ∞ (fun t ↦ φ.toFun (c.symm t).val) w :=
      (subvariety_psh_contDiffOn η hη φ c hc).contDiffAt (c.open_target.mem_nhds hw)
    have hφ_ne : φ.toFun (c.symm w).val ≠ 0 := fun h0 ↦
      (c.symm w).prop.2 ((φ.eq_zero_iff (c.symm w).val).mp h0)
    exact contDiffAt_const.sub (hφ_cdAt.log hφ_ne)
  have hv_ge1 : 1 ≤ v (c.symm w) := by
    have hφ_pos : 0 < φ.toFun (c.symm w).val :=
      lt_of_le_of_ne (φ.nonneg _) fun h0 ↦
        (c.symm w).prop.2 ((φ.eq_zero_iff (c.symm w).val).mp h0.symm)
    have hlog : Real.log (φ.toFun (c.symm w).val) ≤ C₀ := by
      calc Real.log (φ.toFun (c.symm w).val)
          ≤ Real.log (Real.exp C₀) := Real.log_le_log hφ_pos (hB_le (c.symm w).val)
        _ = C₀ := Real.log_exp C₀
    dsimp only [v]; linarith
  -- Unitary diagonalization `SR` of `ωZ_w` to `stdKahlerAltForm m`:
  obtain ⟨S, hS⟩ := exists_kahler_unitary_diag ωZ_w (gZ.real c hc w) (gZ.oneOne c hc w)
    (fun u hu ↦ gZ.pos c hc hw u hu)
  let SR : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    (S.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hSR_I : ∀ u, SR (Complex.I • u) = Complex.I • SR u := fun u ↦ S.map_smul Complex.I u
  have hvol_pos : 0 < volVal ωZ_w :=
    (kahlerTwoForm_volume_pos ωZ_w (gZ.real c hc w) (gZ.oneOne c hc w)
      (fun u hu ↦ gZ.pos c hc hw u hu)).2
  have hdet_S : LinearMap.det SR.toLinearMap * volVal ωZ_w = 1 := by
    have h1 : volVal (ωZ_w.compContinuousLinearMap SR) =
        LinearMap.det SR.toLinearMap * volVal ωZ_w := by
      dsimp only [volVal]
      rw [volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        topAlt_compCLM_stdRealBasis]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
    rw [hS] at h1
    have hstd1 : volVal (stdKahlerAltForm m) = 1 := by
      dsimp only [volVal]; rw [volForm_stdKahler_basis, Complex.one_re]
    rw [hstd1] at h1; exact h1.symm
  have hdet_pos : 0 < LinearMap.det SR.toLinearMap := by nlinarith
  -- Compute `(dη_w (stdRealBasis m)).re` via `topAlt_compCLM_stdRealBasis` +
  -- `altWedge_twoForm_stdKahlerPower_basis`:
  let α2 : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
    (Complex.I : ℂ) • (cinfExtDeriv m Zreg 1 dbarG).inChart c hc w
  have hdη_eq : LinearMap.det SR.toLinearMap * (dη_w (stdRealBasis m)).re =
      ((m - 1).factorial : ℝ) *
        ∑ j : Fin m, (α2 ![SR (stdRealBasis m ⟨2 * j.val, by omega⟩),
          Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩)]).re := by
    have htop := topAlt_compCLM_stdRealBasis dη_w SR
    have hcomp_dη : dη_w.compContinuousLinearMap SR =
        altDomCast (by omega : 2 + 2 * (m - 1) = 2 * m)
          (altWedge (α2.compContinuousLinearMap SR)
            (altTwoFormPower (stdKahlerAltForm m) (m - 1))) := by
      ext x
      dsimp only [dη_w]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, altDomCast_apply,
        altDomCast_apply]
      have h1 : (altWedge α2 (altTwoFormPower ωZ_w (m - 1))).compContinuousLinearMap SR =
          altWedge (α2.compContinuousLinearMap SR)
            ((altTwoFormPower ωZ_w (m - 1)).compContinuousLinearMap SR) :=
        altWedge_compContinuousLinearMap α2 (altTwoFormPower ωZ_w (m - 1)) SR
      have h2 := congrArg (fun F ↦ F (x ∘ finCongr (by omega : 2 + 2 * (m - 1) = 2 * m))) h1
      rw [altTwoFormPower_compCLM, hS] at h2
      exact h2
    rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply] at htop
    rw [hcomp_dη, altWedge_twoForm_stdKahlerPower_basis hm] at htop
    have hre := congrArg Complex.re htop
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re, Complex.natCast_im, Complex.re_sum] at hre
    rw [← hre]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpair : stdRealBasis m ⟨2 * j.val + 1, by omega⟩ =
        Complex.I • stdRealBasis m ⟨2 * j.val, by omega⟩ := by
      ext k; rw [stdRealBasis_odd, stdRealBasis_even]
      by_cases hk : k = j <;> simp [hk]
    change ((α2.compContinuousLinearMap SR)
      ![stdRealBasis m ⟨2 * j.val, by omega⟩, stdRealBasis m ⟨2 * j.val + 1, by omega⟩]).re = _
    rw [hpair]
    have hvc : SR ∘ ![stdRealBasis m ⟨2 * j.val, by omega⟩,
        Complex.I • stdRealBasis m ⟨2 * j.val, by omega⟩] =
        ![SR (stdRealBasis m ⟨2 * j.val, by omega⟩),
          Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩)] := by
      funext k; fin_cases k
      · rfl
      · exact hSR_I _
    change (α2 (SR ∘ ![stdRealBasis m ⟨2 * j.val, by omega⟩,
      Complex.I • stdRealBasis m ⟨2 * j.val, by omega⟩])).re = _
    rw [hvc]
  -- Relate `α2 ![u, I • u]` to `(1/2) (D_u² (gM ∘ c.symm) + D_{I•u}² (gM ∘ c.symm))`:
  have hα2_val : ∀ u : Fin m → ℂ, (α2 ![u, Complex.I • u]).re =
      (1 / 2 : ℝ) *
        (deriv (deriv (fun t : ℝ ↦ gM (c.symm (w + t • u)))) 0 +
         deriv (deriv (fun s : ℝ ↦ gM (c.symm (w + s • (Complex.I • u))))) 0) := fun u ↦ by
    have hcd_g : ContDiffAt ℝ ∞ (gM ∘ c.symm) w :=
      (hgM_cd c hc).contDiffAt (c.open_target.mem_nhds hw)
    have hloc := complexI_smul_extDeriv_dbar_zeroForm_apply hcd_g u
    have hα2_eq : α2 = (Complex.I : ℂ) • extDeriv
        (fun y ↦ pointwiseBidegreeProj m 1 0
          (extDeriv (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0)
            ((gM ∘ c.symm) z : ℂ)) y)) w := by
      dsimp only [α2]
      refine congrArg ((Complex.I : ℂ) • ·) ?_
      rw [cinfExtDeriv_inChart_of_mem dbarG c hc hw]
      have hev_dbar : dbarG.inChart c hc =ᶠ[𝓝 w]
          fun y ↦ pointwiseBidegreeProj m 1 0
            (extDeriv (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0)
              ((gM ∘ c.symm) z : ℂ)) y) := by
        filter_upwards [c.open_target.mem_nhds hw] with y hy
        dsimp only [dbarG]
        rw [cinfBidegreeProj_inChart, cinfExtDeriv_inChart_of_mem _ c hc hy]
        refine congrArg (pointwiseBidegreeProj m 1 0) ?_
        have hev_G : (cinfZeroFormOfRealFun gM hgM_cd).inChart c hc =ᶠ[𝓝 y]
            fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℂ) (Fin 0)
              ((gM ∘ c.symm) z : ℂ) := by
          filter_upwards [c.open_target.mem_nhds hy] with z hz
          exact cinfZeroFormOfRealFun_inChart_of_mem hgM_cd hc hz
        dsimp only [extDeriv]
        rw [hev_G.fderiv_eq]
      dsimp only [extDeriv]
      rw [hev_dbar.fderiv_eq]; rfl
    rw [hα2_eq, hloc]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; rfl
  -- Pointwise chain-rule + Levi lower bound along any `u : Fin m → ℂ`:
  have hR_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hdir_lb : ∀ u : Fin m → ℂ,
      (deriv (fun t : ℝ ↦ hM (c.symm (w + t • u))) 0) ^ 2 +
        (deriv (fun s : ℝ ↦ hM (c.symm (w + s • (Complex.I • u)))) 0) ^ 2 -
        (8 * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) * (ωZ_w ![u, Complex.I • u]).re ≤
      (α2 ![u, Complex.I • u]).re := fun u ↦ by
    rw [hα2_val u]
    have hcd_re : ContDiffAt ℝ ∞ (fun t : ℝ ↦ v (c.symm (w + t • u))) 0 := by
      have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ w + t • u) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have h0 : w + (0 : ℝ) • u = w := by simp
      change ContDiffAt ℝ ∞ ((v ∘ c.symm) ∘ fun t : ℝ ↦ w + t • u) 0
      exact (h0 ▸ hv_cdAt).comp 0 hlin.contDiffAt
    have hcd_im : ContDiffAt ℝ ∞ (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u)))) 0 := by
      have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ w + s • (Complex.I • u)) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have h0 : w + (0 : ℝ) • (Complex.I • u) = w := by simp
      change ContDiffAt ℝ ∞ ((v ∘ c.symm) ∘ fun s : ℝ ↦ w + s • (Complex.I • u)) 0
      exact (h0 ▸ hv_cdAt).comp 0 hlin.contDiffAt
    have h1 := deriv_deriv_sq_comp_div convexLogCutoffProfile_contDiff hcd_re (R := (M : ℝ) + 1)
    have h2 := deriv_deriv_sq_comp_div convexLogCutoffProfile_contDiff hcd_im (R := (M : ℝ) + 1)
    have h0_re : w + (0 : ℝ) • u = w := by simp
    have h0_im : w + (0 : ℝ) • (Complex.I • u) = w := by simp
    rw [h0_re] at h1; rw [h0_im] at h2
    have hs_nn : 0 ≤ v (c.symm w) / ((M : ℝ) + 1) := div_nonneg (by linarith) hR_pos.le
    have hq_nn : 0 ≤ convexLogCutoffProfile (v (c.symm w) / ((M : ℝ) + 1)) :=
      convexLogCutoffProfile_nonneg _
    have hq_le1 : convexLogCutoffProfile (v (c.symm w) / ((M : ℝ) + 1)) ≤ 1 :=
      convexLogCutoffProfile_le_one hs_nn
    have hq'_bd := convexLogCutoffProfile_deriv_bounds hs_nn
    have hq''_nn := convexLogCutoffProfile_deriv2_nonneg hs_nn
    have hlevi := subvariety_psh_log_levi_upper η hη φ C₀ c hc hw u
    have hω_nn : 0 ≤ (ωZ_w ![u, Complex.I • u]).re := by
      by_cases hu0 : u = 0
      · subst hu0
        have h0 : ωZ_w ![0, Complex.I • (0 : Fin m → ℂ)] = 0 :=
          ωZ_w.map_coord_zero (0 : Fin 2) rfl
        rw [h0, Complex.zero_re]
      · exact (gZ.pos c hc hw u hu0).le
    have hterm_re : 0 ≤ 2 * convexLogCutoffProfile (v (c.symm w) / ((M : ℝ) + 1)) *
        (deriv (deriv convexLogCutoffProfile) (v (c.symm w) / ((M : ℝ) + 1)) *
          (deriv (fun t : ℝ ↦ v (c.symm (w + t • u))) 0 / ((M : ℝ) + 1)) ^ 2) := by
      positivity
    have hterm_im : 0 ≤ 2 * convexLogCutoffProfile (v (c.symm w) / ((M : ℝ) + 1)) *
        (deriv (deriv convexLogCutoffProfile) (v (c.symm w) / ((M : ℝ) + 1)) *
          (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u)))) 0 / ((M : ℝ) + 1)) ^ 2) := by
      positivity
    set q0 := convexLogCutoffProfile (v (c.symm w) / ((M : ℝ) + 1))
    set q'0 := deriv convexLogCutoffProfile (v (c.symm w) / ((M : ℝ) + 1))
    have hc0_nn : 0 ≤ q0 * (-q'0) := mul_nonneg hq_nn (by linarith)
    have hc0_le2 : q0 * (-q'0) ≤ 2 := by nlinarith
    have hlap : deriv (deriv (fun t : ℝ ↦ v (c.symm (w + t • u)))) 0 +
        deriv (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u))))) 0 ≤
        4 * (φ.ambientDeg : ℝ) * (ωZ_w ![u, Complex.I • u]).re := by linarith
    have hmul_lap : (q0 * (-q'0)) *
        (deriv (deriv (fun t : ℝ ↦ v (c.symm (w + t • u)))) 0 +
          deriv (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u))))) 0) ≤
        8 * (φ.ambientDeg : ℝ) * (ωZ_w ![u, Complex.I • u]).re := by
      calc (q0 * (-q'0)) * _
          ≤ (q0 * (-q'0)) * (4 * (φ.ambientDeg : ℝ) * (ωZ_w ![u, Complex.I • u]).re) :=
            mul_le_mul_of_nonneg_left hlap hc0_nn
        _ ≤ 2 * (4 * (φ.ambientDeg : ℝ) * (ωZ_w ![u, Complex.I • u]).re) :=
            mul_le_mul_of_nonneg_right hc0_le2 (by positivity)
        _ = 8 * (φ.ambientDeg : ℝ) * (ωZ_w ![u, Complex.I • u]).re := by ring
    have hdiv_lap : (q0 * (-q'0)) *
        (deriv (deriv (fun t : ℝ ↦ v (c.symm (w + t • u)))) 0 +
          deriv (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u))))) 0) / ((M : ℝ) + 1) ≤
        (8 * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) * (ωZ_w ![u, Complex.I • u]).re := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmul_lap hR_pos.le
    change _ ≤ (1 / 2 : ℝ) *
      (deriv (deriv (fun t : ℝ ↦ (convexLogCutoffProfile (v (c.symm (w + t • u)) /
          ((M : ℝ) + 1))) ^ 2)) 0 +
       deriv (deriv (fun s : ℝ ↦ (convexLogCutoffProfile (v (c.symm (w + s • (Complex.I • u))) /
          ((M : ℝ) + 1))) ^ 2)) 0)
    rw [h1, h2]
    have hlin_comb : (1 / 2 : ℝ) * (2 * q0 * (q'0 *
          (deriv (deriv (fun t : ℝ ↦ v (c.symm (w + t • u)))) 0 / ((M : ℝ) + 1))) +
        2 * q0 * (q'0 *
          (deriv (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u))))) 0 / ((M : ℝ) + 1)))) =
        -((q0 * (-q'0)) *
          (deriv (deriv (fun t : ℝ ↦ v (c.symm (w + t • u)))) 0 +
            deriv (deriv (fun s : ℝ ↦ v (c.symm (w + s • (Complex.I • u))))) 0) /
          ((M : ℝ) + 1)) := by ring
    linarith
  -- Identify `∑ j, ((D_{u_j} hM)^2 + (D_{I•u_j} hM)^2)` with `(altInner ωZ_w 1 dhM_w dhM_w).re`:
  have halt_eq : (altInner ωZ_w 1 dhM_w dhM_w).re =
      ∑ j : Fin m,
        ((deriv (fun t : ℝ ↦
            hM (c.symm (w + t • SR (stdRealBasis m ⟨2 * j.val, by omega⟩)))) 0) ^ 2 +
         (deriv (fun s : ℝ ↦ hM (c.symm (w + s •
           (Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩))))) 0) ^ 2) := by
    have hG_det : (gramMatrix ωZ_w).det ≠ 0 :=
      (det_gramMatrix_pos ωZ_w (gZ.real c hc w) (gZ.oneOne c hc w)
        (fun u hu ↦ gZ.pos c hc hw u hu)).ne'
    have hinv := altInner_compCLM ωZ_w hG_det SR hSR_I hdet_pos.ne' dhM_w dhM_w
    rw [hS] at hinv
    rw [← hinv, altInner_one_stdKahler_real (dhM_w.compContinuousLinearMap SR) (fun x ↦ by
      change (dhM_w (SR ∘ x)).im = 0
      have hx : SR ∘ x = ![SR (x 0)] := by funext i; fin_cases i; rfl
      rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem hhM_cd hc hw, Complex.ofReal_im])]
    have hdir_eq : ∀ u : Fin m → ℂ,
        ((dhM_w ![u]).re) = deriv (fun t : ℝ ↦ hM (c.symm (w + t • u))) 0 := fun u ↦ by
      rw [cinfExtDeriv_zeroForm_inChart_of_mem hhM_cd hc hw, Complex.ofReal_re]
      have hf_diff : DifferentiableAt ℝ (hM ∘ c.symm) w :=
        ((hhM_cd c hc).contDiffAt (c.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hlin0 : HasDerivAt (fun t : ℝ ↦ w + t • u) u (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w).congr_deriv (one_smul ℝ u)
      have hf0 : HasFDerivAt (hM ∘ c.symm) (fderiv ℝ (hM ∘ c.symm) w) (w + (0 : ℝ) • u) := by
        rw [show w + (0 : ℝ) • u = w by simp]; exact hf_diff.hasFDerivAt
      exact (hf0.comp_hasDerivAt (0 : ℝ) hlin0).deriv.symm
    let ePair : Fin (2 * m) ≃ Fin m × Fin 2 :=
      { toFun := fun r ↦ (⟨r.val / 2, by omega⟩, ⟨r.val % 2, Nat.mod_lt _ (by omega)⟩)
        invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        left_inv := fun r ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨k, b⟩ ↦ Prod.ext (Fin.ext (by dsimp; have := b.isLt; omega))
          (Fin.ext (by dsimp; have := b.isLt; omega)) }
    rw [Fintype.sum_equiv ePair _ (fun p : Fin m × Fin 2 ↦
        ((dhM_w ![SR (stdRealBasis m ⟨2 * p.1.val + p.2.val,
          by have := p.1.isLt; have := p.2.isLt; omega⟩)]).re) ^ 2) (fun r ↦ by
      have hr : (⟨2 * (ePair r).1.val + (ePair r).2.val,
          by have := (ePair r).1.isLt; have := (ePair r).2.isLt; omega⟩ : Fin (2 * m)) = r :=
        Fin.ext (by dsimp [ePair]; omega)
      rw [hr]
      have h1 : SR ∘ ![stdRealBasis m r] = ![SR (stdRealBasis m r)] := by
        funext i; fin_cases i; rfl
      change ((dhM_w (SR ∘ ![stdRealBasis m r])).re) ^ 2 = _
      rw [h1])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : (⟨2 * j.val + (0 : Fin 2).val, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val, by omega⟩ :=
      Fin.ext (by simp)
    have h1 : (⟨2 * j.val + (1 : Fin 2).val, by omega⟩ : Fin (2 * m)) =
        ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp)
    have hpair : SR (stdRealBasis m ⟨2 * j.val + 1, by omega⟩) =
        Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩) := by
      have hp' : stdRealBasis m ⟨2 * j.val + 1, by omega⟩ =
          Complex.I • stdRealBasis m ⟨2 * j.val, by omega⟩ := by
        ext k; rw [stdRealBasis_odd, stdRealBasis_even]
        by_cases hk : k = j <;> simp [hk]
      rw [hp', hSR_I]
    rw [h0, h1, hpair, hdir_eq, hdir_eq]
  -- Evaluate `ωZ_w ![u_j, I • u_j] = 1` for each `u_j = SR (e_{2j})`:
  have hω_one : ∀ j : Fin m,
      (ωZ_w ![SR (stdRealBasis m ⟨2 * j.val, by omega⟩),
        Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩)]).re = 1 := fun j ↦ by
    have hpair : stdRealBasis m ⟨2 * j.val + 1, by omega⟩ =
        Complex.I • stdRealBasis m ⟨2 * j.val, by omega⟩ := by
      ext k; rw [stdRealBasis_odd, stdRealBasis_even]
      by_cases hk : k = j <;> simp [hk]
    have hvc : SR ∘ ![stdRealBasis m ⟨2 * j.val, by omega⟩,
        stdRealBasis m ⟨2 * j.val + 1, by omega⟩] =
        ![SR (stdRealBasis m ⟨2 * j.val, by omega⟩),
          Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩)] := by
      funext k; fin_cases k
      · rfl
      · change SR (stdRealBasis m ⟨2 * j.val + 1, by omega⟩) = _
        rw [hpair, hSR_I]; rfl
    have h1 := congrArg (fun F ↦ (F ![stdRealBasis m ⟨2 * j.val, by omega⟩,
      stdRealBasis m ⟨2 * j.val + 1, by omega⟩]).re) hS
    change (ωZ_w (SR ∘ ![stdRealBasis m ⟨2 * j.val, by omega⟩,
      stdRealBasis m ⟨2 * j.val + 1, by omega⟩])).re = _ at h1
    rw [hvc] at h1
    rw [h1, stdKahlerAltForm_apply, stdRealBasis_even, stdRealBasis_odd, Complex.ofReal_re]
    simp [stdHermitianInner, Pi.single_apply]
  -- Sum `hdir_lb` over `j : Fin m` and multiply by `(m - 1)! * volVal ωZ_w`:
  have hsum_lb : (altInner ωZ_w 1 dhM_w dhM_w).re -
      8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1) ≤
      ∑ j : Fin m, (α2 ![SR (stdRealBasis m ⟨2 * j.val, by omega⟩),
        Complex.I • SR (stdRealBasis m ⟨2 * j.val, by omega⟩)]).re := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦
      hdir_lb (SR (stdRealBasis m ⟨2 * j.val, by omega⟩))
    simp_rw [hω_one, mul_one] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← halt_eq] at hsum
    have heq : (m : ℝ) * (8 * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) =
        8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1) := by ring
    rw [heq] at hsum
    exact hsum
  have hmul1 : ((m - 1).factorial : ℝ) * ((altInner ωZ_w 1 dhM_w dhM_w).re -
      8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) ≤
      LinearMap.det SR.toLinearMap * (dη_w (stdRealBasis m)).re := by
    rw [hdη_eq]
    exact mul_le_mul_of_nonneg_left hsum_lb (Nat.cast_nonneg _)
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 hvol_pos.le
  have hcancel : LinearMap.det SR.toLinearMap * (dη_w (stdRealBasis m)).re * volVal ωZ_w =
      (dη_w (stdRealBasis m)).re := by
    calc LinearMap.det SR.toLinearMap * (dη_w (stdRealBasis m)).re * volVal ωZ_w
        = (LinearMap.det SR.toLinearMap * volVal ωZ_w) * (dη_w (stdRealBasis m)).re := by ring
      _ = 1 * (dη_w (stdRealBasis m)).re := by rw [hdet_S]
      _ = (dη_w (stdRealBasis m)).re := one_mul _
  rw [hcancel] at hmul2
  change ((m - 1).factorial : ℝ) * ((altInner ωZ_w 1 dhM_w dhM_w).re * volVal ωZ_w) ≤
    (dη_w (stdRealBasis m)).re +
      ((m - 1).factorial : ℝ) * (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) * volVal ωZ_w
  linarith

/-- **Exact Vanishing of Pulled-Back Exact Forms on `Z_reg(ℂ)`**
(`subvarietySmoothIntegral_pullback_extDeriv_eq_zero`):
for EVERY irreducible closed subvariety `Z = closure {η}` of codimension `p < d` in a smooth
complex projective variety `X / Spec ℂ` of dimension `d` and EVERY global `C^∞` `(2(d - p) - 1)`-
form `ξ` on `X(ℂ)`,
`∫_{Z_reg(ℂ)} ι_{Z_reg}^*(d ξ) = 0`!
Proved unconditionally via a global plurisubharmonic defining function `φ` for `Z_sing`, the
convex-log cutoff sequence `h_M = q(v / (M + 1))`, compactly supported Stokes' theorem for
`i ∂̄(h_M²) ∧ ω_Z^{m - 1}`, the pointwise Peter–Paul inequality, and dominated convergence on
`Z_reg(ℂ)`. -/
theorem subvarietySmoothIntegral_pullback_extDeriv_eq_zero {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) (hp : p < d)
    (ξ : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) (ComplexPoints toSpecC) (2 * (d - p) - 1)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothIntegral η hη
      (subvarietySmoothPullbackForm η hη (2 * (d - p))
        (realCInfCastDeg (by omega : 2 * (d - p) - 1 + 1 = 2 * (d - p))
          (realCInfExtDeriv (Fin d → ℂ) (ComplexPoints toSpecC) (2 * (d - p) - 1) ξ))) = 0 := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let m := d - p
  have hm : 1 ≤ m := by omega
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let P := canonicalSubvarietyChartPartition d p toSpecC η hη
  -- 1. Extract global PSH defining function `φ` for `Z_sing` and uniform upper bound `B_φ ≥ 1`:
  obtain ⟨φ⟩ := exists_global_psh_defining_function (d := d) (toSpecC := toSpecC)
    (subvarietySingSet (toSpecC := toSpecC) η)
    (isClosed_subvarietySingSet (toSpecC := toSpecC) η)
  let e := φ.embedding
  let ιZ := subvarietySmoothHolomorphicInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  let ιe := projectiveEmbedding_holomorphicImmersion (d := d) (toSpecC := toSpecC) e
  let ιeZ := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let gX := ιe.inducedKahlerMetric
  let gZ := ιeZ.inducedKahlerMetric
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    φ.contMDiff_toFun.continuous.continuousOn
  let B_φ : ℝ := max 1 B₀
  have hB_ge1 : 1 ≤ B_φ := le_max_left 1 B₀
  have hB_pos : 0 < B_φ := lt_of_lt_of_le zero_lt_one hB_ge1
  let C₀ : ℝ := Real.log B_φ
  have hB_le : ∀ x : ComplexPoints toSpecC, φ.toFun x ≤ Real.exp C₀ := fun x ↦ by
    rw [Real.exp_log hB_pos]
    have h1 := hB₀ x (Set.mem_univ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (φ.nonneg x)] at h1
    exact h1.trans (le_max_right 1 B₀)
  -- 2. Define `v = C₀ + 1 - log φ ≥ 1`, `h M = q(v / (M + 1))`, `g M = (h M)^2`, and `K M`:
  let v : Zreg → ℝ := fun y ↦ C₀ + 1 - Real.log (φ.toFun y.val)
  have hv_ge1 : ∀ y : Zreg, 1 ≤ v y := fun y ↦ by
    have hφ_pos : 0 < φ.toFun y.val :=
      lt_of_le_of_ne (φ.nonneg _) fun h0 ↦ y.prop.2 ((φ.eq_zero_iff y.val).mp h0.symm)
    have hlog : Real.log (φ.toFun y.val) ≤ C₀ := by
      calc Real.log (φ.toFun y.val)
          ≤ Real.log (Real.exp C₀) := Real.log_le_log hφ_pos (hB_le y.val)
        _ = C₀ := Real.log_exp C₀
    dsimp only [v]; linarith
  have hv_cd : ∀ c ∈ atlas (Fin m → ℂ) Zreg, ContDiffOn ℝ ∞ (v ∘ c.symm) c.target := fun c hc ↦ by
    intro w hw
    have hφ_cdAt : ContDiffAt ℝ ∞ (fun t ↦ φ.toFun (c.symm t).val) w :=
      (subvariety_psh_contDiffOn η hη φ c hc).contDiffAt (c.open_target.mem_nhds hw)
    have hφ_ne : φ.toFun (c.symm w).val ≠ 0 := fun h0 ↦
      (c.symm w).prop.2 ((φ.eq_zero_iff (c.symm w).val).mp h0)
    exact (contDiffAt_const.sub (hφ_cdAt.log hφ_ne)).contDiffWithinAt
  let h : ℕ → Zreg → ℝ := fun M y ↦ convexLogCutoffProfile (v y / ((M : ℝ) + 1))
  let g : ℕ → Zreg → ℝ := fun M y ↦ (h M y) ^ 2
  have hh_cd : ∀ M, ∀ c ∈ atlas (Fin m → ℂ) Zreg, ContDiffOn ℝ ∞ (h M ∘ c.symm) c.target :=
    fun M c hc ↦ convexLogCutoffProfile_contDiff.comp_contDiffOn ((hv_cd c hc).div_const _)
  have hg_cd : ∀ M, ∀ c ∈ atlas (Fin m → ℂ) Zreg, ContDiffOn ℝ ∞ (g M ∘ c.symm) c.target :=
    fun M c hc ↦ (hh_cd M c hc).pow 2
  have hh_bd : ∀ M y, 0 ≤ h M y ∧ h M y ≤ 1 := fun M y ↦
    ⟨convexLogCutoffProfile_nonneg _,
      convexLogCutoffProfile_le_one (div_nonneg (by linarith [hv_ge1 y]) (by positivity))⟩
  have hh_lim : ∀ y : Zreg, Tendsto (fun M ↦ h M y) atTop (𝓝 1) := fun y ↦ by
    have hdiv : Tendsto (fun M : ℕ ↦ v y / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [← convexLogCutoffProfile_zero]
    exact (convexLogCutoffProfile_contDiff.continuous.tendsto 0).comp hdiv
  let K : ℕ → Set Zreg := fun M ↦ {y : Zreg | Real.exp (C₀ + 1 - ((M : ℝ) + 1)) ≤ φ.toFun y.val}
  have hK_comp : ∀ M, IsCompact (K M) := fun M ↦ by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    let δ : ℝ := Real.exp (C₀ + 1 - ((M : ℝ) + 1))
    have hδ_pos : 0 < δ := Real.exp_pos _
    have himg : Subtype.val '' K M =
        subvarietyComplexPoints (toSpecC := toSpecC) η ∩ {x | δ ≤ φ.toFun x} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.prop.1, hy⟩
      · rintro ⟨hxZ, hxδ⟩
        have hx_ns : x.toSchemePoint ∉ subvarietySingSet (toSpecC := toSpecC) η := fun hsing ↦ by
          have h0 : φ.toFun x = 0 := (φ.eq_zero_iff x).mpr hsing
          have hle : δ ≤ φ.toFun x := hxδ
          linarith
        exact ⟨⟨x, hxZ, hx_ns⟩, hxδ, rfl⟩
    rw [himg]
    refine isCompact_univ.of_isClosed_subset
      ((isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).inter
        (isClosed_Ici.preimage φ.contMDiff_toFun.continuous)) (Set.subset_univ _)
  have hh_supp : ∀ M, ∀ y ∉ K M, h M y = 0 := fun M y hy ↦ by
    have hlt : φ.toFun y.val < Real.exp (C₀ + 1 - ((M : ℝ) + 1)) := lt_of_not_ge hy
    have hφ_pos : 0 < φ.toFun y.val :=
      lt_of_le_of_ne (φ.nonneg _) fun h0 ↦ y.prop.2 ((φ.eq_zero_iff y.val).mp h0.symm)
    have hlog : Real.log (φ.toFun y.val) < C₀ + 1 - ((M : ℝ) + 1) := by
      calc Real.log (φ.toFun y.val)
          < Real.log (Real.exp (C₀ + 1 - ((M : ℝ) + 1))) := Real.log_lt_log hφ_pos hlt
        _ = C₀ + 1 - ((M : ℝ) + 1) := Real.log_exp _
    have hge1 : (1 : ℝ) ≤ v y / ((M : ℝ) + 1) := by
      rw [one_le_div (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      dsimp only [v]; linarith
    exact convexLogCutoffProfile_eq_zero_of_one_le hge1
  -- 3. Finite volume `Vol_real` and uniform `(2m - 1)`-form bound `C_ξ`:
  have hvol_lt : ∑' j : P.idx, ∫⁻ w in (P.chart j).target,
      ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
        volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) < ⊤ :=
    subvarietySmoothLocus_volume_finite (d := d) (p := p) e η hη
  let Vol_real : ℝ := (∑' j : P.idx, ∫⁻ w in (P.chart j).target,
      ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
        volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w))).toReal
  have hVol_nn : 0 ≤ Vol_real := ENNReal.toReal_nonneg
  have hvol_finset : ∀ F : Finset P.idx,
      ∑ j ∈ F, ∫ w in (P.chart j).target,
          P.pou j ((P.chart j).symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w) ≤ Vol_real := by
    intro F
    have hterm_eq : ∀ j : P.idx,
        ∫ w in (P.chart j).target,
          P.pou j ((P.chart j).symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w) =
        (∫⁻ w in (P.chart j).target,
          ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w))).toReal := by
      intro j
      let cj := P.chart j
      have hcj := P.chart_mem j
      have hnn : ∀ w ∈ cj.target, 0 ≤ P.pou j (cj.symm w) *
          volVal (ιeZ.inducedKahlerForm.inChart cj hcj w) := fun w hw ↦
        mul_nonneg (P.pou.nonneg j _)
          (kahlerTwoForm_volume_pos _ (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
            (fun u hu ↦ gZ.pos cj hcj hw u hu)).2.le
      have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
        (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
      have hcont_vol : ContinuousOn (fun w ↦ volVal (ιeZ.inducedKahlerForm.inChart cj hcj w))
          cj.target := by
        have h1 : ContinuousOn (fun w ↦ (volForm (ιeZ.inducedKahlerForm.inChart cj hcj w)
            (stdRealBasis m)).re) cj.target := by
          have hpow : ContinuousOn (fun w ↦ altTwoFormPower
              (ιeZ.inducedKahlerForm.inChart cj hcj w) m (stdRealBasis m)) cj.target := by
            have heq : ∀ w ∈ cj.target, altTwoFormPower
                (ιeZ.inducedKahlerForm.inChart cj hcj w) m =
                (globalTwoFormPower ιeZ.inducedKahlerForm m).inChart cj hcj w := fun w hw ↦
              (globalTwoFormPower_inChart_of_mem ιeZ.inducedKahlerForm m cj hcj hw).symm
            exact (Continuous.comp_continuousOn
              (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
              ((globalTwoFormPower ιeZ.inducedKahlerForm m).contDiffOn cj hcj).continuousOn).congr
              fun w hw ↦ congrArg (fun F ↦ F (stdRealBasis m)) (heq w hw)
          exact Complex.continuous_re.comp_continuousOn
            (continuousOn_const.mul hpow)
        exact h1
      exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        ((MeasureTheory.ae_restrict_iff' cj.open_target.measurableSet).mpr (ae_of_all _ hnn))
        ((hcont_pou.mul hcont_vol).aestronglyMeasurable cj.open_target.measurableSet)
    simp_rw [hterm_eq]
    have hlt_each : ∀ j ∈ F, ∫⁻ w in (P.chart j).target,
        ENNReal.ofReal (P.pou j ((P.chart j).symm w) *
          volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) ≠ ⊤ := fun j _ ↦
      (lt_of_le_of_lt (le_tsum (fun i ↦ _) j) hvol_lt).ne
    rw [← ENNReal.toReal_sum hlt_each]
    exact ENNReal.toReal_mono hvol_lt.ne (sum_le_tsum F)
  obtain ⟨B_ξ, hBξ_nn, hBξ⟩ := smoothProjective_altInner_bounded (d := d) (k := 2 * m - 1) e ξ
  let C_ξ : ℝ := Real.sqrt (((2 * m - 1).factorial : ℝ) * B_ξ)
  have hCξ_nn : 0 ≤ C_ξ := Real.sqrt_nonneg _
  -- 4. Key Stokes + Peter–Paul bound: for every `M : ℕ`, define `dh_M ∧ ι^* ξ` and bound its norm!
  let ιξ : RealCInfForm (Fin m → ℂ) Zreg (2 * m - 1) :=
    subvarietySmoothPullbackForm η hη (2 * m - 1) ξ
  let dh_wedge_ξ (M : ℕ) : CompactCInfForm (Fin m → ℂ) Zreg (2 * m) :=
    ⟨realCInfCastDeg (by omega : 1 + (2 * m - 1) = 2 * m)
      (realCInfWedge m Zreg 1 (2 * m - 1)
        (realCInfExtDeriv (Fin m → ℂ) Zreg 0 (realCInfZeroFormOfRealFun (h M) (hh_cd M))) ιξ), by
      refine ⟨K M, hK_comp M, fun y hy c hc hyc ↦ ?_⟩
      change altDomCast (by omega : 1 + (2 * m - 1) = 2 * m)
        (altWedge ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart c hc
          (c y)) (ιξ.inChart c hc (c y))) = 0
      have hdh0 : (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart c hc
          (c y) = 0 := by
        ext x
        have hx : x = ![x 0] := by funext i; fin_cases i; rfl
        rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hh_cd M) hc (c.map_source hyc)]
        have hopen_out : IsOpen (c.target ∩ c.symm ⁻¹' (K M)ᶜ) :=
          c.isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
        have hev0 : (h M ∘ c.symm) =ᶠ[𝓝 (c y)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen_out.mem_nhds ⟨c.map_source hyc, by
            change c.symm (c y) ∉ K M; rw [c.left_inv hyc]; exact hy⟩] with t ht
          exact hh_supp M (c.symm t) ht.2
        rw [hev0.fderiv_eq, fderiv_const_apply]; simp
      rw [hdh0, altWedge_zero_left_form, map_zero]⟩
  have hwedge_bound : ∀ (M : ℕ) (ε : ℝ), 0 < ε →
      ‖compactManifoldIntegral m Zreg (dh_wedge_ξ M)‖ ≤
        C_ξ * (ε + (2 * (m : ℝ) / (4 * ε)) *
          (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1))) * Vol_real := by
    intro M ε hε
    -- Pick finite chart index set `F_M` hitting `K M`:
    have hfin_set : {j : P.idx | (tsupport (P.pou j) ∩ K M).Nonempty}.Finite := by
      have hloc : ∀ y ∈ K M, ∃ U : Set Zreg, IsOpen U ∧ y ∈ U ∧
          {j : P.idx | (tsupport (P.pou j) ∩ U).Nonempty}.Finite := fun y _ ↦ by
        obtain ⟨V, hVy, hVfin⟩ := P.pou.locallyFinite.closure y
        obtain ⟨U, hUV, hUopen, hyU⟩ := mem_nhds_iff.mp hVy
        exact ⟨U, hUopen, hyU, hVfin.subset fun j ⟨z, hz1, hz2⟩ ↦ ⟨z, hz1, hUV hz2⟩⟩
      choose U hU_open hyU hU_fin using hloc
      obtain ⟨F, hF_cov⟩ := (hK_comp M).elim_finite_subcover
        (fun y : K M ↦ U y.val y.prop) (fun y ↦ hU_open y.val y.prop)
        (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU y hy⟩)
      refine (F.finite_toSet.biUnion fun y _ ↦ hU_fin y.val y.prop).subset ?_
      rintro j ⟨z, hzt, hzK⟩
      obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hF_cov hzK)
      exact Set.mem_iUnion₂.mpr ⟨y, hyF, ⟨z, hzt, hzy⟩⟩
    let F_M : Finset P.idx := hfin_set.toFinset
    -- Compactly supported Stokes form `η_M = i • (∂̄(g M) ∧ ω_Z^{m - 1})`:
    let dbarG := cinfBidegreeProj m Zreg 1 0
      (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (g M) (hg_cd M)))
    let ωZ_pow : CInfDifferentialForm m Zreg (2 * (m - 1)) :=
      SmoothDifferentialForm.toCInf (2 * (m - 1)) (globalTwoFormPower ιeZ.inducedKahlerForm (m - 1))
    let η_cinf : CInfDifferentialForm m Zreg (2 * m - 1) :=
      CInfDifferentialForm.castDeg (by omega : 1 + 2 * (m - 1) = 2 * m - 1)
        ((Complex.I : ℂ) • cinfWedge m Zreg 1 (2 * (m - 1)) dbarG ωZ_pow)
    have hdbarG_supp : ∀ y ∉ K M, ∀ (c : OpenPartialHomeomorph Zreg (Fin m → ℂ))
        (hc : c ∈ atlas (Fin m → ℂ) Zreg), y ∈ c.source →
        dbarG.inChart c hc (c y) = 0 := fun y hy c hc hyc ↦ by
      dsimp only [dbarG]
      rw [cinfBidegreeProj_inChart]
      have hdg0 : (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (g M) (hg_cd M))).inChart c hc
          (c y) = 0 := by
        ext x
        have hx : x = ![x 0] := by funext i; fin_cases i; rfl
        rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hg_cd M) hc (c.map_source hyc)]
        have hopen_out : IsOpen (c.target ∩ c.symm ⁻¹' (K M)ᶜ) :=
          c.isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
        have hev0 : (g M ∘ c.symm) =ᶠ[𝓝 (c y)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen_out.mem_nhds ⟨c.map_source hyc, by
            change c.symm (c y) ∉ K M; rw [c.left_inv hyc]; exact hy⟩] with t ht
          change (h M (c.symm t)) ^ 2 = 0
          rw [hh_supp M (c.symm t) ht.2]; norm_num
        rw [hev0.fderiv_eq, fderiv_const_apply]; simp
      rw [hdg0, map_zero]
    let η_comp : CompactCInfForm (Fin m → ℂ) Zreg (2 * m - 1) :=
      ⟨cinfFormEquivReal m Zreg (2 * m - 1) η_cinf, ⟨K M, hK_comp M, fun y hy c hc hyc ↦ by
        change altDomCast (by omega : 1 + 2 * (m - 1) = 2 * m - 1)
          ((Complex.I : ℂ) • altWedge (dbarG.inChart c hc (c y))
            (ωZ_pow.inChart c hc (c y))) = 0
        rw [hdbarG_supp y hy c hc hyc, altWedge_zero_left_form, smul_zero, map_zero]⟩⟩
    let dη_comp : CompactCInfForm (Fin m → ℂ) Zreg (2 * m) :=
      ⟨cinfFormEquivReal m Zreg (2 * m)
        (CInfDifferentialForm.castDeg (by omega : 2 * m - 1 + 1 = 2 * m)
          ((cinfFormEquivReal m Zreg (2 * m - 1 + 1)).symm
            (compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) η_comp).val)), by
        obtain ⟨K', hK', hη'⟩ := (compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) η_comp).prop
        refine ⟨K', hK', fun y hy c hc hyc ↦ ?_⟩
        change altDomCast (by omega : 2 * m - 1 + 1 = 2 * m)
          ((compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) η_comp).val.inChart c hc (c y)) = 0
        rw [hη' y hy c hc hyc, map_zero]⟩
    have hstokes0 : subvarietySmoothIntegral η hη dη_comp.val = 0 := by
      rw [subvarietySmoothIntegral_eq_compactManifoldIntegral η hη dη_comp]
      exact compactManifoldIntegral_extDeriv_eq_zero hm η_comp
    -- Explicit chart formula for `dη_comp.val`:
    have hdη_inChart : ∀ (c : OpenPartialHomeomorph Zreg (Fin m → ℂ))
        (hc : c ∈ atlas (Fin m → ℂ) Zreg) {w : Fin m → ℂ}, w ∈ c.target →
        dη_comp.val.inChart c hc w =
          altDomCast (by omega : 2 + 2 * (m - 1) = 2 * m)
            (altWedge ((Complex.I : ℂ) • (cinfExtDeriv m Zreg 1 dbarG).inChart c hc w)
              (altTwoFormPower (ιeZ.inducedKahlerForm.inChart c hc w) (m - 1))) := by
      intro c hc w hw
      have hdω0 : cinfExtDeriv m Zreg (2 * (m - 1)) ωZ_pow = 0 := by
        dsimp only [ωZ_pow]
        rw [← toCInf_globalExtDeriv,
          globalExtDeriv_twoFormPower_of_closed ιeZ.inducedKahlerForm_closed (m - 1)]
        apply CInfDifferentialForm.ext; intro c' hc' w'; rfl
      have hce : cinfExtDeriv m Zreg (2 * m - 1) η_cinf =
          CInfDifferentialForm.castDeg (by omega : 2 + 2 * (m - 1) = 2 * m - 1 + 1)
            (cinfWedge m Zreg 2 (2 * (m - 1))
              ((Complex.I : ℂ) • cinfExtDeriv m Zreg 1 dbarG) ωZ_pow) := by
        dsimp only [η_cinf]
        rw [cinfExtDeriv_castDeg, map_smul, cinfExtDeriv_wedge, hdω0, cinfWedge_zero_right,
          smul_zero, add_zero]
        apply CInfDifferentialForm.ext; intro c' hc' w'
        ext x
        simp only [CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_smul,
          cinfWedge_inChart, altDomCast_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          altWedge_smul_left]
        congr 1
      have hreal_eq : (cinfFormEquivReal m Zreg (2 * m - 1 + 1)).symm
          (compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) η_comp).val =
          cinfExtDeriv m Zreg (2 * m - 1) η_cinf := by
        change (cinfFormEquivReal m Zreg (2 * m - 1 + 1)).symm
          (realCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1)
            (cinfFormEquivReal m Zreg (2 * m - 1) η_cinf)) = _
        rw [← cinfFormEquivReal_extDeriv, LinearEquiv.symm_apply_apply]
      change (CInfDifferentialForm.castDeg (by omega : 2 * m - 1 + 1 = 2 * m)
        ((cinfFormEquivReal m Zreg (2 * m - 1 + 1)).symm
          (compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) η_comp).val)).inChart c hc w = _
      rw [hreal_eq, hce, CInfDifferentialForm.inChart_castDeg,
        CInfDifferentialForm.inChart_castDeg]
      ext x
      simp only [altDomCast_apply]
      have hωw : ωZ_pow.inChart c hc w =
          altTwoFormPower (ιeZ.inducedKahlerForm.inChart c hc w) (m - 1) :=
        globalTwoFormPower_inChart_of_mem ιeZ.inducedKahlerForm (m - 1) c hc hw
      change altWedge ((Complex.I : ℂ) • (cinfExtDeriv m Zreg 1 dbarG).inChart c hc w)
        (ωZ_pow.inChart c hc w) _ = _
      rw [hωw]; congr 1
    -- Also `dη_comp.val` vanishes outside `K M`, so `∑ j ∈ F_M, (chartTerm dη).re = 0`:
    have hdη_outK : ∀ y ∉ K M, ∀ (c : OpenPartialHomeomorph Zreg (Fin m → ℂ))
        (hc : c ∈ atlas (Fin m → ℂ) Zreg), y ∈ c.source →
        dη_comp.val.inChart c hc (c y) = 0 := fun y hy c hc hyc ↦ by
      rw [hdη_inChart c hc (c.map_source hyc)]
      have hopen_out : IsOpen (c.target ∩ c.symm ⁻¹' (K M)ᶜ) :=
        c.isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
      have hev0 : dbarG.inChart c hc =ᶠ[𝓝 (c y)] fun _ ↦ 0 := by
        filter_upwards [hopen_out.mem_nhds ⟨c.map_source hyc, by
          change c.symm (c y) ∉ K M; rw [c.left_inv hyc]; exact hy⟩] with t ht
        have hct : c (c.symm t) = t := c.right_inv ht.1
        rw [← hct]
        exact hdbarG_supp (c.symm t) ht.2 c hc (c.map_target ht.1)
      have hdd0 : (cinfExtDeriv m Zreg 1 dbarG).inChart c hc (c y) = 0 := by
        rw [cinfExtDeriv_inChart_of_mem dbarG c hc (c.map_source hyc)]
        dsimp only [extDeriv]
        rw [hev0.fderiv_eq, fderiv_const_apply]
        ext x; rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]; simp
      rw [hdd0, smul_zero, altWedge_zero_left_form, map_zero]
    have hdη_zero_out : ∀ j ∉ F_M, subvarietyChartTermInt P j dη_comp.val = 0 := fun j hj ↦ by
      have hdisj : ¬ (tsupport (P.pou j) ∩ K M).Nonempty := fun hne ↦
        hj (hfin_set.mem_toFinset.mpr hne)
      dsimp only [subvarietyChartTermInt]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
      by_cases hyK : (P.chart j).symm w ∈ K M
      · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hdisj ⟨_, ht, hyK⟩),
          Complex.ofReal_zero, zero_mul]
      · have hw_eq : (P.chart j) ((P.chart j).symm w) = w := (P.chart j).right_inv hw
        have h0 := hdη_outK ((P.chart j).symm w) hyK (P.chart j) (P.chart_mem j)
          ((P.chart j).map_target hw)
        rw [hw_eq] at h0
        rw [h0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero]
    have hdη_sum0 : ∑ j ∈ F_M, (subvarietyChartTermInt P j dη_comp.val).re = 0 := by
      have h1 : ∑ j ∈ F_M, subvarietyChartTermInt P j dη_comp.val = 0 :=
        (tsum_eq_sum (s := F_M) hdη_zero_out).symm.trans hstokes0
      have h2 := congrArg Complex.re h1
      rwa [Complex.re_sum, Complex.zero_re] at h2
    -- Dirichlet energy integral bound over `j ∈ F_M`:
    let dirDens (j : P.idx) (w : Fin m → ℂ) : ℝ :=
      P.pou j ((P.chart j).symm w) *
        ((altInner (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w) 1
          ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart
            (P.chart j) (P.chart_mem j) w)
          ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart
            (P.chart j) (P.chart_mem j) w)).re *
         volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w))
    have hdir_int_le : ∑ j ∈ F_M, ∫ w in (P.chart j).target, dirDens j w ≤
        (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) * Vol_real := by
      have hfact_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
      refine le_of_mul_le_mul_left ?_ hfact_pos
      rw [Finset.mul_sum]
      have hchart_le : ∀ j ∈ F_M,
          ((m - 1).factorial : ℝ) * ∫ w in (P.chart j).target, dirDens j w ≤
            (subvarietyChartTermInt P j dη_comp.val).re +
            ((m - 1).factorial : ℝ) * (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) *
              ∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
                volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w) := by
        intro j _
        let cj := P.chart j
        have hcj := P.chart_mem j
        have hKj_comp : IsCompact (tsupport (P.pou j) ∩ K M) :=
          (hK_comp M).inter_left isClosed_closure
        have hKj_sub : tsupport (P.pou j) ∩ K M ⊆ cj.source :=
          Set.inter_subset_left.trans (P.subord j)
        have hImg_comp : IsCompact (cj '' (tsupport (P.pou j) ∩ K M)) :=
          hKj_comp.image_of_continuousOn (cj.continuousOn.mono hKj_sub)
        -- Integrability of continuous functions on `cj.target` supported in `cj '' (tsupport ∩ K)`:
        have hint_supp : ∀ (F : (Fin m → ℂ) → ℝ), ContinuousOn F cj.target →
            (∀ w ∈ cj.target, cj.symm w ∉ tsupport (P.pou j) ∩ K M → F w = 0) →
            Integrable F (volume.restrict cj.target) := fun F hF_cont hF_zero ↦ by
          have hsub_t : cj '' (tsupport (P.pou j) ∩ K M) ⊆ cj.target := by
            rintro _ ⟨y, hy, rfl⟩; exact cj.map_source (hKj_sub hy)
          have hint_K : IntegrableOn F (cj '' (tsupport (P.pou j) ∩ K M)) volume :=
            (hF_cont.mono hsub_t).integrableOn_compact hImg_comp
          have hmeas : AEStronglyMeasurable F (volume.restrict cj.target) :=
            hF_cont.aestronglyMeasurable cj.open_target.measurableSet
          have hfin : ∫⁻ w in cj.target, ‖F w‖ₑ < ⊤ := by
            have heq : ∫⁻ w in cj.target, ‖F w‖ₑ =
                ∫⁻ w in cj '' (tsupport (P.pou j) ∩ K M), ‖F w‖ₑ := by
              rw [← MeasureTheory.lintegral_indicator cj.open_target.measurableSet,
                ← MeasureTheory.lintegral_indicator hImg_comp.isClosed.measurableSet]
              refine MeasureTheory.lintegral_congr fun w ↦ ?_
              by_cases hw_img : w ∈ cj '' (tsupport (P.pou j) ∩ K M)
              · simp [Set.indicator, hw_img, hsub_t hw_img]
              · by_cases hw_t : w ∈ cj.target
                · have hnot : cj.symm w ∉ tsupport (P.pou j) ∩ K M := fun hmem ↦
                    hw_img ⟨cj.symm w, hmem, cj.right_inv hw_t⟩
                  simp [Set.indicator, hw_img, hw_t, hF_zero w hw_t hnot]
                · simp [Set.indicator, hw_img, hw_t]
            rw [heq]; exact hint_K.hasFiniteIntegral
          exact ⟨hmeas, hfin⟩
        have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
          (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
        have hcont_vol : ContinuousOn
            (fun w ↦ volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) cj.target := by
          have hpow : ContinuousOn (fun w ↦ altTwoFormPower
              (ιeZ.inducedKahlerForm.inChart cj hcj w) m (stdRealBasis m)) cj.target :=
            (Continuous.comp_continuousOn
              (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
              ((globalTwoFormPower ιeZ.inducedKahlerForm m).contDiffOn cj hcj).continuousOn).congr
              fun w hw ↦ congrArg (fun F ↦ F (stdRealBasis m))
                (globalTwoFormPower_inChart_of_mem ιeZ.inducedKahlerForm m cj hcj hw).symm
          exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hpow)
        have hcont_dir : ContinuousOn (dirDens j) cj.target := by
          have hsum_c : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ),
              (∀ a ∈ s, ContinuousOn (f a) cj.target) →
              ContinuousOn (fun w ↦ ∑ a ∈ s, f a w) cj.target := fun s f hf ↦ by
            induction s using Finset.induction_on with
            | empty => simp [continuousOn_const]
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hf a (Finset.mem_insert_self _ _)).add
                (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
          have hprod_c : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℝ),
              (∀ a ∈ s, ContinuousOn (f a) cj.target) →
              ContinuousOn (fun w ↦ ∏ a ∈ s, f a w) cj.target := fun s f hf ↦ by
            induction s using Finset.induction_on with
            | empty => simp [continuousOn_const]
            | @insert a s ha ih =>
              simp_rw [Finset.prod_insert ha]
              exact (hf a (Finset.mem_insert_self _ _)).mul
                (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
          have hGinv : ∀ a b : Fin (2 * m), ContinuousOn
              (fun w ↦ (gramMatrix (ιeZ.inducedKahlerForm.inChart cj hcj w))⁻¹ a b) cj.target :=
            fun a b ↦ (contDiffOn_gramMatrix_inv_entry
              (gZ.kahlerForm.contDiffOn cj hcj)
              (fun w hw ↦ (det_gramMatrix_pos _ (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
                (fun u hu ↦ gZ.pos cj hcj hw u hu)).ne') a b).continuousOn
          have hdh_cont : ∀ I : Fin 1 → Fin (2 * m), ContinuousOn
              (fun w ↦ (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart
                cj hcj w (stdRealBasis m ∘ I)) cj.target := fun I ↦
            Continuous.comp_continuousOn
              (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m ∘ I)).continuous
              ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).contDiffOn
                cj hcj).continuousOn
          have halt_cont : ContinuousOn (fun w ↦
              (altInner (ιeZ.inducedKahlerForm.inChart cj hcj w) 1
                ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w)
                ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w)
              ).re) cj.target := by
            dsimp only [altInner]
            refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
              (hsum_c Finset.univ _ fun I _ ↦ hsum_c Finset.univ _ fun J _ ↦ ?_))
            exact ((Complex.continuous_ofReal.comp_continuousOn
              (hprod_c Finset.univ _ fun r _ ↦ hGinv (I r) (J r))).mul (hdh_cont I)).mul
              (hdh_cont J)
          exact hcont_pou.mul (halt_cont.mul hcont_vol)
        have hdir_int : Integrable (dirDens j) (volume.restrict cj.target) :=
          hint_supp (dirDens j) hcont_dir fun w hw hnot ↦ by
            by_cases hyK : cj.symm w ∈ K M
            · have hnot_t : cj.symm w ∉ tsupport (P.pou j) := fun ht ↦ hnot ⟨ht, hyK⟩
              dsimp only [dirDens]
              rw [image_eq_zero_of_notMem_tsupport hnot_t, zero_mul]
            · have hdh0 : (cinfExtDeriv m Zreg 0
                  (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w = 0 := by
                ext x
                have hx : x = ![x 0] := by funext i; fin_cases i; rfl
                rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hh_cd M) hcj hw]
                have hopen_out : IsOpen (cj.target ∩ cj.symm ⁻¹' (K M)ᶜ) :=
                  cj.isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
                have hev0 : (h M ∘ cj.symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
                  filter_upwards [hopen_out.mem_nhds ⟨hw, hyK⟩] with t ht
                  exact hh_supp M (cj.symm t) ht.2
                rw [hev0.fderiv_eq, fderiv_const_apply]; simp
              dsimp only [dirDens]; rw [hdh0]; simp [altInner]
        have hdη_re_int : Integrable (fun w ↦ P.pou j (cj.symm w) *
            (dη_comp.val.inChart cj hcj w (stdRealBasis m)).re) (volume.restrict cj.target) := by
          have hcont : ContinuousOn (fun w ↦ P.pou j (cj.symm w) *
              (dη_comp.val.inChart cj hcj w (stdRealBasis m)).re) cj.target :=
            hcont_pou.mul (Complex.continuous_re.comp_continuousOn
              (Continuous.comp_continuousOn
                (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
                (dη_comp.val.contDiffOn cj hcj).continuousOn))
          exact hint_supp _ hcont fun w hw hnot ↦ by
            by_cases hyK : cj.symm w ∈ K M
            · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hnot ⟨ht, hyK⟩), zero_mul]
            · have hw_eq : cj (cj.symm w) = w := cj.right_inv hw
              have h0 := hdη_outK (cj.symm w) hyK cj hcj (cj.map_target hw)
              rw [hw_eq] at h0; simp [h0]
        have hvol_int : Integrable (fun w ↦ P.pou j (cj.symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) (volume.restrict cj.target) := by
          refine ⟨(hcont_pou.mul hcont_vol).aestronglyMeasurable cj.open_target.measurableSet, ?_⟩
          have hlt_j : ∫⁻ w in cj.target, ENNReal.ofReal (P.pou j (cj.symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) < ⊤ :=
            lt_of_le_of_lt (le_tsum (fun i : P.idx ↦ ∫⁻ w in (P.chart i).target,
              ENNReal.ofReal (P.pou i ((P.chart i).symm w) *
                volVal (ιeZ.inducedKahlerForm.inChart (P.chart i) (P.chart_mem i) w))) j) hvol_lt
          have hnn : ∀ᵐ w ∂(volume.restrict cj.target),
              ‖P.pou j (cj.symm w) * volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)‖ₑ =
                ENNReal.ofReal (P.pou j (cj.symm w) *
                  volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) :=
            (MeasureTheory.ae_restrict_iff' cj.open_target.measurableSet).mpr
              (ae_of_all _ fun w hw ↦ Real.eNorm_eq_ofReal (mul_nonneg (P.pou.nonneg j _)
                (kahlerTwoForm_volume_pos _ (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
                  (fun u hu ↦ gZ.pos cj hcj hw u hu)).2.le))
          dsimp only [HasFiniteIntegral]
          rwa [MeasureTheory.lintegral_congr_ae hnn]
        have hre_term : (subvarietyChartTermInt P j dη_comp.val).re =
            ∫ w in cj.target, P.pou j (cj.symm w) *
              (dη_comp.val.inChart cj hcj w (stdRealBasis m)).re := by
          dsimp only [subvarietyChartTermInt]
          have h1 : (∫ w in cj.target, (P.pou j (cj.symm w) : ℂ) *
              dη_comp.val.inChart cj hcj w (stdRealBasis m)).re =
              ∫ w in cj.target, ((P.pou j (cj.symm w) : ℂ) *
                dη_comp.val.inChart cj hcj w (stdRealBasis m)).re := by
            have hC_int : Integrable (fun w ↦ (P.pou j (cj.symm w) : ℂ) *
                dη_comp.val.inChart cj hcj w (stdRealBasis m)) (volume.restrict cj.target) := by
              have hcontC : ContinuousOn (fun w ↦ (P.pou j (cj.symm w) : ℂ) *
                  dη_comp.val.inChart cj hcj w (stdRealBasis m)) cj.target :=
                (Complex.continuous_ofReal.comp_continuousOn hcont_pou).mul
                  (Continuous.comp_continuousOn
                    (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
                    (dη_comp.val.contDiffOn cj hcj).continuousOn)
              have hnorm_int : Integrable (fun w ↦ ‖(P.pou j (cj.symm w) : ℂ) *
                  dη_comp.val.inChart cj hcj w (stdRealBasis m)‖) (volume.restrict cj.target) :=
                hint_supp _ (continuous_norm.comp_continuousOn hcontC) fun w hw hnot ↦ by
                  by_cases hyK : cj.symm w ∈ K M
                  · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hnot ⟨ht, hyK⟩),
                      Complex.ofReal_zero, zero_mul, norm_zero]
                  · have hw_eq : cj (cj.symm w) = w := cj.right_inv hw
                    have h0 := hdη_outK (cj.symm w) hyK cj hcj (cj.map_target hw)
                    rw [hw_eq] at h0; simp [h0]
              exact hnorm_int.mono' (hcontC.aestronglyMeasurable cj.open_target.measurableSet)
                (ae_of_all _ fun _ ↦ le_rfl)
            exact (Complex.reCLM.integral_comp_comm hC_int).symm
          rw [h1]
          refine MeasureTheory.setIntegral_congr_fun cj.open_target.measurableSet fun w _ ↦ ?_
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre_term, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add hdη_re_int (hvol_int.const_mul _)]
        refine MeasureTheory.setIntegral_mono_on (hdir_int.const_mul _)
          (hdη_re_int.add (hvol_int.const_mul _)) cj.open_target.measurableSet fun w hw ↦ ?_
        have hpt := subvariety_convexLogCutoff_pointwise_stokes η hη hp φ C₀ hB_le M
          (hh_cd M) (hg_cd M) cj hcj hw
        rw [← hdη_inChart cj hcj hw] at hpt
        have hpou_nn := P.pou.nonneg j (cj.symm w)
        have hmul := mul_le_mul_of_nonneg_left hpt hpou_nn
        dsimp only [dirDens]; linarith
      calc ∑ j ∈ F_M, ((m - 1).factorial : ℝ) * ∫ w in (P.chart j).target, dirDens j w
          ≤ ∑ j ∈ F_M, ((subvarietyChartTermInt P j dη_comp.val).re +
              ((m - 1).factorial : ℝ) * (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) *
                ∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
                  volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) :=
            Finset.sum_le_sum hchart_le
        _ = (∑ j ∈ F_M, (subvarietyChartTermInt P j dη_comp.val).re) +
              ((m - 1).factorial : ℝ) * (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) *
                ∑ j ∈ F_M, ∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
                  volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 0 + ((m - 1).factorial : ℝ) * (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) *
              Vol_real := by
            rw [hdη_sum0]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvol_finset F_M) (by positivity))
        _ = ((m - 1).factorial : ℝ) *
              ((8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) * Vol_real) := by ring
    -- Now bound `‖compactManifoldIntegral m Zreg (dh_wedge_ξ M)‖` via Peter–Paul!
    rw [← subvarietySmoothIntegral_eq_compactManifoldIntegral η hη (dh_wedge_ξ M)]
    have hw_zero_out : ∀ j ∉ F_M, subvarietyChartTermInt P j (dh_wedge_ξ M).val = 0 := fun j hj ↦ by
      have hdisj : ¬ (tsupport (P.pou j) ∩ K M).Nonempty := fun hne ↦
        hj (hfin_set.mem_toFinset.mpr hne)
      dsimp only [subvarietyChartTermInt]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
      by_cases hyK : (P.chart j).symm w ∈ K M
      · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hdisj ⟨_, ht, hyK⟩),
          Complex.ofReal_zero, zero_mul]
      · have h0 := CompactCInfForm.vanish_inChart (dh_wedge_ξ M).prop.choose_spec.2
          (P.chart j) (P.chart_mem j) hw
        -- Use direct `dh_M = 0` outside `K M`:
        have hdh0 : (dh_wedge_ξ M).val.inChart (P.chart j) (P.chart_mem j) w = 0 := by
          have hw_eq : (P.chart j) ((P.chart j).symm w) = w := (P.chart j).right_inv hw
          rw [← hw_eq]
          change altDomCast _ (altWedge ((cinfExtDeriv m Zreg 0
            (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart (P.chart j) (P.chart_mem j)
              ((P.chart j) ((P.chart j).symm w))) _) = 0
          have h1 : (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart
              (P.chart j) (P.chart_mem j) w = 0 := by
            ext x
            have hx : x = ![x 0] := by funext i; fin_cases i; rfl
            rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hh_cd M) (P.chart_mem j) hw]
            have hopen_out : IsOpen ((P.chart j).target ∩ (P.chart j).symm ⁻¹' (K M)ᶜ) :=
              (P.chart j).isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
            have hev0 : (h M ∘ (P.chart j).symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
              filter_upwards [hopen_out.mem_nhds ⟨hw, hyK⟩] with t ht
              exact hh_supp M ((P.chart j).symm t) ht.2
            rw [hev0.fderiv_eq, fderiv_const_apply]; simp
          rw [hw_eq, h1, altWedge_zero_left_form, map_zero]
        simp [hdh0]
    have hsum_eq : subvarietySmoothIntegral η hη (dh_wedge_ξ M).val =
        ∑ j ∈ F_M, subvarietyChartTermInt P j (dh_wedge_ξ M).val := by
      dsimp only [subvarietySmoothIntegral]; exact tsum_eq_sum hw_zero_out
    rw [hsum_eq]
    -- Pointwise Peter–Paul bound on each chart `j ∈ F_M`:
    have hpt_pp : ∀ (j : P.idx) {w : Fin m → ℂ}, w ∈ (P.chart j).target →
        ‖(P.pou j ((P.chart j).symm w) : ℂ) *
            (dh_wedge_ξ M).val.inChart (P.chart j) (P.chart_mem j) w (stdRealBasis m)‖ ≤
          C_ξ * ε * (P.pou j ((P.chart j).symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) +
            C_ξ * (2 * (m : ℝ) / (4 * ε)) * dirDens j w := by
      intro j w hw
      let cj := P.chart j
      have hcj := P.chart_mem j
      let y : Zreg := cj.symm w
      let eX := chartAt (Fin d → ℂ) y.val
      have heX : eX ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ _
      have hy_eX : y.val ∈ eX.source := mem_chart_source _ _
      let L : (Fin m → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (eX ∘ Subtype.val ∘ cj.symm) w
      have hL_I : ∀ u, L (Complex.I • u) = Complex.I • L u :=
        ιZ.toHolomorphicMap.fderiv_real_I_smul hcj heX hw hy_eX
      have hξ_in : ιξ.inChart cj hcj w =
          (ξ.inChart eX heX (eX y.val)).compContinuousLinearMap L :=
        realCInfPullbackForm_inChart_of_mem
          (subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη) ξ
          hcj heX hw hy_eX
      let ωZ_w := ιeZ.inducedKahlerForm.inChart cj hcj w
      have hω_in : ωZ_w = (gX.kahlerForm.inChart eX heX (eX y.val)).compContinuousLinearMap L := by
        let eP := chartAt (Fin e.ambientDim → ℂ) (ιe.toFun y.val)
        have heP : eP ∈ atlas (Fin e.ambientDim → ℂ)
            (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) := chart_mem_atlas _ _
        have hy_eP : ιe.toFun y.val ∈ eP.source := mem_chart_source _ _
        dsimp only [ωZ_w, gX, HolomorphicImmersion.inducedKahlerMetric,
          HolomorphicImmersion.inducedKahlerForm]
        rw [pullbackForm_inChart_of_mem ιeZ.toHolomorphicMap _ hcj heP hw hy_eP,
          pullbackForm_inChart_of_mem ιe.toHolomorphicMap _ heX heP (eX.map_source hy_eX)
            (show ιe.toFun (eX.symm (eX y.val)) ∈ eP.source by
              rw [eX.left_inv hy_eX]; exact hy_eP)]
        have hF₁_open : IsOpen (cj.target ∩ cj.symm ⁻¹' (ιZ.toFun ⁻¹' eX.source)) :=
          cj.isOpen_inter_preimage_symm (eX.open_source.preimage ιZ.contMDiff.continuous)
        have hF₂_open : IsOpen (eX.target ∩ eX.symm ⁻¹' (ιe.toFun ⁻¹' eP.source)) :=
          eX.isOpen_inter_preimage_symm (eP.open_source.preimage ιe.contMDiff.continuous)
        have hF₁_diff : DifferentiableAt ℝ (eX ∘ ιZ.toFun ∘ cj.symm) w :=
          (((ιZ.toHolomorphicMap.contDiffOn_inCharts hcj heX).contDiffAt
            (hF₁_open.mem_nhds ⟨hw, hy_eX⟩)).restrict_scalars ℝ).differentiableAt (by simp)
        have hF₂_diff : DifferentiableAt ℝ (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val) :=
          (((ιe.toHolomorphicMap.contDiffOn_inCharts heX heP).contDiffAt
            (hF₂_open.mem_nhds ⟨eX.map_source hy_eX, by
              change ιe.toFun (eX.symm (eX y.val)) ∈ eP.source
              rw [eX.left_inv hy_eX]; exact hy_eP⟩)).restrict_scalars ℝ).differentiableAt (by simp)
        have hev : (eP ∘ ιeZ.toFun ∘ cj.symm) =ᶠ[𝓝 w] (eP ∘ ιe.toFun ∘ eX.symm) ∘
            (eX ∘ ιZ.toFun ∘ cj.symm) := by
          filter_upwards [hF₁_open.mem_nhds ⟨hw, hy_eX⟩] with t ht
          change eP (ιe.toFun (ιZ.toFun (cj.symm t))) =
            eP (ιe.toFun (eX.symm (eX (ιZ.toFun (cj.symm t)))))
          rw [eX.left_inv ht.2]
        have hchain : fderiv ℝ (eP ∘ ιeZ.toFun ∘ cj.symm) w =
            (fderiv ℝ (eP ∘ ιe.toFun ∘ eX.symm) (eX y.val)).comp L := by
          rw [hev.fderiv_eq]; exact fderiv_comp w hF₂_diff hF₁_diff
        rw [hchain, eX.left_inv hy_eX]; ext v; rfl
      obtain ⟨S, hS⟩ := exists_kahler_unitary_diag ωZ_w (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
        (fun u hu ↦ gZ.pos cj hcj hw u hu)
      let SR : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
        (S.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
      have hSR_I : ∀ u, SR (Complex.I • u) = Complex.I • SR u := fun u ↦ S.map_smul Complex.I u
      have hS' : ((gX.kahlerForm.inChart eX heX (eX y.val)).compContinuousLinearMap L
          ).compContinuousLinearMap SR = stdKahlerAltForm m := by rw [← hω_in]; exact hS
      have hξ_S_bd : ∀ σ : Fin (2 * m - 1) → Fin (2 * m),
          ‖(ιξ.inChart cj hcj w).compContinuousLinearMap SR (stdRealBasis m ∘ σ)‖ ≤ C_ξ := by
        intro σ
        have hsq := pullback_altForm_norm_sq_le_altInner
          (gX.kahlerForm.inChart eX heX (eX y.val)) (gX.real eX heX (eX y.val))
          (gX.oneOne eX heX (eX y.val)) (fun u hu ↦ gX.pos eX heX (eX.map_source hy_eX) u hu)
          L hL_I S hS' (ξ.inChart eX heX (eX y.val)) σ
        have hbd := hBξ eX heX (eX.map_source hy_eX)
        have hle : ‖((ξ.inChart eX heX (eX y.val)).compContinuousLinearMap (L.comp SR))
            (stdRealBasis m ∘ σ)‖ ^ 2 ≤ ((2 * m - 1).factorial : ℝ) * B_ξ :=
          hsq.trans (mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _))
        rw [hξ_in]
        exact Real.le_sqrt_of_sq_le hle
      let dhM_w := (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w
      have hwedge_S : ‖((dh_wedge_ξ M).val.inChart cj hcj w).compContinuousLinearMap SR
          (stdRealBasis m)‖ ≤
          C_ξ * ∑ r : Fin (2 * m), ‖(dhM_w.compContinuousLinearMap SR) ![stdRealBasis m r]‖ := by
        have hcomp : ((dh_wedge_ξ M).val.inChart cj hcj w).compContinuousLinearMap SR =
            altDomCast (by omega : 1 + (2 * m - 1) = 2 * m)
              (altWedge (dhM_w.compContinuousLinearMap SR)
                ((ιξ.inChart cj hcj w).compContinuousLinearMap SR)) := by
          ext x
          change altDomCast (by omega : 1 + (2 * m - 1) = 2 * m)
            (altWedge dhM_w (ιξ.inChart cj hcj w)) (SR ∘ x) = _
          rw [altDomCast_apply, altDomCast_apply]
          have h1 := altWedge_compContinuousLinearMap dhM_w (ιξ.inChart cj hcj w) SR
          exact congrArg (fun F ↦ F (x ∘ finCongr (by omega : 1 + (2 * m - 1) = 2 * m))) h1
        rw [hcomp]
        exact altWedge_one_left_norm_le hm _ _ hξ_S_bd
      have hG_det : (gramMatrix ωZ_w).det ≠ 0 :=
        (det_gramMatrix_pos ωZ_w (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
          (fun u hu ↦ gZ.pos cj hcj hw u hu)).ne'
      have hvol_pos : 0 < volVal ωZ_w :=
        (kahlerTwoForm_volume_pos ωZ_w (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
          (fun u hu ↦ gZ.pos cj hcj hw u hu)).2
      have hdet_S : LinearMap.det SR.toLinearMap * volVal ωZ_w = 1 := by
        have h1 : volVal (ωZ_w.compContinuousLinearMap SR) =
            LinearMap.det SR.toLinearMap * volVal ωZ_w := by
          dsimp only [volVal]
          rw [volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply,
            topAlt_compCLM_stdRealBasis]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
        rw [hS] at h1
        have hstd1 : volVal (stdKahlerAltForm m) = 1 := by
          dsimp only [volVal]; rw [volForm_stdKahler_basis, Complex.one_re]
        rw [hstd1] at h1; exact h1.symm
      have hdet_pos : 0 < LinearMap.det SR.toLinearMap := by nlinarith
      -- Cauchy–Schwarz on `Fin (2 * m)` for `∑ r, ‖(dhM_w ∘ SR) ![e_r]‖`:
      have hdh_real : ∀ x : Fin 1 → Fin m → ℂ, ((dhM_w.compContinuousLinearMap SR) x).im = 0 := by
        intro x
        have hx : SR ∘ x = ![SR (x 0)] := by funext i; fin_cases i; rfl
        change (dhM_w (SR ∘ x)).im = 0
        rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hh_cd M) hcj hw, Complex.ofReal_im]
      have hinv := altInner_compCLM ωZ_w hG_det SR hSR_I hdet_pos.ne' dhM_w dhM_w
      rw [hS] at hinv
      have hsq_eq : ∑ r : Fin (2 * m),
            ‖(dhM_w.compContinuousLinearMap SR) ![stdRealBasis m r]‖ ^ 2 =
          (altInner ωZ_w 1 dhM_w dhM_w).re := by
        rw [← hinv, altInner_one_stdKahler_real _ hdh_real]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have him := hdh_real ![stdRealBasis m r]
        have hnr : ‖(dhM_w.compContinuousLinearMap SR) ![stdRealBasis m r]‖ =
            |((dhM_w.compContinuousLinearMap SR) ![stdRealBasis m r]).re| := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          exact congrArg norm (Complex.ext rfl (him.trans (Complex.ofReal_im _).symm))
        rw [hnr, sq_abs]
      have halt_nn : 0 ≤ (altInner ωZ_w 1 dhM_w dhM_w).re := by
        rw [← hsq_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hcs : ∑ r : Fin (2 * m),
            ‖(dhM_w.compContinuousLinearMap SR) ![stdRealBasis m r]‖ ≤
          Real.sqrt (2 * (m : ℝ) * (altInner ωZ_w 1 dhM_w dhM_w).re) := by
        refine Real.le_sqrt_of_sq_le ?_
        let a : Fin (2 * m) → ℝ := fun r ↦ ‖(dhM_w.compContinuousLinearMap SR) ![stdRealBasis m r]‖
        have hdiff_nn : 0 ≤ ∑ r : Fin (2 * m), ∑ s : Fin (2 * m), (a r - a s) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ r : Fin (2 * m), ∑ s : Fin (2 * m), (a r - a s) ^ 2 =
            2 * ((2 * m : ℕ) : ℝ) * (∑ r : Fin (2 * m), a r ^ 2) -
              2 * (∑ r : Fin (2 * m), a r) ^ 2 := by
          have h1 : ∀ r : Fin (2 * m), ∑ s : Fin (2 * m), (a r - a s) ^ 2 =
              ((2 * m : ℕ) : ℝ) * a r ^ 2 - (2 * a r) * (∑ s : Fin (2 * m), a s) +
                ∑ s : Fin (2 * m), a s ^ 2 := fun r ↦ by
            have he : ∀ s, (a r - a s) ^ 2 = a r ^ 2 - (2 * a r) * a s + a s ^ 2 := fun s ↦ by ring
            simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          have h2 : ∀ r : Fin (2 * m), (2 * a r) * (∑ s : Fin (2 * m), a s) =
              (2 * ∑ s : Fin (2 * m), a s) * a r := fun r ↦ by ring
          simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        rw [hexp, hsq_eq] at hdiff_nn
        push_cast at hdiff_nn; linarith
      have hpp := sqrt_le_peter_paul (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)) halt_nn) hε
      have htop_norm : LinearMap.det SR.toLinearMap *
            ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ =
          ‖((dh_wedge_ξ M).val.inChart cj hcj w).compContinuousLinearMap SR (stdRealBasis m)‖ := by
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, topAlt_compCLM_stdRealBasis,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdet_pos]
      have hnorm_le : ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ ≤
          C_ξ * (ε + (2 * (m : ℝ) * (altInner ωZ_w 1 dhM_w dhM_w).re) / (4 * ε)) *
            volVal ωZ_w := by
        have h1 : LinearMap.det SR.toLinearMap *
            ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ ≤
            C_ξ * (ε + (2 * (m : ℝ) * (altInner ωZ_w 1 dhM_w dhM_w).re) / (4 * ε)) := by
          rw [htop_norm]
          exact hwedge_S.trans (mul_le_mul_of_nonneg_left (hcs.trans hpp) hCξ_nn)
        have h2 := mul_le_mul_of_nonneg_right h1 hvol_pos.le
        have hcancel : LinearMap.det SR.toLinearMap *
            ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ * volVal ωZ_w =
            ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ := by
          calc LinearMap.det SR.toLinearMap *
                ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ * volVal ωZ_w
              = (LinearMap.det SR.toLinearMap * volVal ωZ_w) *
                  ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ := by ring
            _ = 1 * ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ := by rw [hdet_S]
            _ = ‖(dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ := one_mul _
        rwa [hcancel] at h2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.pou.nonneg j _)]
      have hmul := mul_le_mul_of_nonneg_left hnorm_le (P.pou.nonneg j (cj.symm w))
      exact hmul.trans_eq (by dsimp only [dirDens, cj, ωZ_w, dhM_w]; ring)
    -- Integrate `hpt_pp` over `cj.target` and sum over `j ∈ F_M`:
    have hchart_norm : ∀ j ∈ F_M, ‖subvarietyChartTermInt P j (dh_wedge_ξ M).val‖ ≤
        C_ξ * ε * (∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) +
          C_ξ * (2 * (m : ℝ) / (4 * ε)) * (∫ w in (P.chart j).target, dirDens j w) := by
      intro j _
      let cj := P.chart j
      have hcj := P.chart_mem j
      have hKj_comp : IsCompact (tsupport (P.pou j) ∩ K M) :=
        (hK_comp M).inter_left isClosed_closure
      have hKj_sub : tsupport (P.pou j) ∩ K M ⊆ cj.source :=
        Set.inter_subset_left.trans (P.subord j)
      have hImg_comp : IsCompact (cj '' (tsupport (P.pou j) ∩ K M)) :=
        hKj_comp.image_of_continuousOn (cj.continuousOn.mono hKj_sub)
      have hint_supp : ∀ (F : (Fin m → ℂ) → ℝ), ContinuousOn F cj.target →
          (∀ w ∈ cj.target, cj.symm w ∉ tsupport (P.pou j) ∩ K M → F w = 0) →
          Integrable F (volume.restrict cj.target) := fun F hF_cont hF_zero ↦ by
        have hsub_t : cj '' (tsupport (P.pou j) ∩ K M) ⊆ cj.target := by
          rintro _ ⟨y, hy, rfl⟩; exact cj.map_source (hKj_sub hy)
        have hint_K : IntegrableOn F (cj '' (tsupport (P.pou j) ∩ K M)) volume :=
          (hF_cont.mono hsub_t).integrableOn_compact hImg_comp
        have hfin : ∫⁻ w in cj.target, ‖F w‖ₑ < ⊤ := by
          have heq : ∫⁻ w in cj.target, ‖F w‖ₑ =
              ∫⁻ w in cj '' (tsupport (P.pou j) ∩ K M), ‖F w‖ₑ := by
            rw [← MeasureTheory.lintegral_indicator cj.open_target.measurableSet,
              ← MeasureTheory.lintegral_indicator hImg_comp.isClosed.measurableSet]
            refine MeasureTheory.lintegral_congr fun w ↦ ?_
            by_cases hw_img : w ∈ cj '' (tsupport (P.pou j) ∩ K M)
            · simp [Set.indicator, hw_img, hsub_t hw_img]
            · by_cases hw_t : w ∈ cj.target
              · have hnot : cj.symm w ∉ tsupport (P.pou j) ∩ K M := fun hmem ↦
                  hw_img ⟨cj.symm w, hmem, cj.right_inv hw_t⟩
                simp [Set.indicator, hw_img, hw_t, hF_zero w hw_t hnot]
              · simp [Set.indicator, hw_img, hw_t]
          rw [heq]; exact hint_K.hasFiniteIntegral
        exact ⟨hF_cont.aestronglyMeasurable cj.open_target.measurableSet, hfin⟩
      have hcont_pou : ContinuousOn (fun w ↦ P.pou j (cj.symm w)) cj.target :=
        (subvarietyChartPartition_pou_contDiffOn P j cj hcj).continuousOn
      have hcont_vol : ContinuousOn
          (fun w ↦ volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) cj.target := by
        have hpow : ContinuousOn (fun w ↦ altTwoFormPower
            (ιeZ.inducedKahlerForm.inChart cj hcj w) m (stdRealBasis m)) cj.target :=
          (Continuous.comp_continuousOn
            (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)).continuous
            ((globalTwoFormPower ιeZ.inducedKahlerForm m).contDiffOn cj hcj).continuousOn).congr
            fun w hw ↦ congrArg (fun F ↦ F (stdRealBasis m))
              (globalTwoFormPower_inChart_of_mem ιeZ.inducedKahlerForm m cj hcj hw).symm
        exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hpow)
      have hvol_int : Integrable (fun w ↦ P.pou j (cj.symm w) *
          volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) (volume.restrict cj.target) := by
        refine ⟨(hcont_pou.mul hcont_vol).aestronglyMeasurable cj.open_target.measurableSet, ?_⟩
        have hlt_j : ∫⁻ w in cj.target, ENNReal.ofReal (P.pou j (cj.symm w) *
            volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) < ⊤ :=
          lt_of_le_of_lt (le_tsum (fun i : P.idx ↦ ∫⁻ w in (P.chart i).target,
            ENNReal.ofReal (P.pou i ((P.chart i).symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart (P.chart i) (P.chart_mem i) w))) j) hvol_lt
        have hnn : ∀ᵐ w ∂(volume.restrict cj.target),
            ‖P.pou j (cj.symm w) * volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)‖ₑ =
              ENNReal.ofReal (P.pou j (cj.symm w) *
                volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) :=
          (MeasureTheory.ae_restrict_iff' cj.open_target.measurableSet).mpr
            (ae_of_all _ fun w hw ↦ Real.eNorm_eq_ofReal (mul_nonneg (P.pou.nonneg j _)
              (kahlerTwoForm_volume_pos _ (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
                (fun u hu ↦ gZ.pos cj hcj hw u hu)).2.le))
        dsimp only [HasFiniteIntegral]
        rwa [MeasureTheory.lintegral_congr_ae hnn]
      have hdir_int : Integrable (dirDens j) (volume.restrict cj.target) := by
        have hsum_c : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ),
            (∀ a ∈ s, ContinuousOn (f a) cj.target) →
            ContinuousOn (fun w ↦ ∑ a ∈ s, f a w) cj.target := fun s f hf ↦ by
          induction s using Finset.induction_on with
          | empty => simp [continuousOn_const]
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self _ _)).add
              (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        have hprod_c : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℝ),
            (∀ a ∈ s, ContinuousOn (f a) cj.target) →
            ContinuousOn (fun w ↦ ∏ a ∈ s, f a w) cj.target := fun s f hf ↦ by
          induction s using Finset.induction_on with
          | empty => simp [continuousOn_const]
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hf a (Finset.mem_insert_self _ _)).mul
              (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        have hGinv : ∀ a b : Fin (2 * m), ContinuousOn
            (fun w ↦ (gramMatrix (ιeZ.inducedKahlerForm.inChart cj hcj w))⁻¹ a b) cj.target :=
          fun a b ↦ (contDiffOn_gramMatrix_inv_entry
            (gZ.kahlerForm.contDiffOn cj hcj)
            (fun w hw ↦ (det_gramMatrix_pos _ (gZ.real cj hcj w) (gZ.oneOne cj hcj w)
              (fun u hu ↦ gZ.pos cj hcj hw u hu)).ne') a b).continuousOn
        have hdh_cont : ∀ I : Fin 1 → Fin (2 * m), ContinuousOn
            (fun w ↦ (cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart
              cj hcj w (stdRealBasis m ∘ I)) cj.target := fun I ↦
          Continuous.comp_continuousOn
            (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m ∘ I)).continuous
            ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).contDiffOn
              cj hcj).continuousOn
        have halt_cont : ContinuousOn (fun w ↦
            (altInner (ιeZ.inducedKahlerForm.inChart cj hcj w) 1
              ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w)
              ((cinfExtDeriv m Zreg 0 (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w)
            ).re) cj.target := by
          dsimp only [altInner]
          refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
            (hsum_c Finset.univ _ fun I _ ↦ hsum_c Finset.univ _ fun J _ ↦ ?_))
          exact ((Complex.continuous_ofReal.comp_continuousOn
            (hprod_c Finset.univ _ fun r _ ↦ hGinv (I r) (J r))).mul (hdh_cont I)).mul
            (hdh_cont J)
        exact hint_supp (dirDens j) (hcont_pou.mul (halt_cont.mul hcont_vol)) fun w hw hnot ↦ by
          by_cases hyK : cj.symm w ∈ K M
          · dsimp only [dirDens]
            rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hnot ⟨ht, hyK⟩), zero_mul]
          · have hdh0 : (cinfExtDeriv m Zreg 0
                (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w = 0 := by
              ext x
              have hx : x = ![x 0] := by funext i; fin_cases i; rfl
              rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hh_cd M) hcj hw]
              have hopen_out : IsOpen (cj.target ∩ cj.symm ⁻¹' (K M)ᶜ) :=
                cj.isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
              have hev0 : (h M ∘ cj.symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
                filter_upwards [hopen_out.mem_nhds ⟨hw, hyK⟩] with t ht
                exact hh_supp M (cj.symm t) ht.2
              rw [hev0.fderiv_eq, fderiv_const_apply]; simp
            dsimp only [dirDens]; rw [hdh0]; simp [altInner]
      have hlhs_int : Integrable (fun w ↦ ‖(P.pou j (cj.symm w) : ℂ) *
          (dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖) (volume.restrict cj.target) := by
        have hcontL : ContinuousOn (fun w ↦ ‖(P.pou j (cj.symm w) : ℂ) *
            (dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖) cj.target := by
          have h1 : ContinuousOn (fun w ↦ (P.pou j (cj.symm w) : ℂ)) cj.target :=
            Complex.continuous_ofReal.comp_continuousOn hcont_pou
          have h2 : ContinuousOn
              (fun w ↦ (dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)) cj.target := by
            let ev := ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℂ (stdRealBasis m)
            exact ev.continuous.comp_continuousOn
              ((dh_wedge_ξ M).val.contDiffOn cj hcj).continuousOn
          exact continuous_norm.comp_continuousOn (h1.mul h2)
        exact hint_supp _ hcontL fun w hw hnot ↦ by
          by_cases hyK : cj.symm w ∈ K M
          · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hnot ⟨ht, hyK⟩),
              Complex.ofReal_zero, zero_mul, norm_zero]
          · have hdh0 : (dh_wedge_ξ M).val.inChart cj hcj w = 0 := by
              change altDomCast _ (altWedge ((cinfExtDeriv m Zreg 0
                (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w) _) = 0
              have h1 : (cinfExtDeriv m Zreg 0
                  (cinfZeroFormOfRealFun (h M) (hh_cd M))).inChart cj hcj w = 0 := by
                ext x
                have hx : x = ![x 0] := by funext i; fin_cases i; rfl
                rw [hx, cinfExtDeriv_zeroForm_inChart_of_mem (hh_cd M) hcj hw]
                have hopen_out : IsOpen (cj.target ∩ cj.symm ⁻¹' (K M)ᶜ) :=
                  cj.isOpen_inter_preimage_symm (hK_comp M).isClosed.isOpen_compl
                have hev0 : (h M ∘ cj.symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
                  filter_upwards [hopen_out.mem_nhds ⟨hw, hyK⟩] with t ht
                  exact hh_supp M (cj.symm t) ht.2
                rw [hev0.fderiv_eq, fderiv_const_apply]; simp
              rw [h1, altWedge_zero_left_form, map_zero]
            simp [hdh0]
      calc ‖subvarietyChartTermInt P j (dh_wedge_ξ M).val‖
          ≤ ∫ w in cj.target, ‖(P.pou j (cj.symm w) : ℂ) *
              (dh_wedge_ξ M).val.inChart cj hcj w (stdRealBasis m)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ w in cj.target, (C_ξ * ε * (P.pou j (cj.symm w) *
                volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) +
              C_ξ * (2 * (m : ℝ) / (4 * ε)) * dirDens j w) :=
            MeasureTheory.setIntegral_mono_on hlhs_int
              ((hvol_int.const_mul _).add (hdir_int.const_mul _))
              cj.open_target.measurableSet fun w hw ↦ hpt_pp j hw
        _ = C_ξ * ε * (∫ w in cj.target, P.pou j (cj.symm w) *
                volVal (ιeZ.inducedKahlerForm.inChart cj hcj w)) +
              C_ξ * (2 * (m : ℝ) / (4 * ε)) * (∫ w in cj.target, dirDens j w) := by
            rw [MeasureTheory.integral_add (hvol_int.const_mul _) (hdir_int.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    calc ‖∑ j ∈ F_M, subvarietyChartTermInt P j (dh_wedge_ξ M).val‖
        ≤ ∑ j ∈ F_M, ‖subvarietyChartTermInt P j (dh_wedge_ξ M).val‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ F_M, (C_ξ * ε * (∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) +
            C_ξ * (2 * (m : ℝ) / (4 * ε)) * (∫ w in (P.chart j).target, dirDens j w)) :=
          Finset.sum_le_sum hchart_norm
      _ = C_ξ * ε * (∑ j ∈ F_M, ∫ w in (P.chart j).target, P.pou j ((P.chart j).symm w) *
              volVal (ιeZ.inducedKahlerForm.inChart (P.chart j) (P.chart_mem j) w)) +
            C_ξ * (2 * (m : ℝ) / (4 * ε)) *
              (∑ j ∈ F_M, ∫ w in (P.chart j).target, dirDens j w) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C_ξ * ε * Vol_real +
            C_ξ * (2 * (m : ℝ) / (4 * ε)) *
              ((8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1)) * Vol_real) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hvol_finset F_M) (by positivity))
            (mul_le_mul_of_nonneg_left hdir_int_le (by positivity))
      _ = C_ξ * (ε + (2 * (m : ℝ) / (4 * ε)) *
            (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1))) * Vol_real := by ring
  -- 5. Conclude `compactManifoldIntegral m Zreg (dh_wedge_ξ M) → 0`:
  have hwedge_lim : Tendsto (fun M ↦ compactManifoldIntegral m Zreg (dh_wedge_ξ M))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let denom : ℝ := 2 * (C_ξ + 1) * (Vol_real + 1)
    have hdenom_pos : 0 < denom := by positivity
    let ε : ℝ := δ / denom
    have hε_pos : 0 < ε := div_pos hδ hdenom_pos
    have hterm1_lt : C_ξ * ε * Vol_real < δ / 2 := by
      have hle : C_ξ * Vol_real < (C_ξ + 1) * (Vol_real + 1) := by nlinarith
      calc C_ξ * ε * Vol_real
          = (C_ξ * Vol_real) * (δ / (2 * (C_ξ + 1) * (Vol_real + 1))) := by ring
        _ < ((C_ξ + 1) * (Vol_real + 1)) * (δ / (2 * (C_ξ + 1) * (Vol_real + 1))) :=
            mul_lt_mul_of_pos_right hle (div_pos hδ hdenom_pos)
        _ = δ / 2 := by field_simp [show (C_ξ + 1 : ℝ) ≠ 0 by positivity,
            show (Vol_real + 1 : ℝ) ≠ 0 by positivity]
    let K_const : ℝ := C_ξ * (2 * (m : ℝ) / (4 * ε)) *
        (8 * (m : ℝ) * (φ.ambientDeg : ℝ)) * Vol_real
    have hK_nn : 0 ≤ K_const := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K_const / (δ / 2))
    refine ⟨N₀, fun M hM ↦ ?_⟩
    rw [dist_zero_right]
    have hbd := hwedge_bound M ε hε_pos
    have hterm2_lt : K_const / ((M : ℝ) + 1) < δ / 2 := by
      have hM_gt : K_const / (δ / 2) < (M : ℝ) + 1 := by
        have hMN : (N₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      have h2 := (div_lt_iff₀ (half_pos hδ)).mp hM_gt
      linarith
    have hsplit : C_ξ * (ε + (2 * (m : ℝ) / (4 * ε)) *
          (8 * (m : ℝ) * (φ.ambientDeg : ℝ) / ((M : ℝ) + 1))) * Vol_real =
        C_ξ * ε * Vol_real + K_const / ((M : ℝ) + 1) := by dsimp only [K_const]; ring
    linarith
  -- 6. Apply compact Stokes to `h_M • ι^* ξ` and conclude via dominated convergence:
  let dξ_pull : RealCInfForm (Fin m → ℂ) Zreg (2 * m) :=
    subvarietySmoothPullbackForm η hη (2 * m)
      (realCInfCastDeg (by omega : 2 * m - 1 + 1 = 2 * m)
        (realCInfExtDeriv (Fin d → ℂ) (ComplexPoints toSpecC) (2 * m - 1) ξ))
  have hdξ_pull_eq : dξ_pull =
      realCInfCastDeg (by omega : 2 * m - 1 + 1 = 2 * m)
        (realCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) ιξ) := by
    dsimp only [dξ_pull, ιξ, subvarietySmoothPullbackForm]
    rw [realCInfExtDeriv_pullbackForm]
    apply RealCInfForm.ext; intro c hc w
    by_cases hw : w ∈ c.target
    · let eX := chartAt (Fin d → ℂ) (c.symm w).val
      have heX : eX ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ _
      have hyX : (subvarietySmoothGlobalInclusion (d := d) (p := p) (toSpecC := toSpecC)
          η hη).toFun (c.symm w) ∈ eX.source := mem_chart_source _ _
      rw [realCInfPullbackForm_inChart_of_mem _ _ hc heX hw hyX, realCInfCastDeg_inChart,
        realCInfCastDeg_inChart, realCInfPullbackForm_inChart_of_mem _ _ hc heX hw hyX]
      ext v; rfl
    · rw [(realCInfPullbackForm _ (2 * m) _).zero_outside c hc w hw, realCInfCastDeg_inChart,
        (realCInfPullbackForm _ (2 * m - 1 + 1) _).zero_outside c hc w hw, map_zero]
  have hstokes_rel : ∀ M : ℕ,
      compactManifoldIntegral m Zreg
        ⟨realCInfSmulFun (h M) (hh_cd M) dξ_pull, by
          refine ⟨K M, hK_comp M, fun y hy c hc hyc ↦ ?_⟩
          rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc,
            hh_supp M y hy, Complex.ofReal_zero, zero_smul]⟩ =
      -compactManifoldIntegral m Zreg (dh_wedge_ξ M) := fun M ↦ by
    let hξ_comp : CompactCInfForm (Fin m → ℂ) Zreg (2 * m - 1) :=
      ⟨realCInfSmulFun (h M) (hh_cd M) ιξ, ⟨K M, hK_comp M, fun y hy c hc hyc ↦ by
        rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc,
          hh_supp M y hy, Complex.ofReal_zero, zero_smul]⟩⟩
    have hst := compactManifoldIntegral_extDeriv_eq_zero hm hξ_comp
    let rhs_comp : CompactCInfForm (Fin m → ℂ) Zreg (2 * m) :=
      ⟨realCInfSmulFun (h M) (hh_cd M) dξ_pull, by
        refine ⟨K M, hK_comp M, fun y hy c hc hyc ↦ ?_⟩
        rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc,
          hh_supp M y hy, Complex.ofReal_zero, zero_smul]⟩
    have hform_eq :
        ∀ (hcast : 2 * m - 1 + 1 = 2 * m)
          (hmem : cinfFormEquivReal m Zreg (2 * m)
            (CInfDifferentialForm.castDeg hcast
              ((cinfFormEquivReal m Zreg (2 * m - 1 + 1)).symm
                (compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) hξ_comp).val)) ∈
            CompactCInfForm (Fin m → ℂ) Zreg (2 * m)),
          (⟨cinfFormEquivReal m Zreg (2 * m)
            (CInfDifferentialForm.castDeg hcast
              ((cinfFormEquivReal m Zreg (2 * m - 1 + 1)).symm
                (compactCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) hξ_comp).val)), hmem⟩ :
            CompactCInfForm (Fin m → ℂ) Zreg (2 * m)) = dh_wedge_ξ M + rhs_comp :=
      fun hcast _ ↦ by
        apply Subtype.ext; apply RealCInfForm.ext; intro c hc w
        change altDomCast hcast
          ((realCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1)
            (realCInfSmulFun (h M) (hh_cd M) ιξ)).inChart c hc w) =
          (dh_wedge_ξ M).val.inChart c hc w + rhs_comp.val.inChart c hc w
        rw [realCInfExtDeriv_smulFun (h M) (hh_cd M) ιξ]
        change altDomCast hcast
          ((realCInfCastDeg (Nat.one_add (2 * m - 1)) _).inChart c hc w +
            (realCInfSmulFun (h M) (hh_cd M)
              (realCInfExtDeriv (Fin m → ℂ) Zreg (2 * m - 1) ιξ)).inChart c hc w) = _
        rw [map_add, realCInfCastDeg_inChart]
        refine congrArg₂ (· + ·) ?_ ?_
        · dsimp only [dh_wedge_ξ]
          rw [realCInfCastDeg_inChart]
          ext x
          simp only [altDomCast_apply]
          congr 1
        · dsimp only [rhs_comp]; rw [hdξ_pull_eq]
          by_cases hw : w ∈ c.target
          · rw [realCInfSmulFun_inChart_of_mem _ _ c hc hw,
              realCInfSmulFun_inChart_of_mem _ _ c hc hw, realCInfCastDeg_inChart]
            ext x; simp [altDomCast_apply]
          · rw [(realCInfSmulFun (h M) (hh_cd M) _).zero_outside c hc w hw,
              (realCInfSmulFun (h M) (hh_cd M) _).zero_outside c hc w hw, map_zero]
    rw [hform_eq, map_add] at hst
    exact eq_neg_of_add_eq_zero_right hst
  have hlim_zero : Tendsto (fun M ↦ compactManifoldIntegral m Zreg
      ⟨realCInfSmulFun (h M) (hh_cd M) dξ_pull, by
        refine ⟨K M, hK_comp M, fun y hy c hc hyc ↦ ?_⟩
        rw [realCInfSmulFun_inChart_of_mem _ _ c hc (c.map_source hyc), c.left_inv hyc,
          hh_supp M y hy, Complex.ofReal_zero, zero_smul]⟩) atTop (𝓝 0) := by
    have hneg := hwedge_lim.neg
    rw [neg_zero] at hneg
    exact hneg.congr fun M ↦ (hstokes_rel M).symm
  have hlim_int := subvarietySmoothIntegral_tendsto_of_cutoff η hη dξ_pull
    (subvarietySmoothLocus_pullback_integrable η hη _) h hh_cd hh_bd hh_lim
    (fun M ↦ ⟨K M, hK_comp M, hh_supp M⟩)
  exact tendsto_nhds_unique hlim_int hlim_zero

end ConvexLogCutoffAndDirichletDecay

end HodgeConjecture.Cohomology
