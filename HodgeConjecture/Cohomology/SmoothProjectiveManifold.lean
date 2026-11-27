/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.DeRhamSingularComparison
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Phase 20, Module 1: Canonical Complex Manifold Atlas & Kähler Metric on Smooth Projective Schemes

This module proves that for **EVERY** smooth projective scheme `X ⟶ Spec ℂ` of relative
dimension `d` (`[SmoothOfRelativeDimension d toSpecC]`, `[IsProjectiveOverSpecC toSpecC]`), its
canonical complex analytic space `ComplexPoints toSpecC` (endowed with
`canonicalAnalyticTopology toSpecC`) is canonically a **`d`-dimensional holomorphic complex
manifold** (`IsManifold 𝓘(ℂ, Fin d → ℂ) ω`), every `Spec ℂ`-morphism between smooth projective
schemes is holomorphic, every projective closed immersion `e : X ↪ ℙ^N_ℂ` is a
**`HolomorphicImmersion`**, and therefore EVERY `X : SmoothProjectiveHodgePackage.{u}`
automatically carries:

1. **Holomorphic Local Implicit Graph from `SubmersivePresentation`**
   (`exists_holomorphic_local_graph`):
   - Evaluates the polynomial relations of a finite
     `Algebra.SubmersivePresentation (ULift ℂ) S ι σ` as a `C^ω` map
     `(Fin d → ℂ) × (σ → ℂ) → (σ → ℂ)`, computes its exact Jacobian in terms of
     `MvPolynomial.pderiv`, uses `P.jacobian_isUnit` to establish
     `ContinuousLinearMap.IsInvertible`, and invokes Mathlib's `ContDiffAt.implicitFunction` and
     `ContDiffAt.contDiffAt_implicitFunction`.
2. **Projective Affine Shrinking & `Q`/`R` Polynomial–Rational Duality**
   (`SmoothProjectiveAffineDatum`):
   - Shrinks the intersection of a standard-smooth affine open `V` and a projective chart pullback
     `W = e⁻¹(D₊(X_i))` to a common principal affine open `U₀ = X.basicOpen f = X.basicOpen h`
     (`exists_basicOpen_le_affine_inter`), transferring `IsStandardSmoothOfRelativeDimension d`
     and constructing explicit `C^ω` polynomial (`Q`) and rational (`R`) mutual inverses
     identifying `U₀(ℂ)` homeomorphically with the affine zero locus
     `{z : ι → ℂ | evalRel z = 0}`.
3. **Canonical `IsManifold (𝓘(ℂ, Fin d → ℂ)) ω` Atlas, Holomorphic Functoriality, & Immersions**:
   - Builds `smoothProjectiveLocalChart`, proves `ContDiffOn ℂ ω` overlap compatibility, defines
     `smoothProjectiveChartedSpace` / `smoothProjectiveIsManifold` (and `low`-priority instances
     verified to have **ZERO diamond** with `instChartedSpaceProjSpaceComplexPoints N`), proves
     every `Spec ℂ`-morphism is holomorphic (`complexPoints_holomorphicMap_of_hom`), proves
     biholomorphism on `ℙ^N_ℂ` (`smoothProjectiveManifold_biholomorphic_projSpace`), and
     constructs `ProjectiveEmbedding.holomorphicImmersion`.
4. **Canonical Kähler Metric, `BigradedKahlerHarmonicPackage`, & Nonzero `deRhamTraceTop` on EVERY
   `SmoothProjectiveHodgePackage`**:
   - Derives `X.chartedSpace`, `X.isManifold`, `X.holomorphicEmbedding`, `X.kahlerMetric`,
     `X.bigradedHarmonicPackage`, `X.kahlerVolume_integral_pos`, `X.deRhamTraceTop_ne_zero`,
     `X.nontrivial_deRhamCohomology_even`, and `X.isInternal_harmonicBidegree` with ZERO free
     fields and ZERO extra hypotheses!
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open scoped Manifold ContDiff BigOperators Matrix LinearAlgebra.Projectivization

universe u

namespace HodgeConjecture.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

-- === BÖLÜM 1: SubmersivePresentation ve Holomorfik Örtük Fonksiyon Grafiği ===

/-- Complex evaluation homomorphism `MvPolynomial ι (ULift ℂ) →+* ℂ` at `z : ι → ℂ`. -/
def evalMvPolyC {ι : Type*} (z : ι → ℂ) : MvPolynomial ι (ULift.{u} ℂ) →+* ℂ :=
  MvPolynomial.eval₂Hom ULift.ringEquiv.toRingHom z

@[simp]
lemma evalMvPolyC_C {ι : Type*} (z : ι → ℂ) (c : ULift.{u} ℂ) :
    evalMvPolyC.{u} z (MvPolynomial.C c) = c.down :=
  MvPolynomial.eval₂Hom_C _ _ c

@[simp]
lemma evalMvPolyC_X {ι : Type*} (z : ι → ℂ) (i : ι) :
    evalMvPolyC.{u} z (MvPolynomial.X i) = z i :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- Every multivariate polynomial over `ULift ℂ` in finitely many variables evaluates to a `C^ω`
complex-analytic function `(ι → ℂ) → ℂ`. -/
theorem contDiff_evalMvPolyC {ι : Type*} [Fintype ι] (p : MvPolynomial ι (ULift.{u} ℂ)) :
    ContDiff ℂ ω (fun z : ι → ℂ ↦ evalMvPolyC.{u} z p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hEq : (fun z : ι → ℂ ↦ evalMvPolyC.{u} z (MvPolynomial.C a)) =
        fun _ ↦ a.down := by
      funext z; exact evalMvPolyC_C z a
    rw [hEq]
    exact contDiff_const
  | add p q hp hq =>
    have hEq : (fun z : ι → ℂ ↦ evalMvPolyC.{u} z (p + q)) =
        fun z ↦ evalMvPolyC.{u} z p + evalMvPolyC.{u} z q := by
      funext z; exact map_add _ p q
    rw [hEq]
    exact hp.add hq
  | mul_X p i hp =>
    have hEq : (fun z : ι → ℂ ↦ evalMvPolyC.{u} z (p * MvPolynomial.X i)) =
        fun z ↦ evalMvPolyC.{u} z p * z i := by
      funext z; rw [map_mul, evalMvPolyC_X]
    rw [hEq]
    exact hp.mul (contDiff_apply ℂ (fun _ : ι ↦ ℂ) i)

/-- Exact complex Fréchet derivative of a multivariate polynomial in terms of formal partial
derivatives `MvPolynomial.pderiv`. -/
theorem hasFDerivAt_evalMvPolyC {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι (ULift.{u} ℂ)) (z : ι → ℂ) :
    HasFDerivAt (fun w : ι → ℂ ↦ evalMvPolyC.{u} w p)
      (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) z := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hEq : (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (MvPolynomial.C a)) =
        fun _ ↦ a.down := by
      funext w; exact evalMvPolyC_C w a
    have hsum : (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i (MvPolynomial.C a)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPolynomial.pderiv_C, map_zero, zero_smul]
    rw [hEq, hsum]
    exact hasFDerivAt_const a.down z
  | add p q hp hq =>
    have hEq : (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (p + q)) =
        fun w ↦ evalMvPolyC.{u} w p + evalMvPolyC.{u} w q := by
      funext w; exact map_add _ p q
    have hsum :
        (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i (p + q)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) =
        (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) +
        (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i q) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_add, add_smul]
    rw [hEq, hsum]
    exact hp.add hq
  | mul_X p j hp =>
    have hEq : (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (p * MvPolynomial.X j)) =
        fun w ↦ evalMvPolyC.{u} w p * w j := by
      funext w; rw [map_mul, evalMvPolyC_X]
    have hX : HasFDerivAt (fun w : ι → ℂ ↦ w j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j).hasFDerivAt
    have hmul := hp.mul hX
    have hsum :
        (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) =
        evalMvPolyC.{u} z p • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j +
          z j • (∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) := by
      rw [Finset.smul_sum]
      have hterm : ∀ i : ι,
          evalMvPolyC.{u} z (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i =
          (if j = i then evalMvPolyC.{u} z p •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i else 0) +
            z j • (evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) := by
        intro i
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, evalMvPolyC_X,
          MvPolynomial.pderiv_X, Pi.single_apply, smul_smul, mul_comm (z j), add_smul, add_comm]
        congr 1
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      calc
        ∑ i : ι, evalMvPolyC.{u} z (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i
          = ∑ i : ι,
              ((if j = i then evalMvPolyC.{u} z p •
                  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i else 0) +
                z j • (evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
                  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i)) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i : ι, if j = i then evalMvPolyC.{u} z p •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i else 0) +
              ∑ i : ι, z j • (evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) :=
            Finset.sum_add_distrib
        _ = evalMvPolyC.{u} z p •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j +
              ∑ i : ι, z j • (evalMvPolyC.{u} z (MvPolynomial.pderiv i p) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) := by
            congr 1
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij.symm]
            · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    rw [hEq, hsum]
    exact hmul

/-- Directional derivative of `evalMvPolyC · p` along a standard coordinate vector `Pi.single k 1`
equals the evaluation of the formal partial derivative `MvPolynomial.pderiv k p`. -/
lemma fderiv_evalMvPolyC_single {ι : Type*} [Finite ι] [DecidableEq ι]
    (p : MvPolynomial ι (ULift.{u} ℂ)) (z : ι → ℂ) (k : ι) :
    fderiv ℂ (fun w : ι → ℂ ↦ evalMvPolyC.{u} w p) z (Pi.single k (1 : ℂ)) =
      evalMvPolyC.{u} z (MvPolynomial.pderiv k p) := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [(hasFDerivAt_evalMvPolyC p z).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Pi.single_eq_of_ne hik]
  · intro hnot; exact (hnot (Finset.mem_univ k)).elim

/-- Variable-splitting equivalence `Fin d ⊕ σ ≃ ι` associated to a finite
`SubmersivePresentation` of dimension `d`, sending `Sum.inr j` to `P.map j` and `Sum.inl r`
bijectively to the complement of `Set.range P.map`. -/
def splitSubmersiveVars {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) : Fin d ⊕ σ ≃ ι :=
  (Equiv.sumComm (Fin d) σ).trans <|
    ((Equiv.ofInjective P.map P.map_inj).sumCongr
      (Finite.equivFinOfCardEq (by
        rw [Nat.card_coe_set_eq, Set.ncard_compl,
          Set.ncard_range_of_injective P.map_inj, ← hdim,
          Algebra.Presentation.dimension])).symm).trans
      (Equiv.Set.sumCompl (Set.range P.map))

@[simp]
lemma splitSubmersiveVars_inr {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (j : σ) :
    splitSubmersiveVars P hdim (Sum.inr j) = P.map j :=
  rfl

@[simp]
lemma splitSubmersiveVars_symm_map {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (j : σ) :
    (splitSubmersiveVars P hdim).symm (P.map j) = Sum.inr j := by
  rw [← splitSubmersiveVars_inr P hdim j, Equiv.symm_apply_apply]

/-- Continuous `ℂ`-linear coordinate-splitting equivalence
`((Fin d → ℂ) × (σ → ℂ)) ≃L[ℂ] (ι → ℂ)` induced by `splitSubmersiveVars P hdim`. -/
def submersiveSplitCLE {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) : ((Fin d → ℂ) × (σ → ℂ)) ≃L[ℂ] (ι → ℂ) where
  toFun uv i := Sum.elim uv.1 uv.2 ((splitSubmersiveVars P hdim).symm i)
  invFun z :=
    (fun r ↦ z (splitSubmersiveVars P hdim (Sum.inl r)),
     fun j ↦ z (P.map j))
  map_add' uv₁ uv₂ := by
    funext i
    simp only [Pi.add_apply]
    cases h : (splitSubmersiveVars P hdim).symm i with
    | inl r => rfl
    | inr j => rfl
  map_smul' c uv := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases h : (splitSubmersiveVars P hdim).symm i with
    | inl r => rfl
    | inr j => rfl
  left_inv uv := by
    ext r
    · simp
    · simp
  right_inv z := by
    funext i
    dsimp only
    cases h : (splitSubmersiveVars P hdim).symm i with
    | inl r =>
      have hi : i = splitSubmersiveVars P hdim (Sum.inl r) :=
        (Equiv.symm_apply_eq _).mp h
      simp only [Sum.elim_inl, ← hi]
    | inr j =>
      have hi : i = P.map j := (Equiv.symm_apply_eq _).mp h
      simp only [Sum.elim_inr, ← hi]
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    cases h : (splitSubmersiveVars P hdim).symm i with
    | inl r => exact (continuous_apply r).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun r ↦ continuous_apply _).prodMk (continuous_pi fun j ↦ continuous_apply _)

lemma submersiveSplitCLE_inr_single {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (k : σ) :
    submersiveSplitCLE P hdim (0, Pi.single k (1 : ℂ)) = Pi.single (P.map k) (1 : ℂ) := by
  funext i
  change Sum.elim (0 : Fin d → ℂ) (Pi.single k (1 : ℂ))
      ((splitSubmersiveVars P hdim).symm i) =
    (Pi.single (P.map k) (1 : ℂ) : ι → ℂ) i
  by_cases hik : i = P.map k
  · subst hik
    simp
  · rw [Pi.single_eq_of_ne hik]
    cases h : (splitSubmersiveVars P hdim).symm i with
    | inl r => rfl
    | inr j =>
      have hne : j ≠ k := by
        intro hjk
        subst hjk
        exact hik ((Equiv.symm_apply_eq _).mp h)
      simp [Pi.single_eq_of_ne hne]

/-- The polynomial relation evaluation map `(Fin d → ℂ) × (σ → ℂ) → (σ → ℂ)` of a finite
`SubmersivePresentation` over `ULift ℂ`. -/
def evalSubmersiveRel {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (uv : (Fin d → ℂ) × (σ → ℂ)) : σ → ℂ :=
  fun j ↦ evalMvPolyC.{u} (submersiveSplitCLE P hdim uv) (P.relation j)

/-- `evalSubmersiveRel P hdim` is globally complex-analytic (`ContDiff ℂ ω`). -/
theorem contDiff_evalSubmersiveRel {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) :
    ContDiff ℂ ω (evalSubmersiveRel P hdim) := by
  rw [contDiff_pi]
  intro j
  exact (contDiff_evalMvPolyC (P.relation j)).comp (submersiveSplitCLE P hdim).contDiff

/-- Exact partial derivative formula of `evalSubmersiveRel` in the dependent (`σ`) coordinates. -/
theorem fderiv_evalSubmersiveRel_inr_single {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (uv₀ : (Fin d → ℂ) × (σ → ℂ)) (j k : σ) :
    (fderiv ℂ (evalSubmersiveRel P hdim) uv₀ (0, Pi.single k (1 : ℂ))) j =
      evalMvPolyC.{u} (submersiveSplitCLE P hdim uv₀)
        (MvPolynomial.pderiv (P.map k) (P.relation j)) := by
  let L := submersiveSplitCLE P hdim
  have hcomp : ∀ r : σ,
      HasFDerivAt (fun uv : (Fin d → ℂ) × (σ → ℂ) ↦ evalSubmersiveRel P hdim uv r)
        ((fderiv ℂ (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (P.relation r)) (L uv₀)).comp
          L.toContinuousLinearMap) uv₀ := by
    intro r
    have h1 : HasFDerivAt (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (P.relation r))
        (fderiv ℂ (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (P.relation r)) (L uv₀))
        (L uv₀) :=
      ((contDiff_evalMvPolyC (P.relation r)).differentiable (by simp) (L uv₀)).hasFDerivAt
    exact h1.comp uv₀ L.hasFDerivAt
  have hpi : HasFDerivAt (evalSubmersiveRel P hdim)
      (ContinuousLinearMap.pi fun r : σ ↦
        (fderiv ℂ (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (P.relation r)) (L uv₀)).comp
          L.toContinuousLinearMap) uv₀ :=
    hasFDerivAt_pi.mpr hcomp
  rw [hpi.fderiv]
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [submersiveSplitCLE_inr_single P hdim k]
  exact fderiv_evalMvPolyC_single (P.relation j) (L uv₀) (P.map k)

/-- Relating polynomial evaluation at `z₀ i = (φ (P.val i)).down` for a `ℂ`-point
`φ : S →ₐ[ULift ℂ] ULift ℂ` with `φ ∘ aeval P.val`. -/
lemma evalMvPolyC_of_algHom {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Finite σ] (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) (p : MvPolynomial ι (ULift.{u} ℂ)) :
    evalMvPolyC.{u} (fun i ↦ (φ (P.val i)).down) p =
      (φ (MvPolynomial.aeval P.val p)).down := by
  have hhom :
      evalMvPolyC.{u} (fun i ↦ (φ (P.val i)).down) =
        ULift.ringEquiv.toRingHom.comp
          (φ.toRingHom.comp (MvPolynomial.aeval P.val).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [evalMvPolyC_C, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, AlgHom.commutes]
      rfl
    · intro i
      simp only [evalMvPolyC_X, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rfl
  exact RingHom.congr_fun hhom p

/-- **Invertibility of the Dependent-Variable Jacobian (`ContinuousLinearMap.IsInvertible`)**:
At every `ℂ`-point `φ : S →ₐ[ULift ℂ] ULift ℂ`, the partial derivative of `evalSubmersiveRel` in
the `σ` variables is a continuous linear isomorphism on `σ → ℂ` (from `P.jacobian_isUnit`). -/
theorem isInvertible_fderiv_evalSubmersiveRel_inr {S : Type u} [CommRing S]
    [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) :
    let z₀ : ι → ℂ := fun i ↦ (φ (P.val i)).down
    let uv₀ : (Fin d → ℂ) × (σ → ℂ) := (submersiveSplitCLE P hdim).symm z₀
    (fderiv ℂ (evalSubmersiveRel P hdim) uv₀ ∘L
      ContinuousLinearMap.inr ℂ (Fin d → ℂ) (σ → ℂ)).IsInvertible := by
  intro z₀ uv₀
  let L : (σ → ℂ) →L[ℂ] (σ → ℂ) :=
    fderiv ℂ (evalSubmersiveRel P hdim) uv₀ ∘L
      ContinuousLinearMap.inr ℂ (Fin d → ℂ) (σ → ℂ)
  let M : Matrix σ σ ℂ :=
    LinearMap.toMatrix (Pi.basisFun ℂ σ) (Pi.basisFun ℂ σ) L.toLinearMap
  have hLuv : submersiveSplitCLE P hdim uv₀ = z₀ :=
    (submersiveSplitCLE P hdim).apply_symm_apply z₀
  have hM_eq : M = ((evalMvPolyC.{u} z₀).mapMatrix P.jacobiMatrix)ᵀ := by
    ext j k
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, P.jacobiMatrix_apply k j]
    simp only [ContinuousLinearMap.coe_coe, Pi.basisFun_repr, Pi.basisFun_apply]
    change (fderiv ℂ (evalSubmersiveRel P hdim) uv₀ (0, Pi.single k (1 : ℂ))) j = _
    rw [fderiv_evalSubmersiveRel_inr_single P hdim uv₀ j k, hLuv]
  have hdet_eq : M.det = (φ P.jacobian).down := by
    rw [hM_eq, Matrix.det_transpose, ← RingHom.map_det, evalMvPolyC_of_algHom P φ,
      P.jacobian_eq_jacobiMatrix_det, P.algebraMap_eq]
    rfl
  have hdet_unit : IsUnit M.det := by
    rw [hdet_eq]
    exact (P.jacobian_isUnit.map φ.toRingHom).map ULift.ringEquiv.toRingHom
  let eL : (σ → ℂ) ≃ₗ[ℂ] (σ → ℂ) := LinearEquiv.ofIsUnitDet hdet_unit
  let Linv : (σ → ℂ) →L[ℂ] (σ → ℂ) := eL.symm.toLinearMap.toContinuousLinearMap
  have hL_eq : ∀ v : σ → ℂ, eL v = L v := fun _ ↦ rfl
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := Linv) ?_ ?_
  · ext v j
    change L (eL.symm v) j = v j
    rw [← hL_eq, eL.apply_symm_apply]
  · ext v j
    change eL.symm (L v) j = v j
    rw [← hL_eq, eL.symm_apply_apply]

/-- **Holomorphic Local Implicit Graph Theorem (`ContDiffAt.implicitFunction` for
`SubmersivePresentation`)**: near any `ℂ`-point `φ : S →ₐ[ULift ℂ] ULift ℂ`, the complex zero
locus `evalSubmersiveRel (u, v) = 0` is locally the graph `v = ψ(u)` of a unique complex-analytic
(`C^ω`) function `ψ : (Fin d → ℂ) → (σ → ℂ)` on a product of open neighborhoods `U₁ × U₂`! -/
theorem exists_holomorphic_local_graph {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    {d : ℕ} (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ)
    (hdim : P.dimension = d) (φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) :
    let z₀ : ι → ℂ := fun i ↦ (φ (P.val i)).down
    let uv₀ : (Fin d → ℂ) × (σ → ℂ) := (submersiveSplitCLE P hdim).symm z₀
    ∃ (U₁ : Set (Fin d → ℂ)) (U₂ : Set (σ → ℂ))
      (ψ : (Fin d → ℂ) → (σ → ℂ)),
      IsOpen U₁ ∧ uv₀.1 ∈ U₁ ∧ IsOpen U₂ ∧ uv₀.2 ∈ U₂ ∧
      ψ uv₀.1 = uv₀.2 ∧
      ContDiffOn ℂ ω ψ U₁ ∧
      (∀ u ∈ U₁, ψ u ∈ U₂) ∧
      (∀ u ∈ U₁, ∀ v ∈ U₂, evalSubmersiveRel P hdim (u, v) = 0 ↔ v = ψ u) := by
  intro z₀ uv₀
  have hzero : evalSubmersiveRel P hdim uv₀ = 0 := by
    funext j
    dsimp only [evalSubmersiveRel]
    rw [(submersiveSplitCLE P hdim).apply_symm_apply, evalMvPolyC_of_algHom P φ,
      P.aeval_val_relation j, map_zero]
    rfl
  have hcdf : ContDiffAt ℂ ω (evalSubmersiveRel P hdim) uv₀ :=
    (contDiff_evalSubmersiveRel P hdim).contDiffAt
  have hif₂ := isInvertible_fderiv_evalSubmersiveRel_inr P hdim φ
  let ψ : (Fin d → ℂ) → (σ → ℂ) := hcdf.implicitFunction (by simp) hif₂
  have hψ0 : ψ uv₀.1 = uv₀.2 := hcdf.implicitFunction_apply_self (by simp) hif₂
  have hψ_cd : ContDiffAt ℂ ω ψ uv₀.1 := hcdf.contDiffAt_implicitFunction (by simp) hif₂
  have hψ_iff : ∀ᶠ w in 𝓝 uv₀,
      evalSubmersiveRel P hdim w = evalSubmersiveRel P hdim uv₀ ↔ ψ w.1 = w.2 :=
    hcdf.eventually_apply_eq_iff_implicitFunction (by simp) hif₂
  rw [hzero] at hψ_iff
  have hprod : ∃ V₁ ∈ 𝓝 uv₀.1, ∃ V₂ ∈ 𝓝 uv₀.2,
      ∀ u ∈ V₁, ∀ v ∈ V₂, evalSubmersiveRel P hdim (u, v) = 0 ↔ ψ u = v := by
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hψ_iff
    obtain ⟨p, hp, q, hq, hpq⟩ := hψ_iff
    exact ⟨{u | p u}, hp, {v | q v}, hq, fun u hu v hv ↦ hpq hu hv⟩
  obtain ⟨V₁, hV₁_nhds, V₂, hV₂_nhds, hV_iff⟩ := hprod
  obtain ⟨O₁, hO₁_sub, hO₁_open, hu₀_O₁⟩ := mem_nhds_iff.mp hV₁_nhds
  obtain ⟨U₂, hU₂_sub, hU₂_open, hv₀_U₂⟩ := mem_nhds_iff.mp hV₂_nhds
  obtain ⟨W₁, hW₁_sub, hW₁_open, hu₀_W₁⟩ :=
    mem_nhds_iff.mp (hψ_cd.eventually (by simp : (ω : WithTop ℕ∞) ≠ ∞))
  obtain ⟨W₂, hW₂_sub, hW₂_open, hu₀_W₂⟩ := mem_nhds_iff.mp
    (hψ_cd.continuousAt.preimage_mem_nhds (hU₂_open.mem_nhds (hψ0 ▸ hv₀_U₂)))
  refine ⟨O₁ ∩ W₁ ∩ W₂, U₂, ψ,
    (hO₁_open.inter hW₁_open).inter hW₂_open, ⟨⟨hu₀_O₁, hu₀_W₁⟩, hu₀_W₂⟩,
    hU₂_open, hv₀_U₂, hψ0, ?_, ?_, ?_⟩
  · intro u hu
    exact (hW₁_sub hu.1.2).contDiffWithinAt
  · intro u hu
    exact hW₂_sub hu.2
  · intro u hu v hv
    rw [hV_iff u (hO₁_sub hu.1.1) v (hU₂_sub hv), eq_comm]

-- === BÖLÜM 2: Projektif Haritalarda Afin Daraltma ve Q/R Polinom–Rasyonel İkiliği ===

/-- Canonical `ULift ℂ`-algebra structure on the sections `Γ(X, U)` of an open set `U ⊆ X` over
`SpecComplex.{u}`. -/
@[instance_reducible]
def sectionComplexAlg {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u}) (U : X.Opens) :
    Algebra (ULift.{u} ℂ) Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
    toSpecC.appLE ⊤ U (fun _ _ ↦ trivial)).hom.toAlgebra

/-- Ring homomorphism `Γ(X, U) →+* ULift ℂ` evaluating a section at a `ℂ`-point `x ∈ U`. -/
def complexPointEval {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) (U : X.Opens) (hxU : x.toSchemePoint ∈ U) :
    Γ(X, U) →+* ULift.{u} ℂ :=
  (x.val.appLE U ⊤ (fun pt _ ↦ by
    obtain rfl : pt = default := Subsingleton.elim pt default
    exact hxU) ≫ (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).hom).hom

lemma complexPointEval_res {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) {U V : X.Opens} (hUV : U ≤ V)
    (hxU : x.toSchemePoint ∈ U) (s : Γ(X, V)) :
    complexPointEval x U hxU ((X.presheaf.map (homOfLE hUV).op).hom s) =
      complexPointEval x V (hUV hxU) s := by
  have hmap : X.presheaf.map (homOfLE hUV).op ≫
      x.val.appLE U ⊤ (fun pt _ ↦ by
        obtain rfl : pt = default := Subsingleton.elim pt default
        exact hxU) =
      x.val.appLE V ⊤ (fun pt _ ↦ by
        obtain rfl : pt = default := Subsingleton.elim pt default
        exact hUV hxU) :=
    Scheme.Hom.map_appLE x.val _ (homOfLE hUV).op
  exact congrArg (fun m ↦
    (m ≫ (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).hom).hom s) hmap

lemma complexPointEval_algMap {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) (U : X.Opens) (hxU : x.toSchemePoint ∈ U) (c : ULift.{u} ℂ) :
    letI : Algebra (ULift.{u} ℂ) Γ(X, U) := sectionComplexAlg toSpecC U
    complexPointEval x U hxU (algebraMap (ULift.{u} ℂ) Γ(X, U) c) = c := by
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  have hle : ⊤ ≤ x.val ⁻¹ᵁ U := fun pt _ ↦ by
    obtain rfl : pt = default := Subsingleton.elim pt default
    exact hxU
  have hU_top : U ≤ toSpecC ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  have hcomp :
      toSpecC.appLE ⊤ U hU_top ≫ x.val.appLE U ⊤ hle =
        (x.val ≫ toSpecC).appLE ⊤ ⊤ (fun _ _ ↦ trivial) := by
    rw [Scheme.Hom.comp_appLE x.val toSpecC ⊤ ⊤ (fun _ _ ↦ trivial)]
    dsimp only [Scheme.Hom.appLE]
    rw [Category.assoc]
    congr 1
    exact Scheme.Hom.map_appLE x.val hle (homOfLE hU_top).op
  have hcongr : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂)
      (W₁ : B.Opens) (W₂ : A.Opens) (hf₁ : W₂ ≤ f₁ ⁻¹ᵁ W₁),
      f₁.appLE W₁ W₂ hf₁ = f₂.appLE W₁ W₂ (h ▸ hf₁) := by
    rintro _ _ _ _ rfl _ _ _; rfl
  have hid : (x.val ≫ toSpecC).appLE ⊤ ⊤ (fun _ _ ↦ trivial) =
      𝟙 Γ(SpecComplex.{u}, ⊤) := by
    rw [hcongr x.property ⊤ ⊤ (fun _ _ ↦ trivial)]
    dsimp only [Scheme.Hom.appLE]
    have hmap : SpecComplex.{u}.presheaf.map
        (homOfLE (show (⊤ : SpecComplex.{u}.Opens) ≤ (𝟙 SpecComplex.{u}) ⁻¹ᵁ ⊤ from
          fun _ _ ↦ trivial)).op = 𝟙 Γ(SpecComplex.{u}, ⊤) :=
      SpecComplex.{u}.presheaf.map_id (Opposite.op ⊤)
    change 𝟙 Γ(SpecComplex.{u}, ⊤) ≫ _ = _
    rw [hmap, Category.id_comp]
  have htot :
      (eTop.inv ≫ toSpecC.appLE ⊤ U hU_top) ≫ (x.val.appLE U ⊤ hle ≫ eTop.hom) =
        𝟙 (CommRingCat.of (ULift.{u} ℂ)) := by
    rw [Category.assoc, ← Category.assoc (toSpecC.appLE ⊤ U hU_top), hcomp, hid,
      Category.id_comp, eTop.inv_hom_id]
  exact congrArg (fun m ↦ m.hom c) htot

/-- Evaluation `complexPointEval` bundled as a `ULift ℂ`-algebra homomorphism
`Γ(X, U) →ₐ[ULift ℂ] ULift ℂ`. -/
def complexPointEvalAlgHom {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) (U : X.Opens) (hxU : x.toSchemePoint ∈ U) :
    @AlgHom (ULift.{u} ℂ) Γ(X, U) (ULift.{u} ℂ) _ _ _ (sectionComplexAlg toSpecC U) _ :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, U) := sectionComplexAlg toSpecC U
  { complexPointEval x U hxU with
    commutes' := fun c ↦ complexPointEval_algMap x U hxU c }

/-- Exact membership characterization of a principal basic open `X.basicOpen h` on `ℂ`-points:
`x ∈ X.basicOpen h ↔ complexPointEval x W hxW h ≠ 0`. -/
lemma mem_basicOpen_iff_complexPointEval_ne_zero {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} (x : ComplexPoints toSpecC)
    {W : X.Opens} (hxW : x.toSchemePoint ∈ W) (h : Γ(X, W)) :
    x.toSchemePoint ∈ X.basicOpen h ↔ complexPointEval x W hxW h ≠ 0 := by
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  have htop : x.val ⁻¹ᵁ W = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
    obtain rfl : pt = default := Subsingleton.elim pt default
    exact hxW
  have hle : ⊤ ≤ x.val ⁻¹ᵁ W := htop.ge
  have hres_iso : IsIso (SpecComplex.{u}.presheaf.map (homOfLE hle).op) := by
    have hEq : homOfLE hle = eqToHom htop.symm := rfl
    rw [hEq]
    infer_instance
  let isoRes := asIso (SpecComplex.{u}.presheaf.map (homOfLE hle).op)
  let eRing : Γ(SpecComplex.{u}, x.val ⁻¹ᵁ W) ≃+* ULift.{u} ℂ :=
    (isoRes ≪≫ eTop).commRingCatIsoToRingEquiv
  have hev_eq : complexPointEval x W hxW h = eRing ((x.val.app W).hom h) := rfl
  have hpre : x.toSchemePoint ∈ X.basicOpen h ↔
      (default : SpecComplex.{u}) ∈ SpecComplex.{u}.basicOpen ((x.val.app W).hom h) := by
    change (default : SpecComplex.{u}) ∈ x.val ⁻¹ᵁ X.basicOpen h ↔ _
    rw [Scheme.preimage_basicOpen]
  rw [hpre, hev_eq]
  constructor
  · intro hmem hzero
    have happ0 : (x.val.app W).hom h = 0 := eRing.injective (hzero.trans (map_zero eRing).symm)
    rw [happ0, Scheme.basicOpen_zero] at hmem
    exact hmem
  · intro hne
    have hu : IsUnit (eRing ((x.val.app W).hom h)) := isUnit_iff_ne_zero.mpr hne
    have hu' : IsUnit ((x.val.app W).hom h) := by
      have := hu.map eRing.symm.toRingHom
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu']
    exact hxW

/-- Compatibility between `projPointChartRingHom` on `ℙ^K_ℂ` and `complexPointEval` along any
`Spec ℂ`-morphism `hmap : X ⟶ ℙ^K_ℂ`. -/
lemma complexPointEval_pullback_projChart {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecX) (K : ℕ) (k : Fin (K + 1))
    (hmap : X ⟶ ProjSpaceComplex.{u} K)
    (hcomm : hmap ≫ projSpaceToSpecC.{u} K = toSpecX)
    (hxK : x.toSchemePoint ∈ hmap ⁻¹ᵁ projBasicOpen.{u} K k)
    (Q : HomogeneousLocalization.Away (projGrading.{u} K) (MvPolynomial.X k)) :
    projPointChartRingHom (ComplexPoints.map hmap hcomm x) k hxK Q =
      complexPointEval x (hmap ⁻¹ᵁ projBasicOpen.{u} K k) hxK
        (((Proj.basicOpenIsoAway (projGrading.{u} K) (MvPolynomial.X k)
          (mem_projGrading_X K k) Nat.zero_lt_one).hom ≫
          hmap.app (projBasicOpen.{u} K k)).hom Q) := by
  let Uk : (ProjSpaceComplex.{u} K).Opens := Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let y := ComplexPoints.map hmap hcomm x
  let yLift := projPointChartLift y k hxK
  have hfac : yLift ≫ Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
      (mem_projGrading_X K k) Nat.zero_lt_one = x.val ≫ hmap :=
    projPointChartLift_awayι y k hxK
  have hpre_eq : Spec.preimage yLift = (Scheme.ΓSpecIso _).inv ≫ yLift.appTop ≫ eTop.hom := by
    have hnat := Scheme.ΓSpecIso_inv_naturality (Spec.preimage yLift)
    rw [Spec.map_preimage] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, eTop.inv_hom_id, Category.comp_id]
  have htop_le : ⊤ ≤ (x.val ≫ hmap) ⁻¹ᵁ Uk := fun pt _ ↦ by
    obtain rfl : pt = default := Subsingleton.elim pt default
    exact hxK
  have haway_top : ⊤ ≤ (Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
      (mem_projGrading_X K k) Nat.zero_lt_one) ⁻¹ᵁ Uk := fun pt _ ↦ by
    have hr := Proj.opensRange_awayι (projGrading.{u} K) (MvPolynomial.X k)
      (mem_projGrading_X K k) Nat.zero_lt_one
    change (Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
      (mem_projGrading_X K k) Nat.zero_lt_one).base pt ∈
      Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
    rw [← hr]
    exact ⟨pt, rfl⟩
  have hcomp_eq :
      Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫ hmap.app Uk ≫
        x.val.appLE (hmap ⁻¹ᵁ Uk) ⊤ (fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default
          exact hxK) ≫ eTop.hom = Spec.preimage yLift := by
    rw [hpre_eq, ← awayToSection_comp_awayι_appLE K k, Category.assoc]
    congr 1
    have h1 : (Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
        (mem_projGrading_X K k) Nat.zero_lt_one).appLE Uk ⊤ haway_top ≫ yLift.appTop =
        (yLift ≫ Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
          (mem_projGrading_X K k) Nat.zero_lt_one).appLE Uk ⊤ (hfac.symm ▸ htop_le) := by
      rw [Scheme.Hom.comp_appLE yLift _ Uk ⊤ (hfac.symm ▸ htop_le),
        Scheme.Hom.appLE, Category.assoc]
      congr 1
      exact yLift.naturality (homOfLE haway_top).op
    have h2 : (x.val ≫ hmap).appLE Uk ⊤ htop_le =
        hmap.app Uk ≫ x.val.appLE (hmap ⁻¹ᵁ Uk) ⊤ (fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default
          exact hxK) :=
      Scheme.Hom.comp_appLE x.val hmap Uk ⊤ htop_le
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [h1, ← h2]
    have hcongr_appLE : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂)
        (U : B.Opens) (V : A.Opens) (hf₁ : V ≤ f₁ ⁻¹ᵁ U),
        f₁.appLE U V hf₁ = f₂.appLE U V (h ▸ hf₁) := by
      rintro _ _ _ _ rfl _ _ _; rfl
    exact (hcongr_appLE hfac Uk ⊤ _).symm
  change (Spec.preimage yLift).hom Q = _
  rw [← hcomp_eq]
  rfl

/-- Construct a `ℂ`-point `y : ComplexPoints toSpecC` lying in an affine open `U` from any
`ULift ℂ`-algebra homomorphism `φ : Γ(X, U) →ₐ[ULift ℂ] ULift ℂ`. -/
def complexPointOfAlgHom {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    {U : X.Opens} (hU : IsAffineOpen U)
    (φ : @AlgHom (ULift.{u} ℂ) Γ(X, U) (ULift.{u} ℂ) _ _ _ (sectionComplexAlg toSpecC U) _) :
    ComplexPoints toSpecC :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, U) := sectionComplexAlg toSpecC U
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec, by
    have hU_top : U ≤ toSpecC ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec toSpecC
      (isAffineOpen_top SpecComplex.{u}) hU hU_top, IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    have hcomp :
        ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
          toSpecC.appLE ⊤ U hU_top) ≫ CommRingCat.ofHom φ.toRingHom =
        𝟙 (CommRingCat.of (ULift.{u} ℂ)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact φ.commutes c
    rw [hcomp, Spec.map_id]⟩

lemma complexPointOfAlgHom_mem {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    {U : X.Opens} (hU : IsAffineOpen U)
    (φ : @AlgHom (ULift.{u} ℂ) Γ(X, U) (ULift.{u} ℂ) _ _ _ (sectionComplexAlg toSpecC U) _) :
    (complexPointOfAlgHom hU φ).toSchemePoint ∈ U := by
  let : Algebra (ULift.{u} ℂ) Γ(X, U) := sectionComplexAlg toSpecC U
  have hmem : (complexPointOfAlgHom hU φ).toSchemePoint ∈ Set.range hU.fromSpec :=
    ⟨(Spec.map (CommRingCat.ofHom φ.toRingHom)).base default, rfl⟩
  rwa [hU.range_fromSpec] at hmem

lemma complexPointEval_complexPointOfAlgHom {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    {U : X.Opens} (hU : IsAffineOpen U)
    (φ : @AlgHom (ULift.{u} ℂ) Γ(X, U) (ULift.{u} ℂ) _ _ _ (sectionComplexAlg toSpecC U) _)
    (s : Γ(X, U)) :
    complexPointEval (complexPointOfAlgHom hU φ) U (complexPointOfAlgHom_mem hU φ) s = φ s := by
  let : Algebra (ULift.{u} ℂ) Γ(X, U) := sectionComplexAlg toSpecC U
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let fφ : SpecComplex.{u} ⟶ Spec Γ(X, U) := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hle : ⊤ ≤ (fφ ≫ hU.fromSpec) ⁻¹ᵁ U := fun pt _ ↦ by
    obtain rfl : pt = default := Subsingleton.elim pt default
    exact complexPointOfAlgHom_mem hU φ
  have hfrom : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc]
    have hmap : (Spec Γ(X, U)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
        (Spec Γ(X, U)).presheaf.map (homOfLE hU.fromSpec_preimage_self.ge).op =
        𝟙 Γ(Spec Γ(X, U), ⊤) := by
      rw [← Functor.map_comp]
      exact (Spec Γ(X, U)).presheaf.map_id (Opposite.op ⊤)
    rw [hmap, Category.comp_id]
  have happ : (fφ ≫ hU.fromSpec).appLE U ⊤ hle ≫ eTop.hom =
      CommRingCat.ofHom φ.toRingHom := by
    rw [Scheme.Hom.comp_appLE fφ hU.fromSpec U ⊤ hle]
    have hle' : ⊤ ≤ fφ ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) := hle
    have hmap2 : hU.fromSpec.app U ≫ fφ.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ hle' =
        hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge ≫ fφ.appTop := by
      rw [show hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
          hU.fromSpec.app U ≫
            (Spec Γ(X, U)).presheaf.map (homOfLE hU.fromSpec_preimage_self.ge).op from rfl,
        Category.assoc]
      congr 1
    rw [hmap2, hfrom, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc, eTop.inv_hom_id,
      Category.comp_id]
  exact congrArg (fun m ↦ m.hom s) happ

/-- Index equivalence `Fin N ≃ { j : Fin (N + 1) // j ≠ i }` via `Fin.succAbove i`. -/
def finSuccAboveEquiv {N : ℕ} (i : Fin (N + 1)) : Fin N ≃ { j : Fin (N + 1) // j ≠ i } :=
  Equiv.ofBijective (fun k : Fin N ↦ ⟨i.succAbove k, Fin.succAbove_ne i k⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨j, hj⟩ ↦ by
       obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
       exact ⟨k, Subtype.ext hk⟩⟩

/-- Ring isomorphism `MvPolynomial (Fin N) (ULift ℂ) ≃+* (ℂ[X₀,...,X_N]_{X_i})₀` matching the
`i`-th affine chart of `ℙ^N_ℂ` with the polynomial ring in `N` variables. -/
def polyNToAwayEquiv (N : ℕ) (i : Fin (N + 1)) :
    MvPolynomial (Fin N) (ULift.{u} ℂ) ≃+*
      HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) :=
  (MvPolynomial.renameEquiv (ULift.{u} ℂ) (finSuccAboveEquiv i)).toRingEquiv.trans
    (mvPolyEquivAway.{u} N i)

lemma polyNToAwayEquiv_C (N : ℕ) (i : Fin (N + 1)) (c : ULift.{u} ℂ) :
    polyNToAwayEquiv.{u} N i (MvPolynomial.C c) = complexToAwayHom.{u} N i c := by
  dsimp [polyNToAwayEquiv]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, mvPolyEquivAway_C]

lemma polyNToAwayEquiv_X (N : ℕ) (i : Fin (N + 1)) (k : Fin N) :
    polyNToAwayEquiv.{u} N i (MvPolynomial.X k) = coordRatio.{u} N i (i.succAbove k) := by
  dsimp [polyNToAwayEquiv]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change mvPolyToAwayHom.{u} N i (MvPolynomial.X ⟨i.succAbove k, Fin.succAbove_ne i k⟩) = _
  simp [mvPolyToAwayHom]

/-- **Section 2 Package (`SmoothProjectiveAffineDatum`)**:
Around a point `x : ComplexPoints toSpecC` of a smooth projective scheme `X ⟶ Spec ℂ` with
projective embedding `e : X ↪ ℙ^N_ℂ`, packages:
- a standard projective chart index `chartIdx : Fin (N + 1)` and principal affine open
  `U₀ ≤ e⁻¹(D₊(X_{chartIdx}))` containing `x.toSchemePoint`,
- a finite `SubmersivePresentation (ULift ℂ) Γ(X, U₀) ι σ` of dimension `d`,
- the polynomial denominator `H`, polynomial map `Q : (ι → ℂ) → (Fin N → ℂ)`, and rational
  map `R : (Fin N → ℂ) → (ι → ℂ)` giving exact mutual inversion and a homeomorphism between
  `U₀(ℂ)` and the affine zero locus `{z : ι → ℂ | ∀ j, evalMvPolyC z (pres.relation j) = 0}`!
-/
structure SmoothProjectiveAffineDatum {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC) where
  /-- Ambient projective chart index `i : Fin (N + 1)` with `e(x) ∈ D₊(X_i)`. -/
  chartIdx : Fin (e.ambientDim + 1)
  /-- Principal affine open `U₀ ⊆ X` containing `x.toSchemePoint`. -/
  U₀ : X.Opens
  /-- Affineness of `U₀`. -/
  hU₀_aff : IsAffineOpen U₀
  /-- `U₀` sits inside the projective chart pullback `e⁻¹(D₊(X_i))`. -/
  hU₀_le_W : U₀ ≤ e.hom ⁻¹ᵁ projBasicOpen.{u} e.ambientDim chartIdx
  /-- Membership of `x.toSchemePoint` in `U₀`. -/
  hxU₀ : x.toSchemePoint ∈ U₀
  /-- Generator index type of the submersive presentation of `Γ(X, U₀)`. -/
  ι : Type
  /-- Relation index type of the submersive presentation of `Γ(X, U₀)`. -/
  σ : Type
  [fintype_ι : Fintype ι]
  [fintype_σ : Fintype σ]
  [decEq_ι : DecidableEq ι]
  [decEq_σ : DecidableEq σ]
  /-- Finite submersive presentation of `Γ(X, U₀)` over `ULift ℂ`. -/
  pres : @Algebra.SubmersivePresentation (ULift.{u} ℂ) Γ(X, U₀) ι σ _ _
    (sectionComplexAlg toSpecC U₀) _
  /-- Dimension `|ι| - |σ| = d`. -/
  hdim :
    letI : Algebra (ULift.{u} ℂ) Γ(X, U₀) := sectionComplexAlg toSpecC U₀
    pres.dimension = d
  /-- Nonvanishing polynomial `H` cutting out `U₀(ℂ)` inside `D₊(X_i)(ℂ)`. -/
  H : MvPolynomial (Fin e.ambientDim) (ULift.{u} ℂ)
  /-- Polynomial lifts `Qpoly k` expressing ambient chart coordinates in terms of `pres.val`. -/
  Qpoly : Fin e.ambientDim → MvPolynomial ι (ULift.{u} ℂ)
  /-- Rational numerators `Rnum a` expressing `pres.val a` in ambient chart coordinates. -/
  Rnum : ι → MvPolynomial (Fin e.ambientDim) (ULift.{u} ℂ)
  /-- Rational denominator exponents `Rexp a` for `pres.val a`. -/
  Rexp : ι → ℕ
  /-- Exact characterization of `U₀(ℂ)` by `e(y) ∈ D₊(X_i)(ℂ)` and `H(chart_i(e(y))) ≠ 0`.
  -/
  mem_U₀_iff : ∀ y : ComplexPoints toSpecC,
    y.toSchemePoint ∈ U₀ ↔
      ComplexPoints.map e.hom e.comm y ∈ (projSpaceOpenChart.{u} e.ambientDim chartIdx).source ∧
      evalMvPolyC.{u}
        (projSpaceOpenChart.{u} e.ambientDim chartIdx (ComplexPoints.map e.hom e.comm y)) H ≠ 0
  /-- Ambient chart coordinates of `y ∈ U₀(ℂ)` equal `Q` of `y`'s presentation coordinates. -/
  chart_eq_Q :
    letI : Algebra (ULift.{u} ℂ) Γ(X, U₀) := sectionComplexAlg toSpecC U₀
    ∀ (y : ComplexPoints toSpecC) (hy : y.toSchemePoint ∈ U₀) (k : Fin e.ambientDim),
      projSpaceOpenChart.{u} e.ambientDim chartIdx (ComplexPoints.map e.hom e.comm y) k =
        evalMvPolyC.{u} (fun a ↦ (complexPointEval y U₀ hy (pres.val a)).down) (Qpoly k)
  /-- Presentation coordinates of `y ∈ U₀(ℂ)` equal `R` of `y`'s ambient chart coordinates. -/
  coord_eq_R :
    letI : Algebra (ULift.{u} ℂ) Γ(X, U₀) := sectionComplexAlg toSpecC U₀
    ∀ (y : ComplexPoints toSpecC) (hy : y.toSchemePoint ∈ U₀) (a : ι),
      (complexPointEval y U₀ hy (pres.val a)).down =
        evalMvPolyC.{u}
          (projSpaceOpenChart.{u} e.ambientDim chartIdx (ComplexPoints.map e.hom e.comm y))
          (Rnum a) /
          (evalMvPolyC.{u}
            (projSpaceOpenChart.{u} e.ambientDim chartIdx (ComplexPoints.map e.hom e.comm y)) H) ^
            (Rexp a)

attribute [instance] SmoothProjectiveAffineDatum.fintype_ι
attribute [instance] SmoothProjectiveAffineDatum.fintype_σ
attribute [instance] SmoothProjectiveAffineDatum.decEq_ι
attribute [instance] SmoothProjectiveAffineDatum.decEq_σ

namespace SmoothProjectiveAffineDatum

variable {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension d toSpecC] {e : ProjectiveEmbedding toSpecC}
  {x : ComplexPoints toSpecC}

/-- The `a`-th generator `D.pres.val a ∈ Γ(X, D.U₀)` (explicitly using `sectionComplexAlg`). -/
def gen (D : SmoothProjectiveAffineDatum d e x) (a : D.ι) : Γ(X, D.U₀) :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  D.pres.val a

/-- The `j`-th relation polynomial `D.pres.relation j : MvPolynomial D.ι (ULift ℂ)`. -/
def rel (D : SmoothProjectiveAffineDatum d e x) (j : D.σ) : MvPolynomial D.ι (ULift.{u} ℂ) :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  D.pres.relation j

/-- Coordinate-splitting equivalence `((Fin d → ℂ) × (D.σ → ℂ)) ≃L[ℂ] (D.ι → ℂ)`. -/
def splitCLE (D : SmoothProjectiveAffineDatum d e x) :
    ((Fin d → ℂ) × (D.σ → ℂ)) ≃L[ℂ] (D.ι → ℂ) :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  submersiveSplitCLE D.pres D.hdim

/-- Relation evaluation map `((Fin d → ℂ) × (D.σ → ℂ)) → (D.σ → ℂ)` of `D`. -/
def evalRel (D : SmoothProjectiveAffineDatum d e x) :
    (Fin d → ℂ) × (D.σ → ℂ) → (D.σ → ℂ) :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  evalSubmersiveRel D.pres D.hdim

/-- The polynomial map `Q : (D.ι → ℂ) → (Fin e.ambientDim → ℂ)` of a datum `D`. -/
def Q (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ) : Fin e.ambientDim → ℂ :=
  fun k ↦ evalMvPolyC.{u} z (D.Qpoly k)

/-- The rational map `R : (Fin e.ambientDim → ℂ) → (D.ι → ℂ)` of a datum `D`. -/
def R (D : SmoothProjectiveAffineDatum d e x) (w : Fin e.ambientDim → ℂ) : D.ι → ℂ :=
  fun a ↦ evalMvPolyC.{u} w (D.Rnum a) / (evalMvPolyC.{u} w D.H) ^ (D.Rexp a)

/-- Presentation coordinates `coord : U₀(ℂ) → (D.ι → ℂ)` of a `ℂ`-point in `D.U₀`. -/
def coord (D : SmoothProjectiveAffineDatum d e x) (y : ComplexPoints toSpecC)
    (hy : y.toSchemePoint ∈ D.U₀) : D.ι → ℂ :=
  fun a ↦ (complexPointEval y D.U₀ hy (D.gen a)).down

lemma contDiff_Q (D : SmoothProjectiveAffineDatum d e x) : ContDiff ℂ ω D.Q := by
  rw [contDiff_pi]
  intro k
  exact contDiff_evalMvPolyC (D.Qpoly k)

lemma contDiffOn_R (D : SmoothProjectiveAffineDatum d e x) :
    ContDiffOn ℂ ω D.R { w : Fin e.ambientDim → ℂ | evalMvPolyC.{u} w D.H ≠ 0 } := by
  rw [contDiffOn_pi]
  intro a
  exact (contDiff_evalMvPolyC (D.Rnum a)).contDiffOn.div
    ((contDiff_evalMvPolyC D.H).pow (D.Rexp a)).contDiffOn
    (fun w hw ↦ pow_ne_zero (D.Rexp a) hw)

lemma isOpen_evalH_ne_zero (D : SmoothProjectiveAffineDatum d e x) :
    IsOpen { w : Fin e.ambientDim → ℂ | evalMvPolyC.{u} w D.H ≠ 0 } :=
  isOpen_ne.preimage (contDiff_evalMvPolyC D.H).continuous

lemma coord_rel (D : SmoothProjectiveAffineDatum d e x) (y : ComplexPoints toSpecC)
    (hy : y.toSchemePoint ∈ D.U₀) (j : D.σ) :
    evalMvPolyC.{u} (D.coord y hy) (D.rel j) = 0 := by
  let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  have hEq : D.coord y hy =
      fun a ↦ (complexPointEvalAlgHom y D.U₀ hy (D.pres.val a)).down := rfl
  rw [hEq, show D.rel j = D.pres.relation j from rfl,
    evalMvPolyC_of_algHom D.pres (complexPointEvalAlgHom y D.U₀ hy), D.pres.aeval_val_relation j,
    map_zero]
  rfl

lemma chart_eq_Q_coord (D : SmoothProjectiveAffineDatum d e x) (y : ComplexPoints toSpecC)
    (hy : y.toSchemePoint ∈ D.U₀) :
    projSpaceOpenChart.{u} e.ambientDim D.chartIdx (ComplexPoints.map e.hom e.comm y) =
      D.Q (D.coord y hy) := by
  funext k
  exact D.chart_eq_Q y hy k

lemma coord_eq_R_chart (D : SmoothProjectiveAffineDatum d e x) (y : ComplexPoints toSpecC)
    (hy : y.toSchemePoint ∈ D.U₀) :
    D.coord y hy =
      D.R (projSpaceOpenChart.{u} e.ambientDim D.chartIdx (ComplexPoints.map e.hom e.comm y)) := by
  funext a
  exact D.coord_eq_R y hy a

/-- Inverse reconstruction: every complex solution `z : D.ι → ℂ` of `D.rel` yields a canonical
`ℂ`-point `D.fromZero z hz ∈ D.U₀(ℂ)`! -/
def fromZero (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) : ComplexPoints toSpecC :=
  letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  let ev : MvPolynomial D.ι (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    MvPolynomial.aeval (fun a ↦ ULift.up (z a))
  have hker : ∀ p ∈ D.pres.ker, ev p = 0 := by
    have hle : D.pres.ker ≤ RingHom.ker ev.toRingHom := by
      rw [← D.pres.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      apply ULift.ext
      have hrel : (ev (D.pres.relation j)).down = evalMvPolyC.{u} z (D.rel j) := by
        have hhom : ULift.ringEquiv.toRingHom.comp ev.toRingHom = evalMvPolyC.{u} z := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_C, evalMvPolyC_C, ev]
            rfl
          · intro a
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_X, evalMvPolyC_X, ev]
            rfl
        exact RingHom.congr_fun hhom (D.pres.relation j)
      change (ev (D.pres.relation j)).down = 0
      rw [hrel, hz j]
    exact fun p hp ↦ hle hp
  let φQ : D.pres.Quotient →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    Ideal.Quotient.liftₐ D.pres.ker ev hker
  let φ : Γ(X, D.U₀) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    φQ.comp (D.pres.quotientEquiv.restrictScalars (ULift.{u} ℂ)).symm.toAlgHom
  complexPointOfAlgHom D.hU₀_aff φ

lemma fromZero_mem_U₀ (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) :
    (D.fromZero z hz).toSchemePoint ∈ D.U₀ :=
  complexPointOfAlgHom_mem D.hU₀_aff _

lemma coord_fromZero (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) :
    D.coord (D.fromZero z hz) (D.fromZero_mem_U₀ z hz) = z := by
  let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  funext a
  dsimp only [coord, gen, fromZero]
  rw [complexPointEval_complexPointOfAlgHom]
  have hsymm : (D.pres.quotientEquiv.restrictScalars (ULift.{u} ℂ)).symm (D.pres.val a) =
      Ideal.Quotient.mk D.pres.ker (MvPolynomial.X a) := by
    apply D.pres.quotientEquiv.injective
    have h1 : D.pres.quotientEquiv
        ((D.pres.quotientEquiv.restrictScalars (ULift.{u} ℂ)).symm (D.pres.val a)) =
        D.pres.val a :=
      D.pres.quotientEquiv.apply_symm_apply (D.pres.val a)
    rw [h1, Algebra.Presentation.quotientEquiv_mk, D.pres.algebraMap_apply, MvPolynomial.aeval_X]
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm, Ideal.Quotient.liftₐ_apply]
  change (MvPolynomial.aeval (fun i ↦ ULift.up (z i)) (MvPolynomial.X a)).down = z a
  simp

lemma chart_fromZero (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) :
    projSpaceOpenChart.{u} e.ambientDim D.chartIdx
        (ComplexPoints.map e.hom e.comm (D.fromZero z hz)) = D.Q z := by
  rw [D.chart_eq_Q_coord (D.fromZero z hz) (D.fromZero_mem_U₀ z hz), D.coord_fromZero z hz]

lemma map_fromZero (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) :
    ComplexPoints.map e.hom e.comm (D.fromZero z hz) =
      (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).symm (D.Q z) := by
  have hmem : ComplexPoints.map e.hom e.comm (D.fromZero z hz) ∈
      (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).source :=
    ((D.mem_U₀_iff (D.fromZero z hz)).mp (D.fromZero_mem_U₀ z hz)).1
  rw [← D.chart_fromZero z hz, (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).left_inv hmem]

lemma evalH_Q_ne_zero (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) :
    evalMvPolyC.{u} (D.Q z) D.H ≠ 0 := by
  rw [← D.chart_fromZero z hz]
  exact ((D.mem_U₀_iff (D.fromZero z hz)).mp (D.fromZero_mem_U₀ z hz)).2

lemma R_Q_eq (D : SmoothProjectiveAffineDatum d e x) (z : D.ι → ℂ)
    (hz : ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0) :
    D.R (D.Q z) = z := by
  rw [← D.chart_fromZero z hz,
    ← D.coord_eq_R_chart (D.fromZero z hz) (D.fromZero_mem_U₀ z hz), D.coord_fromZero z hz]

lemma fromZero_coord (D : SmoothProjectiveAffineDatum d e x) (y : ComplexPoints toSpecC)
    (hy : y.toSchemePoint ∈ D.U₀) :
    D.fromZero (D.coord y hy) (D.coord_rel y hy) = y := by
  apply ComplexPoints.map_injective_of_mono e.hom e.comm
  have hmem₁ : ComplexPoints.map e.hom e.comm (D.fromZero (D.coord y hy) (D.coord_rel y hy)) ∈
      (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).source :=
    ((D.mem_U₀_iff _).mp (D.fromZero_mem_U₀ _ _)).1
  have hmem₂ : ComplexPoints.map e.hom e.comm y ∈
      (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).source :=
    ((D.mem_U₀_iff y).mp hy).1
  apply (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).injOn hmem₁ hmem₂
  rw [D.chart_fromZero, D.chart_eq_Q_coord y hy]

/-- **Homeomorphism `U₀(ℂ) ≃ₜ {z : D.ι → ℂ | evalRel z = 0}`**:
On every `SmoothProjectiveAffineDatum`, the presentation coordinate map `D.coord` is a
homeomorphism onto the complex zero locus of `D.rel`! -/
def coordHomeomorph [IsProjectiveOverSpecC toSpecC] (D : SmoothProjectiveAffineDatum d e x) :
    { y : ComplexPoints toSpecC // y.toSchemePoint ∈ D.U₀ } ≃ₜ
      { z : D.ι → ℂ // ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0 } where
  toFun y := ⟨D.coord y.val y.property, D.coord_rel y.val y.property⟩
  invFun z := ⟨D.fromZero z.val z.property, D.fromZero_mem_U₀ z.val z.property⟩
  left_inv y := Subtype.ext (D.fromZero_coord y.val y.property)
  right_inv z := Subtype.ext (D.coord_fromZero z.val z.property)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    let U₀Sub := { y : ComplexPoints toSpecC // y.toSchemePoint ∈ D.U₀ }
    have hmap_cont : Continuous (fun y : U₀Sub ↦ ComplexPoints.map e.hom e.comm y.val) :=
      (continuous_map_of_isProjective e.hom e.comm).comp continuous_subtypeVal
    have hch_cont : Continuous (fun y : U₀Sub ↦
        projSpaceOpenChart.{u} e.ambientDim D.chartIdx (ComplexPoints.map e.hom e.comm y.val)) :=
      (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).continuousOn_toFun.comp_continuous
        hmap_cont (fun y ↦ ((D.mem_U₀_iff y.val).mp y.property).1)
    have hR_cont : Continuous (fun y : U₀Sub ↦
        D.R (projSpaceOpenChart.{u} e.ambientDim D.chartIdx
          (ComplexPoints.map e.hom e.comm y.val))) :=
      D.contDiffOn_R.continuousOn.comp_continuous hch_cont
        (fun y ↦ ((D.mem_U₀_iff y.val).mp y.property).2)
    exact hR_cont.congr fun y ↦ (D.coord_eq_R_chart y.val y.property).symm
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hclosed : IsClosedEmbedding (ComplexPoints.map e.hom e.comm) :=
      isClosedEmbedding_map_of_isClosedImmersion e.hom e.comm
    rw [hclosed.isInducing.continuous_iff]
    have hEq :
        ComplexPoints.map e.hom e.comm ∘
          (fun z : { z : D.ι → ℂ // ∀ j : D.σ, evalMvPolyC.{u} z (D.rel j) = 0 } ↦
            D.fromZero z.val z.property) =
        fun z ↦ (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).symm (D.Q z.val) := by
      funext z
      exact D.map_fromZero z.val z.property
    rw [hEq]
    exact (projSpaceOpenChart.{u} e.ambientDim D.chartIdx).continuousOn_invFun.comp_continuous
      (D.contDiff_Q.continuous.comp continuous_subtypeVal) (fun _ ↦ Set.mem_univ _)

end SmoothProjectiveAffineDatum

/-- **Construction of `SmoothProjectiveAffineDatum` at Every Point `x : ComplexPoints toSpecC`**:
Shrinks the intersection of a standard-smooth affine neighborhood `V` and the projective chart
pullback `W = e⁻¹(D₊(X_i))` to a common principal open `U₀ = X.basicOpen f = X.basicOpen h`,
transfers `IsStandardSmoothOfRelativeDimension d`, and constructs the exact polynomial/rational
duality `(H, Qpoly, Rnum, Rexp)`. -/
def smoothProjectiveAffineDatum {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC) :
    SmoothProjectiveAffineDatum d e x := by
  classical
  let N := e.ambientDim
  let hiEx := exists_chart_projComplexPoint (ComplexPoints.map e.hom e.comm x)
  let i : Fin (N + 1) := hiEx.choose
  have hxW : x.toSchemePoint ∈ e.hom ⁻¹ᵁ projBasicOpen.{u} N i := hiEx.choose_spec
  let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
  let W : X.Opens := e.hom ⁻¹ᵁ Ui
  have hW_aff : IsAffineOpen W := hUi_aff.preimage e.hom
  -- Extract a standard-smooth affine neighborhood `V ∋ x.toSchemePoint` over `SpecComplex`.
  have hsmEx := SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
    (n := d) (f := toSpecC) x.toSchemePoint
  let S_open := hsmEx.choose
  let V := hsmEx.choose_spec.choose_spec.choose
  have hV_aff : IsAffineOpen V := hsmEx.choose_spec.choose_spec.choose_spec.choose
  have hxV : x.toSchemePoint ∈ V := hsmEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hVS : V ≤ toSpecC ⁻¹ᵁ S_open :=
    hsmEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hsmV : RingHom.IsStandardSmoothOfRelativeDimension d (toSpecC.appLE S_open V hVS).hom :=
    hsmEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hS_top : S_open = ⊤ := by
    ext p
    obtain rfl : p = toSpecC.base x.toSchemePoint := Subsingleton.elim _ _
    exact ⟨fun _ ↦ trivial, fun _ ↦ hVS hxV⟩
  have hV_top : V ≤ toSpecC ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  have hsmV_top :
      RingHom.IsStandardSmoothOfRelativeDimension d (toSpecC.appLE ⊤ V hV_top).hom := by
    revert hVS hsmV
    rw [hS_top]
    intro _ hsmV
    exact hsmV
  -- Shrink `V ⊓ W` to a common principal open `U₀ = X.basicOpen f_sec = X.basicOpen h_sec`.
  have hinter := exists_basicOpen_le_affine_inter hV_aff hW_aff x.toSchemePoint ⟨hxV, hxW⟩
  let f_sec : Γ(X, V) := hinter.choose
  let h_sec : Γ(X, W) := hinter.choose_spec.choose
  have hUeq : X.basicOpen f_sec = X.basicOpen h_sec := hinter.choose_spec.choose_spec.1
  let U₀ : X.Opens := X.basicOpen h_sec
  have hxU₀ : x.toSchemePoint ∈ U₀ := by
    dsimp only [U₀]
    rw [← hUeq]
    exact hinter.choose_spec.choose_spec.2
  have hU₀_aff : IsAffineOpen U₀ := hW_aff.basicOpen h_sec
  have hU₀_le_W : U₀ ≤ W := X.basicOpen_le h_sec
  have hU₀_le_V : U₀ ≤ V := by
    dsimp only [U₀]
    rw [← hUeq]
    exact X.basicOpen_le f_sec
  -- Transfer `IsStandardSmoothOfRelativeDimension d` to `sectionComplexAlg toSpecC U₀`.
  have hlocV : @IsLocalization.Away Γ(X, V) _ f_sec Γ(X, U₀) _
      (X.presheaf.map (homOfLE hU₀_le_V).op).hom.toAlgebra :=
    hV_aff.isLocalization_of_eq_basicOpen f_sec (homOfLE hU₀_le_V) hUeq.symm
  have hsm_res :
      RingHom.IsStandardSmoothOfRelativeDimension 0
        (X.presheaf.map (homOfLE hU₀_le_V).op).hom := by
    let : Algebra Γ(X, V) Γ(X, U₀) := (X.presheaf.map (homOfLE hU₀_le_V).op).hom.toAlgebra
    exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway f_sec
  have hU₀_top : U₀ ≤ toSpecC ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  have hsmU₀_top :
      RingHom.IsStandardSmoothOfRelativeDimension d (toSpecC.appLE ⊤ U₀ hU₀_top).hom := by
    have hfac : (toSpecC.appLE ⊤ U₀ hU₀_top).hom =
        (X.presheaf.map (homOfLE hU₀_le_V).op).hom.comp (toSpecC.appLE ⊤ V hV_top).hom := by
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
    rw [hfac, ← zero_add d]
    exact hsm_res.comp hsmV_top
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  have hsmU₀ :
      @Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, U₀) _ _
        (sectionComplexAlg toSpecC U₀) := by
    change RingHom.IsStandardSmoothOfRelativeDimension d
      ((eTop.inv ≫ toSpecC.appLE ⊤ U₀ hU₀_top).hom)
    rw [CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      eTop.symm.commRingCatIsoToRingEquiv hsmU₀_top
  letI : Algebra (ULift.{u} ℂ) Γ(X, U₀) := sectionComplexAlg toSpecC U₀
  have hpresEx := hsmU₀.out
  let ι : Type := hpresEx.choose
  let σ : Type := hpresEx.choose_spec.choose
  letI : Finite σ := hpresEx.choose_spec.choose_spec.choose
  letI : Finite ι := hpresEx.choose_spec.choose_spec.choose_spec.choose
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype σ := Fintype.ofFinite σ
  let P : Algebra.SubmersivePresentation (ULift.{u} ℂ) Γ(X, U₀) ι σ :=
    hpresEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hdim : P.dimension = d :=
    hpresEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  -- Surjective ring hom `πW : MvPolynomial (Fin N) (ULift ℂ) ↠ Γ(X, W)`.
  let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
    (mem_projGrading_X N i) Nat.zero_lt_one
  let ρW : HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) →+* Γ(X, W) :=
    (eUi.hom ≫ e.hom.app Ui).hom
  let πW : MvPolynomial (Fin N) (ULift.{u} ℂ) →+* Γ(X, W) :=
    ρW.comp (polyNToAwayEquiv.{u} N i).toRingHom
  have hπW_surj : Function.Surjective πW :=
    ((e.hom.app_surjective Ui hUi_aff).comp (ConcreteCategory.bijective_of_isIso eUi.hom).2).comp
      (polyNToAwayEquiv.{u} N i).surjective
  let res : Γ(X, W) →+* Γ(X, U₀) := (X.presheaf.map (homOfLE hU₀_le_W).op).hom
  -- Lift `h_sec` to `H`, chart coordinates to `Qpoly`, and `P.val` to `Rnum / H ^ Rexp`.
  have hH_ex := hπW_surj h_sec
  let H : MvPolynomial (Fin N) (ULift.{u} ℂ) := hH_ex.choose
  have hH : πW H = h_sec := hH_ex.choose_spec
  let Qpoly : Fin N → MvPolynomial ι (ULift.{u} ℂ) :=
    fun k ↦ P.σ (res (πW (MvPolynomial.X k)))
  haveI : IsLocalization.Away h_sec Γ(X, U₀) := hW_aff.isLocalization_basicOpen h_sec
  have hfrac : ∀ a : ι, ∃ (b : Γ(X, W)) (m : ℕ),
      P.val a * res (h_sec ^ m) = res b := by
    intro a
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hspec⟩ :=
      IsLocalization.surj (Submonoid.powers h_sec) (P.val a)
    exact ⟨b, m, hspec⟩
  let Rexp : ι → ℕ := fun a ↦ (hfrac a).choose_spec.choose
  let Rnum : ι → MvPolynomial (Fin N) (ULift.{u} ℂ) :=
    fun a ↦ (hπW_surj (hfrac a).choose).choose
  have hRspec : ∀ a : ι,
      P.val a * res (πW (H ^ Rexp a)) = res (πW (Rnum a)) := by
    intro a
    rw [map_pow, hH, (hπW_surj (hfrac a).choose).choose_spec]
    exact (hfrac a).choose_spec.choose_spec
  -- Evaluation identity on `W(ℂ)`: `(eval y (πW p)).down = evalMvPolyC (ch y) p`.
  have hπW_eval : ∀ (y : ComplexPoints toSpecC) (hyW : y.toSchemePoint ∈ W)
      (p : MvPolynomial (Fin N) (ULift.{u} ℂ)),
      (complexPointEval y W hyW (πW p)).down =
        evalMvPolyC.{u}
          (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y)) p := by
    intro y hyW p
    have hyW' : y.toSchemePoint ∈ e.hom ⁻¹ᵁ projBasicOpen.{u} N i := hyW
    have hyW'' : (ComplexPoints.map e.hom e.comm y).toSchemePoint ∈
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := hyW
    have hhom : ULift.ringEquiv.toRingHom.comp ((complexPointEval y W hyW).comp πW) =
        evalMvPolyC.{u} (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, evalMvPolyC_C]
        change (complexPointEval y W hyW
          (ρW (polyNToAwayEquiv.{u} N i (MvPolynomial.C c)))).down = c.down
        rw [polyNToAwayEquiv_C, ← complexPointEval_pullback_projChart y N i e.hom e.comm hyW']
        change (projPointChartRingHom (ComplexPoints.map e.hom e.comm y) i hyW''
          (complexToAwayHom.{u} N i c)).down = c.down
        dsimp only [complexToAwayHom, RingHom.coe_comp, Function.comp_apply]
        rw [projPointChartRingHom_fromZero]
        change ((degZeroRingEquiv.{u} N).symm (degZeroRingEquiv.{u} N c)).down = c.down
        rw [(degZeroRingEquiv.{u} N).symm_apply_apply]
      · intro k
        simp only [RingHom.coe_comp, Function.comp_apply, evalMvPolyC_X]
        change (complexPointEval y W hyW
          (ρW (polyNToAwayEquiv.{u} N i (MvPolynomial.X k)))).down =
          projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y) k
        rw [polyNToAwayEquiv_X, ← complexPointEval_pullback_projChart y N i e.hom e.comm hyW']
        have hy_src : ComplexPoints.map e.hom e.comm y ∈ projChartSet.{u} N i := hyW''
        change (projPointChartRingHom (ComplexPoints.map e.hom e.comm y) i hyW''
          (coordRatio.{u} N i (i.succAbove k))).down =
          projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y) k
        rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
        rfl
    exact RingHom.congr_fun hhom p
  refine
    { chartIdx := i
      U₀ := U₀
      hU₀_aff := hU₀_aff
      hU₀_le_W := hU₀_le_W
      hxU₀ := hxU₀
      ι := ι
      σ := σ
      pres := P
      hdim := hdim
      H := H
      Qpoly := Qpoly
      Rnum := Rnum
      Rexp := Rexp
      mem_U₀_iff := fun y ↦ ?_
      chart_eq_Q := fun y hy k ↦ ?_
      coord_eq_R := fun y hy a ↦ ?_ }
  · constructor
    · intro hyU₀
      have hyW : y.toSchemePoint ∈ W := hU₀_le_W hyU₀
      refine ⟨hyW, ?_⟩
      rw [← hπW_eval y hyW H, hH]
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero y hyW h_sec).mp hyU₀
      exact fun h0 ↦ hne (ULift.ext h0)
    · rintro ⟨hyW, hHne⟩
      have hyW' : y.toSchemePoint ∈ W := hyW
      rw [mem_basicOpen_iff_complexPointEval_ne_zero y hyW' h_sec]
      intro h0
      apply hHne
      rw [← hπW_eval y hyW' H, hH, h0]
      rfl
  · have hyW : y.toSchemePoint ∈ W := hU₀_le_W hy
    have h1 : evalMvPolyC.{u} (fun a ↦ (complexPointEval y U₀ hy (P.val a)).down) (Qpoly k) =
        (complexPointEval y U₀ hy (res (πW (MvPolynomial.X k)))).down := by
      rw [show (fun a ↦ (complexPointEval y U₀ hy (P.val a)).down) =
            fun a ↦ (complexPointEvalAlgHom y U₀ hy (P.val a)).down from rfl,
        evalMvPolyC_of_algHom P (complexPointEvalAlgHom y U₀ hy)]
      change (complexPointEval y U₀ hy (MvPolynomial.aeval P.val (P.σ _))).down = _
      rw [P.aeval_val_σ]
    rw [h1, complexPointEval_res y hU₀_le_W hy, hπW_eval y hyW (MvPolynomial.X k), evalMvPolyC_X]
  · have hyW : y.toSchemePoint ∈ W := hU₀_le_W hy
    have hHne : evalMvPolyC.{u}
        (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y)) H ≠ 0 := by
      rw [← hπW_eval y hyW H, hH]
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero y hyW h_sec).mp hy
      exact fun h0 ↦ hne (ULift.ext h0)
    have hev := congrArg (fun t ↦ (complexPointEval y U₀ hy t).down) (hRspec a)
    dsimp only [res] at hev
    simp only [map_mul, complexPointEval_res y hU₀_le_W hy] at hev
    change (complexPointEval y U₀ hy (P.val a)).down *
        (complexPointEval y W hyW (πW (H ^ Rexp a))).down =
      (complexPointEval y W hyW (πW (Rnum a))).down at hev
    rw [hπW_eval y hyW (H ^ Rexp a), hπW_eval y hyW (Rnum a), map_pow] at hev
    exact eq_div_of_mul_eq (pow_ne_zero (Rexp a) hHne) hev

-- === BÖLÜM 3: Yerel Holomorfik Haritalar, Geçiş Uyumluluğu, Kanonik Manifold ve Gömülme ===

/-- Local holomorphic chart data packaging a `SmoothProjectiveAffineDatum` together with the
implicit-function neighborhood `(U₁, U₂, ψ)` around `x`. -/
structure SmoothProjectiveChartData {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC) where
  datum : SmoothProjectiveAffineDatum d e x
  U₁ : Set (Fin d → ℂ)
  U₂ : Set (datum.σ → ℂ)
  ψ : (Fin d → ℂ) → (datum.σ → ℂ)
  hU₁_open : IsOpen U₁
  hu₀_mem : (datum.splitCLE.symm (datum.coord x datum.hxU₀)).1 ∈ U₁
  hU₂_open : IsOpen U₂
  hv₀_mem : (datum.splitCLE.symm (datum.coord x datum.hxU₀)).2 ∈ U₂
  hψ_base : ψ (datum.splitCLE.symm (datum.coord x datum.hxU₀)).1 =
    (datum.splitCLE.symm (datum.coord x datum.hxU₀)).2
  hψ_contDiff : ContDiffOn ℂ ω ψ U₁
  hψ_mapsTo : ∀ u ∈ U₁, ψ u ∈ U₂
  hψ_iff : ∀ u ∈ U₁, ∀ v ∈ U₂, datum.evalRel (u, v) = 0 ↔ v = ψ u

/-- Choice of `SmoothProjectiveChartData` at any point `x : ComplexPoints toSpecC`. -/
def smoothProjectiveChartData {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC) :
    SmoothProjectiveChartData d e x := by
  let D := smoothProjectiveAffineDatum d e x
  letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  have hgraph := exists_holomorphic_local_graph D.pres D.hdim
    (complexPointEvalAlgHom x D.U₀ D.hxU₀)
  exact
    { datum := D
      U₁ := hgraph.choose
      U₂ := hgraph.choose_spec.choose
      ψ := hgraph.choose_spec.choose_spec.choose
      hU₁_open := hgraph.choose_spec.choose_spec.choose_spec.1
      hu₀_mem := hgraph.choose_spec.choose_spec.choose_spec.2.1
      hU₂_open := hgraph.choose_spec.choose_spec.choose_spec.2.2.1
      hv₀_mem := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.1
      hψ_base := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hψ_contDiff := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      hψ_mapsTo := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      hψ_iff := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }

namespace SmoothProjectiveChartData

variable {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
  {e : ProjectiveEmbedding toSpecC} {x : ComplexPoints toSpecC}

/-- Open source subset of `ComplexPoints toSpecC` for the local holomorphic chart. -/
def chartSource (C : SmoothProjectiveChartData d e x) : Set (ComplexPoints toSpecC) :=
  { y | ∃ hy : y.toSchemePoint ∈ C.datum.U₀,
    let uv := C.datum.splitCLE.symm (C.datum.coord y hy)
    uv.1 ∈ C.U₁ ∧ uv.2 ∈ C.U₂ }

lemma isOpen_chartSource (C : SmoothProjectiveChartData d e x) : IsOpen C.chartSource := by
  let U₀_pts : Set (ComplexPoints toSpecC) := { y | y.toSchemePoint ∈ C.datum.U₀ }
  let ch := projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
  let F : ComplexPoints toSpecC → (Fin d → ℂ) × (C.datum.σ → ℂ) :=
    fun y ↦ C.datum.splitCLE.symm (C.datum.R (ch (ComplexPoints.map e.hom e.comm y)))
  have hU₀_open : IsOpen U₀_pts :=
    C.datum.U₀.isOpen.preimage (continuous_toSchemePoint_of_isProjective toSpecC)
  have hEq : C.chartSource = U₀_pts ∩ F ⁻¹' (C.U₁ ×ˢ C.U₂) := by
    ext y
    constructor
    · rintro ⟨hy, h1, h2⟩
      refine ⟨hy, ?_⟩
      change (F y).1 ∈ C.U₁ ∧ (F y).2 ∈ C.U₂
      dsimp only [F, ch]
      rw [← C.datum.coord_eq_R_chart y hy]
      exact ⟨h1, h2⟩
    · rintro ⟨hy, hmem⟩
      refine ⟨hy, ?_⟩
      change (F y).1 ∈ C.U₁ ∧ (F y).2 ∈ C.U₂ at hmem
      dsimp only [F, ch] at hmem
      rwa [← C.datum.coord_eq_R_chart y hy] at hmem
  have hF_cont : ContinuousOn F U₀_pts := by
    have hch : ContinuousOn (fun y ↦ ch (ComplexPoints.map e.hom e.comm y)) U₀_pts :=
      ch.continuousOn_toFun.comp (continuous_map_of_isProjective e.hom e.comm).continuousOn
        (fun y hy ↦ ((C.datum.mem_U₀_iff y).mp hy).1)
    have hR : ContinuousOn (fun y ↦ C.datum.R (ch (ComplexPoints.map e.hom e.comm y))) U₀_pts :=
      C.datum.contDiffOn_R.continuousOn.comp hch
        (fun y hy ↦ ((C.datum.mem_U₀_iff y).mp hy).2)
    exact C.datum.splitCLE.symm.continuous.comp_continuousOn hR
  rw [hEq]
  exact hF_cont.isOpen_inter_preimage hU₀_open (C.hU₁_open.prod C.hU₂_open)

omit [IsProjectiveOverSpecC toSpecC] in
lemma mem_chartSource_self (C : SmoothProjectiveChartData d e x) : x ∈ C.chartSource :=
  ⟨C.datum.hxU₀, C.hu₀_mem, C.hv₀_mem⟩

omit [IsProjectiveOverSpecC toSpecC] in
lemma graph_rel_eq_zero (C : SmoothProjectiveChartData d e x) {u : Fin d → ℂ}
    (hu : u ∈ C.U₁) (j : C.datum.σ) :
    evalMvPolyC.{u} (C.datum.splitCLE (u, C.ψ u)) (C.datum.rel j) = 0 := by
  have h0 : C.datum.evalRel (u, C.ψ u) = 0 :=
    (C.hψ_iff u hu (C.ψ u) (C.hψ_mapsTo u hu)).mpr rfl
  exact congrFun h0 j

open Classical in
/-- Explicit `OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin d → ℂ)` built from `C`. -/
def toOpenPartialHomeomorph (C : SmoothProjectiveChartData d e x) :
    OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin d → ℂ) where
  toFun y :=
    (C.datum.splitCLE.symm
      (C.datum.R (projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
        (ComplexPoints.map e.hom e.comm y)))).1
  invFun u :=
    if hu : u ∈ C.U₁ then
      C.datum.fromZero (C.datum.splitCLE (u, C.ψ u)) (C.graph_rel_eq_zero hu)
    else x
  source := C.chartSource
  target := C.U₁
  map_source' y hy := by
    rcases hy with ⟨hyU₀, h1, _⟩
    rw [← C.datum.coord_eq_R_chart y hyU₀]
    exact h1
  map_target' u hu := by
    simp only [hu, ↓reduceDIte]
    refine ⟨C.datum.fromZero_mem_U₀ _ _, ?_⟩
    rw [C.datum.coord_fromZero, C.datum.splitCLE.symm_apply_apply]
    exact ⟨hu, C.hψ_mapsTo u hu⟩
  left_inv' y hy := by
    rcases hy with ⟨hyU₀, h1, h2⟩
    let uv := C.datum.splitCLE.symm (C.datum.coord y hyU₀)
    have hto : (C.datum.splitCLE.symm
        (C.datum.R (projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
          (ComplexPoints.map e.hom e.comm y)))).1 = uv.1 := by
      rw [← C.datum.coord_eq_R_chart y hyU₀]
    rw [hto]
    have h1' : uv.1 ∈ C.U₁ := h1
    simp only [h1', ↓reduceDIte]
    have hrel : C.datum.evalRel (uv.1, uv.2) = 0 := by
      funext j
      change evalMvPolyC.{u} (C.datum.splitCLE uv) (C.datum.rel j) = 0
      rw [C.datum.splitCLE.apply_symm_apply]
      exact C.datum.coord_rel y hyU₀ j
    have hv_eq : uv.2 = C.ψ uv.1 := (C.hψ_iff uv.1 h1 uv.2 h2).mp hrel
    have hz_eq : C.datum.splitCLE (uv.1, C.ψ uv.1) = C.datum.coord y hyU₀ := by
      rw [← hv_eq]
      change C.datum.splitCLE uv = C.datum.coord y hyU₀
      exact C.datum.splitCLE.apply_symm_apply _
    have hcongr : ∀ {z₁ z₂ : C.datum.ι → ℂ} (h : z₁ = z₂)
        (hz₁ : ∀ j, evalMvPolyC.{u} z₁ (C.datum.rel j) = 0)
        (hz₂ : ∀ j, evalMvPolyC.{u} z₂ (C.datum.rel j) = 0),
        C.datum.fromZero z₁ hz₁ = C.datum.fromZero z₂ hz₂ := by
      rintro _ _ rfl _ _; rfl
    exact (hcongr hz_eq _ (C.datum.coord_rel y hyU₀)).trans (C.datum.fromZero_coord y hyU₀)
  right_inv' u hu := by
    simp only [hu, ↓reduceDIte]
    rw [← C.datum.coord_eq_R_chart _ (C.datum.fromZero_mem_U₀ _ _),
      C.datum.coord_fromZero, C.datum.splitCLE.symm_apply_apply]
  open_source := C.isOpen_chartSource
  open_target := C.hU₁_open
  continuousOn_toFun := by
    let ch := projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
    have hch : ContinuousOn (fun y ↦ ch (ComplexPoints.map e.hom e.comm y)) C.chartSource :=
      ch.continuousOn_toFun.comp (continuous_map_of_isProjective e.hom e.comm).continuousOn
        (fun y hy ↦ ((C.datum.mem_U₀_iff y).mp hy.1).1)
    have hR : ContinuousOn (fun y ↦ C.datum.R (ch (ComplexPoints.map e.hom e.comm y)))
        C.chartSource :=
      C.datum.contDiffOn_R.continuousOn.comp hch
        (fun y hy ↦ ((C.datum.mem_U₀_iff y).mp hy.1).2)
    exact continuous_fst.comp_continuousOn (C.datum.splitCLE.symm.continuous.comp_continuousOn hR)
  continuousOn_invFun := by
    have hclosed : IsClosedEmbedding (ComplexPoints.map e.hom e.comm) :=
      isClosedEmbedding_map_of_isClosedImmersion e.hom e.comm
    rw [hclosed.isInducing.continuousOn_iff]
    let ch := projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
    have hcont : ContinuousOn
        (fun u ↦ ch.symm (C.datum.Q (C.datum.splitCLE (u, C.ψ u)))) C.U₁ :=
      ch.continuousOn_invFun.comp
        (C.datum.contDiff_Q.continuous.comp_continuousOn <|
          C.datum.splitCLE.continuous.comp_continuousOn <|
            continuousOn_id.prodMk C.hψ_contDiff.continuousOn)
        (fun _ _ ↦ Set.mem_univ _)
    refine hcont.congr fun u hu ↦ ?_
    change ComplexPoints.map e.hom e.comm (if hu' : u ∈ C.U₁ then _ else x) = _
    simp only [hu, ↓reduceDIte, C.datum.map_fromZero]
    rfl

open Classical in
lemma chart_symm_eq_Q (C : SmoothProjectiveChartData d e x) {u : Fin d → ℂ}
    (hu : u ∈ C.U₁) :
    projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
        (ComplexPoints.map e.hom e.comm (C.toOpenPartialHomeomorph.symm u)) =
      C.datum.Q (C.datum.splitCLE (u, C.ψ u)) := by
  change projSpaceOpenChart.{u} e.ambientDim C.datum.chartIdx
    (ComplexPoints.map e.hom e.comm (if hu' : u ∈ C.U₁ then _ else x)) = _
  simp only [hu, ↓reduceDIte, C.datum.chart_fromZero]

open Classical in
lemma coord_symm (C : SmoothProjectiveChartData d e x) {u : Fin d → ℂ}
    (hu : u ∈ C.U₁) :
    C.datum.coord (C.toOpenPartialHomeomorph.symm u)
        (C.toOpenPartialHomeomorph.map_target
          (show u ∈ C.toOpenPartialHomeomorph.target from hu)).1 =
      C.datum.splitCLE (u, C.ψ u) := by
  have h1 : C.toOpenPartialHomeomorph.symm u =
      C.datum.fromZero (C.datum.splitCLE (u, C.ψ u)) (C.graph_rel_eq_zero hu) := by
    change (if hu' : u ∈ C.U₁ then _ else x) = _
    simp only [hu, ↓reduceDIte]
  have hcongr : ∀ {y₁ y₂ : ComplexPoints toSpecC} (h : y₁ = y₂)
      (h₁ : y₁.toSchemePoint ∈ C.datum.U₀) (h₂ : y₂.toSchemePoint ∈ C.datum.U₀),
      C.datum.coord y₁ h₁ = C.datum.coord y₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  exact (hcongr h1 _ (C.datum.fromZero_mem_U₀ _ _)).trans (C.datum.coord_fromZero _ _)

end SmoothProjectiveChartData

/-- **Local Holomorphic Chart `smoothProjectiveLocalChart d e x`** around any point
`x : ComplexPoints toSpecC` of a smooth projective scheme `X ⟶ Spec ℂ` of dimension `d`. -/
def smoothProjectiveLocalChart {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC) :
    OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin d → ℂ) :=
  (smoothProjectiveChartData d e x).toOpenPartialHomeomorph

lemma smoothProjectiveLocalChart_mem_source {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC) :
    x ∈ (smoothProjectiveLocalChart d e x).source :=
  (smoothProjectiveChartData d e x).mem_chartSource_self

/-- **Holomorphic Transition Compatibility (`ContDiffOn ℂ ω`)**:
For any projective embedding `e : X ↪ ℙ^N_ℂ` and any two points `x₁, x₂ ∈ X(ℂ)`, the chart
transition `(smoothProjectiveLocalChart d e x₁).symm ≫ₕ smoothProjectiveLocalChart d e x₂`
is complex-analytic (`ContDiffOn ℂ ω`) on its open source! -/
theorem smoothProjectiveLocalChart_transition_contDiffOn {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x₁ x₂ : ComplexPoints toSpecC) :
    ContDiffOn ℂ ω
      ((smoothProjectiveLocalChart d e x₁).symm.trans (smoothProjectiveLocalChart d e x₂))
      ((smoothProjectiveLocalChart d e x₁).symm.trans
        (smoothProjectiveLocalChart d e x₂)).source := by
  let C₁ := smoothProjectiveChartData d e x₁
  let C₂ := smoothProjectiveChartData d e x₂
  let N := e.ambientDim
  let ch₁ := projSpaceOpenChart.{u} N C₁.datum.chartIdx
  let ch₂ := projSpaceOpenChart.{u} N C₂.datum.chartIdx
  let e_map := ComplexPoints.map e.hom e.comm
  let tr : (Fin N → ℂ) → (Fin N → ℂ) := ch₁.symm.trans ch₂
  let g₁ : (Fin d → ℂ) → (Fin N → ℂ) :=
    fun w ↦ C₁.datum.Q (C₁.datum.splitCLE (w, C₁.ψ w))
  let g₂ : (Fin N → ℂ) → (Fin d → ℂ) :=
    fun v ↦ (C₂.datum.splitCLE.symm (C₂.datum.R v)).1
  have hopen := ((smoothProjectiveLocalChart d e x₁).symm.trans
    (smoothProjectiveLocalChart d e x₂)).open_source
  intro w hw
  have hw₁ : w ∈ C₁.U₁ := hw.1
  let y : ComplexPoints toSpecC := C₁.toOpenPartialHomeomorph.symm w
  have hy₂ : y ∈ C₂.chartSource := hw.2
  have hy₁ : y ∈ C₁.chartSource := C₁.toOpenPartialHomeomorph.map_target hw₁
  have hch₁_mem : e_map y ∈ ch₁.source := ((C₁.datum.mem_U₀_iff y).mp hy₁.1).1
  have hch₂_mem : e_map y ∈ ch₂.source := ((C₂.datum.mem_U₀_iff y).mp hy₂.1).1
  have hg₁_eq : g₁ w = ch₁ (e_map y) := (C₁.chart_symm_eq_Q hw₁).symm
  have htr_src : g₁ w ∈ (ch₁.symm.trans ch₂).source := by
    refine ⟨Set.mem_univ _, ?_⟩
    change ch₁.symm (g₁ w) ∈ ch₂.source
    rw [hg₁_eq, ch₁.left_inv hch₁_mem]
    exact hch₂_mem
  have htr_eq : tr (g₁ w) = ch₂ (e_map y) := by
    change ch₂ (ch₁.symm (g₁ w)) = ch₂ (e_map y)
    rw [hg₁_eq, ch₁.left_inv hch₁_mem]
  have hH₂_ne : evalMvPolyC.{u} (tr (g₁ w)) C₂.datum.H ≠ 0 := by
    rw [htr_eq]
    exact ((C₂.datum.mem_U₀_iff y).mp hy₂.1).2
  have hg₁_cd : ContDiffAt ℂ ω g₁ w :=
    C₁.datum.contDiff_Q.contDiffAt.comp w <|
      C₁.datum.splitCLE.contDiff.contDiffAt.comp w <|
        contDiffAt_id.prodMk (C₁.hψ_contDiff.contDiffAt (C₁.hU₁_open.mem_nhds hw₁))
  have htr_cd : ContDiffAt ℂ ω tr (g₁ w) :=
    (projSpaceOpenChart_transition_contDiffOn.{u}
      C₁.datum.chartIdx C₂.datum.chartIdx).contDiffAt
      ((ch₁.symm.trans ch₂).open_source.mem_nhds htr_src)
  have hg₂_cd : ContDiffAt ℂ ω g₂ (tr (g₁ w)) :=
    contDiffAt_fst.comp _ <|
      C₂.datum.splitCLE.symm.contDiff.contDiffAt.comp _ <|
        C₂.datum.contDiffOn_R.contDiffAt (C₂.datum.isOpen_evalH_ne_zero.mem_nhds hH₂_ne)
  have hcomp_cd : ContDiffAt ℂ ω (g₂ ∘ tr ∘ g₁) w :=
    hg₂_cd.comp w (htr_cd.comp w hg₁_cd)
  have hev : (fun t ↦ ((smoothProjectiveLocalChart d e x₁).symm.trans
      (smoothProjectiveLocalChart d e x₂)) t) =ᶠ[𝓝 w] (g₂ ∘ tr ∘ g₁) := by
    filter_upwards [hopen.mem_nhds hw] with t ht
    have ht₁ : t ∈ C₁.U₁ := ht.1
    have hty₁ : C₁.toOpenPartialHomeomorph.symm t ∈ C₁.chartSource :=
      C₁.toOpenPartialHomeomorph.map_target ht₁
    have hch₁_t : e_map (C₁.toOpenPartialHomeomorph.symm t) ∈ ch₁.source :=
      ((C₁.datum.mem_U₀_iff _).mp hty₁.1).1
    have hg₁_t : g₁ t = ch₁ (e_map (C₁.toOpenPartialHomeomorph.symm t)) :=
      (C₁.chart_symm_eq_Q ht₁).symm
    change g₂ (ch₂ (e_map (C₁.toOpenPartialHomeomorph.symm t))) =
      g₂ (ch₂ (ch₁.symm (g₁ t)))
    rw [hg₁_t, ch₁.left_inv hch₁_t]
  exact (hcomp_cd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Complex `ChartedSpace (Fin d → ℂ)` on `ComplexPoints toSpecC` induced by a projective
embedding `e : X ↪ ℙ^N_ℂ`. -/
@[instance_reducible]
def smoothProjectiveChartedSpaceOf {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecC) where
  atlas := { c | ∃ x : ComplexPoints toSpecC, c = smoothProjectiveLocalChart d e x }
  chartAt x := smoothProjectiveLocalChart d e x
  mem_chart_source x := smoothProjectiveLocalChart_mem_source d e x
  chart_mem_atlas x := ⟨x, rfl⟩

/-- `IsManifold (𝓘(ℂ, Fin d → ℂ)) ω` on `ComplexPoints toSpecC` for
`smoothProjectiveChartedSpaceOf`. -/
theorem smoothProjectiveIsManifoldOf {X : Scheme.{u}} (d : ℕ)
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ)) ω
      (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpaceOf d e) :=
  letI : ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecC) := smoothProjectiveChartedSpaceOf d e
  isManifold_of_contDiffOn (𝓘(ℂ, Fin d → ℂ)) ω (ComplexPoints toSpecC)
    (by
      rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
      simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
        smoothProjectiveLocalChart_transition_contDiffOn d e x₁ x₂)

/-- **Canonical Complex `ChartedSpace (Fin d → ℂ)`** on `ComplexPoints toSpecC` for ANY smooth
projective scheme `X ⟶ Spec ℂ` of relative dimension `d`. -/
@[instance_reducible]
def smoothProjectiveChartedSpace {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [h : IsProjectiveOverSpecC toSpecC] :
    ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecC) :=
  smoothProjectiveChartedSpaceOf d (Classical.choice h.exists_closedImmersion)

/-- **Canonical Holomorphic Complex Manifold (`IsManifold (𝓘(ℂ, Fin d → ℂ)) ω`)** on
`ComplexPoints toSpecC` for ANY smooth projective scheme `X ⟶ Spec ℂ` of dimension `d`! -/
theorem smoothProjectiveIsManifold {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [h : IsProjectiveOverSpecC toSpecC] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ)) ω
      (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC) :=
  smoothProjectiveIsManifoldOf d (Classical.choice h.exists_closedImmersion)

/-- Low-priority `ChartedSpace` instance for arbitrary smooth projective schemes over `Spec ℂ`,
preserving `instChartedSpaceProjSpaceComplexPoints N` on `ℙ^N_ℂ(ℂ)` without any diamond! -/
instance (priority := low) instChartedSpaceSmoothProjective {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecC) :=
  smoothProjectiveChartedSpace d toSpecC

/-- Low-priority `IsManifold ω` instance for arbitrary smooth projective schemes over `Spec ℂ`,
preserving `instIsManifoldProjSpaceComplexPoints N` on `ℙ^N_ℂ(ℂ)` without any diamond! -/
instance (priority := low) instIsManifoldSmoothProjective {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    @IsManifold ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ)) ω
      (ComplexPoints toSpecC) _ (instChartedSpaceSmoothProjective d toSpecC) :=
  smoothProjectiveIsManifold d toSpecC

-- Zero-diamond verification on `ℙ^N_ℂ(ℂ)` (`rfl`!).
example (N : ℕ) :
    (inferInstance : ChartedSpace (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N))) =
      instChartedSpaceProjSpaceComplexPoints.{u} N :=
  rfl

example (N : ℕ) :
    (inferInstance :
      IsManifold (𝓘(ℂ, Fin N → ℂ)) ω (ComplexPoints (projSpaceToSpecC.{u} N))) =
      instIsManifoldProjSpaceComplexPoints.{u} N :=
  rfl

/-- **Core Holomorphicity Theorem (Morphisms into `ℙ^N_ℂ`)**:
Every `Spec ℂ`-morphism `f : X ⟶ ProjSpaceComplex N` from a smooth projective scheme `X` of
relative dimension `d` induces a complex-analytic (`ContMDiff ω`) map `X(ℂ) → ℙ^N_ℂ(ℂ)` from
`smoothProjectiveChartedSpaceOf d eX` to `instChartedSpaceProjSpaceComplexPoints N`! -/
theorem contMDiff_map_to_projSpace {X : Scheme.{u}} {d N : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (f : X ⟶ ProjSpaceComplex.{u} N) (hf : f ≫ projSpaceToSpecC.{u} N = toSpecX) :
    @ContMDiff ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ))
      (ComplexPoints toSpecX) _ (smoothProjectiveChartedSpaceOf d eX)
      (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
      (ComplexPoints (projSpaceToSpecC.{u} N)) _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      ω (ComplexPoints.map f hf) := by
  classical
  let : ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecX) :=
    smoothProjectiveChartedSpaceOf d eX
  let : IsManifold (𝓘(ℂ, Fin d → ℂ)) ω (ComplexPoints toSpecX) :=
    smoothProjectiveIsManifoldOf d eX
  intro x₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_map_of_isProjective f hf).continuousAt, ?_⟩
  let C := smoothProjectiveChartData d eX x₀
  let D := C.datum
  let y₀ := ComplexPoints.map f hf x₀
  let j : Fin (N + 1) := (exists_chart_projComplexPoint y₀).choose
  have hy₀_j : y₀.toSchemePoint ∈ projBasicOpen.{u} N j :=
    (exists_chart_projComplexPoint y₀).choose_spec
  let Vj := projBasicOpen.{u} N j
  let ch_j := projSpaceOpenChart.{u} N j
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id,
    contDiffWithinAt_univ]
  change ContDiffAt ℂ ω
    (ch_j ∘ ComplexPoints.map f hf ∘ C.toOpenPartialHomeomorph.symm)
    (C.toOpenPartialHomeomorph x₀)
  -- Shrink `D.U₀` to a principal open `Dg = X.basicOpen g_sec ≤ f ⁻¹ᵁ Vj` around `x₀`.
  obtain ⟨g_sec, hDg_le_V, hx₀_Dg⟩ :=
    D.hU₀_aff.exists_basicOpen_le (V := f ⁻¹ᵁ Vj) ⟨x₀.toSchemePoint, hy₀_j⟩ D.hxU₀
  let Dg : X.Opens := X.basicOpen g_sec
  have hDg_le_U₀ : Dg ≤ D.U₀ := X.basicOpen_le g_sec
  let res_g : Γ(X, D.U₀) →+* Γ(X, Dg) := (X.presheaf.map (homOfLE hDg_le_U₀).op).hom
  have : IsLocalization.Away g_sec Γ(X, Dg) := D.hU₀_aff.isLocalization_basicOpen g_sec
  let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecX D.U₀
  let G_poly : MvPolynomial D.ι (ULift.{u} ℂ) := D.pres.σ g_sec
  let eVj := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X j)
    (mem_projGrading_X N j) Nat.zero_lt_one
  let pull : HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X j) →+* Γ(X, Dg) :=
    (eVj.hom ≫ f.app Vj ≫ X.presheaf.map (homOfLE hDg_le_V).op).hom
  have hfrac : ∀ k : Fin N, ∃ (a : Γ(X, D.U₀)) (m : ℕ),
      pull (coordRatio.{u} N j (j.succAbove k)) * res_g (g_sec ^ m) = res_g a := by
    intro k
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hspec⟩ :=
      IsLocalization.surj (Submonoid.powers g_sec) (pull (coordRatio.{u} N j (j.succAbove k)))
    exact ⟨a, m, hspec⟩
  let A_poly : Fin N → MvPolynomial D.ι (ULift.{u} ℂ) := fun k ↦ D.pres.σ (hfrac k).choose
  let m_exp : Fin N → ℕ := fun k ↦ (hfrac k).choose_spec.choose
  have hA_spec : ∀ k : Fin N,
      pull (coordRatio.{u} N j (j.succAbove k)) * res_g (g_sec ^ m_exp k) =
        res_g (MvPolynomial.aeval D.pres.val (A_poly k)) := fun k ↦ by
    dsimp only [A_poly]
    rw [D.pres.aeval_val_σ]
    exact (hfrac k).choose_spec.choose_spec
  let u₀ : Fin d → ℂ := C.toOpenPartialHomeomorph x₀
  have hu₀_U₁ : u₀ ∈ C.U₁ := C.toOpenPartialHomeomorph.map_source C.mem_chartSource_self
  let zFun : (Fin d → ℂ) → (D.ι → ℂ) := fun w ↦ D.splitCLE (w, C.ψ w)
  have hzFun_cd : ContDiffAt ℂ ω zFun u₀ :=
    D.splitCLE.contDiff.contDiffAt.comp u₀ <|
      contDiffAt_id.prodMk (C.hψ_contDiff.contDiffAt (C.hU₁_open.mem_nhds hu₀_U₁))
  have hz_eval : ∀ (y : ComplexPoints toSpecX) (hy : y.toSchemePoint ∈ D.U₀)
      (p : MvPolynomial D.ι (ULift.{u} ℂ)),
      evalMvPolyC.{u} (D.coord y hy) p =
        (complexPointEval y D.U₀ hy (MvPolynomial.aeval D.pres.val p)).down := fun y hy p ↦ by
    have hEq : D.coord y hy =
        fun a ↦ (complexPointEvalAlgHom y D.U₀ hy (D.pres.val a)).down := rfl
    rw [hEq, evalMvPolyC_of_algHom D.pres (complexPointEvalAlgHom y D.U₀ hy)]
    rfl
  have hzFun_u₀ : zFun u₀ = D.coord x₀ D.hxU₀ := by
    have hx_eq : C.toOpenPartialHomeomorph.symm u₀ = x₀ :=
      C.toOpenPartialHomeomorph.left_inv C.mem_chartSource_self
    have h1 : D.coord (C.toOpenPartialHomeomorph.symm u₀)
        (C.toOpenPartialHomeomorph.map_target hu₀_U₁).1 = zFun u₀ :=
      C.coord_symm hu₀_U₁
    have hcongr : ∀ {x₁ x₂ : ComplexPoints toSpecX} (h : x₁ = x₂)
        (h₁ : x₁.toSchemePoint ∈ D.U₀) (h₂ : x₂.toSchemePoint ∈ D.U₀),
        D.coord x₁ h₁ = D.coord x₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    exact h1.symm.trans (hcongr hx_eq _ D.hxU₀)
  have hG_u₀_ne : evalMvPolyC.{u} (zFun u₀) G_poly ≠ 0 := by
    rw [hzFun_u₀, hz_eval x₀ D.hxU₀ G_poly]
    dsimp only [G_poly]
    rw [D.pres.aeval_val_σ]
    have hne := (mem_basicOpen_iff_complexPointEval_ne_zero x₀ D.hxU₀ g_sec).mp hx₀_Dg
    exact fun h0 ↦ hne (ULift.ext h0)
  let ratFun : (Fin d → ℂ) → (Fin N → ℂ) := fun w k ↦
    evalMvPolyC.{u} (zFun w) (A_poly k) / (evalMvPolyC.{u} (zFun w) G_poly) ^ (m_exp k)
  have hrat_cd : ContDiffAt ℂ ω ratFun u₀ := by
    rw [contDiffAt_pi]
    intro k
    exact ((contDiff_evalMvPolyC (A_poly k)).contDiffAt.comp u₀ hzFun_cd).div
      (((contDiff_evalMvPolyC G_poly).pow (m_exp k)).contDiffAt.comp u₀ hzFun_cd)
      (pow_ne_zero (m_exp k) hG_u₀_ne)
  have hG_open : IsOpen (C.U₁ ∩ { w | evalMvPolyC.{u} (zFun w) G_poly ≠ 0 }) := by
    have hcont : ContinuousOn (fun w ↦ evalMvPolyC.{u} (zFun w) G_poly) C.U₁ :=
      (contDiff_evalMvPolyC G_poly).continuous.comp_continuousOn
        (D.splitCLE.continuous.comp_continuousOn
          (continuousOn_id.prodMk C.hψ_contDiff.continuousOn))
    exact hcont.isOpen_inter_preimage C.hU₁_open isOpen_ne
  have hev : (ch_j ∘ ComplexPoints.map f hf ∘ C.toOpenPartialHomeomorph.symm) =ᶠ[𝓝 u₀]
      ratFun := by
    filter_upwards [hG_open.mem_nhds ⟨hu₀_U₁, hG_u₀_ne⟩] with w ⟨hw₁, hGw_ne⟩
    let y : ComplexPoints toSpecX := C.toOpenPartialHomeomorph.symm w
    have hyU₀ : y.toSchemePoint ∈ D.U₀ := (C.toOpenPartialHomeomorph.map_target hw₁).1
    have hcoord_w : D.coord y hyU₀ = zFun w := C.coord_symm hw₁
    have hy_Dg : y.toSchemePoint ∈ Dg := by
      rw [mem_basicOpen_iff_complexPointEval_ne_zero y hyU₀ g_sec]
      intro h0
      apply hGw_ne
      rw [← hcoord_w, hz_eval y hyU₀ G_poly]
      dsimp only [G_poly]
      rw [D.pres.aeval_val_σ, h0]
      rfl
    have hy_Vj' : y.toSchemePoint ∈ f ⁻¹ᵁ projBasicOpen.{u} N j := hDg_le_V hy_Dg
    have hy_Vj : (ComplexPoints.map f hf y).toSchemePoint ∈
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X j) := hy_Vj'
    funext k
    change projSpaceOpenChart.{u} N j (ComplexPoints.map f hf y) k = ratFun w k
    have hy_src : ComplexPoints.map f hf y ∈ projChartSet.{u} N j := hy_Vj
    rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
    change (projPointChartRingHom (ComplexPoints.map f hf y) j hy_Vj
      (coordRatio.{u} N j (j.succAbove k))).down = ratFun w k
    have hev_k := congrArg (fun t ↦ (complexPointEval y Dg hy_Dg t).down) (hA_spec k)
    dsimp only [res_g] at hev_k
    simp only [map_mul, complexPointEval_res y hDg_le_U₀ hy_Dg] at hev_k
    have hpull_ev :
        complexPointEval y Dg hy_Dg (pull (coordRatio.{u} N j (j.succAbove k))) =
          projPointChartRingHom (ComplexPoints.map f hf y) j hy_Vj
            (coordRatio.{u} N j (j.succAbove k)) := by
      rw [complexPointEval_pullback_projChart y N j f hf hy_Vj']
      exact complexPointEval_res y hDg_le_V hy_Dg _
    rw [hpull_ev] at hev_k
    have hpow_g : (complexPointEval y D.U₀ hyU₀ (g_sec ^ m_exp k)).down =
        (evalMvPolyC.{u} (zFun w) G_poly) ^ m_exp k := by
      rw [map_pow, ← hcoord_w, hz_eval y hyU₀ G_poly]
      dsimp only [G_poly]
      rw [D.pres.aeval_val_σ]
      exact map_pow (ULift.ringEquiv (R := ℂ)).toRingHom _ (m_exp k)
    have hnum_k : (complexPointEval y D.U₀ hyU₀
        (MvPolynomial.aeval D.pres.val (A_poly k))).down =
        evalMvPolyC.{u} (zFun w) (A_poly k) := by
      rw [← hcoord_w, hz_eval y hyU₀ (A_poly k)]
    change (projPointChartRingHom (ComplexPoints.map f hf y) j hy_Vj
        (coordRatio.{u} N j (j.succAbove k))).down *
        (complexPointEval y D.U₀ hyU₀ (g_sec ^ m_exp k)).down =
      (complexPointEval y D.U₀ hyU₀ (MvPolynomial.aeval D.pres.val (A_poly k))).down at hev_k
    rw [hpow_g, hnum_k] at hev_k
    exact eq_div_of_mul_eq (pow_ne_zero (m_exp k) hGw_ne) hev_k
  exact hrat_cd.congr_of_eventuallyEq hev

/-- **Holomorphic Functoriality Between Smooth Projective Schemes**:
Every `Spec ℂ`-morphism `f : X ⟶ Y` between smooth projective schemes of dimensions `d₁, d₂`
is holomorphic (`ContMDiff ω`) with respect to ANY choices of projective embeddings `eX, eY`! -/
theorem contMDiff_map_of_hom {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY)
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    @ContMDiff ℂ _ (Fin d₁ → ℂ) _ _ (Fin d₁ → ℂ) _ (𝓘(ℂ, Fin d₁ → ℂ))
      (ComplexPoints toSpecX) _ (smoothProjectiveChartedSpaceOf d₁ eX)
      (Fin d₂ → ℂ) _ _ (Fin d₂ → ℂ) _ (𝓘(ℂ, Fin d₂ → ℂ))
      (ComplexPoints toSpecY) _ (smoothProjectiveChartedSpaceOf d₂ eY)
      ω (ComplexPoints.map f hf) := by
  let : ChartedSpace (Fin d₁ → ℂ) (ComplexPoints toSpecX) :=
    smoothProjectiveChartedSpaceOf d₁ eX
  let : IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω (ComplexPoints toSpecX) :=
    smoothProjectiveIsManifoldOf d₁ eX
  let : ChartedSpace (Fin d₂ → ℂ) (ComplexPoints toSpecY) :=
    smoothProjectiveChartedSpaceOf d₂ eY
  let : IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω (ComplexPoints toSpecY) :=
    smoothProjectiveIsManifoldOf d₂ eY
  let M := eY.ambientDim
  let g : X ⟶ ProjSpaceComplex.{u} M := f ≫ eY.hom
  have hg : g ≫ projSpaceToSpecC.{u} M = toSpecX := by rw [Category.assoc, eY.comm, hf]
  let gHol : @HolomorphicMap d₁ M (ComplexPoints toSpecX) (ComplexPoints (projSpaceToSpecC.{u} M))
      _ (smoothProjectiveChartedSpaceOf d₁ eX) (smoothProjectiveIsManifoldOf d₁ eX)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} M)
      (instIsManifoldProjSpaceComplexPoints.{u} M) :=
    @HolomorphicMap.mk d₁ M (ComplexPoints toSpecX) (ComplexPoints (projSpaceToSpecC.{u} M))
      _ (smoothProjectiveChartedSpaceOf d₁ eX) (smoothProjectiveIsManifoldOf d₁ eX)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} M)
      (instIsManifoldProjSpaceComplexPoints.{u} M)
      (ComplexPoints.map g hg) (contMDiff_map_to_projSpace eX g hg)
  intro x₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_map_of_isProjective f hf).continuousAt, ?_⟩
  let C₁ := smoothProjectiveChartData d₁ eX x₀
  let y₀ := ComplexPoints.map f hf x₀
  let C₂ := smoothProjectiveChartData d₂ eY y₀
  let ch₂ := projSpaceOpenChart.{u} M C₂.datum.chartIdx
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id,
    contDiffWithinAt_univ]
  change ContDiffAt ℂ ω
    (C₂.toOpenPartialHomeomorph ∘ ComplexPoints.map f hf ∘ C₁.toOpenPartialHomeomorph.symm)
    (C₁.toOpenPartialHomeomorph x₀)
  let u₀ := C₁.toOpenPartialHomeomorph x₀
  have hu₀_t : u₀ ∈ C₁.toOpenPartialHomeomorph.target :=
    C₁.toOpenPartialHomeomorph.map_source C₁.mem_chartSource_self
  have hgx₀_src : gHol.toFun (C₁.toOpenPartialHomeomorph.symm u₀) ∈ ch₂.source := by
    rw [C₁.toOpenPartialHomeomorph.left_inv C₁.mem_chartSource_self]
    change ComplexPoints.map (f ≫ eY.hom) hg x₀ ∈ ch₂.source
    rw [ComplexPoints.map_comp f eY.hom hf eY.comm x₀]
    exact ((C₂.datum.mem_U₀_iff y₀).mp C₂.datum.hxU₀).1
  have hcd_g := @HolomorphicMap.contDiffOn_inCharts d₁ M
    (ComplexPoints toSpecX) (ComplexPoints (projSpaceToSpecC.{u} M))
    _ (smoothProjectiveChartedSpaceOf d₁ eX) (smoothProjectiveIsManifoldOf d₁ eX)
    _ (instChartedSpaceProjSpaceComplexPoints.{u} M) (instIsManifoldProjSpaceComplexPoints.{u} M)
    gHol C₁.toOpenPartialHomeomorph ⟨x₀, rfl⟩ ch₂ ⟨C₂.datum.chartIdx, rfl⟩
  have hopen_g : IsOpen (C₁.toOpenPartialHomeomorph.target ∩
      C₁.toOpenPartialHomeomorph.symm ⁻¹' (gHol.toFun ⁻¹' ch₂.source)) :=
    C₁.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (ch₂.open_source.preimage gHol.contMDiff.continuous)
  have hcd_g_at :
      ContDiffAt ℂ ω (ch₂ ∘ gHol.toFun ∘ C₁.toOpenPartialHomeomorph.symm) u₀ :=
    hcd_g.contDiffAt (hopen_g.mem_nhds ⟨hu₀_t, hgx₀_src⟩)
  have hH_ne : evalMvPolyC.{u}
      ((ch₂ ∘ gHol.toFun ∘ C₁.toOpenPartialHomeomorph.symm) u₀) C₂.datum.H ≠ 0 := by
    change evalMvPolyC.{u}
      (ch₂ (gHol.toFun (C₁.toOpenPartialHomeomorph.symm u₀))) C₂.datum.H ≠ 0
    rw [C₁.toOpenPartialHomeomorph.left_inv C₁.mem_chartSource_self]
    change evalMvPolyC.{u} (ch₂ (ComplexPoints.map (f ≫ eY.hom) hg x₀)) C₂.datum.H ≠ 0
    rw [ComplexPoints.map_comp f eY.hom hf eY.comm x₀]
    exact ((C₂.datum.mem_U₀_iff y₀).mp C₂.datum.hxU₀).2
  let post : (Fin M → ℂ) → (Fin d₂ → ℂ) :=
    fun v ↦ (C₂.datum.splitCLE.symm (C₂.datum.R v)).1
  have hpost_cd : ContDiffAt ℂ ω post
      ((ch₂ ∘ gHol.toFun ∘ C₁.toOpenPartialHomeomorph.symm) u₀) :=
    contDiffAt_fst.comp _ <|
      C₂.datum.splitCLE.symm.contDiff.contDiffAt.comp _ <|
        C₂.datum.contDiffOn_R.contDiffAt (C₂.datum.isOpen_evalH_ne_zero.mem_nhds hH_ne)
  have hcomp_cd :
      ContDiffAt ℂ ω
        (post ∘ ch₂ ∘ gHol.toFun ∘ C₁.toOpenPartialHomeomorph.symm) u₀ :=
    hpost_cd.comp u₀ hcd_g_at
  have hEq_fun :
      (C₂.toOpenPartialHomeomorph ∘ ComplexPoints.map f hf ∘
          C₁.toOpenPartialHomeomorph.symm) =
        (post ∘ ch₂ ∘ gHol.toFun ∘ C₁.toOpenPartialHomeomorph.symm) := by
    funext w
    change (C₂.datum.splitCLE.symm
      (C₂.datum.R (ch₂ (ComplexPoints.map eY.hom eY.comm
        (ComplexPoints.map f hf (C₁.toOpenPartialHomeomorph.symm w)))))).1 =
      (C₂.datum.splitCLE.symm
        (C₂.datum.R (ch₂ (ComplexPoints.map (f ≫ eY.hom) hg
          (C₁.toOpenPartialHomeomorph.symm w))))).1
    rw [ComplexPoints.map_comp f eY.hom hf eY.comm]
  rw [hEq_fun]
  exact hcomp_cd

/-- **Canonical Holomorphic Map Induced by ANY `Spec ℂ`-Morphism `f : X ⟶ Y`** between smooth
projective schemes of dimensions `d₁` and `d₂`! -/
def complexPoints_holomorphicMap_of_hom {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    @HolomorphicMap d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
      _ (smoothProjectiveChartedSpace d₁ toSpecX) (smoothProjectiveIsManifold d₁ toSpecX)
      _ (smoothProjectiveChartedSpace d₂ toSpecY) (smoothProjectiveIsManifold d₂ toSpecY) where
  toFun := ComplexPoints.map f hf
  contMDiff := contMDiff_map_of_hom _ _ f hf

/-- **Biholomorphism Between the General Smooth-Projective Atlas and the Standard Projective Atlas
on `ℙ^N_ℂ(ℂ)`**: the identity map `id : ℙ^N_ℂ(ℂ) → ℙ^N_ℂ(ℂ)` is complex-analytic (`ContMDiff ω`)
in BOTH directions between `smoothProjectiveChartedSpace N (projSpaceToSpecC N)` and
`instChartedSpaceProjSpaceComplexPoints N`! -/
theorem smoothProjectiveManifold_biholomorphic_projSpace (N : ℕ) :
    @ContMDiff ℂ _ (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
      (ComplexPoints (projSpaceToSpecC.{u} N)) _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
      (ComplexPoints (projSpaceToSpecC.{u} N)) _
      (instChartedSpaceProjSpaceComplexPoints.{u} N) ω id ∧
    @ContMDiff ℂ _ (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
      (ComplexPoints (projSpaceToSpecC.{u} N)) _
      (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
      (ComplexPoints (projSpaceToSpecC.{u} N)) _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N)) ω id := by
  constructor
  · have hEq : ComplexPoints.map (𝟙 (ProjSpaceComplex.{u} N))
        (Category.id_comp (projSpaceToSpecC.{u} N)) = id := by
      funext x; exact ComplexPoints.map_id _ x
    rw [← hEq]
    exact contMDiff_map_to_projSpace _ (𝟙 (ProjSpaceComplex.{u} N)) (Category.id_comp _)
  · let e₀ := Classical.choice (instIsProjectiveProjSpace.{u} N).exists_closedImmersion
    let eId := projSpaceProjEmbedding.{u} N
    have h1 :
        @ContMDiff ℂ _ (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
          (ComplexPoints (projSpaceToSpecC.{u} N)) _
          (instChartedSpaceProjSpaceComplexPoints.{u} N)
          (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
          (ComplexPoints (projSpaceToSpecC.{u} N)) _
          (smoothProjectiveChartedSpaceOf N eId) ω id := by
      intro x₀
      rw [@contMDiffAt_iff ℂ _ (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
        (ComplexPoints (projSpaceToSpecC.{u} N)) _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
        (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
        (ComplexPoints (projSpaceToSpecC.{u} N)) _ (smoothProjectiveChartedSpaceOf N eId)]
      refine ⟨continuous_id.continuousAt, ?_⟩
      let j := (exists_chart_projComplexPoint x₀).choose
      let ch_j := projSpaceOpenChart.{u} N j
      let C := smoothProjectiveChartData N eId x₀
      let ch_i := projSpaceOpenChart.{u} N C.datum.chartIdx
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id,
        contDiffWithinAt_univ]
      change ContDiffAt ℂ ω (C.toOpenPartialHomeomorph ∘ id ∘ ch_j.symm) (ch_j x₀)
      let w₀ := ch_j x₀
      have hx₀_j : x₀ ∈ ch_j.source := (exists_chart_projComplexPoint x₀).choose_spec
      have hx₀_i : x₀ ∈ ch_i.source := by
        have hmem := ((C.datum.mem_U₀_iff x₀).mp C.datum.hxU₀).1
        have hid : ComplexPoints.map eId.hom eId.comm x₀ = x₀ := ComplexPoints.map_id _ x₀
        rwa [hid] at hmem
      have htr_src : w₀ ∈ (ch_j.symm.trans ch_i).source := by
        refine ⟨Set.mem_univ _, ?_⟩
        change ch_j.symm (ch_j x₀) ∈ ch_i.source
        rw [ch_j.left_inv hx₀_j]
        exact hx₀_i
      have htr_cd : ContDiffAt ℂ ω (ch_j.symm.trans ch_i) w₀ :=
        (projSpaceOpenChart_transition_contDiffOn.{u} j C.datum.chartIdx).contDiffAt
          ((ch_j.symm.trans ch_i).open_source.mem_nhds htr_src)
      have hH_ne : evalMvPolyC.{u} ((ch_j.symm.trans ch_i) w₀) C.datum.H ≠ 0 := by
        change evalMvPolyC.{u} (ch_i (ch_j.symm (ch_j x₀))) C.datum.H ≠ 0
        rw [ch_j.left_inv hx₀_j]
        have hne := ((C.datum.mem_U₀_iff x₀).mp C.datum.hxU₀).2
        have hid : ComplexPoints.map eId.hom eId.comm x₀ = x₀ := ComplexPoints.map_id _ x₀
        rwa [hid] at hne
      let post : (Fin N → ℂ) → (Fin N → ℂ) :=
        fun v ↦ (C.datum.splitCLE.symm (C.datum.R v)).1
      have hpost_cd : ContDiffAt ℂ ω post ((ch_j.symm.trans ch_i) w₀) :=
        contDiffAt_fst.comp _ <|
          C.datum.splitCLE.symm.contDiff.contDiffAt.comp _ <|
            C.datum.contDiffOn_R.contDiffAt (C.datum.isOpen_evalH_ne_zero.mem_nhds hH_ne)
      have hEq : (C.toOpenPartialHomeomorph ∘ id ∘ ch_j.symm) =
          post ∘ (ch_j.symm.trans ch_i) := by
        funext w
        exact congrArg (fun p ↦ (C.datum.splitCLE.symm (C.datum.R (ch_i p))).1)
          (ComplexPoints.map_id (projSpaceToSpecC.{u} N) (ch_j.symm w))
      rw [hEq]
      exact hpost_cd.comp w₀ htr_cd
    have h2 :
        @ContMDiff ℂ _ (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
          (ComplexPoints (projSpaceToSpecC.{u} N)) _
          (smoothProjectiveChartedSpaceOf N eId)
          (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
          (ComplexPoints (projSpaceToSpecC.{u} N)) _
          (smoothProjectiveChartedSpaceOf N e₀) ω id := by
      have hEq : ComplexPoints.map (𝟙 (ProjSpaceComplex.{u} N))
          (Category.id_comp (projSpaceToSpecC.{u} N)) = id := by
        funext x; exact ComplexPoints.map_id _ x
      rw [← hEq]
      exact contMDiff_map_of_hom eId e₀ (𝟙 (ProjSpaceComplex.{u} N)) (Category.id_comp _)
    exact @ContMDiff.comp ℂ _
      (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ)) _ _
      (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ)) _ _
      (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ)) _ _
      (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (smoothProjectiveChartedSpaceOf N eId)
      (smoothProjectiveChartedSpaceOf N e₀)
      id ω id h2 h1

/-- **Holomorphic Immersion Theorem for ANY Projective Embedding `e : X ↪ ℙ^N_ℂ`**:
For EVERY smooth scheme `X ⟶ Spec ℂ` of relative dimension `d` and EVERY projective closed
immersion `e : ProjectiveEmbedding toSpecC` (ambient dimension `N`), `ComplexPoints.map e.hom`
is a genuine **`HolomorphicImmersion d N (ComplexPoints toSpecC) (ℙ^N_ℂ(ℂ))`** with respect to
`smoothProjectiveChartedSpace d toSpecC` on `X(ℂ)` and
`instChartedSpaceProjSpaceComplexPoints N` on `ℙ^N_ℂ(ℂ)`! -/
def projectiveEmbedding_holomorphicImmersion {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    @HolomorphicImmersion d e.ambientDim
      (ComplexPoints toSpecC) (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim))
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} e.ambientDim)
      (instIsManifoldProjSpaceComplexPoints.{u} e.ambientDim) := by
  let N := e.ambientDim
  let e₀ := Classical.choice hproj.exists_closedImmersion
  let e_map := ComplexPoints.map e.hom e.comm
  have hcont :
      @ContMDiff ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ))
        (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
        (Fin N → ℂ) _ _ (Fin N → ℂ) _ (𝓘(ℂ, Fin N → ℂ))
        (ComplexPoints (projSpaceToSpecC.{u} N)) _
        (instChartedSpaceProjSpaceComplexPoints.{u} N) ω e_map :=
    contMDiff_map_to_projSpace e₀ e.hom e.comm
  let eHol : @HolomorphicMap d N (ComplexPoints toSpecC) (ComplexPoints (projSpaceToSpecC.{u} N))
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N) :=
    @HolomorphicMap.mk d N (ComplexPoints toSpecC) (ComplexPoints (projSpaceToSpecC.{u} N))
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N) e_map hcont
  let idHol : @HolomorphicMap d d (ComplexPoints toSpecC) (ComplexPoints toSpecC)
      _ (smoothProjectiveChartedSpaceOf d e) (smoothProjectiveIsManifoldOf d e)
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC) :=
    @HolomorphicMap.mk d d (ComplexPoints toSpecC) (ComplexPoints toSpecC)
      _ (smoothProjectiveChartedSpaceOf d e) (smoothProjectiveIsManifoldOf d e)
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC) id (by
      have hEq : ComplexPoints.map (𝟙 X) (Category.id_comp toSpecC) = id := by
        funext z; exact ComplexPoints.map_id _ z
      rw [← hEq]
      exact contMDiff_map_of_hom e e₀ (𝟙 X) (Category.id_comp toSpecC))
  refine @HolomorphicImmersion.mk d N
    (ComplexPoints toSpecC) (ComplexPoints (projSpaceToSpecC.{u} N))
    _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
    _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
    (instIsManifoldProjSpaceComplexPoints.{u} N) eHol ?_
  intro e₁ he₁ e₂ he₂ w hw hf2
  let x : ComplexPoints toSpecC := e₁.symm w
  let C := smoothProjectiveChartData d e x
  let c_e := C.toOpenPartialHomeomorph
  let ch_e := projSpaceOpenChart.{u} N C.datum.chartIdx
  have hx_e₁ : x ∈ e₁.source := e₁.map_target hw
  have hx_ce : x ∈ c_e.source := C.mem_chartSource_self
  have hfx_e₂ : e_map x ∈ e₂.source := hf2
  have hfx_che : e_map x ∈ ch_e.source := ((C.datum.mem_U₀_iff x).mp C.datum.hxU₀).1
  have hH_ne : evalMvPolyC.{u} (ch_e (e_map x)) C.datum.H ≠ 0 :=
    ((C.datum.mem_U₀_iff x).mp C.datum.hxU₀).2
  -- Smoothness of `F := e₂ ∘ e_map ∘ e₁.symm` at `w` (hence `DifferentiableAt ℝ`).
  let F : (Fin d → ℂ) → (Fin N → ℂ) := e₂ ∘ e_map ∘ e₁.symm
  have hF_open : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (e_map ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage hcont.continuous)
  have hF_cd : ContDiffAt ℂ ω F w :=
    (@HolomorphicMap.contDiffOn_inCharts d N
      (ComplexPoints toSpecC) (ComplexPoints (projSpaceToSpecC.{u} N))
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N)
      eHol e₁ he₁ e₂ he₂).contDiffAt (hF_open.mem_nhds ⟨hw, hf2⟩)
  have hF_diff : DifferentiableAt ℝ F w := (hF_cd.restrict_scalars ℝ).differentiableAt (by simp)
  -- Construct a smooth left inverse `L_left : (Fin N → ℂ) → (Fin d → ℂ)` of `F` near `w`!
  let tr_amb : (Fin N → ℂ) → (Fin N → ℂ) := e₂.symm.trans ch_e
  let g : (Fin N → ℂ) → (Fin d → ℂ) :=
    fun v ↦ (C.datum.splitCLE.symm (C.datum.R v)).1
  let tr_src : (Fin d → ℂ) → (Fin d → ℂ) := c_e.symm.trans e₁
  let L_left : (Fin N → ℂ) → (Fin d → ℂ) := tr_src ∘ g ∘ tr_amb
  -- Prove `DifferentiableAt ℝ L_left (F w)`:
  have htr_amb_cd : ContDiffAt ℂ ω tr_amb (F w) := by
    rcases he₂ with ⟨j, rfl⟩
    have hmem : F w ∈ ((projSpaceOpenChart.{u} N j).symm.trans ch_e).source := by
      refine ⟨Set.mem_univ _, ?_⟩
      change (projSpaceOpenChart.{u} N j).symm
        (projSpaceOpenChart.{u} N j (e_map x)) ∈ ch_e.source
      rw [(projSpaceOpenChart.{u} N j).left_inv hfx_e₂]
      exact hfx_che
    exact (projSpaceOpenChart_transition_contDiffOn.{u} j C.datum.chartIdx).contDiffAt
      (((projSpaceOpenChart.{u} N j).symm.trans ch_e).open_source.mem_nhds hmem)
  have htr_amb_val : tr_amb (F w) = ch_e (e_map x) := by
    change ch_e (e₂.symm (e₂ (e_map x))) = ch_e (e_map x)
    rw [e₂.left_inv hfx_e₂]
  have hg_cd : ContDiffAt ℂ ω g (tr_amb (F w)) := by
    rw [htr_amb_val]
    exact contDiffAt_fst.comp _ <|
      C.datum.splitCLE.symm.contDiff.contDiffAt.comp _ <|
        C.datum.contDiffOn_R.contDiffAt (C.datum.isOpen_evalH_ne_zero.mem_nhds hH_ne)
  have hg_val : g (tr_amb (F w)) = c_e x := by
    rw [htr_amb_val]
    rfl
  have htr_src_cd : ContDiffAt ℂ ω tr_src (g (tr_amb (F w))) := by
    rw [hg_val]
    have hcd_id := @HolomorphicMap.contDiffOn_inCharts d d
      (ComplexPoints toSpecC) (ComplexPoints toSpecC)
      _ (smoothProjectiveChartedSpaceOf d e) (smoothProjectiveIsManifoldOf d e)
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
      idHol c_e ⟨x, rfl⟩ e₁ he₁
    have hopen_id : IsOpen (c_e.target ∩ c_e.symm ⁻¹' (id ⁻¹' e₁.source)) :=
      c_e.isOpen_inter_preimage_symm e₁.open_source
    have hmem_id : c_e x ∈ c_e.target ∩ c_e.symm ⁻¹' (id ⁻¹' e₁.source) := by
      refine ⟨c_e.map_source hx_ce, ?_⟩
      change c_e.symm (c_e x) ∈ e₁.source
      rw [c_e.left_inv hx_ce]
      exact hx_e₁
    exact hcd_id.contDiffAt (hopen_id.mem_nhds hmem_id)
  have hL_diff : DifferentiableAt ℝ L_left (F w) :=
    ((htr_src_cd.comp (F w) (hg_cd.comp (F w) htr_amb_cd)).restrict_scalars ℝ).differentiableAt
      (by simp)
  -- Prove `L_left ∘ F =ᶠ[𝓝 w] id`!
  have hopen_nbhd :
      IsOpen (e₁.target ∩ e₁.symm ⁻¹' (c_e.source ∩ e_map ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm
      (c_e.open_source.inter (e₂.open_source.preimage hcont.continuous))
  have hev : L_left ∘ F =ᶠ[𝓝 w] id := by
    filter_upwards [hopen_nbhd.mem_nhds ⟨hw, hx_ce, hfx_e₂⟩] with t ⟨ht₁, ht_ce, ht_e₂⟩
    change e₁ (c_e.symm (g (ch_e (e₂.symm (e₂ (e_map (e₁.symm t))))))) = t
    rw [e₂.left_inv ht_e₂]
    change e₁ (c_e.symm (c_e (e₁.symm t))) = t
    rw [c_e.left_inv ht_ce, e₁.right_inv ht₁]
  have hcomp :
      (fderiv ℝ L_left (F w)).comp (fderiv ℝ F w) =
        ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    rw [← fderiv_comp w hL_diff hF_diff, hev.fderiv_eq, fderiv_id]
  intro u v huv
  have h1 := congrArg (fderiv ℝ L_left (F w)) huv
  have hu := congrArg (fun M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ M u) hcomp
  have hv := congrArg (fun M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ M v) hcomp
  exact hu.symm.trans (h1.trans hv)

end HodgeConjecture.Cohomology

-- === BÖLÜM 4: SmoothProjectiveHodgePackage Kanonik Kähler Metriği ve Harmonik Paket ===

namespace HodgeConjecture.Cycles

open HodgeConjecture.Cohomology CategoryTheory Limits AlgebraicGeometry
open scoped Manifold ContDiff DirectSum

/-- **Dot-Notation `ProjectiveEmbedding.holomorphicImmersion`**:
Every projective closed immersion `e : X ↪ ℙ^N_ℂ` of a smooth scheme `X ⟶ Spec ℂ` of
dimension `d` induces a genuine `HolomorphicImmersion d e.ambientDim` from `X(ℂ)` into
`ℙ^N_ℂ(ℂ)`. -/
def ProjectiveEmbedding.holomorphicImmersion {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    @HolomorphicImmersion d e.ambientDim
      (ComplexPoints toSpecC) (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim))
      _ (smoothProjectiveChartedSpace d toSpecC) (smoothProjectiveIsManifold d toSpecC)
      _ (instChartedSpaceProjSpaceComplexPoints.{u} e.ambientDim)
      (instIsManifoldProjSpaceComplexPoints.{u} e.ambientDim) :=
  projectiveEmbedding_holomorphicImmersion e

namespace SmoothProjectiveHodgePackage

/-- **Canonical Complex Charted Space on EVERY `SmoothProjectiveHodgePackage`** (`X.chartedSpace`),
modelled on `Fin X.dim → ℂ` with ZERO free fields! -/
@[instance_reducible]
def chartedSpace (X : SmoothProjectiveHodgePackage.{u}) :
    ChartedSpace (Fin X.dim → ℂ) (ComplexPoints X.toSpecC) :=
  smoothProjectiveChartedSpace X.dim X.toSpecC

/-- **Canonical Holomorphic Complex Manifold Structure on EVERY `SmoothProjectiveHodgePackage`**
(`X.isManifold : IsManifold (𝓘(ℂ, Fin X.dim → ℂ)) ω (ComplexPoints X.toSpecC)`), ZERO free
fields! -/
theorem isManifold (X : SmoothProjectiveHodgePackage.{u}) :
    @IsManifold ℂ _ (Fin X.dim → ℂ) _ _ (Fin X.dim → ℂ) _ (𝓘(ℂ, Fin X.dim → ℂ)) ω
      (ComplexPoints X.toSpecC) _ X.chartedSpace :=
  smoothProjectiveIsManifold X.dim X.toSpecC

/-- **Canonical Holomorphic Projective Immersion `X(ℂ) ↪ ℙ^N_ℂ(ℂ)`** for EVERY
`X : SmoothProjectiveHodgePackage.{u}`! -/
def holomorphicEmbedding (X : SmoothProjectiveHodgePackage.{u}) :
    @HolomorphicImmersion X.dim X.projEmbedding.ambientDim
      (ComplexPoints X.toSpecC)
      (ComplexPoints (projSpaceToSpecC.{u} X.projEmbedding.ambientDim))
      _ X.chartedSpace X.isManifold
      _ (instChartedSpaceProjSpaceComplexPoints.{u} X.projEmbedding.ambientDim)
      (instIsManifoldProjSpaceComplexPoints.{u} X.projEmbedding.ambientDim) :=
  X.projEmbedding.holomorphicImmersion

/-- **Canonical Induced Fubini–Study Kähler Metric** on EVERY `X : SmoothProjectiveHodgePackage`
(ZERO free fields, ZERO extra hypotheses)! -/
def kahlerMetric (X : SmoothProjectiveHodgePackage.{u}) :
    @KahlerManifoldMetric X.dim (ComplexPoints X.toSpecC) _ X.chartedSpace X.isManifold :=
  letI := X.chartedSpace
  letI := X.isManifold
  X.holomorphicEmbedding.inducedKahlerMetric

/-- **Canonical `BigradedKahlerHarmonicPackage`** on EVERY `X : SmoothProjectiveHodgePackage`
(ZERO free fields, ZERO extra hypotheses)! -/
def bigradedHarmonicPackage (X : SmoothProjectiveHodgePackage.{u}) :
    BigradedKahlerHarmonicPackage.{u} :=
  letI := X.chartedSpace
  letI := X.isManifold
  X.holomorphicEmbedding.bigradedHarmonicPackage

/-- **Strict Positivity of the Canonical Kähler Volume Integral `∫_{X(ℂ)} ω^n / n! > 0`** for
EVERY `X : SmoothProjectiveHodgePackage`! -/
theorem kahlerVolume_integral_pos (X : SmoothProjectiveHodgePackage.{u}) :
    letI := X.chartedSpace
    letI := X.isManifold
    0 < (smoothManifoldIntegral X.dim (ComplexPoints X.toSpecC)
      X.holomorphicEmbedding.inducedVolumeForm).re := by
  let := X.chartedSpace
  let := X.isManifold
  have : Nonempty (ComplexPoints X.toSpecC) := X.nonempty_analyticSpace
  exact inducedVolumeForm_integral_pos X.holomorphicEmbedding

/-- **Universal Non-Vanishing of the Canonical de Rham Top-Degree Orientation Trace**:
For EVERY `X : SmoothProjectiveHodgePackage`,
`deRhamTraceTop X.dim (ComplexPoints X.toSpecC) ≠ 0`! -/
theorem deRhamTraceTop_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    letI := X.chartedSpace
    letI := X.isManifold
    deRhamTraceTop X.dim (ComplexPoints X.toSpecC) ≠ 0 := by
  let := X.chartedSpace
  let := X.isManifold
  intro h0
  have htr := LinearMap.congr_fun h0
    (deRhamClass X.holomorphicEmbedding.inducedVolumeForm
      X.holomorphicEmbedding.inducedVolumeForm_closed)
  rw [deRhamTraceTop_deRhamClass, LinearMap.zero_apply] at htr
  have hpos := X.kahlerVolume_integral_pos
  rw [htr, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Universal Even-Degree de Rham Cohomology Nontriviality**:
For EVERY `X : SmoothProjectiveHodgePackage` and EVERY `m ≤ X.dim`, `H^{2m}_{dR}(X(ℂ), ℂ)` is
provably nontrivial (represented by the nonzero harmonic `(m, m)`-form `ω^m`)! -/
theorem nontrivial_deRhamCohomology_even (X : SmoothProjectiveHodgePackage.{u})
    {m : ℕ} (hm : m ≤ X.dim) :
    letI := X.chartedSpace
    letI := X.isManifold
    Nontrivial (DeRhamCohomology X.dim (ComplexPoints X.toSpecC) (2 * m)) := by
  let := X.chartedSpace
  let := X.isManifold
  have : Nonempty (ComplexPoints X.toSpecC) := X.nonempty_analyticSpace
  exact HodgeConjecture.Cohomology.nontrivial_deRhamCohomology_even hm X.kahlerMetric

/-- **Universal Analytic Harmonic Hodge Decomposition**:
For EVERY `X : SmoothProjectiveHodgePackage` and EVERY degree `k : ℕ`, the harmonic `k`-forms on
`X(ℂ)` decompose as the internal direct sum of their harmonic `(p, k - p)` bidegree pieces! -/
theorem isInternal_harmonicBidegree (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    letI := X.chartedSpace
    letI := X.isManifold
    DirectSum.IsInternal (HarmonicBidegreeSubmodule X.kahlerMetric k) := by
  let := X.chartedSpace
  let := X.isManifold
  exact HodgeConjecture.Cohomology.isInternal_harmonicBidegree X.kahlerMetric k

end SmoothProjectiveHodgePackage

end HodgeConjecture.Cycles
