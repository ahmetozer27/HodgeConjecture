/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.SubvarietySmoothLocus
public import HodgeConjecture.Cohomology.RationalFundamentalClass

/-!
# Phase 24, Module 24B-1: Local Cohomology Vanishing, Thom Classes & Irreducible Cycle Class

This module (Part 1 of the 3-module Phase 24B split) constructs the canonical rational cycle class
`irreducibleCycleClass η hη` of EVERY irreducible closed subvariety `Z = closure {η}` of
codimension `p` in ANY smooth complex projective variety `X / Spec ℂ` of dimension `d`, directly
via local cohomology and complex-oriented Thom classes (without Hironaka resolution of
singularities):

1. **Relative Singular Chains, Homology, Exact Field Duality, Triple LES & Open MV**:
   - `SimplexFamily.RelativeChains`, `SimplexFamily.relativeBoundary`,
     `SimplexFamily.RelativeHomology`, `SimplexFamily.relativeCohomologyEquivDual`,
     `SimplexFamily.relativeHomology_exists_finite_subcover`, `SimplexFamily.openTripleSES`,
     and `SimplexFamily.relativeOpenMVSES`.
2. **Product-Box & Stratified Relative Vanishing (`j < 2c`)**:
   - `productBox_relativeCohomology_subsingleton`,
     `open_submanifold_relativeHomology_subsingleton`,
     `open_submanifold_relativeCohomology_subsingleton`,
     `submanifold_relativeCohomology_subsingleton`, and
     `zariskiClosed_relativeCohomology_subsingleton`.
3. **Singular-Locus Excision, Local Complex-Oriented `ℚ`-Thom Classes & Global Cycle Class**:
   - `subvariety_excision_singularLocus_equiv`, `stdBallThomClass`,
     `stdBallThomClass_eq_deRham`, `stdBallThomClass_relativeRatToSmoothSingular_ne_zero`,
     `stdBallThomClass_holomorphic_pullback`, `localSubmanifoldThomClass`,
     `localSubmanifoldThomClass_overlap_eq`, `subvarietyThomClass`, and `irreducibleCycleClass`.

Downstream Phase 24B modules built directly on this frozen `.olean`:
- **Module 24B-2 (`FiniteUnionPoincareDuality.lean`)**:
  `finiteChartConvexUnion_deRhamPoincareDuality` and
  `compactExtendByZero_deRham_surjective_compl_zariskiClosed`.
- **Module 24B-3 (`CompactSupportThomPairing.lean`)**:
  `subvarietySmoothChartedSpace`, `subvarietySmoothIsManifold`,
  `subvarietySmoothPullbackCompactForm`, and `irreducibleCycleClass_pairing_compactSupport`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open MeasureTheory TopologicalSpace Opposite Convexity
open scoped Manifold ContDiff BigOperators Matrix Simplicial TensorProduct

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Relative Singular Chains, Homology, Field Duality, Triple & Open MV Sequences ===

namespace SimplexFamily

section RelativeHomologyAndDuality

variable {M : Type u} [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K]

/-- Submodule of `K`-chains supported on simplices landing inside `A : Set M`. -/
def subsetChainSubmodule (A : Set M) (k : ℕ) : Submodule K (F.Simplex k →₀ K) :=
  Submodule.span K (Set.range fun σ : F.SubsetSimplex A k ↦ Finsupp.single σ.val (1 : K))

/-- Relative singular `k`-chains `C_k(M, A; K) = (F.Simplex k →₀ K) / C_k(A; K)`. -/
abbrev RelativeChains (A : Set M) (k : ℕ) : Type _ :=
  (F.Simplex k →₀ K) ⧸ F.subsetChainSubmodule K A k

/-- Boundary operator `∂_k : (F.Simplex (k + 1) →₀ K) →ₗ[K] (F.Simplex k →₀ K)`. -/
def chainBoundary (k : ℕ) : (F.Simplex (k + 1) →₀ K) →ₗ[K] (F.Simplex k →₀ K) :=
  Finsupp.lsum K fun σ ↦
    LinearMap.toSpanSingleton K (F.Simplex k →₀ K)
      (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) • Finsupp.single (F.face i σ) 1)

lemma chainBoundary_single (k : ℕ) (σ : F.Simplex (k + 1)) (c : K) :
    F.chainBoundary K k (Finsupp.single σ c) =
      c • ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) • Finsupp.single (F.face i σ) 1 := by
  simp [chainBoundary]

/-- Pairing of a `K`-cochain with a `K`-chain via `Finsupp.linearCombination`. -/
lemma linearCombination_chainBoundary (k : ℕ) (φ : F.Cochain K k)
    (c : F.Simplex (k + 1) →₀ K) :
    Finsupp.linearCombination K φ (F.chainBoundary K k c) =
      Finsupp.linearCombination K (F.coboundary K k φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single σ a =>
    rw [F.chainBoundary_single, map_smul, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    have hsum : ∑ i : Fin (k + 2),
        Finsupp.linearCombination K φ (((-1 : K) ^ i.val) • Finsupp.single (F.face i σ) 1) =
        F.coboundary K k φ σ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
    rw [hsum, smul_eq_mul]

lemma chainBoundary_sq (k : ℕ) (c : F.Simplex (k + 2) →₀ K) :
    F.chainBoundary K k (F.chainBoundary K (k + 1) c) = 0 := by
  classical
  ext τ
  rw [Finsupp.zero_apply]
  have h1 := F.linearCombination_chainBoundary K k (Pi.single τ (1 : K))
    (F.chainBoundary K (k + 1) c)
  rw [F.linearCombination_chainBoundary K (k + 1), F.coboundary_sq,
    Finsupp.linearCombination_zero, LinearMap.zero_apply] at h1
  have h2 : Finsupp.linearCombination K (Pi.single τ (1 : K))
      (F.chainBoundary K k (F.chainBoundary K (k + 1) c)) =
      (F.chainBoundary K k (F.chainBoundary K (k + 1) c)) τ := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    by_cases hτ : τ ∈ (F.chainBoundary K k (F.chainBoundary K (k + 1) c)).support
    · rw [Finset.sum_eq_single τ]
      · simp
      · intro σ _ hστ; simp [Pi.single_eq_of_ne hστ]
      · intro h; exact (h hτ).elim
    · rw [Finsupp.notMem_support_iff.mp hτ]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hne : σ ≠ τ := fun h ↦ hτ (h ▸ hσ)
      simp [Pi.single_eq_of_ne hne]
  exact h2.symm.trans h1

lemma chainBoundary_mem_subsetChainSubmodule (A : Set M) (k : ℕ)
    {c : F.Simplex (k + 1) →₀ K} (hc : c ∈ F.subsetChainSubmodule K A (k + 1)) :
    F.chainBoundary K k c ∈ F.subsetChainSubmodule K A k := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hx) hc
  rcases hx with ⟨σ, rfl⟩
  rw [F.chainBoundary_single, one_smul]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨F.subsetFace i σ, rfl⟩

/-- Relative boundary operator `∂_k : RelativeChains F K A (k + 1) →ₗ[K] RelativeChains F K A k`. -/
def relativeBoundary (A : Set M) (k : ℕ) :
    F.RelativeChains K A (k + 1) →ₗ[K] F.RelativeChains K A k :=
  Submodule.mapQ (F.subsetChainSubmodule K A (k + 1)) (F.subsetChainSubmodule K A k)
    (F.chainBoundary K k)
    (fun _ hc ↦ F.chainBoundary_mem_subsetChainSubmodule K A k hc)

lemma relativeBoundary_mk (A : Set M) (k : ℕ) (c : F.Simplex (k + 1) →₀ K) :
    F.relativeBoundary K A k (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (F.chainBoundary K k c) := rfl

lemma relativeBoundary_sq (A : Set M) (k : ℕ) (c : F.RelativeChains K A (k + 2)) :
    F.relativeBoundary K A k (F.relativeBoundary K A (k + 1) c) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk (F.chainBoundary K k (F.chainBoundary K (k + 1) z)) = 0
  rw [F.chainBoundary_sq, Submodule.Quotient.mk_zero]

/-- Relative `k`-cycles `Z_k(M, A; K) ≤ C_k(M, A; K)`. -/
def RelativeCycles (A : Set M) (k : ℕ) : Submodule K (F.RelativeChains K A k) :=
  match k with
  | 0 => ⊤
  | k' + 1 => LinearMap.ker (F.relativeBoundary K A k')

/-- Relative `k`-boundaries `B_k(M, A; K) ≤ Z_k(M, A; K)`. -/
def RelativeBoundaries (A : Set M) (k : ℕ) : Submodule K (F.RelativeCycles K A k) :=
  (LinearMap.range (F.relativeBoundary K A k)).comap (F.RelativeCycles K A k).subtype

/-- Relative singular homology `H_k(M, A; K) = Z_k(M, A; K) / B_k(M, A; K)`. -/
abbrev RelativeHomology (A : Set M) (k : ℕ) : Type _ :=
  F.RelativeCycles K A k ⧸ F.RelativeBoundaries K A k

/-- Canonical `K`-linear isomorphism `C^k(M, A; K) ≃ₗ[K] (C_k(M, A; K) →ₗ[K] K)`. -/
def relativeCochainsEquivDualChains (A : Set M) (k : ℕ) :
    F.RelativeCochains K A k ≃ₗ[K] (F.RelativeChains K A k →ₗ[K] K) where
  toFun φ :=
    Submodule.liftQ (F.subsetChainSubmodule K A k) (Finsupp.linearCombination K φ.val)
      (Submodule.span_le.mpr (by
        rintro _ ⟨σ, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
        exact φ.prop σ.val σ.prop))
  invFun f :=
    ⟨fun σ ↦ f (Submodule.Quotient.mk (Finsupp.single σ 1)), fun σ hσ ↦ by
      have hmem : Finsupp.single σ (1 : K) ∈ F.subsetChainSubmodule K A k :=
        Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩
      have h0 : (Submodule.Quotient.mk (Finsupp.single σ (1 : K)) : F.RelativeChains K A k) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      change f (Submodule.Quotient.mk (Finsupp.single σ 1)) = 0
      rw [h0, map_zero]⟩
  map_add' φ ψ := LinearMap.ext fun c ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Finsupp.linearCombination K (φ.val + ψ.val) z =
      Finsupp.linearCombination K φ.val z + Finsupp.linearCombination K ψ.val z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; ring
    | single σ a => simp [mul_add]
  map_smul' a φ := LinearMap.ext fun c ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Finsupp.linearCombination K (a • φ.val) z = a * Finsupp.linearCombination K φ.val z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
    | single σ b => simp [mul_left_comm]
  left_inv φ := Subtype.ext (funext fun σ ↦ by
    change Finsupp.linearCombination K φ.val (Finsupp.single σ 1) = φ.val σ
    rw [Finsupp.linearCombination_single, one_smul])
  right_inv f := LinearMap.ext fun c ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Finsupp.linearCombination K
        (fun σ ↦ f (Submodule.Quotient.mk (Finsupp.single σ 1))) z =
      f (Submodule.Quotient.mk z)
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, hx, hy, Submodule.Quotient.mk_add, map_add]
    | single σ a =>
      rw [Finsupp.linearCombination_single, ← map_smul, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]

lemma relativeCochainsEquivDualChains_mk (A : Set M) (k : ℕ)
    (φ : F.RelativeCochains K A k) (z : F.Simplex k →₀ K) :
    F.relativeCochainsEquivDualChains K A k φ (Submodule.Quotient.mk z) =
      Finsupp.linearCombination K φ.val z := rfl

lemma relativeCochainsEquivDualChains_coboundary (A : Set M) (k : ℕ)
    (φ : F.RelativeCochains K A k) (c : F.RelativeChains K A (k + 1)) :
    F.relativeCochainsEquivDualChains K A (k + 1) (F.relativeCoboundary K A k φ) c =
      F.relativeCochainsEquivDualChains K A k φ (F.relativeBoundary K A k c) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [F.relativeCochainsEquivDualChains_mk, F.relativeBoundary_mk,
    F.relativeCochainsEquivDualChains_mk]
  exact (F.linearCombination_chainBoundary K k φ.val z).symm

/-- **Exact Field Duality for Relative Singular Cohomology & Homology**:
over ANY field `K`, `H^k(M, A; K) ≃ₗ[K] (H_k(M, A; K) →ₗ[K] K)` canonically! -/
def relativeCohomologyEquivDual (A : Set M) (k : ℕ) :
    F.RelativeCohomology K A k ≃ₗ[K] (F.RelativeHomology K A k →ₗ[K] K) := by
  let evalCocycle : ((F.relativeCochainComplex K A).Z k) →ₗ[K] (F.RelativeHomology K A k →ₗ[K] K) :=
    { toFun := fun φ ↦
        let φ' : F.RelativeCochains K A k := φ.val
        Submodule.liftQ (F.RelativeBoundaries K A k)
          ((F.relativeCochainsEquivDualChains K A k φ').comp (F.RelativeCycles K A k).subtype)
          (by
            intro z hz
            rw [LinearMap.mem_ker]
            rcases hz with ⟨b, hb⟩
            have hzb : z.val = F.relativeBoundary K A k b := hb.symm
            change F.relativeCochainsEquivDualChains K A k φ' z.val = 0
            rw [hzb, ← F.relativeCochainsEquivDualChains_coboundary K A k φ' b,
              show F.relativeCoboundary K A k φ' = 0 from φ.prop, map_zero, LinearMap.zero_apply])
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun c ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        let φ₁' : F.RelativeCochains K A k := φ₁.val
        let φ₂' : F.RelativeCochains K A k := φ₂.val
        change F.relativeCochainsEquivDualChains K A k (φ₁' + φ₂') z.val =
          F.relativeCochainsEquivDualChains K A k φ₁' z.val +
            F.relativeCochainsEquivDualChains K A k φ₂' z.val
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun a φ ↦ LinearMap.ext fun c ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        let φ' : F.RelativeCochains K A k := φ.val
        change F.relativeCochainsEquivDualChains K A k (a • φ') z.val =
          a * F.relativeCochainsEquivDualChains K A k φ' z.val
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  let fwd : F.RelativeCohomology K A k →ₗ[K] (F.RelativeHomology K A k →ₗ[K] K) :=
    Submodule.liftQ ((F.relativeCochainComplex K A).B k) evalCocycle (by
      intro φ hφ
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      cases k with
      | zero =>
        rw [SimpleCochainComplex.B, Submodule.mem_bot] at hφ
        subst hφ; simp
      | succ k' =>
        rcases hφ with ⟨ψ, hψ⟩
        let φ' : F.RelativeCochains K A (k' + 1) := φ.val
        let ψ' : F.RelativeCochains K A k' := ψ
        have hφψ : φ' = F.relativeCoboundary K A k' ψ' := hψ.symm
        change F.relativeCochainsEquivDualChains K A (k' + 1) φ' z.val = 0
        rw [hφψ, F.relativeCochainsEquivDualChains_coboundary K A k' ψ' z.val,
          show F.relativeBoundary K A k' z.val = 0 from z.prop, map_zero])
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    let φ' : F.RelativeCochains K A k := φ.val
    have hvan : ∀ z : F.RelativeCycles K A k,
        F.relativeCochainsEquivDualChains K A k φ' z.val = 0 := fun z ↦
      LinearMap.congr_fun hx (Submodule.Quotient.mk z)
    cases k with
    | zero =>
      rw [SimpleCochainComplex.B, Submodule.mem_bot]
      apply Subtype.ext
      change φ' = 0
      apply (F.relativeCochainsEquivDualChains K A 0).injective
      rw [map_zero]
      apply LinearMap.ext; intro c
      exact hvan ⟨c, trivial⟩
    | succ k' =>
      let f := F.relativeCochainsEquivDualChains K A (k' + 1) φ'
      have hker : LinearMap.ker (F.relativeBoundary K A k') ≤ LinearMap.ker f := fun c hc ↦
        hvan ⟨c, hc⟩
      let gRange : LinearMap.range (F.relativeBoundary K A k') →ₗ[K] K :=
        (Submodule.liftQ (LinearMap.ker (F.relativeBoundary K A k')) f hker).comp
          (LinearMap.quotKerEquivRange (F.relativeBoundary K A k')).symm.toLinearMap
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (F.relativeBoundary K A k'))
      let g : F.RelativeChains K A k' →ₗ[K] K :=
        gRange.comp (Submodule.projectionOnto _ Q hQ)
      let ψ : F.RelativeCochains K A k' := (F.relativeCochainsEquivDualChains K A k').symm g
      refine ⟨ψ, ?_⟩
      change F.relativeCoboundary K A k' ψ = φ'
      apply (F.relativeCochainsEquivDualChains K A (k' + 1)).injective
      apply LinearMap.ext; intro c
      rw [F.relativeCochainsEquivDualChains_coboundary K A k' ψ c,
        LinearEquiv.apply_symm_apply]
      have hproj : Submodule.projectionOnto _ Q hQ (F.relativeBoundary K A k' c) =
          ⟨F.relativeBoundary K A k' c, ⟨c, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_left hQ ⟨F.relativeBoundary K A k' c, ⟨c, rfl⟩⟩
      change gRange (Submodule.projectionOnto _ Q hQ (F.relativeBoundary K A k' c)) = f c
      rw [hproj]
      dsimp only [gRange, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hsym : (LinearMap.quotKerEquivRange (F.relativeBoundary K A k')).symm
          ⟨F.relativeBoundary K A k' c, ⟨c, rfl⟩⟩ = Submodule.Quotient.mk c := by
        apply (LinearMap.quotKerEquivRange (F.relativeBoundary K A k')).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      rw [hsym]; rfl
  · intro L
    let Lcyc : F.RelativeCycles K A k →ₗ[K] K :=
      L.comp (Submodule.mkQ (F.RelativeBoundaries K A k))
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (F.RelativeCycles K A k)
    let g : F.RelativeChains K A k →ₗ[K] K := Lcyc.comp (Submodule.projectionOnto _ Q hQ)
    let φ : F.RelativeCochains K A k := (F.relativeCochainsEquivDualChains K A k).symm g
    have hφd : F.relativeCoboundary K A k φ = 0 := by
      apply (F.relativeCochainsEquivDualChains K A (k + 1)).injective
      rw [map_zero]
      apply LinearMap.ext; intro b
      rw [F.relativeCochainsEquivDualChains_coboundary K A k φ b, LinearEquiv.apply_symm_apply]
      have hcyc : F.relativeBoundary K A k b ∈ F.RelativeCycles K A k := by
        cases k with
        | zero => trivial
        | succ k' => exact F.relativeBoundary_sq K A k' b
      have hproj : Submodule.projectionOnto _ Q hQ (F.relativeBoundary K A k b) =
          ⟨F.relativeBoundary K A k b, hcyc⟩ :=
        Submodule.projectionOnto_apply_left hQ ⟨F.relativeBoundary K A k b, hcyc⟩
      change Lcyc (Submodule.projectionOnto _ Q hQ (F.relativeBoundary K A k b)) = 0
      rw [hproj]
      have hbd : (⟨F.relativeBoundary K A k b, hcyc⟩ : F.RelativeCycles K A k) ∈
          F.RelativeBoundaries K A k := ⟨b, rfl⟩
      change L (Submodule.Quotient.mk _) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hbd, map_zero]
    refine ⟨(F.relativeCochainComplex K A).mkClass φ hφd, ?_⟩
    apply LinearMap.ext; intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change F.relativeCochainsEquivDualChains K A k φ z.val = L (Submodule.Quotient.mk z)
    rw [LinearEquiv.apply_symm_apply]
    change Lcyc (Submodule.projectionOnto _ Q hQ z.val) = L (Submodule.Quotient.mk z)
    rw [Submodule.projectionOnto_apply_left hQ z]; rfl

lemma relativeCohomologyEquivDual_mk (A : Set M) (k : ℕ)
    (φ : (F.relativeCochainComplex K A).Z k) (z : F.RelativeCycles K A k) :
    F.relativeCohomologyEquivDual K A k (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) =
      F.relativeCochainsEquivDualChains K A k φ.val z.val := rfl

lemma relativeCohomology_subsingleton_iff_homology (A : Set M) (k : ℕ) :
    Subsingleton (F.RelativeCohomology K A k) ↔ Subsingleton (F.RelativeHomology K A k) := by
  constructor
  · intro h
    refine subsingleton_iff_forall_eq 0 |>.mpr fun c ↦ ?_
    by_contra hc
    let b := Module.Basis.ofVectorSpace K (F.RelativeHomology K A k)
    have hcoord : ∃ i, b.repr c i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : b.repr c = 0 := Finsupp.ext hall
      exact hc (b.repr.injective (h0.trans (LinearEquiv.map_zero b.repr).symm))
    obtain ⟨i, hi⟩ := hcoord
    let f : F.RelativeHomology K A k →ₗ[K] K := b.coord i
    have hf0 : f = 0 := (F.relativeCohomologyEquivDual K A k).symm.injective
      (Subsingleton.elim ((F.relativeCohomologyEquivDual K A k).symm f)
        ((F.relativeCohomologyEquivDual K A k).symm 0))
    exact hi (LinearMap.congr_fun hf0 c)
  · intro h
    exact (F.relativeCohomologyEquivDual K A k).injective.subsingleton

/-- Pushforward of a simplex from `F.restrictOpens U` to `F.restrictOpens V` for `U ≤ V`. -/
def restrictOpensLeSimplex {U V : Opens M} (hUV : U ≤ V) {k : ℕ}
    (τ : (F.restrictOpens U).Simplex k) : (F.restrictOpens V).Simplex k :=
  ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion hUV, continuous_inclusion hUV⟩)).app
      (op ⦋k⦌) τ.val, τ.prop⟩

/-- Pushforward of a simplex from `F.restrictOpens U` to `F`. -/
def openPushSimplex (U : Opens M) {k : ℕ} (τ : (F.restrictOpens U).Simplex k) : F.Simplex k :=
  ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌) τ.val,
    τ.prop⟩

lemma openPushSimplex_face (U : Opens M) {k : ℕ} (i : Fin (k + 2))
    (τ : (F.restrictOpens U).Simplex (k + 1)) :
    F.openPushSimplex U ((F.restrictOpens U).face i τ) = F.face i (F.openPushSimplex U τ) :=
  Subtype.ext rfl

/-- Pushforward of relative chains along an open inclusion `U ↪ M`. -/
def openPushforwardChain (U : Opens M) (k : ℕ) :
    ((F.restrictOpens U).Simplex k →₀ K) →ₗ[K] (F.Simplex k →₀ K) :=
  Finsupp.lsum K fun τ ↦
    LinearMap.toSpanSingleton K (F.Simplex k →₀ K) (Finsupp.single (F.openPushSimplex U τ) 1)

lemma openPushforwardChain_single (U : Opens M) (k : ℕ)
    (τ : (F.restrictOpens U).Simplex k) (a : K) :
    F.openPushforwardChain K U k (Finsupp.single τ a) =
      Finsupp.single (F.openPushSimplex U τ) a := by
  simp [openPushforwardChain]

lemma openPushforwardChain_boundary (U : Opens M) (k : ℕ)
    (c : (F.restrictOpens U).Simplex (k + 1) →₀ K) :
    F.openPushforwardChain K U k ((F.restrictOpens U).chainBoundary K k c) =
      F.chainBoundary K k (F.openPushforwardChain K U (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single τ a =>
    rw [(F.restrictOpens U).chainBoundary_single, map_smul, map_sum,
      F.openPushforwardChain_single, F.chainBoundary_single]
    refine congrArg (a • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, F.openPushforwardChain_single, F.openPushSimplex_face]

/-- Pushforward of relative chains `C_k(U, U ∩ A; K) →ₗ[K] C_k(M, A; K)`. -/
def openPushforwardRelativeChains (U : Opens M) (A : Set M) (k : ℕ) :
    (F.restrictOpens U).RelativeChains K (Subtype.val ⁻¹' A) k →ₗ[K] F.RelativeChains K A k :=
  Submodule.mapQ _ _ (F.openPushforwardChain K U k) (by
    intro c hc
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ Submodule.smul_mem _ a hx) hc
    rcases hx with ⟨τ, rfl⟩
    rw [Submodule.mem_comap, F.openPushforwardChain_single]
    have hrange : F.simplexRange (F.openPushSimplex U τ.val) ⊆ A :=
      (F.mem_simplexRange_iff _).mpr fun z ↦ τ.prop ⟨z, rfl⟩
    exact Submodule.subset_span ⟨⟨F.openPushSimplex U τ.val, hrange⟩, rfl⟩)

lemma openPushforwardRelativeChains_mk (U : Opens M) (A : Set M) (k : ℕ)
    (z : (F.restrictOpens U).Simplex k →₀ K) :
    F.openPushforwardRelativeChains K U A k (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (F.openPushforwardChain K U k z) := rfl

lemma openPushforwardRelativeChains_boundary (U : Opens M) (A : Set M) (k : ℕ)
    (c : (F.restrictOpens U).RelativeChains K (Subtype.val ⁻¹' A) (k + 1)) :
    F.openPushforwardRelativeChains K U A k ((F.restrictOpens U).relativeBoundary K _ k c) =
      F.relativeBoundary K A k (F.openPushforwardRelativeChains K U A (k + 1) c) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [(F.restrictOpens U).relativeBoundary_mk, F.openPushforwardRelativeChains_mk,
    F.openPushforwardRelativeChains_mk, F.relativeBoundary_mk, F.openPushforwardChain_boundary]

/-- Pushforward of relative homology `H_k(U, U ∩ A; K) →ₗ[K] H_k(M, A; K)`. -/
def openPushforwardRelativeHomology (U : Opens M) (A : Set M) (k : ℕ) :
    (F.restrictOpens U).RelativeHomology K (Subtype.val ⁻¹' A) k →ₗ[K]
      F.RelativeHomology K A k :=
  let onCyc : (F.restrictOpens U).RelativeCycles K (Subtype.val ⁻¹' A) k →ₗ[K]
      F.RelativeCycles K A k :=
    { toFun := fun z ↦ ⟨F.openPushforwardRelativeChains K U A k z.val, by
        cases k with
        | zero => trivial
        | succ k' =>
          change F.relativeBoundary K A k' (F.openPushforwardRelativeChains K U A (k' + 1) z.val) =
            0
          rw [← F.openPushforwardRelativeChains_boundary,
            show (F.restrictOpens U).relativeBoundary K _ k' z.val = 0 from z.prop, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.mapQ _ _ onCyc (by
    rintro z ⟨b, hb⟩
    refine ⟨F.openPushforwardRelativeChains K U A (k + 1) b, ?_⟩
    rw [← F.openPushforwardRelativeChains_boundary, hb]; rfl)

/-- Exact duality between `openPullbackRelative` and `openPushforwardRelativeHomology`. -/
lemma relativeCohomologyEquivDual_openPullback (U : Opens M) (A : Set M) (k : ℕ)
    (α : F.RelativeCohomology K A k)
    (c : (F.restrictOpens U).RelativeHomology K (Subtype.val ⁻¹' A) k) :
    (F.restrictOpens U).relativeCohomologyEquivDual K (Subtype.val ⁻¹' A) k
        (F.openPullbackRelative K U A k α) c =
      F.relativeCohomologyEquivDual K A k α (F.openPushforwardRelativeHomology K U A k c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ z.val
  let φ' : F.RelativeCochains K A k := φ.val
  let φU : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k :=
    (F.openPullbackRelativeHom K U A).f k φ'
  have hL : (F.restrictOpens U).relativeCohomologyEquivDual K (Subtype.val ⁻¹' A) k
      (F.openPullbackRelative K U A k (Submodule.Quotient.mk φ)) (Submodule.Quotient.mk z) =
      Finsupp.linearCombination K φU.val w := by
    change (F.restrictOpens U).relativeCochainsEquivDualChains K (Subtype.val ⁻¹' A) k φU z.val = _
    rw [← hw, (F.restrictOpens U).relativeCochainsEquivDualChains_mk]
  have hR : F.relativeCohomologyEquivDual K A k (Submodule.Quotient.mk φ)
      (F.openPushforwardRelativeHomology K U A k (Submodule.Quotient.mk z)) =
      Finsupp.linearCombination K φ'.val (F.openPushforwardChain K U k w) := by
    change F.relativeCochainsEquivDualChains K A k φ'
        (F.openPushforwardRelativeChains K U A k z.val) = _
    rw [← hw, F.openPushforwardRelativeChains_mk, F.relativeCochainsEquivDualChains_mk]
  rw [hL, hR]
  have hlin : ∀ u : (F.restrictOpens U).Simplex k →₀ K,
      Finsupp.linearCombination K φU.val u =
        Finsupp.linearCombination K φ'.val (F.openPushforwardChain K U k u) := fun u ↦ by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single τ a =>
      rw [F.openPushforwardChain_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]; rfl
  exact hlin w

/-- Compactness of the image of a single singular `k`-simplex. -/
lemma isCompact_simplexRange {k : ℕ} (σ : F.Simplex k) : IsCompact (F.simplexRange σ) := by
  rw [simplexRange, ← Set.image_univ]
  exact isCompact_univ.image (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val).continuous

/-- **Finite-Support Homology Theorem**: every relative homology class `c ∈ H_k(M, A; K)` lies in
the image of `openPushforwardRelativeHomology W A k` for some open `W : Opens M` containing the
compact union of simplex ranges of a finite representative! -/
theorem relativeHomology_mem_range_openPushforward_of_compact (A : Set M) (k : ℕ)
    (c : F.RelativeHomology K A k) :
    ∃ (C : Set M), IsCompact C ∧
      ∀ (W : Opens M), C ⊆ (W : Set M) →
        c ∈ LinearMap.range (F.openPushforwardRelativeHomology K W A k) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ z.val
  let C : Set M := ⋃ σ ∈ w.support, F.simplexRange σ
  have hC : IsCompact C := w.support.isCompact_biUnion fun σ _ ↦ F.isCompact_simplexRange σ
  refine ⟨C, hC, fun W hCW ↦ ?_⟩
  have hsuppW : ∀ σ ∈ w.support, F.simplexRange σ ⊆ (W : Set M) := fun σ hσ ↦
    (Set.subset_biUnion_of_mem hσ).trans hCW
  open Classical in
  let liftChain : (F.restrictOpens W).Simplex k →₀ K :=
    w.sum fun σ a ↦
      if h : F.simplexRange σ ⊆ (W : Set M) then
        Finsupp.single (F.subsetOpensSimplexEquiv W k ⟨σ, h⟩) a
      else 0
  have hpush_eq : F.openPushforwardChain K W k liftChain = w := by
    dsimp only [liftChain]
    rw [Finsupp.sum, map_sum]
    have hterm : ∀ σ ∈ w.support,
        F.openPushforwardChain K W k
          (if h : F.simplexRange σ ⊆ (W : Set M) then
            Finsupp.single (F.subsetOpensSimplexEquiv W k ⟨σ, h⟩) (w σ)
          else 0) = Finsupp.single σ (w σ) := fun σ hσ ↦ by
      rw [dite_eq_left_of_eq_true (eq_true (hsuppW σ hσ)), F.openPushforwardChain_single]
      refine congrArg (fun s ↦ Finsupp.single s (w σ)) ?_
      exact Subtype.ext (pushforward_liftSimplexToOpens σ.val _)
    rw [Finset.sum_congr rfl hterm]
    exact Finsupp.sum_single w
  have hcycW : (Submodule.Quotient.mk liftChain :
      (F.restrictOpens W).RelativeChains K (Subtype.val ⁻¹' A) k) ∈
      (F.restrictOpens W).RelativeCycles K (Subtype.val ⁻¹' A) k := by
    cases k with
    | zero => trivial
    | succ k' =>
      change Submodule.Quotient.mk ((F.restrictOpens W).chainBoundary K k' liftChain) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hbdM : F.chainBoundary K k' w ∈ F.subsetChainSubmodule K A k' := by
        have h0 : F.relativeBoundary K A k' z.val = 0 := z.prop
        rw [← hw, F.relativeBoundary_mk, Submodule.Quotient.mk_eq_zero] at h0
        exact h0
      have hbd_push : F.openPushforwardChain K W k'
          ((F.restrictOpens W).chainBoundary K k' liftChain) = F.chainBoundary K k' w := by
        rw [F.openPushforwardChain_boundary, hpush_eq]
      have hmemA : ∀ τ ∈ ((F.restrictOpens W).chainBoundary K k' liftChain).support,
          (F.restrictOpens W).simplexRange τ ⊆ Subtype.val ⁻¹' A := by
        intro τ hτ
        let σM : F.Simplex k' := F.openPushSimplex W τ
        have hne : (F.chainBoundary K k' w) σM ≠ 0 := by
          rw [← hbd_push]
          have hcoeff : ∀ (u : (F.restrictOpens W).Simplex k' →₀ K),
              (F.openPushforwardChain K W k' u) σM = u τ := fun u ↦ by
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
            | single τ' a =>
              rw [F.openPushforwardChain_single, Finsupp.single_apply, Finsupp.single_apply]
              by_cases h : τ' = τ
              · subst h; simp [σM]
              · have hneM : F.openPushSimplex W τ' ≠ σM := fun heq ↦ h (by
                  apply Subtype.ext
                  apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k'⦌)).injective
                  ext t
                  exact congrArg (fun s : F.Simplex k' ↦
                    (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k'⦌) s.val) t) heq)
                simp [h, hneM]
          rw [hcoeff]
          exact Finsupp.mem_support_iff.mp hτ
        have hσM_A : F.simplexRange σM ⊆ A := by
          by_contra hnot
          let φ : F.RelativeCochains K A k' :=
            ⟨fun σ ↦ if σ = σM then 1 else 0, fun σ hσ ↦ by
              simp only [ite_eq_right_iff, one_ne_zero, imp_false]
              rintro rfl; exact hnot hσ⟩
          have h0 : F.relativeCochainsEquivDualChains K A k' φ
              (Submodule.Quotient.mk (F.chainBoundary K k' w)) = 0 := by
            rw [(Submodule.Quotient.mk_eq_zero _).mpr hbdM, map_zero]
          have hval : F.relativeCochainsEquivDualChains K A k' φ
              (Submodule.Quotient.mk (F.chainBoundary K k' w)) = (F.chainBoundary K k' w) σM := by
            rw [F.relativeCochainsEquivDualChains_mk, Finsupp.linearCombination_apply, Finsupp.sum]
            rw [Finset.sum_eq_single σM]
            · simp [φ]
            · intro σ _ hne'; simp [φ, hne']
            · intro hnotMem; exact (hnotMem (Finsupp.mem_support_iff.mpr hne)).elim
          exact hne (hval.symm.trans h0)
        rw [(F.restrictOpens W).mem_simplexRange_iff]
        intro t
        exact hσM_A ⟨t, rfl⟩
      rw [← Finsupp.sum_single ((F.restrictOpens W).chainBoundary K k' liftChain)]
      rw [Finsupp.sum]
      refine Submodule.sum_mem _ fun τ hτ ↦ ?_
      have hsm : Finsupp.single τ (((F.restrictOpens W).chainBoundary K k' liftChain) τ) =
          (((F.restrictOpens W).chainBoundary K k' liftChain) τ) • Finsupp.single τ 1 := by simp
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨τ, hmemA τ hτ⟩, rfl⟩)
  refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk liftChain, hcycW⟩, ?_⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
  congr 1; apply Subtype.ext
  change F.openPushforwardRelativeChains K W A k (Submodule.Quotient.mk liftChain) = z.val
  rw [F.openPushforwardRelativeChains_mk, hpush_eq, hw]

/-- Finite-subcover corollary for any open cover `{U_i}_{i ∈ ι}` of `M`. -/
theorem relativeHomology_exists_finite_subcover {ι : Type*} (U : ι → Opens M)
    (hU : ⨆ i, U i = ⊤) (A : Set M) (k : ℕ) (c : F.RelativeHomology K A k) :
    ∃ s : Finset ι,
      c ∈ LinearMap.range (F.openPushforwardRelativeHomology K (s.sup U) A k) := by
  obtain ⟨C, hC, hW⟩ := F.relativeHomology_mem_range_openPushforward_of_compact K A k c
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen)
    (fun x _ ↦ by
      have hx : x ∈ (⨆ i, U i : Opens M) := by rw [hU]; trivial
      simpa [Opens.mem_iSup] using hx)
  refine ⟨s, hW (s.sup U) fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact (Finset.le_sup (f := U) hi) hxi

end RelativeHomologyAndDuality

-- === SECTION 1B: Open Subset Triple Short Exact Sequence & Open Cover Relative Mayer–Vietoris ===

section OpenTripleAndRelativeOpenMV

variable {M : Type u} [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K]

/-- **Open-Subset Triple Short Exact Sequence**:
for ANY open `U : Opens M` and subset `A ⊆ U`:
`0 → C^*(M, U; K) → C^*(M, A; K) → C^*(U, Subtype.val ⁻¹' A; K) → 0`. -/
def openTripleSES (U : Opens M) {A : Set M} (hAU : A ⊆ (U : Set M)) :
    SimpleCochainSES (F.relativeCochainComplex K (U : Set M))
      (F.relativeCochainComplex K A)
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A)) where
  i := F.relativeMonoHom K hAU
  p := F.openPullbackRelativeHom K U A
  i_inj _ φ₁ φ₂ hEq := Subtype.ext (congrArg (fun x : F.RelativeCochains K A _ ↦ x.val) hEq)
  p_surj k ψ := by
    open Classical in
    let φval : F.Cochain K k := fun σ ↦
      if h : F.simplexRange σ ⊆ (U : Set M) then
        ψ.val (F.subsetOpensSimplexEquiv U k ⟨σ, h⟩)
      else 0
    have hφA : ∀ σ : F.Simplex k, F.simplexRange σ ⊆ A → φval σ = 0 := fun σ hσ ↦ by
      have hσU : F.simplexRange σ ⊆ (U : Set M) := hσ.trans hAU
      dsimp only [φval]; rw [dite_eq_left_of_eq_true (eq_true hσU)]
      refine ψ.prop _ ?_
      rw [(F.restrictOpens U).mem_simplexRange_iff]
      intro z
      change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
        (liftSimplexToOpens σ.val _)) z).val ∈ A
      dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]
      exact hσ ⟨z, rfl⟩
    refine ⟨⟨φval, hφA⟩, Subtype.ext (funext fun τ ↦ ?_)⟩
    have hτU : F.simplexRange
        ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋k⦌) τ.val, τ.prop⟩ ⊆ (U : Set M) :=
      (F.mem_simplexRange_iff _).mpr fun z ↦
        ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z).prop
    change (if h : _ then ψ.val _ else 0) = ψ.val τ
    rw [dite_eq_left_of_eq_true (eq_true hτU)]
    exact congrArg ψ.val (Subtype.ext (liftSimplexToOpens_pushforward τ.val _))
  exact k φ := by
    constructor
    · intro h0
      refine ⟨⟨φ.val, fun σ hσ ↦ ?_⟩, rfl⟩
      let τ := F.subsetOpensSimplexEquiv U k ⟨σ, hσ⟩
      have hτ := congrFun (congrArg Subtype.val h0) τ
      have hpush : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋k⦌) τ.val, τ.prop⟩ : F.Simplex k) = σ :=
        Subtype.ext (pushforward_liftSimplexToOpens σ.val _)
      rwa [show ((F.openPullbackRelativeHom K U A).f k φ).val τ = φ.val σ by
        change φ.val _ = φ.val σ; rw [hpush]] at hτ
    · rintro ⟨ψ, rfl⟩
      apply Subtype.ext; funext τ
      exact ψ.prop _ ((F.mem_simplexRange_iff _).mpr fun z ↦
        ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z).prop)

/-- If `H^k(M, U; K) = 0` and `H^{k+1}(M, U; K) = 0`, then `openPullbackRelative U A k` is a
linear isomorphism `H^k(M, A; K) ≃ₗ[K] H^k(U, Subtype.val ⁻¹' A; K)`! -/
theorem openPullbackRelative_bijective_of_subsingleton (U : Opens M) {A : Set M}
    (hAU : A ⊆ (U : Set M)) (k : ℕ)
    [Subsingleton (F.RelativeCohomology K (U : Set M) k)]
    [Subsingleton (F.RelativeCohomology K (U : Set M) (k + 1))] :
    Function.Bijective (F.openPullbackRelative K U A k) := by
  let S := F.openTripleSES K U hAU
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := (S.exact_i_p k x).mp hx
    rw [← hy, Subsingleton.elim y 0, map_zero]
  · intro y
    exact (S.exact_p_δ k y).mp (Subsingleton.elim _ _)

/-- If `H^k(M, U; K) = 0` and `H^k(U, U ∩ A; K) = 0`, then `H^k(M, A; K) = 0`! -/
theorem relativeCohomology_subsingleton_of_openTriple (U : Opens M) {A : Set M}
    (hAU : A ⊆ (U : Set M)) (k : ℕ)
    [Subsingleton (F.RelativeCohomology K (U : Set M) k)]
    [Subsingleton ((F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' A) k)] :
    Subsingleton (F.RelativeCohomology K A k) := by
  let S := F.openTripleSES K U hAU
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  have hp0 : S.p.cohom k x = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := (S.exact_i_p k x).mp hp0
  rw [← hy, Subsingleton.elim y 0, map_zero]

/-- `(U, V)`-small `k`-cochains vanishing on all simplices landing in `A : Set M`. -/
def SmallRelativeToACochains (U V : Opens M) (A : Set M) (k : ℕ) :
    Submodule K (F.SmallCochain K U V k) where
  carrier := { φ | ∀ σ : F.SmallSimplex U V k, F.simplexRange σ.val ⊆ A → φ σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' {φ ψ} hφ hψ σ hσ := by
    change φ σ + ψ σ = 0; rw [hφ σ hσ, hψ σ hσ, add_zero]
  smul_mem' c {φ} hφ σ hσ := by
    change c * φ σ = 0; rw [hφ σ hσ, mul_zero]

/-- Cochain complex of `(U, V)`-small cochains relative to `A : Set M`. -/
def smallRelativeToAComplex (U V : Opens M) (A : Set M) : SimpleCochainComplex K where
  obj k := F.SmallRelativeToACochains K U V A k
  d k :=
    { toFun := fun φ ↦ ⟨F.smallCoboundary K U V k φ.val, fun σ hσ ↦ by
        change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F.smallFace i σ) = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [φ.prop (F.smallFace i σ) ((F.simplexRange_face_subset i σ.val).trans hσ), mul_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (F.smallCoboundary K U V k) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (F.smallCoboundary K U V k) _ _) }
  d_comp_d k φ := Subtype.ext (F.smallCoboundary_sq K U V k φ.val)

/-- Restriction `C^*(M, A; K) → C^*_{small(U, V)}(M, A; K)`. -/
def smallRelativeToARestrictHom (U V : Opens M) (A : Set M) :
    SimpleCochainHom (F.relativeCochainComplex K A) (F.smallRelativeToAComplex K U V A) where
  f k :=
    { toFun := fun φ ↦ ⟨F.smallRestrict K U V k φ.val, fun σ hσ ↦ φ.prop σ.val hσ⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- When `A : Opens M` is open and `U ⊔ V = ⊤`, `C^*(M, A; K) → C^*_{small(U,V)}(M, A; K)`
induces cohomology isomorphisms in ALL degrees (via Five Lemma on `relativePairSES` +
`smallRestrictCohom_bijective` on `M` and on `A`)! -/
theorem smallRelativeToARestrict_bijective {U V : Opens M} (hUV : U ⊔ V = ⊤) (A : Opens M)
    (k : ℕ) :
    Function.Bijective ((F.smallRelativeToARestrictHom K U V (A : Set M)).cohom k) := by
  let UA : Opens A := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let VA : Opens A := ⟨Subtype.val ⁻¹' (V : Set M), V.isOpen.preimage continuous_subtypeVal⟩
  have hUVA : UA ⊔ VA = ⊤ := by
    apply Opens.ext; ext ⟨x, hx⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    have hxUV : x ∈ (U ⊔ V : Opens M) := by rw [hUV]; trivial
    exact hxUV
  let FA := F.restrictOpens A
  let pushA (m : ℕ) (τ : FA.SmallSimplex UA VA m) : F.SmallSimplex U V m :=
    ⟨⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
        (op ⦋m⦌) τ.val.val, τ.val.prop⟩, by
      rcases τ.prop with hU | hV
      · exact Or.inl fun z ↦ hU z
      · exact Or.inr fun z ↦ hV z⟩
  let smallToSmallA : SimpleCochainHom (F.smallCochainComplex K U V)
      (FA.smallCochainComplex K UA VA) :=
    { f := fun m ↦
        { toFun := fun φ τ ↦ φ (pushA m τ)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  let smallSES : SimpleCochainSES (F.smallRelativeToAComplex K U V (A : Set M))
      (F.smallCochainComplex K U V) (FA.smallCochainComplex K UA VA) :=
    { i := { f := fun m ↦ (F.SmallRelativeToACochains K U V (A : Set M) m).subtype,
             comm := fun _ _ ↦ rfl }
      p := smallToSmallA
      i_inj := fun _ ↦ Subtype.val_injective
      p_surj := fun m ψ ↦ by
        open Classical in
        refine ⟨fun σ ↦
          if hA : F.simplexRange σ.val ⊆ (A : Set M) then
            ψ ⟨F.subsetOpensSimplexEquiv A m ⟨σ.val, hA⟩, by
              rcases σ.prop with hU | hV
              · refine Or.inl fun z ↦ ?_
                change ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋m⦌)
                  (liftSimplexToOpens σ.val.val _)) z).val ∈ U
                dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hU z
              · refine Or.inr fun z ↦ ?_
                change ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋m⦌)
                  (liftSimplexToOpens σ.val.val _)) z).val ∈ V
                dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hV z⟩
          else 0, funext fun τ ↦ ?_⟩
        have hA : F.simplexRange (pushA m τ).val ⊆ (A : Set M) :=
          (F.mem_simplexRange_iff _).mpr fun z ↦
            ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋m⦌) τ.val.val) z).prop
        change (if h : _ then ψ _ else 0) = ψ τ
        rw [dite_eq_left_of_eq_true (eq_true hA)]
        exact congrArg ψ (Subtype.ext (Subtype.ext (liftSimplexToOpens_pushforward τ.val.val _)))
      exact := fun m φ ↦ by
        constructor
        · intro h0
          refine ⟨⟨φ, fun σ hσ ↦ ?_⟩, rfl⟩
          let τ : FA.SmallSimplex UA VA m :=
            ⟨F.subsetOpensSimplexEquiv A m ⟨σ.val, hσ⟩, by
              rcases σ.prop with hU | hV
              · refine Or.inl fun z ↦ ?_
                change ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋m⦌)
                  (liftSimplexToOpens σ.val.val _)) z).val ∈ U
                dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hU z
              · refine Or.inr fun z ↦ ?_
                change ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋m⦌)
                  (liftSimplexToOpens σ.val.val _)) z).val ∈ V
                dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hV z⟩
          have hτ : φ (pushA m τ) = 0 := congrFun h0 τ
          have hpush : pushA m τ = σ :=
            Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val _))
          rwa [hpush] at hτ
        · rintro ⟨ψ, rfl⟩
          funext τ
          exact ψ.prop _ ((F.mem_simplexRange_iff _).mpr fun z ↦
            ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋m⦌) τ.val.val) z).prop) }
  let γHom : SimpleCochainHom (F.subsetCochainComplex K (A : Set M))
      (FA.smallCochainComplex K UA VA) :=
    { f := fun m ↦ ((FA.smallRestrictCochainHom K UA VA).f m).comp
        ((F.subsetToOpensCochainHom K A).f m)
      comm := fun m φ ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          (FA.smallRestrictCochainHom K UA VA).comm, (F.subsetToOpensCochainHom K A).comm] }
  let mor : SimpleCochainSESMorphism (F.relativePairSES K (A : Set M)) smallSES :=
    { α := F.smallRelativeToARestrictHom K U V (A : Set M)
      β := F.smallRestrictCochainHom K U V
      γ := γHom
      comm_i := fun _ _ ↦ rfl
      comm_p := fun m φ ↦ funext fun τ ↦ rfl }
  refine mor.bijective_of_sides (F.smallRestrictCochainHom_cohom_bijective K hUV) (fun m ↦ ?_) k
  have hfac : mor.γ.cohom m =
      ((FA.smallRestrictCochainHom K UA VA).cohom m).comp
        (F.subsetOpensCohomEquiv K A m).toLinearMap := by
    apply LinearMap.ext; intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
  rw [hfac]
  exact (FA.smallRestrictCochainHom_cohom_bijective K hUVA m).comp
    (F.subsetOpensCohomEquiv K A m).bijective

/-- **Open-Cover Relative Mayer–Vietoris Short Exact Sequence**:
`0 → C^*_{small(U,V)}(M, A) → C^*(U, U∩A) × C^*(V, V∩A) → C^*(U∩V, U∩V∩A) → 0`
for ANY opens `U, V : Opens M` and ANY `A : Set M`! -/
def relativeOpenMVSES (U V : Opens M) (A : Set M) :
    SimpleCochainSES (F.smallRelativeToAComplex K U V A)
      (((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A)).prod
        ((F.restrictOpens V).relativeCochainComplex K (Subtype.val ⁻¹' A)))
      ((F.restrictOpens (U ⊓ V)).relativeCochainComplex K (Subtype.val ⁻¹' A)) where
  i :=
    { f := fun k ↦
        { toFun := fun φ ↦
            (⟨fun τ ↦ φ.val (F.pushLeftSmall U V τ), fun τ hτ ↦
                φ.prop _ ((F.mem_simplexRange_iff _).mpr fun z ↦ hτ ⟨z, rfl⟩)⟩,
             ⟨fun τ ↦ φ.val (F.pushRightSmall U V τ), fun τ hτ ↦
                φ.prop _ ((F.mem_simplexRange_iff _).mpr fun z ↦ hτ ⟨z, rfl⟩)⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  p :=
    { f := fun k ↦
        { toFun := fun pair ↦
            let a : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k := pair.1
            let b : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := pair.2
            ⟨fun τ ↦
                a.val (F.restrictOpensLeSimplex (inf_le_left : U ⊓ V ≤ U) τ) -
                  b.val (F.restrictOpensLeSimplex (inf_le_right : U ⊓ V ≤ V) τ),
              fun τ hτ ↦ by
                have h1 : a.val (F.restrictOpensLeSimplex (inf_le_left : U ⊓ V ≤ U) τ) = 0 :=
                  a.prop _ (((F.restrictOpens U).mem_simplexRange_iff _).mpr
                    fun z ↦ hτ ⟨z, rfl⟩)
                have h2 : b.val (F.restrictOpensLeSimplex (inf_le_right : U ⊓ V ≤ V) τ) = 0 :=
                  b.prop _ (((F.restrictOpens V).mem_simplexRange_iff _).mpr
                    fun z ↦ hτ ⟨z, rfl⟩)
                change a.val _ - b.val _ = 0
                rw [h1, h2, sub_self]⟩
          map_add' := fun p₁ p₂ ↦ Subtype.ext (funext fun τ ↦ by
            let a₁ : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k := p₁.1
            let b₁ : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := p₁.2
            let a₂ : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k := p₂.1
            let b₂ : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := p₂.2
            change (a₁.val _ + a₂.val _) - (b₁.val _ + b₂.val _) =
              (a₁.val _ - b₁.val _) + (a₂.val _ - b₂.val _)
            ring)
          map_smul' := fun c pair ↦ Subtype.ext (funext fun τ ↦ by
            let a : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k := pair.1
            let b : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := pair.2
            change c * a.val _ - c * b.val _ = c * (a.val _ - b.val _)
            ring) }
      comm := fun k pair ↦ Subtype.ext (funext fun τ ↦ by
        let a : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k := pair.1
        let b : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := pair.2
        change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
            (a.val (F.restrictOpensLeSimplex inf_le_left
                ((F.restrictOpens (U ⊓ V)).face i τ)) -
             b.val (F.restrictOpensLeSimplex inf_le_right
                ((F.restrictOpens (U ⊓ V)).face i τ))) =
          (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
            a.val ((F.restrictOpens U).face i (F.restrictOpensLeSimplex inf_le_left τ))) -
          (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
            b.val ((F.restrictOpens V).face i (F.restrictOpensLeSimplex inf_le_right τ)))
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_sub]; rfl) }
  i_inj := fun k φ₁ φ₂ hEq ↦ by
    apply Subtype.ext; funext σ
    rcases σ.prop with hU | hV
    · let τ : (F.restrictOpens U).Simplex k :=
        ⟨liftSimplexToOpens σ.val.val hU, by
          change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
      have hL : φ₁.val (F.pushLeftSmall U V τ) = φ₂.val (F.pushLeftSmall U V τ) :=
        congrFun (congrArg Subtype.val (congrArg Prod.fst hEq)) τ
      have hpush : F.pushLeftSmall U V τ = σ :=
        Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val hU))
      rwa [hpush] at hL
    · let τ : (F.restrictOpens V).Simplex k :=
        ⟨liftSimplexToOpens σ.val.val hV, by
          change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
      have hR : φ₁.val (F.pushRightSmall U V τ) = φ₂.val (F.pushRightSmall U V τ) :=
        congrFun (congrArg Subtype.val (congrArg Prod.snd hEq)) τ
      have hpush : F.pushRightSmall U V τ = σ :=
        Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val hV))
      rwa [hpush] at hR
  p_surj := fun k γ ↦ by
    open Classical in
    let αval : (F.restrictOpens U).Cochain K k := fun τ ↦
      if hV : ∀ z, ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z).val ∈ V then
        have hUV : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
            (F.openPushSimplex U τ).val) z ∈ (U ⊓ V : Opens M) := fun z ↦
          ⟨((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z).prop, hV z⟩
        γ.val ⟨liftSimplexToOpens (F.openPushSimplex U τ).val hUV, by
          change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact τ.prop⟩
      else 0
    have hαA : ∀ τ : (F.restrictOpens U).Simplex k,
        (F.restrictOpens U).simplexRange τ ⊆ Subtype.val ⁻¹' A → αval τ = 0 := fun τ hτ ↦ by
      dsimp only [αval]
      split_ifs with hV
      · refine γ.prop _ ?_
        rw [(F.restrictOpens (U ⊓ V)).mem_simplexRange_iff]
        intro z
        change ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌)
          (liftSimplexToOpens _ _)) z).val ∈ A
        dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]
        exact hτ ⟨z, rfl⟩
      · rfl
    refine ⟨(⟨αval, hαA⟩, 0), Subtype.ext (funext fun τ ↦ ?_)⟩
    change αval (F.restrictOpensLeSimplex inf_le_left τ) - 0 = γ.val τ
    rw [sub_zero]
    have hV : ∀ z, ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
        (F.restrictOpensLeSimplex inf_le_left τ).val) z).val ∈ V := fun z ↦
      ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌) τ.val) z).prop.2
    dsimp only [αval]; rw [dite_eq_left_of_eq_true (eq_true hV)]
    refine congrArg γ.val (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌)).injective
    ext z
    change ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌)
      (liftSimplexToOpens _ _)) z).val = _
    dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; rfl
  exact := fun k pair ↦ by
    open Classical in
    rcases pair with ⟨α, β⟩
    let α' : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k := α
    let β' : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := β
    constructor
    · intro h0
      have hEqUV : ∀ τ : (F.restrictOpens (U ⊓ V)).Simplex k,
          α'.val (F.restrictOpensLeSimplex inf_le_left τ) =
            β'.val (F.restrictOpensLeSimplex inf_le_right τ) := fun τ ↦
        sub_eq_zero.mp (congrFun (congrArg Subtype.val h0) τ)
      let φval : F.SmallCochain K U V k := fun σ ↦
        if hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ U then
          α'.val ⟨liftSimplexToOpens σ.val.val hU, by
            change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
        else
          have hV : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ V :=
            σ.prop.resolve_left hU
          β'.val ⟨liftSimplexToOpens σ.val.val hV, by
            change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
      have hφA : ∀ σ : F.SmallSimplex U V k, F.simplexRange σ.val ⊆ A → φval σ = 0 := fun σ hσ ↦ by
        dsimp only [φval]
        split_ifs with hU
        · refine α'.prop _ (((F.restrictOpens U).mem_simplexRange_iff _).mpr fun z ↦ ?_)
          change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
            (liftSimplexToOpens σ.val.val hU)) z).val ∈ A
          dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hσ ⟨z, rfl⟩
        · refine β'.prop _ (((F.restrictOpens V).mem_simplexRange_iff _).mpr fun z ↦ ?_)
          change ((TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌)
            (liftSimplexToOpens σ.val.val _)) z).val ∈ A
          dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hσ ⟨z, rfl⟩
      refine ⟨⟨φval, hφA⟩, Prod.ext (Subtype.ext (funext fun τ ↦ ?_))
        (Subtype.ext (funext fun τ ↦ ?_))⟩
      · have hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
            (F.pushLeftSmall U V τ).val.val) z ∈ U := fun z ↦
          ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z).prop
        change (if h : _ then α'.val _ else β'.val _) = α'.val τ
        rw [dite_eq_left_of_eq_true (eq_true hU)]
        exact congrArg α'.val (Subtype.ext (liftSimplexToOpens_pushforward τ.val hU))
      · change (if h : _ then α'.val _ else β'.val _) = β'.val τ
        split_ifs with hU
        · have hUV : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
              (F.pushRightSmall U V τ).val.val) z ∈ (U ⊓ V : Opens M) := fun z ↦
            ⟨hU z, ((TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌) τ.val) z).prop⟩
          let τUV : (F.restrictOpens (U ⊓ V)).Simplex k :=
            ⟨liftSimplexToOpens (F.pushRightSmall U V τ).val.val hUV, by
              change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact τ.prop⟩
          have h1 : (⟨liftSimplexToOpens (F.pushRightSmall U V τ).val.val hU, by
                change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact τ.prop⟩ :
              (F.restrictOpens U).Simplex k) = F.restrictOpensLeSimplex inf_le_left τUV := by
            apply Subtype.ext
            apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
            ext z
            change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
              (liftSimplexToOpens _ hU)) z).val =
              ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌)
                (liftSimplexToOpens _ hUV)) z).val
            dsimp only [liftSimplexToOpens]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
          have h2 : F.restrictOpensLeSimplex inf_le_right τUV = τ := by
            apply Subtype.ext
            apply (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌)).injective
            ext z
            change ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌)
              (liftSimplexToOpens _ hUV)) z).val = _
            dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; rfl
          rw [h1, hEqUV τUV, h2]
        · exact congrArg β'.val (Subtype.ext (liftSimplexToOpens_pushforward τ.val _))
    · rintro ⟨φ, hφ⟩
      rcases Prod.mk.inj hφ with ⟨hαeq, hβeq⟩
      apply Subtype.ext; funext τ
      have heq : F.pushLeftSmall U V (F.restrictOpensLeSimplex inf_le_left τ) =
          F.pushRightSmall U V (F.restrictOpensLeSimplex inf_le_right τ) :=
        Subtype.ext (Subtype.ext rfl)
      have h1 : α'.val (F.restrictOpensLeSimplex inf_le_left τ) =
          φ.val (F.pushLeftSmall U V (F.restrictOpensLeSimplex inf_le_left τ)) :=
        (congrFun (congrArg Subtype.val hαeq) _).symm
      have h2 : β'.val (F.restrictOpensLeSimplex inf_le_right τ) =
          φ.val (F.pushRightSmall U V (F.restrictOpensLeSimplex inf_le_right τ)) :=
        (congrFun (congrArg Subtype.val hβeq) _).symm
      change α'.val _ - β'.val _ = 0
      rw [h1, h2, heq, sub_self]

/-- **Open-Cover Relative Mayer–Vietoris Vanishing**: if `U ⊔ V = ⊤` and `A : Opens M` is open,
and `H^k(U, U∩A) = 0`, `H^k(V, V∩A) = 0`, and (when `k = m + 1`) `H^m(U∩V, U∩V∩A) = 0`, then
`H^k(M, A) = 0`! -/
theorem relativeOpenMV_subsingleton {U V : Opens M} (hUV : U ⊔ V = ⊤) (A : Opens M) (k : ℕ)
    [Subsingleton ((F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)]
    [Subsingleton ((F.restrictOpens V).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)]
    (hInter : ∀ m, k = m + 1 → Subsingleton
      ((F.restrictOpens (U ⊓ V)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m)) :
    Subsingleton (F.RelativeCohomology K (A : Set M) k) := by
  have hbij := F.smallRelativeToARestrict_bijective K hUV A k
  have hSmSub : Subsingleton ((F.smallRelativeToAComplex K U V (A : Set M)).H k) := by
    let S := F.relativeOpenMVSES K U V (A : Set M)
    have hProdSub : Subsingleton
        ((((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' (A : Set M))).prod
          ((F.restrictOpens V).relativeCochainComplex K (Subtype.val ⁻¹' (A : Set M)))).H k) :=
      (SimpleCochainComplex.prodCohomEquiv _ _ k).injective.subsingleton
    refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
    cases k with
    | zero =>
      exact S.i_cohom_zero_injective (Subsingleton.elim _ _)
    | succ m =>
      have := hInter m rfl
      have hi0 : S.i.cohom (m + 1) x = 0 := Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := (S.exact_δ_i m x).mp hi0
      rw [← hy, Subsingleton.elim y 0, map_zero]
  exact hbij.1.subsingleton

/-- **Open-Cover Relative Mayer–Vietoris Gluing (Existence & Uniqueness)**:
if `U ⊔ V = ⊤`, `A : Opens M` is open, and `H^{k-1}(U∩V, U∩V∩A) = 0` (when `k = m + 1`), then
any pair `(α, β)` with `p(α, β) = 0` glues to a **UNIQUE** global class `τ ∈ H^k(M, A)`! -/
theorem relativeOpenMV_gluing {U V : Opens M} (hUV : U ⊔ V = ⊤) (A : Opens M) (k : ℕ)
    (hInter : ∀ m, k = m + 1 → Subsingleton
      ((F.restrictOpens (U ⊓ V)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m))
    (α : (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)
    (β : (F.restrictOpens V).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)
    (hagree :
      ((F.relativeOpenMVSES K U V (A : Set M)).p.cohom k)
        ((SimpleCochainComplex.prodCohomEquiv _ _ k).symm (α, β)) = 0) :
    ∃! τ : F.RelativeCohomology K (A : Set M) k,
      F.openPullbackRelative K U (A : Set M) k τ = α ∧
      F.openPullbackRelative K V (A : Set M) k τ = β := by
  let S := F.relativeOpenMVSES K U V (A : Set M)
  let eSmall := LinearEquiv.ofBijective
    ((F.smallRelativeToARestrictHom K U V (A : Set M)).cohom k)
    (F.smallRelativeToARestrict_bijective K hUV A k)
  let eProd := SimpleCochainComplex.prodCohomEquiv
    ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' (A : Set M)))
    ((F.restrictOpens V).relativeCochainComplex K (Subtype.val ⁻¹' (A : Set M))) k
  have hcomp_eq : ∀ τ : F.RelativeCohomology K (A : Set M) k,
      eProd (S.i.cohom k (eSmall τ)) =
        (F.openPullbackRelative K U (A : Set M) k τ,
         F.openPullbackRelative K V (A : Set M) k τ) := fun τ ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
    refine Prod.ext ?_ ?_
    · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
    · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
  have hi_inj : Function.Injective (S.i.cohom k) := by
    cases k with
    | zero => exact S.i_cohom_zero_injective
    | succ m =>
      have := hInter m rfl
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy⟩ := (S.exact_δ_i m x).mp hx
      rw [← hy, Subsingleton.elim y 0, map_zero]
  obtain ⟨u, hu⟩ := (S.exact_i_p k (eProd.symm (α, β))).mp hagree
  refine ⟨eSmall.symm u, ?_, ?_⟩
  · have h := hcomp_eq (eSmall.symm u)
    rw [eSmall.apply_symm_apply, hu, eProd.apply_symm_apply] at h
    exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
  · rintro τ ⟨hτU, hτV⟩
    apply eSmall.injective
    rw [eSmall.apply_symm_apply]
    apply hi_inj
    apply eProd.injective
    rw [hcomp_eq τ, hτU, hτV, hu, eProd.apply_symm_apply]

/-- Injectivity form of `relativeOpenMV_gluing`: two classes in `H^k(M, A)` agreeing on `U` and `V`
are equal whenever `H^{k-1}(U∩V, U∩V∩A) = 0`. -/
theorem relativeOpenMV_ext {U V : Opens M} (hUV : U ⊔ V = ⊤) (A : Opens M) (k : ℕ)
    (hInter : ∀ m, k = m + 1 → Subsingleton
      ((F.restrictOpens (U ⊓ V)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m))
    {τ₁ τ₂ : F.RelativeCohomology K (A : Set M) k}
    (hU : F.openPullbackRelative K U (A : Set M) k τ₁ =
      F.openPullbackRelative K U (A : Set M) k τ₂)
    (hV : F.openPullbackRelative K V (A : Set M) k τ₁ =
      F.openPullbackRelative K V (A : Set M) k τ₂) :
    τ₁ = τ₂ := by
  let S := F.relativeOpenMVSES K U V (A : Set M)
  let eSmall := LinearEquiv.ofBijective
    ((F.smallRelativeToARestrictHom K U V (A : Set M)).cohom k)
    (F.smallRelativeToARestrict_bijective K hUV A k)
  let eProd := SimpleCochainComplex.prodCohomEquiv
    ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' (A : Set M)))
    ((F.restrictOpens V).relativeCochainComplex K (Subtype.val ⁻¹' (A : Set M))) k
  have hcomp_eq : ∀ τ : F.RelativeCohomology K (A : Set M) k,
      eProd (S.i.cohom k (eSmall τ)) =
        (F.openPullbackRelative K U (A : Set M) k τ,
         F.openPullbackRelative K V (A : Set M) k τ) := fun τ ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
    refine Prod.ext ?_ ?_
    · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
    · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
  have hi_inj : Function.Injective (S.i.cohom k) := by
    cases k with
    | zero => exact S.i_cohom_zero_injective
    | succ m =>
      have := hInter m rfl
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy⟩ := (S.exact_δ_i m x).mp hx
      rw [← hy, Subsingleton.elim y 0, map_zero]
  apply eSmall.injective; apply hi_inj; apply eProd.injective
  rw [hcomp_eq τ₁, hcomp_eq τ₂, hU, hV]

end OpenTripleAndRelativeOpenMV

end SimplexFamily

-- === SECTION 2: Product Box, Submanifold & Stratified Relative Cohomology Vanishing ===

section ProductBoxAndStratifiedVanishing

/-- Canonical `ℚ`-linear equivalence between `((contSimplexFamily M).cochainComplex ℚ).H k`
and `RationalSingularCohomology (TopCat.of M) k`. -/
def contCohomEquivRationalSingular (M : Type u) [TopologicalSpace M] (k : ℕ) :
    ((contSimplexFamily M).cochainComplex ℚ).H k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of M) k :=
  (singularCohomologyGroupEquivFamily M k).symm.trans
    (singularCohomologyEquivRational (TopCat.of M) k)

/-- Relative cohomology vanishes identically when the relative subset is `Set.univ`. -/
lemma SimplexFamily.relativeCohomology_subsingleton_univ {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (k : ℕ) :
    Subsingleton (F.RelativeCohomology K Set.univ k) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk z = Submodule.Quotient.mk 0
  congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
  exact z.val.prop σ (Set.subset_univ _)

/-- Relative cohomology vanishes identically on an empty space. -/
lemma SimplexFamily.relativeCohomology_subsingleton_isEmpty {M : Type u} [TopologicalSpace M]
    [IsEmpty M] (F : SimplexFamily M) (K : Type*) [Field K] (A : Set M) (k : ℕ) :
    Subsingleton (F.RelativeCohomology K A k) := by
  have hA : A = Set.univ := Set.eq_univ_of_forall fun x ↦ IsEmpty.elim ‹IsEmpty M› x
  rw [hA]
  exact F.relativeCohomology_subsingleton_univ K k

/-- Homeomorphism invariance of continuous relative singular cohomology `H^k(M, A; K)`. -/
def contRelativeCohomologyEquivOfHomeomorph {M₁ M₂ : Type u} [TopologicalSpace M₁]
    [TopologicalSpace M₂] (K : Type*) [Field K] (e : M₁ ≃ₜ M₂) {A₁ : Set M₁} {A₂ : Set M₂}
    (hA : ∀ x, x ∈ A₁ ↔ e x ∈ A₂) (k : ℕ) :
    (contSimplexFamily M₂).RelativeCohomology K A₂ k ≃ₗ[K]
      (contSimplexFamily M₁).RelativeCohomology K A₁ k :=
  let f : SimplexFamilyMap (contSimplexFamily M₁) (contSimplexFamily M₂) :=
    SimplexFamilyMap.ofContinuous e e.continuous
  let g : SimplexFamilyMap (contSimplexFamily M₂) (contSimplexFamily M₁) :=
    SimplexFamilyMap.ofContinuous e.symm e.symm.continuous
  have hfA : Set.MapsTo f.toFun A₁ A₂ := fun x hx ↦ (hA x).mp hx
  have hgA : Set.MapsTo g.toFun A₂ A₁ := fun y hy ↦ (hA (e.symm y)).mpr (by simpa using hy)
  LinearEquiv.ofLinearMap
    ((f.pullbackRelativeHom K hfA).cohom k)
    ((g.pullbackRelativeHom K hgA).cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      refine congrArg z.val.val (Subtype.ext ?_)
      apply (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋k⦌)).injective
      ext t; exact e.symm_apply_apply _)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      refine congrArg z.val.val (Subtype.ext ?_)
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋k⦌)).injective
      ext t; exact e.apply_symm_apply _)

/-- Smooth diffeomorphism invariance of smooth-singular relative cohomology. -/
def smoothRelativeCohomologyEquivOfDiffeo {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (g : RealSmoothMap E₂ E₁ M₂ M₁)
    (hfg : ∀ x, g.toFun (f.toFun x) = x) (hgf : ∀ y, f.toFun (g.toFun y) = y)
    {A₁ : Set M₁} {A₂ : Set M₂} (hA : ∀ x, x ∈ A₁ ↔ f.toFun x ∈ A₂) (k : ℕ) :
    (smoothSimplexFamily E₂ M₂).RelativeCohomology ℂ A₂ k ≃ₗ[ℂ]
      (smoothSimplexFamily E₁ M₁).RelativeCohomology ℂ A₁ k :=
  let Ff := SimplexFamilyMap.ofRealSmooth f
  let Fg := SimplexFamilyMap.ofRealSmooth g
  have hfA : Set.MapsTo Ff.toFun A₁ A₂ := fun x hx ↦ (hA x).mp hx
  have hgA : Set.MapsTo Fg.toFun A₂ A₁ := fun y hy ↦ (hA (g.toFun y)).mpr (by rw [hgf]; exact hy)
  LinearEquiv.ofLinearMap
    ((Ff.pullbackRelativeHom ℂ hfA).cohom k)
    ((Fg.pullbackRelativeHom ℂ hgA).cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      refine congrArg z.val.val (Subtype.ext ?_)
      apply (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋k⦌)).injective
      ext t; exact hfg _)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      refine congrArg z.val.val (Subtype.ext ?_)
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋k⦌)).injective
      ext t; exact hgf _)

/-- Canonical `K`-linear constant 0-cocycle map `K →ₗ[K] H^0(F; K)`. -/
private def constZeroFamilyCohom {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (K : Type*) [Field K] : K →ₗ[K] (F.cochainComplex K).H 0 where
  toFun c := Submodule.Quotient.mk ⟨fun _ ↦ c, by
    change (F.cochainComplex K).d 0 (fun _ ↦ c) = 0
    funext σ; change ∑ i : Fin 2, ((-1 : K) ^ i.val) * c = 0
    rw [Fin.sum_univ_two]; norm_num⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Helper: `constZeroFamilyCohom` on `puncturedRn (n + 2)` over `ℚ` is bijective! -/
private lemma constZeroRat_puncturedRn_bijective (n : ℕ) :
    Function.Bijective
      (constZeroFamilyCohom (contSimplexFamily (puncturedRn.{u} (n + 2))) ℚ) := by
  have : Nonempty (puncturedRn.{u} (n + 2)) :=
    ⟨⟨ULift.up (Pi.single 0 (1 : ℝ)), fun h ↦ by have := congrFun h 0; simp at this⟩⟩
  have hinj : Function.Injective
      (constZeroFamilyCohom (contSimplexFamily (puncturedRn.{u} (n + 2))) ℚ) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    change Submodule.Quotient.mk _ = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero, SimpleCochainComplex.B, Submodule.mem_bot] at hq
    obtain ⟨x₀⟩ := ‹Nonempty (puncturedRn.{u} (n + 2))›
    let σ₀ : (contSimplexFamily (puncturedRn.{u} (n + 2))).Simplex 0 :=
      ⟨(TopCat.toSSetObjEquiv (TopCat.of _) (op ⦋0⦌)).symm (ContinuousMap.const _ x₀), trivial⟩
    exact congrFun (congrArg Subtype.val hq) σ₀
  -- Dimension count via complexification: `ℂ ⊗[ℚ] H^0 ≃ₗ[ℂ] ℂ`, so `finrank_ℚ H^0 = 1`!
  let V := ((contSimplexFamily (puncturedRn.{u} (n + 2))).cochainComplex ℚ).H 0
  let eC : Complexification V ≃ₗ[ℂ] ℂ :=
    (LinearEquiv.baseChange ℚ ℂ _ _ (contCohomEquivRationalSingular _ 0)).trans
      ((LinearEquiv.ofBijective _
          (puncturedRn_singularToSmoothSingular_bijective.{u} (n + 1) 0)).trans
        (LinearEquiv.ofBijective _ (puncturedRn_smooth_cohom_props.{u} n).1).symm)
  classical
  let b := Module.Basis.ofVectorSpace ℚ V
  let bC := (b.baseChange ℂ).map eC
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex ℚ V) :=
    Module.Finite.finite_basis bC
  have hfinV : Module.Finite ℚ V := Module.Finite.of_basis b
  have hfr : Module.finrank ℚ V = 1 := by
    rw [Module.finrank_eq_nat_card_basis b, ← Module.finrank_eq_nat_card_basis bC,
      Module.finrank_self]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_self, hfr])).mp hinj⟩

/-- Bijectivity of `constZeroFamilyCohom` from any `K`-linear isomorphism `H^0(F; K) ≃ₗ[K] K`
when `F` has at least one `0`-simplex. -/
private lemma constZeroFamilyCohom_bijective_of_equiv {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (h0 : Nonempty (F.Simplex 0))
    (e : (F.cochainComplex K).H 0 ≃ₗ[K] K) :
    Function.Bijective (constZeroFamilyCohom F K) := by
  have hinj : Function.Injective (constZeroFamilyCohom F K) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    change Submodule.Quotient.mk _ = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero, SimpleCochainComplex.B, Submodule.mem_bot] at hq
    exact congrFun (congrArg Subtype.val hq) h0.some
  have : Module.Finite K ((F.cochainComplex K).H 0) := Module.Finite.equiv e.symm
  have hfr : Module.finrank K ((F.cochainComplex K).H 0) = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_self, hfr])).mp hinj⟩

/-- Smooth squared `L²`-norm on `Fin q → ℂ`: `∑ i, Complex.normSq (y i)`. -/
def complexSqNorm {q : ℕ} (y : Fin q → ℂ) : ℝ :=
  ∑ i : Fin q, Complex.normSq (y i)

lemma contDiff_complexSqNorm (q : ℕ) : ContDiff ℝ ∞ (complexSqNorm (q := q)) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hi : ContDiff ℝ ∞ (fun y : Fin q → ℂ ↦ y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℂ) i).contDiff
  have heq : (fun y : Fin q → ℂ ↦ Complex.normSq (y i)) =
      fun y ↦ (Complex.reCLM (y i)) ^ 2 + (Complex.imCLM (y i)) ^ 2 := funext fun y ↦ by
    simp [Complex.normSq_apply, sq]
  rw [heq]
  exact ((Complex.reCLM.contDiff.comp hi).pow 2).add ((Complex.imCLM.contDiff.comp hi).pow 2)

lemma complexSqNorm_nonneg {q : ℕ} (y : Fin q → ℂ) : 0 ≤ complexSqNorm y :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

lemma norm_sq_le_complexSqNorm {q : ℕ} (y : Fin q → ℂ) :
    ‖y‖ ^ 2 ≤ complexSqNorm y := by
  rw [Pi.norm_def]
  have hle : ∀ i : Fin q, ‖y i‖ ^ 2 ≤ complexSqNorm y := fun i ↦ by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (y j)) (Finset.mem_univ i)
  by_cases hq : (Finset.univ : Finset (Fin q)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hq fun i : Fin q ↦ ‖y i‖₊
    rw [hi]; exact hle i
  · rw [Finset.not_nonempty_iff_eq_empty.mp hq, Finset.sup_empty]
    simp [complexSqNorm_nonneg]

/-- Smooth homotopy equivalence between `U₁ × (U₂ \ {0})` and `puncturedRn (2 * q)` for ANY
open convex `U₁ ⊆ ℂ^{d-q}` (`x₀ ∈ U₁`) and open convex `U₂ ⊆ ℂ^q` (`0 ∈ U₂`, `q = q' + 1`). -/
private def productConvexPunctured_homotopyEquiv {d q' : ℕ}
    {U₁ : Set (Fin (d - (q' + 1)) → ℂ)} {U₂ : Set (Fin (q' + 1) → ℂ)}
    (hU₁_open : IsOpen U₁) (hU₁_conv : Convex ℝ U₁) {x₀ : Fin (d - (q' + 1)) → ℂ} (hx₀ : x₀ ∈ U₁)
    (hU₂_open : IsOpen U₂) (hU₂_conv : Convex ℝ U₂) (h0U₂ : (0 : Fin (q' + 1) → ℂ) ∈ U₂) :
    let q := q' + 1
    let E := (Fin (d - q) → ℂ) × (Fin q → ℂ)
    let P_punc : Opens (ULift.{u} E) :=
      ⟨{p | p.down.1 ∈ U₁ ∧ p.down.2 ∈ U₂ ∧ p.down.2 ≠ 0},
        ((hU₁_open.preimage continuous_fst).inter
          ((hU₂_open.preimage continuous_snd).inter
            (isClosed_singleton.isOpen_compl.preimage continuous_snd))).preimage
          continuous_uliftDown⟩
    RealSmoothHomotopyEquiv E (Fin (2 * q) → ℝ) P_punc (puncturedRn.{u} (2 * q)) :=
  let q := q' + 1
  let E := (Fin (d - q) → ℂ) × (Fin q → ℂ)
  let P_punc : Opens (ULift.{u} E) :=
    ⟨{p | p.down.1 ∈ U₁ ∧ p.down.2 ∈ U₂ ∧ p.down.2 ≠ 0},
      ((hU₁_open.preimage continuous_fst).inter
        ((hU₂_open.preimage continuous_snd).inter
          (isClosed_singleton.isOpen_compl.preimage continuous_snd))).preimage
        continuous_uliftDown⟩
  let hε := Metric.isOpen_iff.mp hU₂_open 0 h0U₂
  let ε : ℝ := hε.choose
  have hε_pos : 0 < ε := hε.choose_spec.1
  have hε_sub : Metric.ball (0 : Fin q → ℂ) ε ⊆ U₂ := hε.choose_spec.2
  -- Smooth radial contraction factor `s(y) = (ε / 2) / √(ε² + ‖y‖₂²) ∈ (0, 1/2]`:
  let s : (Fin q → ℂ) → ℝ := fun y ↦ (ε / 2) / Real.sqrt (ε ^ 2 + complexSqNorm y)
  have hden_pos : ∀ y, 0 < ε ^ 2 + complexSqNorm y := fun y ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hε_pos) (complexSqNorm_nonneg y)
  have hs_pos : ∀ y, 0 < s y := fun y ↦
    div_pos (half_pos hε_pos) (Real.sqrt_pos.mpr (hden_pos y))
  have hs_le_half : ∀ y, s y ≤ 1 / 2 := fun y ↦ by
    dsimp only [s]
    have hge : ε ≤ Real.sqrt (ε ^ 2 + complexSqNorm y) :=
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε_pos.le).symm
        _ ≤ Real.sqrt (ε ^ 2 + complexSqNorm y) :=
          Real.sqrt_le_sqrt (by linarith [complexSqNorm_nonneg y])
    have hsqrt_pos : 0 < Real.sqrt (ε ^ 2 + complexSqNorm y) := lt_of_lt_of_le hε_pos hge
    rw [div_le_div_iff₀ hsqrt_pos zero_lt_two]; linarith
  have hs_ball : ∀ y, s y • y ∈ Metric.ball (0 : Fin q → ℂ) ε := fun y ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos y).le]
    have hsqrt_pos : 0 < Real.sqrt (ε ^ 2 + complexSqNorm y) := Real.sqrt_pos.mpr (hden_pos y)
    have hny_lt : ‖y‖ < Real.sqrt (ε ^ 2 + complexSqNorm y) := by
      have hsq : ‖y‖ ^ 2 < ε ^ 2 + complexSqNorm y := by
        linarith [sq_pos_of_pos hε_pos, norm_sq_le_complexSqNorm y]
      rw [← Real.sqrt_sq (norm_nonneg y)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    dsimp only [s]
    calc (ε / 2) / Real.sqrt (ε ^ 2 + complexSqNorm y) * ‖y‖
        < (ε / 2) / Real.sqrt (ε ^ 2 + complexSqNorm y) * Real.sqrt (ε ^ 2 + complexSqNorm y) :=
          mul_lt_mul_of_pos_left hny_lt (div_pos (half_pos hε_pos) hsqrt_pos)
      _ = ε / 2 := div_mul_cancel₀ _ hsqrt_pos.ne'
      _ < ε := half_lt_self hε_pos
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.div
      ((contDiff_const.add (contDiff_complexSqNorm q)).sqrt fun y ↦ (hden_pos y).ne')
      fun y ↦ (Real.sqrt_pos.mpr (hden_pos y)).ne'
  let toPunc : RealSmoothMap E (Fin (2 * q) → ℝ) P_punc (puncturedRn.{u} (2 * q)) :=
    RealSmoothMap.ofULiftOpen (fun p : E ↦ (realCoordEquiv q).symm p.2)
      (fun p h0 ↦ p.prop.2.2 ((realCoordEquiv q).symm.injective (h0.trans (map_zero _).symm)))
      ((realCoordEquiv q).symm.contDiff.comp contDiff_snd).contDiffOn
  let fromPunc : RealSmoothMap (Fin (2 * q) → ℝ) E (puncturedRn.{u} (2 * q)) P_punc :=
    RealSmoothMap.ofULiftOpen
      (fun v : Fin (2 * q) → ℝ ↦ (x₀, s (realCoordEquiv q v) • realCoordEquiv q v))
      (fun v ↦
        have hv : realCoordEquiv q v.val.down ≠ 0 := fun h0 ↦
          v.prop ((realCoordEquiv q).injective (h0.trans (map_zero _).symm))
        ⟨hx₀, hε_sub (hs_ball _), smul_ne_zero (hs_pos _).ne' hv⟩)
      (contDiff_const.prodMk
        ((hs_cd.comp (realCoordEquiv q).contDiff).smul (realCoordEquiv q).contDiff)).contDiffOn
  { toFun := toPunc
    invFun := fromPunc
    left_inv := RealSmoothHomotopy.ofULiftOpen
      (fun t (p : E) ↦
        (x₀ + Real.smoothTransition t • (p.1 - x₀),
         ((1 - Real.smoothTransition t) * s p.2 + Real.smoothTransition t) • p.2))
      (fun t p ↦ by
        have ht0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
        have ht1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
        have h1 : x₀ + Real.smoothTransition t • (p.val.down.1 - x₀) ∈ U₁ := by
          have hEq : x₀ + Real.smoothTransition t • (p.val.down.1 - x₀) =
              (1 - Real.smoothTransition t) • x₀ + Real.smoothTransition t • p.val.down.1 := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [hEq]
          exact hU₁_conv hx₀ p.prop.1 (sub_nonneg.mpr ht1) ht0 (by ring)
        let c := (1 - Real.smoothTransition t) * s p.val.down.2 + Real.smoothTransition t
        have hc_pos : 0 < c := by
          dsimp only [c]
          have := hs_pos p.val.down.2
          rcases eq_or_lt_of_le ht1 with h1 | hlt
          · rw [h1]; linarith
          · have : 0 < (1 - Real.smoothTransition t) * s p.val.down.2 :=
              mul_pos (sub_pos.mpr hlt) this
            linarith
        have hc_le : c ≤ 1 := by
          dsimp only [c]
          have := hs_le_half p.val.down.2
          nlinarith
        have h2 : c • p.val.down.2 ∈ U₂ := by
          have hEq : c • p.val.down.2 = (1 - c) • (0 : Fin q → ℂ) + c • p.val.down.2 := by
            rw [smul_zero, zero_add]
          rw [hEq]
          exact hU₂_conv h0U₂ p.prop.2.1 (sub_nonneg.mpr hc_le) hc_pos.le (by ring)
        exact ⟨h1, h2, smul_ne_zero hc_pos.ne' p.prop.2.2⟩)
      ((contDiff_const.add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
            ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).prodMk
        ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
            (hs_cd.comp (contDiff_snd.comp contDiff_snd))).add
            (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
          (contDiff_snd.comp contDiff_snd))).contDiffOn
      (fun p ↦ Prod.ext (by
        change x₀ + Real.smoothTransition 0 • _ = x₀
        rw [Real.smoothTransition.zero, zero_smul, add_zero])
        (by
          change ((1 - Real.smoothTransition 0) * s _ + Real.smoothTransition 0) • _ =
            s ((realCoordEquiv q) ((realCoordEquiv q).symm p.val.down.2)) •
              (realCoordEquiv q) ((realCoordEquiv q).symm p.val.down.2)
          rw [Real.smoothTransition.zero, sub_zero, one_mul, add_zero,
            (realCoordEquiv q).apply_symm_apply]))
      (fun p ↦ Prod.ext (by
        change x₀ + Real.smoothTransition 1 • (p.val.down.1 - x₀) = p.val.down.1
        rw [Real.smoothTransition.one, one_smul, add_sub_cancel])
        (by
          change ((1 - Real.smoothTransition 1) * s _ + Real.smoothTransition 1) • _ = _
          rw [Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_smul]; rfl))
    right_inv := RealSmoothHomotopy.ofULiftOpen
      (fun t (v : Fin (2 * q) → ℝ) ↦
        ((1 - Real.smoothTransition t) * s (realCoordEquiv q v) + Real.smoothTransition t) • v)
      (fun t v ↦ by
        have ht0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
        have ht1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
        have hc_pos : 0 < (1 - Real.smoothTransition t) * s (realCoordEquiv q v.val.down) +
            Real.smoothTransition t := by
          have := hs_pos (realCoordEquiv q v.val.down)
          rcases eq_or_lt_of_le ht1 with h1 | hlt
          · rw [h1]; linarith
          · have : 0 < (1 - Real.smoothTransition t) * s (realCoordEquiv q v.val.down) :=
              mul_pos (sub_pos.mpr hlt) this
            linarith
        exact smul_ne_zero hc_pos.ne' v.prop)
      ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          (hs_cd.comp ((realCoordEquiv q).contDiff.comp contDiff_snd))).add
          (Real.smoothTransition.contDiff.comp contDiff_fst)).smul contDiff_snd).contDiffOn
      (fun v ↦ by
        change ((1 - Real.smoothTransition 0) * s _ + Real.smoothTransition 0) • v.val.down =
          (realCoordEquiv q).symm (s (realCoordEquiv q v.val.down) • realCoordEquiv q v.val.down)
        rw [Real.smoothTransition.zero, sub_zero, one_mul, add_zero, map_smul,
          (realCoordEquiv q).symm_apply_apply])
      (fun v ↦ by
        change ((1 - Real.smoothTransition 1) * s _ + Real.smoothTransition 1) • v.val.down =
          v.val.down
        rw [Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_smul]) }

/-- **Product-Convex Relative Vanishing (`j < 2 * q`, BOTH `ℚ`-singular and `ℂ`-smooth-singular)**:
for ANY product of open convex sets `U₁ × U₂ ⊆ ℂ^{d-q} × ℂ^q` and ANY `j < 2 * q`, both
`H^j(U₁ × U₂, U₁ × (U₂ \ {0}); ℚ)` and `H^j_{sm}(U₁ × U₂, U₁ × (U₂ \ {0}); ℂ)` vanish! -/
theorem productConvex_relativeCohomology_subsingleton {d q : ℕ}
    {U₁ : Set (Fin (d - q) → ℂ)} {U₂ : Set (Fin q → ℂ)}
    (hU₁_open : IsOpen U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_open : IsOpen U₂) (hU₂_conv : Convex ℝ U₂)
    {j : ℕ} (hj : j < 2 * q) :
    let E := (Fin (d - q) → ℂ) × (Fin q → ℂ)
    let P : Opens (ULift.{u} E) :=
      ⟨{p | p.down.1 ∈ U₁ ∧ p.down.2 ∈ U₂},
        ((hU₁_open.preimage continuous_fst).inter
          (hU₂_open.preimage continuous_snd)).preimage continuous_uliftDown⟩
    let A : Set P := {w | w.val.down.2 ≠ 0}
    Subsingleton ((contSimplexFamily P).RelativeCohomology ℚ A j) ∧
    Subsingleton ((smoothSimplexFamily E P).RelativeCohomology ℂ A j) := by
  intro E P A
  cases q with
  | zero => omega
  | succ q' =>
    by_cases hne : U₁.Nonempty ∧ (0 : Fin (q' + 1) → ℂ) ∈ U₂
    · rcases hne with ⟨⟨x₀, hx₀⟩, h0U₂⟩
      -- Star-shaped contractibility of `P`:
      have hP_star : IsStarShaped ⟨ULift.up ⁻¹' (P : Set (ULift.{u} E)),
          P.isOpen.preimage continuous_uliftUp⟩ (x₀, 0) :=
        isStarShaped_of_convex (hU₁_conv.prod hU₂_conv) ⟨hx₀, h0U₂⟩
      let eP := uliftStarShapedHomotopyEquiv.{u} P (x₀, 0) hP_star
      have hP_sm_0 : Function.Bijective (constZeroSmoothCohom E P) :=
        (constZeroSmoothCohom_bijective_iff eP).mpr constZeroSmoothCohom_punit_bijective.{u}
      have hP_sm_succ : ∀ m, Subsingleton (RealSmoothSingularCohomology E P (m + 1)) := fun m ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} m
        exact (eP.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
      have hP_rat_succ : ∀ m, Subsingleton (((contSimplexFamily P).cochainComplex ℚ).H (m + 1)) :=
        fun m ↦ by
          have := rationalSingularCohomology_punit_succ.{u} m
          have := (eP.rationalSingularEquiv (m + 1)).symm.injective.subsingleton
          exact (contCohomEquivRationalSingular P (m + 1)).injective.subsingleton
      have hP_rat_0 : Function.Bijective (constZeroFamilyCohom (contSimplexFamily P) ℚ) := by
        let xP : P := ⟨ULift.up (x₀, 0), ⟨hx₀, h0U₂⟩⟩
        exact constZeroFamilyCohom_bijective_of_equiv (contSimplexFamily P) ℚ
          ⟨⟨(TopCat.toSSetObjEquiv (TopCat.of P) (op ⦋0⦌)).symm (ContinuousMap.const _ xP),
            trivial⟩⟩
          ((contCohomEquivRationalSingular P 0).trans
            ((eP.rationalSingularEquiv 0).symm.trans rationalSingularCohomology_punit_zero.{u}))
      -- Open subset `A_open : Opens P` diffeomorphic to `P_punc`:
      let A_open : Opens P :=
        ⟨A, (isClosed_singleton.isOpen_compl.preimage
          (continuous_snd.comp (continuous_uliftDown.comp continuous_subtypeVal)))⟩
      let P_punc : Opens (ULift.{u} E) :=
        ⟨{p | p.down.1 ∈ U₁ ∧ p.down.2 ∈ U₂ ∧ p.down.2 ≠ 0},
          ((hU₁_open.preimage continuous_fst).inter
            ((hU₂_open.preimage continuous_snd).inter
              (isClosed_singleton.isOpen_compl.preimage continuous_snd))).preimage
            continuous_uliftDown⟩
      have hle_punc : P_punc ≤ P := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
      have hA_eq : A_open =
          ⟨Subtype.val ⁻¹' (P_punc : Set (ULift.{u} E)),
            P_punc.isOpen.preimage continuous_subtypeVal⟩ := by
        apply Opens.ext; ext ⟨⟨⟨a, b⟩⟩, hab⟩
        exact ⟨fun h ↦ ⟨hab.1, hab.2, h⟩, fun h ↦ h.2.2⟩
      let dEq := opensEqDiffeo (E := E) hA_eq
      let dPull := opensPullbackDiffeo (E := E) hle_punc
      let hEquiv := productConvexPunctured_homotopyEquiv.{u}
        hU₁_open hU₁_conv hx₀ hU₂_open hU₂_conv h0U₂
      let hp_sm (k : ℕ) := (hEquiv.smoothSingularEquiv k).symm
      let hp_rat (k : ℕ) := (contCohomEquivRationalSingular P_punc k).trans
        ((hEquiv.rationalSingularEquiv k).symm.trans
          (contCohomEquivRationalSingular (puncturedRn.{u} (2 * (q' + 1))) k).symm)
      have hp0_sm : Function.Bijective (constZeroSmoothCohom E P_punc) :=
        (constZeroSmoothCohom_bijective_iff hEquiv).mpr
          (puncturedRn_smooth_cohom_props.{u} (2 * q')).1
      have hP_punc_ne : Nonempty P_punc :=
        let v₀ : puncturedRn.{u} (2 * (q' + 1)) :=
          ⟨ULift.up (Pi.single 0 (1 : ℝ)), fun h ↦ by have := congrFun h 0; simp at this⟩
        ⟨hEquiv.invFun.toFun v₀⟩
      have hp0_rat : Function.Bijective (constZeroFamilyCohom (contSimplexFamily P_punc) ℚ) :=
        constZeroFamilyCohom_bijective_of_equiv (contSimplexFamily P_punc) ℚ
          ⟨⟨(TopCat.toSSetObjEquiv (TopCat.of P_punc) (op ⦋0⦌)).symm
            (ContinuousMap.const _ hP_punc_ne.some), trivial⟩⟩
          ((hp_rat 0).trans
            (LinearEquiv.ofBijective _ (constZeroRat_puncturedRn_bijective.{u} (2 * q'))).symm)
      have hA_sm_0 : Function.Bijective (constZeroSmoothCohom E A_open) :=
        (constZeroSmoothCohom_bijective_iff dEq).mpr
          ((constZeroSmoothCohom_bijective_iff dPull).mp hp0_sm)
      have hA_rat_0 : Function.Bijective (constZeroFamilyCohom (contSimplexFamily A_open) ℚ) :=
        let xA : A_open := dEq.invFun.toFun (dPull.toFun.toFun hP_punc_ne.some)
        let eA0 := (contCohomEquivRationalSingular A_open 0).trans
          ((dEq.rationalSingularEquiv 0).symm.trans
            ((dPull.rationalSingularEquiv 0).trans
              ((contCohomEquivRationalSingular P_punc 0).symm.trans
                (LinearEquiv.ofBijective _ hp0_rat).symm)))
        constZeroFamilyCohom_bijective_of_equiv (contSimplexFamily A_open) ℚ
          ⟨⟨(TopCat.toSSetObjEquiv (TopCat.of A_open) (op ⦋0⦌)).symm (ContinuousMap.const _ xA),
            trivial⟩⟩ eA0
      -- Relative pair SES for `ℚ` and `ℂ`:
      let Sℚ := (contSimplexFamily P).relativePairSES ℚ A
      let Sℂ := (smoothSimplexFamily E P).relativePairSES ℂ A
      let eResCont (m : ℕ) :
          (((contSimplexFamily P).restrictOpens A_open).cochainComplex ℚ).H m ≃ₗ[ℚ]
            ((contSimplexFamily A_open).cochainComplex ℚ).H m :=
        let fwd : SimpleCochainHom (((contSimplexFamily P).restrictOpens A_open).cochainComplex ℚ)
            ((contSimplexFamily A_open).cochainComplex ℚ) :=
          { f := fun _ ↦
              { toFun := fun φ σ ↦ φ ⟨σ.val, trivial⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            comm := fun _ _ ↦ rfl }
        let bwd : SimpleCochainHom ((contSimplexFamily A_open).cochainComplex ℚ)
            (((contSimplexFamily P).restrictOpens A_open).cochainComplex ℚ) :=
          { f := fun _ ↦
              { toFun := fun ψ σ ↦ ψ ⟨σ.val, trivial⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            comm := fun _ _ ↦ rfl }
        LinearEquiv.ofLinearMap (fwd.cohom m) (bwd.cohom m)
          (LinearMap.ext fun x ↦ by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
          (LinearMap.ext fun x ↦ by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
      let eSubℚ (m : ℕ) :
          ((contSimplexFamily P).subsetCochainComplex ℚ A).H m ≃ₗ[ℚ]
            ((contSimplexFamily A_open).cochainComplex ℚ).H m :=
        ((contSimplexFamily P).subsetOpensCohomEquiv ℚ A_open m).trans (eResCont m)
      let eSubℂ (m : ℕ) :
          ((smoothSimplexFamily E P).subsetCochainComplex ℂ A).H m ≃ₗ[ℂ]
            RealSmoothSingularCohomology E A_open m :=
        ((smoothSimplexFamily E P).subsetOpensCohomEquiv ℂ A_open m).trans
          (smoothRestrictOpensCohomEquiv A_open m)
      have hp0_ℚ_bij : Function.Bijective (Sℚ.p.cohom 0) := by
        have hcomp : Function.Bijective (eSubℚ 0 ∘ Sℚ.p.cohom 0 ∘
            constZeroFamilyCohom (contSimplexFamily P) ℚ) := by
          convert hA_rat_0 using 1; funext _; rfl
        have h1 : Function.Bijective
            (Sℚ.p.cohom 0 ∘ constZeroFamilyCohom (contSimplexFamily P) ℚ) :=
          (Function.Bijective.of_comp_iff' (eSubℚ 0).bijective _).mp hcomp
        exact (Function.Bijective.of_comp_iff _ hP_rat_0).mp h1
      have hp0_ℂ_bij : Function.Bijective (Sℂ.p.cohom 0) := by
        have hcomp : Function.Bijective (eSubℂ 0 ∘ Sℂ.p.cohom 0 ∘ constZeroSmoothCohom E P) := by
          convert hA_sm_0 using 1; funext _; rfl
        have h1 : Function.Bijective (Sℂ.p.cohom 0 ∘ constZeroSmoothCohom E P) :=
          (Function.Bijective.of_comp_iff' (eSubℂ 0).bijective _).mp hcomp
        exact (Function.Bijective.of_comp_iff _ hP_sm_0).mp h1
      cases j with
      | zero =>
        constructor
        · refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ Sℚ.i_cohom_zero_injective ?_
          apply hp0_ℚ_bij.1
          rw [(Sℚ.exact_i_p 0 _).mpr ⟨x, rfl⟩, map_zero, map_zero]
        · refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ Sℂ.i_cohom_zero_injective ?_
          apply hp0_ℂ_bij.1
          rw [(Sℂ.exact_i_p 0 _).mpr ⟨x, rfl⟩, map_zero, map_zero]
      | succ j' =>
        cases j' with
        | zero =>
          constructor
          · have := hP_rat_succ 0
            refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
            obtain ⟨y, hy⟩ := (Sℚ.exact_δ_i 0 x).mp (Subsingleton.elim _ _)
            obtain ⟨z, hz⟩ := hp0_ℚ_bij.2 y
            rw [← hy, ← hz, (Sℚ.exact_p_δ 0 _).mpr ⟨z, rfl⟩]
          · have : Subsingleton (((smoothSimplexFamily E P).cochainComplex ℂ).H 1) := hP_sm_succ 0
            refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
            obtain ⟨y, hy⟩ := (Sℂ.exact_δ_i 0 x).mp (Subsingleton.elim _ _)
            obtain ⟨z, hz⟩ := hp0_ℂ_bij.2 y
            rw [← hy, ← hz, (Sℂ.exact_p_δ 0 _).mpr ⟨z, rfl⟩]
        | succ m =>
          have hPunc_rat : Subsingleton
              (((contSimplexFamily (puncturedRn.{u} (2 * (q' + 1)))).cochainComplex ℚ).H
                (m + 1)) := by
            have := puncturedRn_rational_subsingleton.{u} (2 * q') (m + 1) (Nat.succ_ne_zero m)
              (by omega)
            exact (contCohomEquivRationalSingular _ (m + 1)).injective.subsingleton
          have hPunc_sm : Subsingleton
              (RealSmoothSingularCohomology (Fin (2 * (q' + 1)) → ℝ)
                (puncturedRn.{u} (2 * (q' + 1))) (m + 1)) :=
            (puncturedRn_smooth_cohom_props.{u} (2 * q')).2.2 (m + 1) (Nat.succ_ne_zero m)
              (by omega)
          have hA_rat_sub : Subsingleton
              (((contSimplexFamily P).subsetCochainComplex ℚ A).H (m + 1)) := by
            have : Subsingleton (((contSimplexFamily P_punc).cochainComplex ℚ).H (m + 1)) :=
              (hp_rat (m + 1)).injective.subsingleton
            have : Subsingleton (RationalSingularCohomology (TopCat.of P_punc) (m + 1)) :=
              (contCohomEquivRationalSingular P_punc (m + 1)).symm.injective.subsingleton
            have : Subsingleton (RationalSingularCohomology (TopCat.of A_open) (m + 1)) :=
              ((dEq.rationalSingularEquiv (m + 1)).symm.trans
                (dPull.rationalSingularEquiv (m + 1))).injective.subsingleton
            have : Subsingleton (((contSimplexFamily A_open).cochainComplex ℚ).H (m + 1)) :=
              (contCohomEquivRationalSingular A_open (m + 1)).injective.subsingleton
            exact (eSubℚ (m + 1)).injective.subsingleton
          have hA_sm_sub : Subsingleton
              (((smoothSimplexFamily E P).subsetCochainComplex ℂ A).H (m + 1)) := by
            have : Subsingleton (RealSmoothSingularCohomology E P_punc (m + 1)) :=
              (hp_sm (m + 1)).injective.subsingleton
            have : Subsingleton (RealSmoothSingularCohomology E A_open (m + 1)) :=
              ((dEq.smoothSingularEquiv (m + 1)).symm.trans
                (dPull.smoothSingularEquiv (m + 1))).injective.subsingleton
            exact (eSubℂ (m + 1)).injective.subsingleton
          constructor
          · have := hP_rat_succ (m + 1)
            refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
            obtain ⟨y, hy⟩ := (Sℚ.exact_δ_i (m + 1) x).mp (Subsingleton.elim _ _)
            rw [← hy, Subsingleton.elim y 0, map_zero]
          · have : Subsingleton (((smoothSimplexFamily E P).cochainComplex ℂ).H (m + 2)) :=
              hP_sm_succ (m + 1)
            refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
            obtain ⟨y, hy⟩ := (Sℂ.exact_δ_i (m + 1) x).mp (Subsingleton.elim _ _)
            rw [← hy, Subsingleton.elim y 0, map_zero]
    · -- Either `U₁ = ∅` or `0 ∉ U₂`, so `A = Set.univ`!
      have hA_univ : A = Set.univ := Set.eq_univ_of_forall fun w ↦ by
        intro h0
        apply hne
        exact ⟨⟨w.val.down.1, w.prop.1⟩, h0 ▸ w.prop.2⟩
      rw [hA_univ]
      exact ⟨(contSimplexFamily P).relativeCohomology_subsingleton_univ ℚ j,
        (smoothSimplexFamily E P).relativeCohomology_subsingleton_univ ℂ j⟩

/-- **Product-Box Relative Vanishing (`j < 2 * q`)**:
on `B₁ × B₂ = ball 0 r₁ × ball 0 r₂ ⊆ ℂ^{d-q} × ℂ^q`, `H^j(B₁ × B₂, B₁ × (B₂ \ {0}); ℚ) = 0`! -/
theorem productBox_relativeCohomology_subsingleton {d q : ℕ} {r₁ r₂ : ℝ}
    {j : ℕ} (hj : j < 2 * q) :
    let E := (Fin (d - q) → ℂ) × (Fin q → ℂ)
    let P : Opens (ULift.{u} E) :=
      ⟨{p | p.down.1 ∈ Metric.ball (0 : Fin (d - q) → ℂ) r₁ ∧
            p.down.2 ∈ Metric.ball (0 : Fin q → ℂ) r₂},
        ((Metric.isOpen_ball.preimage continuous_fst).inter
          (Metric.isOpen_ball.preimage continuous_snd)).preimage continuous_uliftDown⟩
    Subsingleton ((contSimplexFamily P).RelativeCohomology ℚ {w | w.val.down.2 ≠ 0} j) :=
  (productConvex_relativeCohomology_subsingleton.{u} Metric.isOpen_ball (convex_ball 0 r₁)
    Metric.isOpen_ball (convex_ball 0 r₂) hj).1

/-- Fast O(1)-heartbeat helper: transfer relative cohomology across nested `restrictOpens`
when `U ≤ V` and `VU : Opens V` has the exact same underlying subset of `M` as `U`. -/
private def SimplexFamily.nestedRestrictOpensRelativeEquiv {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Set M)
    (V U : Opens M) (hUV : U ≤ V) (VU : Opens V) (hVU : ∀ p : V, p ∈ VU ↔ p.val ∈ U) (k : ℕ) :
    ((F.restrictOpens V).restrictOpens VU).RelativeCohomology K
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set V)) k ≃ₗ[K]
      (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' A) k := by
  let f : ContinuousMap VU U :=
    ⟨fun p ↦ ⟨p.val.val, (hVU p.val).mp p.prop⟩,
      Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _⟩
  let g : ContinuousMap U VU :=
    ⟨fun p ↦ ⟨⟨p.val, hUV p.prop⟩, (hVU _).mpr p.prop⟩,
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _⟩
  have hpush_f : ∀ {r} (τ : ((F.restrictOpens V).restrictOpens VU).Simplex r),
      (F.restrictOpens U).isMem r ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋r⦌) τ.val) := by
    intro r τ
    have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of U ⟶ TopCat.of M)).app (op ⦋r⦌)
          ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋r⦌) τ.val) =
        (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of V ⟶ TopCat.of M)).app (op ⦋r⦌)
          ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
            TopCat.of VU ⟶ TopCat.of V)).app (op ⦋r⦌) τ.val) := by
      apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋r⦌)).injective
      ext t; rfl
    change F.isMem r _
    rw [hEq]; exact τ.prop
  have hpush_g : ∀ {r} (τ : (F.restrictOpens U).Simplex r),
      ((F.restrictOpens V).restrictOpens VU).isMem r
        ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋r⦌) τ.val) := by
    intro r τ
    have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of V ⟶ TopCat.of M)).app (op ⦋r⦌)
          ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
            TopCat.of VU ⟶ TopCat.of V)).app (op ⦋r⦌)
            ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋r⦌) τ.val)) =
        (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of U ⟶ TopCat.of M)).app (op ⦋r⦌) τ.val := by
      apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋r⦌)).injective
      ext t; rfl
    change F.isMem r _
    rw [hEq]; exact τ.prop
  let fwd : SimpleCochainHom
      (((F.restrictOpens V).restrictOpens VU).relativeCochainComplex K
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set V)))
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A)) :=
    { f := fun r ↦
        { toFun := fun ψ ↦
            ⟨fun τ ↦ ψ.val ⟨(TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋r⦌) τ.val, hpush_g τ⟩,
              fun τ hτ ↦ ψ.prop _
                ((((F.restrictOpens V).restrictOpens VU).mem_simplexRange_iff _).mpr
                  fun z ↦ hτ ⟨z, rfl⟩)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun r ψ ↦ by
        apply Subtype.ext; funext τ
        change ∑ i : Fin (r + 2), _ = ∑ i : Fin (r + 2), _
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ ((-1 : K) ^ i.val) * x) ?_
        refine congrArg ψ.val (Subtype.ext ?_)
        apply (TopCat.toSSetObjEquiv (TopCat.of VU) (op ⦋r⦌)).injective
        ext t; rfl }
  let bwd : SimpleCochainHom
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A))
      (((F.restrictOpens V).restrictOpens VU).relativeCochainComplex K
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set V))) :=
    { f := fun r ↦
        { toFun := fun φ ↦
            ⟨fun τ ↦ φ.val ⟨(TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋r⦌) τ.val, hpush_f τ⟩,
              fun τ hτ ↦ φ.prop _ (((F.restrictOpens U).mem_simplexRange_iff _).mpr
                fun z ↦ hτ ⟨z, rfl⟩)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun r φ ↦ by
        apply Subtype.ext; funext τ
        change ∑ i : Fin (r + 2), _ = ∑ i : Fin (r + 2), _
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ ((-1 : K) ^ i.val) * x) ?_
        refine congrArg φ.val (Subtype.ext ?_)
        apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋r⦌)).injective
        ext t; rfl }
  exact LinearEquiv.ofLinearMap (fwd.cohom k) (bwd.cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1)

/-- Membership characterization for finite `Finset.sup` in `Opens M`. -/
private lemma mem_finset_sup_opens {M : Type*} [TopologicalSpace M] {ι : Type*}
    (s : Finset ι) (U : ι → Opens M) (x : M) :
    x ∈ s.sup U ↔ ∃ i ∈ s, x ∈ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    change x ∈ U a ∨ x ∈ t.sup U ↔ ∃ i ∈ insert a t, x ∈ U i
    rw [ih]
    simp [Finset.mem_insert]

/-- **Hereditary Finite-Union MV Vanishing**:
if `F` is a `SimplexFamily` on `M`, `A : Opens M`, `m : ℕ`, and `U₁, ..., U_r : Opens M` each
satisfy `∀ V ≤ U_i, ∀ j < m, Subsingleton (H^j(V, V ∩ A; K))`, then their union `s.sup U` also
satisfies the exact same hereditary vanishing property! -/
private theorem hereditary_relativeVanishing_finset_sup {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Opens M) (m : ℕ)
    {ι : Type*} (U : ι → Opens M) (s : Finset ι)
    (hU : ∀ i ∈ s, ∀ (V : Opens M), V ≤ U i → ∀ j < m,
      Subsingleton ((F.restrictOpens V).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) j)) :
    ∀ (V : Opens M), V ≤ s.sup U → ∀ j < m,
      Subsingleton ((F.restrictOpens V).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V hV j _
    have : IsEmpty V := ⟨fun p ↦ by
      have hp : p.val ∈ (⊥ : Opens M) := by simpa using hV p.prop
      exact hp⟩
    exact (F.restrictOpens V).relativeCohomology_subsingleton_isEmpty K _ j
  | insert a t ha ih =>
    intro V hV j hj
    have hUa : ∀ (W : Opens M), W ≤ U a → ∀ k < m,
        Subsingleton ((F.restrictOpens W).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k) :=
      hU a (Finset.mem_insert_self a t)
    have hUt : ∀ (W : Opens M), W ≤ t.sup U → ∀ k < m,
        Subsingleton ((F.restrictOpens W).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k) :=
      ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    let V₁ : Opens V := ⟨Subtype.val ⁻¹' (U a : Set M), (U a).isOpen.preimage continuous_subtypeVal⟩
    let V₂ : Opens V :=
      ⟨Subtype.val ⁻¹' ((t.sup U : Opens M) : Set M),
        (t.sup U).isOpen.preimage continuous_subtypeVal⟩
    have hVcov : V₁ ⊔ V₂ = ⊤ := by
      apply Opens.ext; ext ⟨x, hx⟩
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      have hx' : x ∈ U a ⊔ t.sup U := by rw [← Finset.sup_insert]; exact hV hx
      exact hx'
    let AV : Opens V := ⟨Subtype.val ⁻¹' (A : Set M), A.isOpen.preimage continuous_subtypeVal⟩
    have hV₁ : Subsingleton (((F.restrictOpens V).restrictOpens V₁).RelativeCohomology K
        (Subtype.val ⁻¹' (AV : Set V)) j) :=
      have := hUa (V ⊓ U a) inf_le_right j hj
      (F.nestedRestrictOpensRelativeEquiv K (A : Set M) V (V ⊓ U a) inf_le_left V₁
        (fun p ↦ ⟨fun h ↦ ⟨p.prop, h⟩, fun h ↦ h.2⟩) j).injective.subsingleton
    have hV₂ : Subsingleton (((F.restrictOpens V).restrictOpens V₂).RelativeCohomology K
        (Subtype.val ⁻¹' (AV : Set V)) j) :=
      have := hUt (V ⊓ t.sup U) inf_le_right j hj
      (F.nestedRestrictOpensRelativeEquiv K (A : Set M) V (V ⊓ t.sup U) inf_le_left V₂
        (fun p ↦ ⟨fun h ↦ ⟨p.prop, h⟩, fun h ↦ h.2⟩) j).injective.subsingleton
    have hV₁₂ : ∀ r, j = r + 1 →
        Subsingleton (((F.restrictOpens V).restrictOpens (V₁ ⊓ V₂)).RelativeCohomology K
          (Subtype.val ⁻¹' (AV : Set V)) r) := fun r hr ↦
      have := hUa (V ⊓ (U a ⊓ t.sup U)) (inf_le_right.trans inf_le_left) r (by omega)
      (F.nestedRestrictOpensRelativeEquiv K (A : Set M) V (V ⊓ (U a ⊓ t.sup U)) inf_le_left
        (V₁ ⊓ V₂) (fun p ↦ ⟨fun h ↦ ⟨p.prop, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩)
        r).injective.subsingleton
    exact (F.restrictOpens V).relativeOpenMV_subsingleton K hVcov AV j hV₁₂

/-- **Compact-Support Reduction for Relative Vanishing**:
if every compact `C ⊆ M` is contained in an open `W : Opens M` with `H^k(W, W ∩ A; K) = 0`, then
BOTH `H_k(M, A; K) = 0` and `H^k(M, A; K) = 0`! -/
theorem SimplexFamily.relativeVanishing_of_compact_open_subsingleton {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] (A : Set M) (k : ℕ)
    (hcov : ∀ C : Set M, IsCompact C → ∃ W : Opens M, C ⊆ (W : Set M) ∧
      Subsingleton ((F.restrictOpens W).RelativeCohomology K (Subtype.val ⁻¹' A) k)) :
    Subsingleton (F.RelativeHomology K A k) ∧ Subsingleton (F.RelativeCohomology K A k) := by
  have hHom : Subsingleton (F.RelativeHomology K A k) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun c ↦ ?_
    obtain ⟨C, hC, hpush⟩ := F.relativeHomology_mem_range_openPushforward_of_compact K A k c
    obtain ⟨W, hCW, hW_sub⟩ := hcov C hC
    obtain ⟨cW, rfl⟩ := hpush W hCW
    have : Subsingleton ((F.restrictOpens W).RelativeHomology K (Subtype.val ⁻¹' A) k) :=
      ((F.restrictOpens W).relativeCohomology_subsingleton_iff_homology K _ k).mp hW_sub
    rw [Subsingleton.elim cW 0, map_zero]
  exact ⟨hHom, (F.relativeCohomology_subsingleton_iff_homology K A k).mpr hHom⟩

/-- Helper: transfer `RelativeCohomology` vanishing across an equality of opens `U = V`. -/
private lemma relativeCohomology_subsingleton_of_opens_eq {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Set M) {U V : Opens M} (hUV : U = V)
    (k : ℕ) (h : Subsingleton ((F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' A) k)) :
    Subsingleton ((F.restrictOpens V).RelativeCohomology K (Subtype.val ⁻¹' A) k) := by
  subst hUV; exact h

/-- **Open Submanifold Relative Homology & Cohomology Vanishing (`j < 2 * q`, ALL open `Ω`)**:
for ANY open `Ω ⊆ ULift ((Fin (d - q) → ℂ) × (Fin q → ℂ))` and ANY `j < 2 * q`:
1. `Subsingleton ((contSimplexFamily Ω).RelativeHomology ℚ {w | w.val.down.2 ≠ 0} j)`,
2. `Subsingleton ((contSimplexFamily Ω).RelativeCohomology ℚ {w | w.val.down.2 ≠ 0} j)`,
3. `Subsingleton ((smoothSimplexFamily _ Ω).RelativeCohomology ℂ {w | w.val.down.2 ≠ 0} j)`! -/
theorem open_submanifold_relativeHomology_and_cohomology_subsingleton {d q : ℕ}
    (Ω : Opens (ULift.{u} ((Fin (d - q) → ℂ) × (Fin q → ℂ)))) {j : ℕ} (hj : j < 2 * q) :
    let E := (Fin (d - q) → ℂ) × (Fin q → ℂ)
    let A : Set Ω := {w | w.val.down.2 ≠ 0}
    Subsingleton ((contSimplexFamily Ω).RelativeHomology ℚ A j) ∧
    Subsingleton ((contSimplexFamily Ω).RelativeCohomology ℚ A j) ∧
    Subsingleton ((smoothSimplexFamily E Ω).RelativeCohomology ℂ A j) := by
  intro E A
  let A_open : Opens Ω :=
    ⟨A, (isClosed_singleton.isOpen_compl.preimage
      (continuous_snd.comp (continuous_uliftDown.comp continuous_subtypeVal)))⟩
  -- Helper: vanishing on a single product-convex open `P₀ ⊆ Ω` (as an open subset of `Ω`):
  have hsingle : ∀ (U₁ : Set (Fin (d - q) → ℂ)) (U₂ : Set (Fin q → ℂ))
      (hU₁_o : IsOpen U₁) (hU₁_c : Convex ℝ U₁) (hU₂_o : IsOpen U₂) (hU₂_c : Convex ℝ U₂)
      (hsub : ∀ a ∈ U₁, ∀ b ∈ U₂, ULift.up (a, b) ∈ Ω),
      let W : Opens Ω :=
        ⟨{w | w.val.down.1 ∈ U₁ ∧ w.val.down.2 ∈ U₂},
          ((hU₁_o.preimage continuous_fst).inter (hU₂_o.preimage continuous_snd)).preimage
            (continuous_uliftDown.comp continuous_subtypeVal)⟩
      ∀ k < 2 * q,
        Subsingleton (((contSimplexFamily Ω).restrictOpens W).RelativeCohomology
          ℚ (Subtype.val ⁻¹' (A_open : Set Ω)) k) ∧
        Subsingleton (((smoothSimplexFamily E Ω).restrictOpens W).RelativeCohomology
          ℂ (Subtype.val ⁻¹' (A_open : Set Ω)) k) := by
    intro U₁ U₂ hU₁_o hU₁_c hU₂_o hU₂_c hsub W k hk
    let P₀ : Opens (ULift.{u} E) :=
      ⟨{p | p.down.1 ∈ U₁ ∧ p.down.2 ∈ U₂},
        ((hU₁_o.preimage continuous_fst).inter (hU₂_o.preimage continuous_snd)).preimage
          continuous_uliftDown⟩
    have hP₀_le : P₀ ≤ Ω := fun p hp ↦ hsub p.down.1 hp.1 p.down.2 hp.2
    obtain ⟨hQ_P₀, hC_P₀⟩ :=
      productConvex_relativeCohomology_subsingleton.{u} hU₁_o hU₁_c hU₂_o hU₂_c hk
    have hW_eq : W =
        ⟨Subtype.val ⁻¹' (P₀ : Set (ULift.{u} E)),
          P₀.isOpen.preimage continuous_subtypeVal⟩ := by ext ⟨_, _⟩; rfl
    let eHomeo : (W : Type u) ≃ₜ P₀ :=
      { toFun := fun x ↦ ⟨x.val.val, x.prop⟩
        invFun := fun y ↦ ⟨⟨y.val, hP₀_le y.prop⟩, y.prop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtypeVal.comp continuous_subtypeVal) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtypeVal _) _ }
    have hQ_W : Subsingleton ((contSimplexFamily W).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A_open : Set Ω)) k) :=
      (contRelativeCohomologyEquivOfHomeomorph ℚ eHomeo
        (A₁ := Subtype.val ⁻¹' (A_open : Set Ω)) (A₂ := {w | w.val.down.2 ≠ 0})
        (fun _ ↦ Iff.rfl) k).symm.injective.subsingleton
    -- Transfer between `(contSimplexFamily Ω).restrictOpens W` and `contSimplexFamily W`:
    have hQ_res : Subsingleton (((contSimplexFamily Ω).restrictOpens W).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A_open : Set Ω)) k) := by
      let fwd : SimpleCochainHom
          (((contSimplexFamily Ω).restrictOpens W).relativeCochainComplex ℚ
            (Subtype.val ⁻¹' (A_open : Set Ω)))
          ((contSimplexFamily W).relativeCochainComplex ℚ (Subtype.val ⁻¹' (A_open : Set Ω))) :=
        { f := fun r ↦
            { toFun := fun φ ↦
                ⟨fun τ ↦ φ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ φ.prop ⟨τ.val, trivial⟩ hτ⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      let bwd : SimpleCochainHom
          ((contSimplexFamily W).relativeCochainComplex ℚ (Subtype.val ⁻¹' (A_open : Set Ω)))
          (((contSimplexFamily Ω).restrictOpens W).relativeCochainComplex ℚ
            (Subtype.val ⁻¹' (A_open : Set Ω))) :=
        { f := fun r ↦
            { toFun := fun ψ ↦
                ⟨fun τ ↦ ψ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ ψ.prop ⟨τ.val, trivial⟩ hτ⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      have hinj : Function.Injective (fwd.cohom k) :=
        Function.LeftInverse.injective (g := bwd.cohom k) fun x ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
      exact hinj.subsingleton
    -- Smooth transfer via `opensPullbackDiffeo` and `opensEqDiffeo`:
    let dEq := opensEqDiffeo (E := E) hW_eq
    let dPull := opensPullbackDiffeo (E := E) hP₀_le
    let fSm : RealSmoothMap E E W P₀ := dPull.invFun.comp dEq.toFun
    let gSm : RealSmoothMap E E P₀ W := dEq.invFun.comp dPull.toFun
    have hC_W : Subsingleton ((smoothSimplexFamily E W).RelativeCohomology ℂ
        (Subtype.val ⁻¹' (A_open : Set Ω)) k) :=
      (smoothRelativeCohomologyEquivOfDiffeo fSm gSm (fun _ ↦ rfl) (fun _ ↦ rfl)
        (A₁ := Subtype.val ⁻¹' (A_open : Set Ω)) (A₂ := {w | w.val.down.2 ≠ 0})
        (fun _ ↦ Iff.rfl) k).symm.injective.subsingleton
    have hC_res : Subsingleton (((smoothSimplexFamily E Ω).restrictOpens W).RelativeCohomology ℂ
        (Subtype.val ⁻¹' (A_open : Set Ω)) k) := by
      let fwd : SimpleCochainHom
          (((smoothSimplexFamily E Ω).restrictOpens W).relativeCochainComplex ℂ
            (Subtype.val ⁻¹' (A_open : Set Ω)))
          ((smoothSimplexFamily E W).relativeCochainComplex ℂ (Subtype.val ⁻¹' (A_open : Set Ω))) :=
        { f := fun r ↦
            { toFun := fun φ ↦
                ⟨fun τ ↦ φ.val ((smoothRestrictOpensEquiv W r).symm τ), fun τ hτ ↦
                  φ.prop _
                    ((((smoothSimplexFamily E Ω).restrictOpens W).mem_simplexRange_iff _).mpr
                      fun z ↦ hτ ⟨z, rfl⟩)⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      let bwd : SimpleCochainHom
          ((smoothSimplexFamily E W).relativeCochainComplex ℂ (Subtype.val ⁻¹' (A_open : Set Ω)))
          (((smoothSimplexFamily E Ω).restrictOpens W).relativeCochainComplex ℂ
            (Subtype.val ⁻¹' (A_open : Set Ω))) :=
        { f := fun r ↦
            { toFun := fun ψ ↦
                ⟨fun τ ↦ ψ.val (smoothRestrictOpensEquiv W r τ), fun τ hτ ↦
                  ψ.prop _ ((smoothSimplexFamily E W).mem_simplexRange_iff _ |>.mpr
                    fun z ↦ hτ ⟨z, rfl⟩)⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      have hinj : Function.Injective (fwd.cohom k) :=
        Function.LeftInverse.injective (g := bwd.cohom k) fun x ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
          congr 1
      exact hinj.subsingleton
    exact ⟨hQ_res, hC_res⟩
  -- Finite union of product-convex opens inside `Ω` has vanishing for ALL `k < 2 * q`:
  have hprod_union : ∀ (r : ℕ) (U₁ : Fin r → Set (Fin (d - q) → ℂ))
      (U₂ : Fin r → Set (Fin q → ℂ))
      (hU : ∀ i, IsOpen (U₁ i) ∧ Convex ℝ (U₁ i) ∧ IsOpen (U₂ i) ∧ Convex ℝ (U₂ i))
      (hsub : ∀ i, ∀ a ∈ U₁ i, ∀ b ∈ U₂ i, ULift.up (a, b) ∈ Ω),
      let P : Fin r → Opens Ω := fun i ↦
        ⟨{w | w.val.down.1 ∈ U₁ i ∧ w.val.down.2 ∈ U₂ i},
          (((hU i).1.preimage continuous_fst).inter
            ((hU i).2.2.1.preimage continuous_snd)).preimage
            (continuous_uliftDown.comp continuous_subtypeVal)⟩
      ∀ k < 2 * q,
        Subsingleton (((contSimplexFamily Ω).restrictOpens (Finset.univ.sup P)).RelativeCohomology
          ℚ (Subtype.val ⁻¹' (A_open : Set Ω)) k) ∧
        Subsingleton
          (((smoothSimplexFamily E Ω).restrictOpens (Finset.univ.sup P)).RelativeCohomology
            ℂ (Subtype.val ⁻¹' (A_open : Set Ω)) k) := by
    intro r
    induction r with
    | zero =>
      intro U₁ U₂ _ _ P k _
      have : IsEmpty (Finset.univ.sup P : Opens Ω) := ⟨fun x ↦ by
        have hx := x.prop; simp at hx⟩
      exact ⟨((contSimplexFamily Ω).restrictOpens _).relativeCohomology_subsingleton_isEmpty ℚ _ k,
        ((smoothSimplexFamily E Ω).restrictOpens _).relativeCohomology_subsingleton_isEmpty ℂ _ k⟩
    | succ r' ih =>
      intro U₁ U₂ hU hsub P k hk
      let W := Finset.univ.sup P
      let W₁ : Opens Ω := P 0
      let W₂ : Opens Ω := Finset.univ.sup (fun i : Fin r' ↦ P i.succ)
      let W₁₂ : Opens Ω := Finset.univ.sup (fun i : Fin r' ↦
        (⟨{w | w.val.down.1 ∈ U₁ 0 ∩ U₁ i.succ ∧ w.val.down.2 ∈ U₂ 0 ∩ U₂ i.succ},
          ((((hU 0).1.inter (hU i.succ).1).preimage continuous_fst).inter
            (((hU 0).2.2.1.inter (hU i.succ).2.2.1).preimage continuous_snd)).preimage
            (continuous_uliftDown.comp continuous_subtypeVal)⟩ : Opens Ω))
      have hW_eq : W = W₁ ⊔ W₂ := by
        apply Opens.ext; ext x
        simp only [W, W₁, W₂, Opens.coe_sup, Set.mem_union]
        constructor
        · intro hx
          obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens Finset.univ P x).mp hx
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · exact Or.inl hi
          · exact Or.inr (Finset.le_sup (f := fun i : Fin r' ↦ P i.succ) (Finset.mem_univ i') hi)
        · rintro (h1 | h2)
          · exact Finset.le_sup (f := P) (Finset.mem_univ (0 : Fin (r' + 1))) h1
          · obtain ⟨i', _, hi'⟩ := (mem_finset_sup_opens Finset.univ _ x).mp h2
            exact Finset.le_sup (f := P) (Finset.mem_univ i'.succ) hi'
      have hW₁₂_eq : W₁ ⊓ W₂ = W₁₂ := by
        apply Opens.ext; ext x
        simp only [W₁, W₂, W₁₂]
        constructor
        · rintro ⟨h0, h2⟩
          obtain ⟨i', _, hi'⟩ := (mem_finset_sup_opens Finset.univ _ x).mp h2
          exact (mem_finset_sup_opens Finset.univ _ x).mpr
            ⟨i', Finset.mem_univ i', ⟨⟨h0.1, hi'.1⟩, ⟨h0.2, hi'.2⟩⟩⟩
        · intro h
          obtain ⟨i', _, hi'⟩ := (mem_finset_sup_opens Finset.univ _ x).mp h
          exact ⟨⟨hi'.1.1, hi'.2.1⟩,
            (mem_finset_sup_opens Finset.univ _ x).mpr
              ⟨i', Finset.mem_univ i', ⟨hi'.1.2, hi'.2.2⟩⟩⟩
      let V₁ : Opens W := ⟨Subtype.val ⁻¹' (W₁ : Set Ω), W₁.isOpen.preimage continuous_subtypeVal⟩
      let V₂ : Opens W := ⟨Subtype.val ⁻¹' (W₂ : Set Ω), W₂.isOpen.preimage continuous_subtypeVal⟩
      have hVcov : V₁ ⊔ V₂ = ⊤ := by
        apply Opens.ext; ext ⟨x, hx⟩
        simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
        rw [hW_eq] at hx; exact hx
      let AW : Opens W :=
        ⟨Subtype.val ⁻¹' (A_open : Set Ω), A_open.isOpen.preimage continuous_subtypeVal⟩
      have htr : ∀ (F : SimplexFamily Ω) (K : Type) [Field K] (U : Opens Ω) (hUW : U ≤ W)
          (VU : Opens W) (hVU : ∀ p : W, p ∈ VU ↔ p.val ∈ U) (m : ℕ),
          Subsingleton ((F.restrictOpens U).RelativeCohomology K
            (Subtype.val ⁻¹' (A_open : Set Ω)) m) →
          Subsingleton (((F.restrictOpens W).restrictOpens VU).RelativeCohomology K
            (Subtype.val ⁻¹' (AW : Set W)) m) := fun F K _ U hUW VU hVU m hsubU ↦
        (F.nestedRestrictOpensRelativeEquiv K (A_open : Set Ω) W U hUW VU hVU
          m).injective.subsingleton
      have hW₁_van := hsingle (U₁ 0) (U₂ 0) (hU 0).1 (hU 0).2.1 (hU 0).2.2.1 (hU 0).2.2.2 (hsub 0)
        k hk
      have hW₂_van := ih (fun i ↦ U₁ i.succ) (fun i ↦ U₂ i.succ) (fun i ↦ hU i.succ)
        (fun i ↦ hsub i.succ) k hk
      have hW₁₂_van : ∀ m < 2 * q,
          Subsingleton (((contSimplexFamily Ω).restrictOpens (W₁ ⊓ W₂)).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A_open : Set Ω)) m) ∧
          Subsingleton (((smoothSimplexFamily E Ω).restrictOpens (W₁ ⊓ W₂)).RelativeCohomology ℂ
            (Subtype.val ⁻¹' (A_open : Set Ω)) m) := fun m hm ↦ by
        have h := ih (fun i ↦ U₁ 0 ∩ U₁ i.succ) (fun i ↦ U₂ 0 ∩ U₂ i.succ)
          (fun i ↦ ⟨(hU 0).1.inter (hU i.succ).1, (hU 0).2.1.inter (hU i.succ).2.1,
            (hU 0).2.2.1.inter (hU i.succ).2.2.1, (hU 0).2.2.2.inter (hU i.succ).2.2.2⟩)
          (fun i a ha b hb ↦ hsub 0 a ha.1 b hb.1) m hm
        exact ⟨relativeCohomology_subsingleton_of_opens_eq _ _ _ hW₁₂_eq.symm m h.1,
          relativeCohomology_subsingleton_of_opens_eq _ _ _ hW₁₂_eq.symm m h.2⟩
      constructor
      · have := htr (contSimplexFamily Ω) ℚ W₁ (hW_eq.symm ▸ le_sup_left) V₁ (fun _ ↦ Iff.rfl) k
          hW₁_van.1
        have := htr (contSimplexFamily Ω) ℚ W₂ (hW_eq.symm ▸ le_sup_right) V₂ (fun _ ↦ Iff.rfl) k
          hW₂_van.1
        exact ((contSimplexFamily Ω).restrictOpens W).relativeOpenMV_subsingleton ℚ hVcov AW k
          fun m hm ↦ htr (contSimplexFamily Ω) ℚ (W₁ ⊓ W₂)
            (inf_le_left.trans (hW_eq.symm ▸ le_sup_left)) (V₁ ⊓ V₂) (fun _ ↦ Iff.rfl) m
            (hW₁₂_van m (by omega)).1
      · have := htr (smoothSimplexFamily E Ω) ℂ W₁ (hW_eq.symm ▸ le_sup_left) V₁ (fun _ ↦ Iff.rfl) k
          hW₁_van.2
        have := htr (smoothSimplexFamily E Ω) ℂ W₂ (hW_eq.symm ▸ le_sup_right) V₂
          (fun _ ↦ Iff.rfl) k hW₂_van.2
        exact ((smoothSimplexFamily E Ω).restrictOpens W).relativeOpenMV_subsingleton ℂ hVcov AW k
          fun m hm ↦ htr (smoothSimplexFamily E Ω) ℂ (W₁ ⊓ W₂)
            (inf_le_left.trans (hW_eq.symm ▸ le_sup_left)) (V₁ ⊓ V₂) (fun _ ↦ Iff.rfl) m
            (hW₁₂_van m (by omega)).2
  -- Cover any compact `C ⊆ Ω` by finitely many product-balls inside `Ω`!
  have hcov : ∀ C : Set Ω, IsCompact C → ∃ W : Opens Ω, C ⊆ (W : Set Ω) ∧
      Subsingleton (((contSimplexFamily Ω).restrictOpens W).RelativeCohomology ℚ
        (Subtype.val ⁻¹' A) j) ∧
      Subsingleton (((smoothSimplexFamily E Ω).restrictOpens W).RelativeCohomology ℂ
        (Subtype.val ⁻¹' A) j) := by
    intro C hC
    have hball : ∀ w : Ω, ∃ δ : ℝ, 0 < δ ∧
        ∀ a ∈ Metric.ball w.val.down.1 δ, ∀ b ∈ Metric.ball w.val.down.2 δ,
          ULift.up (a, b) ∈ Ω := by
      intro w
      have hopen : IsOpen (ULift.up ⁻¹' (Ω : Set (ULift.{u} E))) :=
        Ω.isOpen.preimage continuous_uliftUp
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen w.val.down w.prop
      refine ⟨δ, hδ, fun a ha b hb ↦ hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp ha, Metric.mem_ball.mp hb⟩
    choose δ hδ_pos hδ_sub using hball
    let B : Ω → Opens Ω := fun w ↦
      ⟨{x | x.val.down.1 ∈ Metric.ball w.val.down.1 (δ w) ∧
            x.val.down.2 ∈ Metric.ball w.val.down.2 (δ w)},
        ((Metric.isOpen_ball.preimage continuous_fst).inter
          (Metric.isOpen_ball.preimage continuous_snd)).preimage
          (continuous_uliftDown.comp continuous_subtypeVal)⟩
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun w ↦ (B w : Set Ω)) (fun w ↦ (B w).isOpen)
      (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hδ_pos w),
        Metric.mem_ball_self (hδ_pos w)⟩)
    let eS : Fin s.card ≃ s := s.equivFin.symm
    let U₁ : Fin s.card → Set (Fin (d - q) → ℂ) :=
      fun i ↦ Metric.ball (eS i).val.val.down.1 (δ (eS i).val)
    let U₂ : Fin s.card → Set (Fin q → ℂ) :=
      fun i ↦ Metric.ball (eS i).val.val.down.2 (δ (eS i).val)
    have hU : ∀ i, IsOpen (U₁ i) ∧ Convex ℝ (U₁ i) ∧ IsOpen (U₂ i) ∧ Convex ℝ (U₂ i) := fun i ↦
      ⟨Metric.isOpen_ball, convex_ball _ _, Metric.isOpen_ball, convex_ball _ _⟩
    have hsub : ∀ i, ∀ a ∈ U₁ i, ∀ b ∈ U₂ i, ULift.up (a, b) ∈ Ω := fun i ↦ hδ_sub (eS i).val
    let P : Fin s.card → Opens Ω := fun i ↦
      ⟨{w | w.val.down.1 ∈ U₁ i ∧ w.val.down.2 ∈ U₂ i},
        (((hU i).1.preimage continuous_fst).inter
          ((hU i).2.2.1.preimage continuous_snd)).preimage
          (continuous_uliftDown.comp continuous_subtypeVal)⟩
    refine ⟨Finset.univ.sup P, fun w hw ↦ ?_, hprod_union s.card U₁ U₂ hU hsub j hj⟩
    obtain ⟨w₀, hw₀s, hwB⟩ := Set.mem_iUnion₂.mp (hs hw)
    exact Finset.le_sup (f := P) (Finset.mem_univ (eS.symm ⟨w₀, hw₀s⟩)) (by
      simpa [P, U₁, U₂, B] using hwB)
  obtain ⟨hHomQ, hCohQ⟩ :=
    (contSimplexFamily Ω).relativeVanishing_of_compact_open_subsingleton ℚ A j
      fun C hC ↦ let ⟨W, hCW, hQ, _⟩ := hcov C hC; ⟨W, hCW, hQ⟩
  obtain ⟨_, hCohC⟩ :=
    (smoothSimplexFamily E Ω).relativeVanishing_of_compact_open_subsingleton ℂ A j
      fun C hC ↦ let ⟨W, hCW, _, hC⟩ := hcov C hC; ⟨W, hCW, hC⟩
  exact ⟨hHomQ, hCohQ, hCohC⟩

/-- **Open Submanifold Relative Homology Vanishing (`j < 2 * q`)**. -/
theorem open_submanifold_relativeHomology_subsingleton {d q : ℕ}
    (Ω : Opens (ULift.{u} ((Fin (d - q) → ℂ) × (Fin q → ℂ)))) {j : ℕ} (hj : j < 2 * q) :
    Subsingleton ((contSimplexFamily Ω).RelativeHomology ℚ {w | w.val.down.2 ≠ 0} j) :=
  (open_submanifold_relativeHomology_and_cohomology_subsingleton Ω hj).1

/-- **Open Submanifold Relative Cohomology Vanishing (`j < 2 * q`)**. -/
theorem open_submanifold_relativeCohomology_subsingleton {d q : ℕ}
    (Ω : Opens (ULift.{u} ((Fin (d - q) → ℂ) × (Fin q → ℂ)))) {j : ℕ} (hj : j < 2 * q) :
    Subsingleton ((contSimplexFamily Ω).RelativeCohomology ℚ {w | w.val.down.2 ≠ 0} j) :=
  (open_submanifold_relativeHomology_and_cohomology_subsingleton Ω hj).2.1

/-- **Locally Modeled Complex Submanifold Relative Vanishing (`j < 2 * q`)**:
for ANY topological space `M : Type u`, ANY closed subset `S ⊆ M` locally modeled by complex
codimension-`q` submanifold charts (`e : OpenPartialHomeomorph M (ℂ^{d-q} × ℂ^q)` slicing `S` as
`{w.2 = 0}`), and ANY `j < 2 * q`, `H^j(M, Sᶜ; ℚ) = 0`! -/
theorem submanifold_relativeCohomology_subsingleton {M : Type u} [TopologicalSpace M]
    {d q : ℕ} (S : Set M) (hS_closed : IsClosed S)
    (hcharts : ∀ z ∈ S, ∃ e : OpenPartialHomeomorph M ((Fin (d - q) → ℂ) × (Fin q → ℂ)),
      z ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    {j : ℕ} (hj : j < 2 * q) :
    Subsingleton ((contSimplexFamily M).RelativeCohomology ℚ Sᶜ j) := by
  let A_open : Opens M := ⟨Sᶜ, hS_closed.isOpen_compl⟩
  -- Every point `x ∈ M` has an open neighborhood `U_x` with hereditary vanishing for `k < 2 * q`:
  have hloc : ∀ x : M, ∃ U : Opens M, x ∈ U ∧
      ∀ (V : Opens M), V ≤ U → ∀ k < 2 * q,
        Subsingleton (((contSimplexFamily M).restrictOpens V).RelativeCohomology
          ℚ (Subtype.val ⁻¹' (A_open : Set M)) k) := by
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨e, hxe, hslice⟩ := hcharts x hxS
      refine ⟨⟨e.source, e.open_source⟩, hxe, fun V hVe k hk ↦ ?_⟩
      let Ω_set : Set (ULift.{u} ((Fin (d - q) → ℂ) × (Fin q → ℂ))) :=
        ULift.up '' (e.target ∩ e.symm ⁻¹' (V : Set M))
      have hΩ_open : IsOpen Ω_set := by
        have h1 : IsOpen (e.target ∩ e.symm ⁻¹' (V : Set M)) :=
          e.isOpen_inter_preimage_symm V.isOpen
        have heq : Ω_set = ULift.down ⁻¹' (e.target ∩ e.symm ⁻¹' (V : Set M)) := by
          ext ⟨p⟩; simp [Ω_set]
        rw [heq]; exact h1.preimage continuous_uliftDown
      let Ω : Opens (ULift.{u} ((Fin (d - q) → ℂ) × (Fin q → ℂ))) := ⟨Ω_set, hΩ_open⟩
      let hHomeo : (V : Type u) ≃ₜ Ω :=
        { toFun := fun y ↦ ⟨ULift.up (e y.val), ⟨e y.val, ⟨e.map_source (hVe y.prop), by
            change e.symm (e y.val) ∈ V; rw [e.left_inv (hVe y.prop)]; exact y.prop⟩, rfl⟩⟩
          invFun := fun p ↦ ⟨e.symm p.val.down, by
            rcases p.prop with ⟨w, ⟨_, hwV⟩, hweq⟩
            have hw : w = p.val.down := congrArg ULift.down hweq
            exact hw ▸ hwV⟩
          left_inv := fun y ↦ Subtype.ext (e.left_inv (hVe y.prop))
          right_inv := fun p ↦ Subtype.ext (ULift.ext (by
            rcases p.prop with ⟨w, ⟨hwt, _⟩, hweq⟩
            have hw : w = p.val.down := congrArg ULift.down hweq
            exact e.right_inv (hw ▸ hwt)))
          continuous_toFun := Continuous.subtype_mk (continuous_uliftUp.comp
            (e.continuousOn.comp_continuous continuous_subtypeVal fun y ↦ hVe y.prop)) _
          continuous_invFun := Continuous.subtype_mk
            (e.continuousOn_symm.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
              fun p ↦ by
                rcases p.prop with ⟨w, ⟨hwt, _⟩, hweq⟩
                have hw : w = p.val.down := congrArg ULift.down hweq
                change p.val.down ∈ e.target
                exact hw ▸ hwt)
            (fun p ↦ by
              rcases p.prop with ⟨w, ⟨_, hwV⟩, hweq⟩
              have hw : w = p.val.down := congrArg ULift.down hweq
              change e.symm p.val.down ∈ V
              exact hw ▸ hwV) }
      have hA_iff : ∀ y : V, y ∈ Subtype.val ⁻¹' (A_open : Set M) ↔
          hHomeo y ∈ ({w | w.val.down.2 ≠ 0} : Set Ω) := fun y ↦ by
        change y.val ∉ S ↔ (e y.val).2 ≠ 0
        exact not_congr (hslice y.val (hVe y.prop))
      have hΩ_sub := open_submanifold_relativeCohomology_subsingleton Ω hk
      have hV_sub : Subsingleton ((contSimplexFamily V).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A_open : Set M)) k) :=
        (contRelativeCohomologyEquivOfHomeomorph ℚ hHomeo hA_iff k).symm.injective.subsingleton
      -- Transfer from `contSimplexFamily V` to `(contSimplexFamily M).restrictOpens V`:
      let fwd : SimpleCochainHom
          (((contSimplexFamily M).restrictOpens V).relativeCochainComplex ℚ
            (Subtype.val ⁻¹' (A_open : Set M)))
          ((contSimplexFamily V).relativeCochainComplex ℚ (Subtype.val ⁻¹' (A_open : Set M))) :=
        { f := fun r ↦
            { toFun := fun φ ↦
                ⟨fun τ ↦ φ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ φ.prop ⟨τ.val, trivial⟩ hτ⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      let bwd : SimpleCochainHom
          ((contSimplexFamily V).relativeCochainComplex ℚ (Subtype.val ⁻¹' (A_open : Set M)))
          (((contSimplexFamily M).restrictOpens V).relativeCochainComplex ℚ
            (Subtype.val ⁻¹' (A_open : Set M))) :=
        { f := fun r ↦
            { toFun := fun ψ ↦
                ⟨fun τ ↦ ψ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ ψ.prop ⟨τ.val, trivial⟩ hτ⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      exact (Function.LeftInverse.injective (f := fwd.cohom k) (g := bwd.cohom k) fun z ↦ by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl).subsingleton
    · refine ⟨A_open, hxS, fun V hVA k _ ↦ ?_⟩
      have hpre : (Subtype.val : V → M) ⁻¹' (A_open : Set M) = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ hVA y.prop
      rw [hpre]
      exact ((contSimplexFamily M).restrictOpens V).relativeCohomology_subsingleton_univ ℚ k
  choose U hxU hU_van using hloc
  refine ((contSimplexFamily M).relativeVanishing_of_compact_open_subsingleton ℚ Sᶜ j
    fun C hC ↦ ?_).2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x ↦ (U x : Set M)) (fun x ↦ (U x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨s.sup U, fun x hx ↦ ?_,
    hereditary_relativeVanishing_finset_sup (contSimplexFamily M) ℚ A_open (2 * q) U s
      (fun i _ ↦ hU_van i) (s.sup U) le_rfl j hj⟩
  obtain ⟨x₀, hx₀s, hxU₀⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Finset.le_sup (f := U) hx₀s hxU₀

/-- **Stratified Zariski-Closed Relative Vanishing (`j < 2 * c`)**:
for ANY smooth projective variety `X / Spec ℂ` of dimension `d`, ANY Zariski-closed subset
`Y ⊆ X` with `∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y`, and ANY `j < 2 * c`:
`H^j(X(ℂ), X(ℂ) \ Y(ℂ); ℚ) = 0`! -/
theorem zariskiClosed_relativeCohomology_subsingleton {X : Scheme.{u}} {d c : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (Y : Set X) (hY_closed : IsClosed Y)
    (hY_codim : ∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y)
    {j : ℕ} (hj : j < 2 * c) :
    Subsingleton ((contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
      {x | x.toSchemePoint ∉ Y} j) := by
  obtain ⟨S⟩ := exists_smoothStratification_of_codim_ge (d := d) (c := c) (toSpecC := toSpecC)
    Y hY_closed hY_codim
  let Z : Fin (S.length + 1) → Set (ComplexPoints toSpecC) :=
    fun i ↦ ComplexPoints.toSchemePoint ⁻¹' S.closed i
  have hZ_closed : ∀ i, IsClosed (Z i) := fun i ↦
    (S.isClosed_closed i).preimage (continuous_toSchemePoint_of_isProjective toSpecC)
  have hind : ∀ (n : ℕ) (hn : n ≤ S.length), ∀ k < 2 * c,
      Subsingleton ((contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
        (Z ⟨n, Nat.lt_succ_of_le hn⟩)ᶜ k) := by
    intro n
    induction n with
    | zero =>
      intro _ k _
      have h0 : (Z ⟨0, Nat.zero_lt_succ S.length⟩)ᶜ = Set.univ := by
        ext x; simp [Z, S.closed_zero]
      rw [h0]
      exact (contSimplexFamily _).relativeCohomology_subsingleton_univ ℚ k
    | succ n' ih =>
      intro hn k hk
      let i : Fin S.length := ⟨n', Nat.lt_of_succ_le hn⟩
      have hprev : Subsingleton ((contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
          (Z i.castSucc)ᶜ k) := ih (Nat.le_of_succ_le hn) k hk
      let U : Opens (ComplexPoints toSpecC) :=
        ⟨(Z i.castSucc)ᶜ, (hZ_closed i.castSucc).isOpen_compl⟩
      have hAU : (Z i.succ)ᶜ ⊆ (U : Set (ComplexPoints toSpecC)) :=
        Set.compl_subset_compl.mpr (Set.preimage_mono (S.mono i))
      -- Inside `U = (Z_i)ᶜ`, `Z_{i+1} ∩ U` is locally modeled by codim-`p_i` charts:
      let S_U : Set U := Subtype.val ⁻¹' (Z i.succ)
      have hSU_closed : IsClosed S_U := (hZ_closed i.succ).preimage continuous_subtypeVal
      have hSU_charts : ∀ z ∈ S_U, ∃ e : OpenPartialHomeomorph U
          ((Fin (d - S.stratumCodim i) → ℂ) × (Fin (S.stratumCodim i) → ℂ)),
          z ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S_U ↔ (e y).2 = 0 := by
        intro z hz
        have hz_notPrev : z.val.toSchemePoint ∉ S.closed i.castSucc := z.prop
        have hz_succ : z.val.toSchemePoint ∈ S.closed i.succ := hz
        rw [S.closed_succ_eq i] at hz_succ
        have hz_cl : z.val.toSchemePoint ∈ closure {S.stratumPoint i} :=
          hz_succ.resolve_left hz_notPrev
        have hz_reg : z.val ∈
            subvarietySmoothComplexPoints (toSpecC := toSpecC) (S.stratumPoint i) := by
          refine ⟨?_, ?_⟩
          · rw [subvarietyComplexPoints_eq_preimage]; exact hz_cl
          · intro hsing; exact hz_notPrev (S.sing_subset i hsing)
        obtain ⟨C⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (toSpecC := toSpecC)
          (S.stratumPoint i) (S.coheight_eq i) z.val hz_reg
        let eU : OpenPartialHomeomorph U
            ((Fin (d - S.stratumCodim i) → ℂ) × (Fin (S.stratumCodim i) → ℂ)) :=
          C.toOpenPartialHomeomorph.subtypeRestr ⟨z⟩
        refine ⟨eU, ?_, fun y hy ↦ ?_⟩
        · rw [C.toOpenPartialHomeomorph.subtypeRestr_source ⟨z⟩]
          exact C.mem_source
        · rw [C.toOpenPartialHomeomorph.subtypeRestr_source ⟨z⟩] at hy
          have hmem_Z : y.val ∈ subvarietyComplexPoints toSpecC (S.stratumPoint i) ↔
              (eU y).2 = 0 := C.mem_subvariety_iff y.val hy
          rw [← hmem_Z, subvarietyComplexPoints_eq_preimage]
          change y.val.toSchemePoint ∈ S.closed i.succ ↔
            y.val.toSchemePoint ∈ closure {S.stratumPoint i}
          rw [S.closed_succ_eq i]
          exact ⟨fun h ↦ h.resolve_left y.prop, fun h ↦ Or.inr h⟩
      have hk_p : k < 2 * S.stratumCodim i :=
        lt_of_lt_of_le hk (Nat.mul_le_mul_left 2 (S.codim_ge i))
      have hSU_van : Subsingleton ((contSimplexFamily U).RelativeCohomology ℚ S_Uᶜ k) :=
        submanifold_relativeCohomology_subsingleton S_U hSU_closed hSU_charts hk_p
      have hres_van : Subsingleton
          (((contSimplexFamily (ComplexPoints toSpecC)).restrictOpens U).RelativeCohomology
            ℚ (Subtype.val ⁻¹' (Z i.succ)ᶜ) k) := by
        let fwd : SimpleCochainHom
            (((contSimplexFamily (ComplexPoints toSpecC)).restrictOpens U).relativeCochainComplex ℚ
              (Subtype.val ⁻¹' (Z i.succ)ᶜ))
            ((contSimplexFamily U).relativeCochainComplex ℚ S_Uᶜ) :=
          { f := fun r ↦
              { toFun := fun φ ↦
                  ⟨fun τ ↦ φ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ φ.prop ⟨τ.val, trivial⟩ hτ⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            comm := fun _ _ ↦ rfl }
        let bwd : SimpleCochainHom
            ((contSimplexFamily U).relativeCochainComplex ℚ S_Uᶜ)
            (((contSimplexFamily (ComplexPoints toSpecC)).restrictOpens U).relativeCochainComplex ℚ
              (Subtype.val ⁻¹' (Z i.succ)ᶜ)) :=
          { f := fun r ↦
              { toFun := fun ψ ↦
                  ⟨fun τ ↦ ψ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ ψ.prop ⟨τ.val, trivial⟩ hτ⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            comm := fun _ _ ↦ rfl }
        exact (Function.LeftInverse.injective (f := fwd.cohom k) (g := bwd.cohom k) fun x ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl).subsingleton
      exact (contSimplexFamily
          (ComplexPoints toSpecC)).relativeCohomology_subsingleton_of_openTriple ℚ U hAU k
  have hlast := hind S.length le_rfl j hj
  have hEq : (Z ⟨S.length, Nat.lt_succ_self S.length⟩)ᶜ =
      {x | x.toSchemePoint ∉ Y} := by
    ext x
    change x.toSchemePoint ∉ S.closed (Fin.last S.length) ↔ x.toSchemePoint ∉ Y
    rw [S.closed_last]
  rwa [hEq] at hlast

end ProductBoxAndStratifiedVanishing

-- === SECTION 3: Singular Locus Excision, Local Thom Classes, and Global Cycle Class ===

section ExcisionAndFiberPoincare

/-- Canonical `K`-linear identification between `((contSimplexFamily M).restrictOpens U)` and
`contSimplexFamily U` on relative cohomology for any `U : Opens M` and `A : Set M`. -/
def SimplexFamily.contRestrictOpensRelativeEquiv {M : Type u} [TopologicalSpace M]
    (K : Type*) [Field K] (U : Opens M) (A : Set M) (k : ℕ) :
    ((contSimplexFamily M).restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' A) k ≃ₗ[K]
      (contSimplexFamily U).RelativeCohomology K (Subtype.val ⁻¹' A) k :=
  let fwd : SimpleCochainHom
      (((contSimplexFamily M).restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A))
      ((contSimplexFamily U).relativeCochainComplex K (Subtype.val ⁻¹' A)) :=
    { f := fun _ ↦
        { toFun := fun φ ↦ ⟨fun τ ↦ φ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ φ.prop ⟨τ.val, trivial⟩ hτ⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  let bwd : SimpleCochainHom
      ((contSimplexFamily U).relativeCochainComplex K (Subtype.val ⁻¹' A))
      (((contSimplexFamily M).restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A)) :=
    { f := fun _ ↦
        { toFun := fun ψ ↦ ⟨fun τ ↦ ψ.val ⟨τ.val, trivial⟩, fun τ hτ ↦ ψ.prop ⟨τ.val, trivial⟩ hτ⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap (fwd.cohom k) (bwd.cohom k)
    (LinearMap.ext fun x ↦ by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- **Singular-Locus Excision Isomorphism** (`subvariety_excision_singularLocus_equiv`):
for ANY irreducible closed subvariety `Z = closure {η}` of codimension `p` in a smooth projective
`d`-dimensional variety `X / Spec ℂ`, restricting to the complement `U₀ = X(ℂ) \ Z_sing(ℂ)` of the
singular locus induces a canonical `ℚ`-linear isomorphism
`H^{2p}(X(ℂ), X(ℂ) \ Z(ℂ); ℚ) ≃ₗ[ℚ] H^{2p}(U₀, U₀ \ Z_reg(ℂ); ℚ)`! -/
def subvariety_excision_singularLocus_equiv {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = p) :
    let Z_pts := subvarietyComplexPoints toSpecC η
    let U₀ : Opens (ComplexPoints toSpecC) :=
      ⟨(subvarietySingComplexPoints (toSpecC := toSpecC) η)ᶜ,
       (isClosed_subvarietySingComplexPoints (toSpecC := toSpecC) η).isOpen_compl⟩
    (contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ Z_ptsᶜ (2 * p) ≃ₗ[ℚ]
      (contSimplexFamily U₀).RelativeCohomology ℚ (Subtype.val ⁻¹' Z_ptsᶜ) (2 * p) :=
  let Z_pts := subvarietyComplexPoints toSpecC η
  let U₀ : Opens (ComplexPoints toSpecC) :=
    ⟨(subvarietySingComplexPoints (toSpecC := toSpecC) η)ᶜ,
     (isClosed_subvarietySingComplexPoints (toSpecC := toSpecC) η).isOpen_compl⟩
  have hsing_codim : ∀ x ∈ subvarietySingSet (toSpecC := toSpecC) η,
      ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight x :=
    (subvariety_smoothLocus_relativeDimension (d := d) (p := p) (toSpecC := toSpecC) η hη).2.2
  have hsing_eq : (U₀ : Set (ComplexPoints toSpecC)) =
      {x | x.toSchemePoint ∉ subvarietySingSet (toSpecC := toSpecC) η} := rfl
  have hU₀_van_0 : Subsingleton ((contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
      (U₀ : Set (ComplexPoints toSpecC)) (2 * p)) :=
    hsing_eq.symm ▸ zariskiClosed_relativeCohomology_subsingleton (d := d) (c := p + 1)
      (subvarietySingSet (toSpecC := toSpecC) η)
      (isClosed_subvarietySingSet (toSpecC := toSpecC) η) hsing_codim (by omega)
  have hU₀_van_1 : Subsingleton ((contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
      (U₀ : Set (ComplexPoints toSpecC)) (2 * p + 1)) :=
    hsing_eq.symm ▸ zariskiClosed_relativeCohomology_subsingleton (d := d) (c := p + 1)
      (subvarietySingSet (toSpecC := toSpecC) η)
      (isClosed_subvarietySingSet (toSpecC := toSpecC) η) hsing_codim (by omega)
  have hsub : Z_ptsᶜ ⊆ (U₀ : Set (ComplexPoints toSpecC)) :=
    Set.compl_subset_compl.mpr (subvarietySingComplexPoints_subset (toSpecC := toSpecC) η)
  (LinearEquiv.ofBijective _
    ((contSimplexFamily (ComplexPoints toSpecC)).openPullbackRelative_bijective_of_subsingleton
      ℚ U₀ hsub (2 * p))).trans
    (SimplexFamily.contRestrictOpensRelativeEquiv ℚ U₀ Z_ptsᶜ (2 * p))

/-- Existence of a smooth nonnegative unit-integral 1D bump function supported in `(-a / 2, a / 2)`
for any `a > 0`. -/
lemma exists_unitBump1D {a : ℝ} (ha : 0 < a) :
    ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ t, 0 ≤ e t) ∧ (∀ t, a / 2 ≤ abs t → e t = 0) ∧
      ∫ t : ℝ, e t = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨a / 4, a / 2, by positivity, by linarith⟩
  have hχ_int : Integrable χ := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hI_pos : 0 < ∫ t : ℝ, χ t := by
    have h0 : 0 < χ 0 := by
      rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      exact zero_lt_one
    exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero χ.continuous hχ_int
      (fun _ ↦ χ.nonneg) h0.ne'
  refine ⟨fun t ↦ (∫ s : ℝ, χ s)⁻¹ * χ t, contDiff_const.mul χ.contDiff,
    fun t ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) χ.nonneg, fun t ht ↦ ?_, ?_⟩
  · have hzero : χ t = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
    change (∫ s : ℝ, χ s)⁻¹ * χ t = 0
    rw [hzero, mul_zero]
  · rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hI_pos.ne']

/-- Helper: linear change of variables relating `∫ s in (-a)..t, g s` and
`(t + a) • ∫ u in Icc 0 1, g (-a + u * (t + a))` for continuous `g : ℝ → F`. -/
private lemma smul_integral_Icc_zero_one_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (_hg : Continuous g) (a t : ℝ) :
    (t + a) • ∫ u in Set.Icc (0 : ℝ) 1, g (-a + u * (t + a)) = ∫ s in (-a)..t, g s := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hta : t + a = 0
  · have ht : t = -a := by linarith
    rw [hta, zero_smul, ht, intervalIntegral.integral_same]
  · have h1 := intervalIntegral.smul_integral_comp_mul_right
      (f := fun s ↦ g (-a + s)) (a := (0 : ℝ)) (b := 1) (c := t + a)
    simp only [zero_mul, one_mul] at h1
    rw [h1, intervalIntegral.integral_comp_add_left g (-a), add_zero]
    have hta' : -a + (t + a) = t := by ring
    rw [hta']

/-- Cumulative distribution function `E(t) = ∫ s in (-a)..t, e s` written in smooth parametric form
`(t + a) * ∫ u in Icc 0 1, e (-a + u * (t + a))`. -/
private def bumpCum1D (a : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t + a) * ∫ u in Set.Icc (0 : ℝ) 1, e (-a + u * (t + a))

private lemma bumpCum1D_eq_intervalIntegral {a : ℝ} {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (t : ℝ) :
    bumpCum1D a e t = ∫ s in (-a)..t, e s := by
  simpa [bumpCum1D, smul_eq_mul] using
    smul_integral_Icc_zero_one_eq_intervalIntegral he.continuous a t

private lemma bumpCum1D_contDiff {a : ℝ} {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (bumpCum1D a e) := by
  let g : ℝ → ℝ → ℝ := fun t u ↦ e (-a + u * (t + a))
  have hg_cd : ContDiffOn ℝ ∞ g.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (he.comp (contDiff_const.add
      (contDiff_snd.mul (contDiff_fst.add contDiff_const)))).contDiffOn
  have hint_cd : ContDiffOn ℝ ∞ (fun t ↦ ∫ u in Set.Icc (0 : ℝ) 1, g t u) Set.univ :=
    ContDiffOn.parametric_integral isOpen_univ isCompact_Icc Subset.rfl hg_cd (by simp)
  exact (contDiff_id.add contDiff_const).mul (contDiffOn_univ.mp hint_cd)

private lemma bumpCum1D_hasDerivAt {a : ℝ} {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (t : ℝ) :
    HasDerivAt (bumpCum1D a e) (e t) t := by
  have hEq : bumpCum1D a e = fun x ↦ ∫ s in (-a)..x, e s :=
    funext (bumpCum1D_eq_intervalIntegral he)
  rw [hEq]
  exact intervalIntegral.integral_hasDerivAt_right (he.continuous.intervalIntegrable _ _)
    (he.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) he.continuous.continuousAt

private lemma bumpCum1D_props {a : ℝ} (ha : 0 < a) {e : ℝ → ℝ} (he_cd : ContDiff ℝ ∞ e)
    (he_nn : ∀ t, 0 ≤ e t) (he_supp : ∀ t, a / 2 ≤ abs t → e t = 0)
    (he_int : ∫ t : ℝ, e t = 1) :
    (∀ t, t ≤ -a → bumpCum1D a e t = 0) ∧
    (∀ t, a ≤ t → bumpCum1D a e t = 1) ∧
    (∀ t, 0 ≤ bumpCum1D a e t ∧ bumpCum1D a e t ≤ 1) := by
  have he_out : ∀ s, s ∉ Set.Icc (-a) a → e s = 0 := fun s hs ↦ by
    apply he_supp
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hIcc : ∫ s in (-a)..a, e s = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero he_out, he_int]
  have hle : ∀ t, t ≤ -a → bumpCum1D a e t = 0 := fun t ht ↦ by
    rw [bumpCum1D_eq_intervalIntegral he_cd, intervalIntegral.integral_symm]
    suffices ∫ s in t..(-a), e s = 0 by rw [this, neg_zero]
    rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ he_supp s ?_
    rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
  have hge : ∀ t, a ≤ t → bumpCum1D a e t = 1 := fun t ht ↦ by
    rw [bumpCum1D_eq_intervalIntegral he_cd,
      ← intervalIntegral.integral_add_adjacent_intervals
        (he_cd.continuous.intervalIntegrable (-a) a) (he_cd.continuous.intervalIntegrable a t),
      hIcc]
    suffices ∫ s in a..t, e s = 0 by rw [this, add_zero]
    rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ he_supp s ?_
    rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]
  refine ⟨hle, hge, fun t ↦ ?_⟩
  by_cases h1 : t ≤ -a
  · rw [hle t h1]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    by_cases h2 : a ≤ t
    · rw [hge t h2]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at h2
      rw [bumpCum1D_eq_intervalIntegral he_cd]
      constructor
      · exact intervalIntegral.integral_nonneg h1.le fun s _ ↦ he_nn s
      · rw [← hIcc,
          ← intervalIntegral.integral_add_adjacent_intervals
            (he_cd.continuous.intervalIntegrable (-a) t) (he_cd.continuous.intervalIntegrable t a)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) h2.le fun s _ ↦ he_nn s]

/-- Wedge product `(e(t) dt) ∧ π^* β` on `ℝ × E` for a 1D function `e : ℝ → ℝ` and an `E`-form
`β : E → (E [⋀^Fin k]→L[ℝ] ℂ)`. -/
private def dtWedge1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (e : ℝ → ℝ) (β : E → (E [⋀^Fin k]→L[ℝ] ℂ)) (p : ℝ × E) :
    (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  (e p.1 : ℂ) •
    ((ContinuousLinearMap.fst ℝ ℝ E).comp
      (ContinuousLinearMap.id ℝ (ℝ × E)) |> fun _ ↦
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
          ((β p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E))))

private lemma dtWedge1D_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (e : ℝ → ℝ) (β : E → (E [⋀^Fin k]→L[ℝ] ℂ)) (p : ℝ × E) (v : Fin (k + 1) → ℝ × E) :
    dtWedge1D e β p v =
      (e p.1 : ℂ) * ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
        ((v i).1 • β p.2 (fun j ↦ (Fin.removeNth i v j).2)) := by
  simp only [dtWedge1D, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- Fiberwise integral `I_α(x) = ∫ s in [-a, a], ι_{∂_t} α(s, x) ds` on `E` for a `(k + 1)`-form
`α` on `ℝ × E`. -/
private def fiberIntegral1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : ℝ) (α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) (x : E) :
    E [⋀^Fin k]→L[ℝ] ℂ :=
  ∫ s in Set.Icc (-a) a, iotaT E k (α (s, x))

/-- Fiberwise primitive `F_α(t, x) = ∫ s in (-a)..t, ι_{∂_t} α(s, x) ds` written in smooth
parametric form `(t + a) • ∫ u in [0, 1], ι_{∂_t} α(-a + u (t + a), x) du`. -/
private def fiberPrim1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : ℝ) (α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) (p : ℝ × E) :
    E [⋀^Fin k]→L[ℝ] ℂ :=
  (p.1 + a) • ∫ u in Set.Icc (0 : ℝ) 1, iotaT E k (α (-a + u * (p.1 + a), p.2))

/-- **1D Fiberwise Compactly Supported Poincaré Homotopy Operator** on `ℝ × E`:
`K_a(α)(t, x) = π^* (F_α(t, x) - E(t) • I_α(x))`.
Simultaneously yields the compactly supported Poincaré lemma on boxes/convex opens AND the
quantitative `O(a · ‖α‖_{L^∞})` primitive (with ZERO derivatives of `α`!) for Bott–Tu gluing. -/
private def fiberCompactHomotopy1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : ℝ) (e : ℝ → ℝ) (α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) (p : ℝ × E) :
    (ℝ × E) [⋀^Fin k]→L[ℝ] ℂ :=
  (fiberPrim1D a α p - (bumpCum1D a e p.1 : ℂ) • fiberIntegral1D a α p.2).compContinuousLinearMap
    (ContinuousLinearMap.snd ℝ ℝ E)

private lemma fiberIntegral1D_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {U : Set E} (hU : IsOpen U) {a : ℝ}
    {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fiberIntegral1D a α) U := by
  let g : E → ℝ → (E [⋀^Fin k]→L[ℝ] ℂ) := fun x s ↦ iotaT E k (α (s, x))
  have hg_cd : ContDiffOn ℝ ∞ g.uncurry (U ×ˢ Set.Icc (-a) a) :=
    (iotaT E k).contDiff.comp_contDiffOn
      (hα.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun p hp ↦ ⟨Set.mem_univ _, hp.1⟩)
  exact ContDiffOn.parametric_integral hU isCompact_Icc Subset.rfl hg_cd (by simp)

private lemma fiberPrim1D_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {U : Set E} (hU : IsOpen U) {a : ℝ}
    {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fiberPrim1D a α) (Set.univ ×ˢ U) := by
  let g : (ℝ × E) → ℝ → (E [⋀^Fin k]→L[ℝ] ℂ) :=
    fun p u ↦ iotaT E k (α (-a + u * (p.1 + a), p.2))
  have hg_cd : ContDiffOn ℝ ∞ g.uncurry ((Set.univ ×ˢ U) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ (-a + q.2 * (q.1.1 + a), q.1.2))
        ((Set.univ ×ˢ U) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (contDiff_const.add
        (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).add contDiff_const))).prodMk
        (contDiff_snd.comp contDiff_fst) |>.contDiffOn
    exact (iotaT E k).contDiff.comp_contDiffOn
      (hα.comp hmap fun q hq ↦ ⟨Set.mem_univ _, hq.1.2⟩)
  have hint_cd : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ ∫ u in Set.Icc (0 : ℝ) 1, g p u)
      (Set.univ ×ˢ U) :=
    ContDiffOn.parametric_integral (isOpen_univ.prod hU) isCompact_Icc Subset.rfl hg_cd (by simp)
  exact ((contDiff_fst.add contDiff_const).contDiffOn).smul hint_cd

private lemma fiberCompactHomotopy1D_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {U : Set E} (hU : IsOpen U) {a : ℝ}
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e)
    {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fiberCompactHomotopy1D a e α) (Set.univ ×ˢ U) := by
  have h1 := fiberPrim1D_contDiffOn (a := a) hU hα
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (bumpCum1D a e p.1 : ℂ) • fiberIntegral1D a α p.2)
      (Set.univ ×ˢ U) :=
    ((Complex.ofRealCLM.contDiff.comp ((bumpCum1D_contDiff he).comp contDiff_fst)).contDiffOn).smul
      ((fiberIntegral1D_contDiffOn (a := a) hU hα).comp contDiffOn_snd fun _ hp ↦ hp.2)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.comp_contDiffOn (h1.sub h2)

private lemma fiberPrim1D_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {U : Set E} (a : ℝ) {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U)) {x : E} (hx : x ∈ U) (t : ℝ) :
    fiberPrim1D a α (t, x) = ∫ s in (-a)..t, iotaT E k (α (s, x)) := by
  have hcont : Continuous (fun s : ℝ ↦ iotaT E k (α (s, x))) :=
    (iotaT E k).continuous.comp
      (hα.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun s ↦ ⟨Set.mem_univ s, hx⟩)
  exact smul_integral_Icc_zero_one_eq_intervalIntegral hcont a t

private lemma fiberCompactHomotopy1D_eq_zero_of_abs_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {U : Set E} {a : ℝ} (ha : 0 < a) {e : ℝ → ℝ}
    (he_cd : ContDiff ℝ ∞ e) (he_nn : ∀ t, 0 ≤ e t) (he_supp : ∀ t, a / 2 ≤ abs t → e t = 0)
    (he_int : ∫ t : ℝ, e t = 1)
    {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (hα_supp : ∀ t x, x ∈ U → a ≤ abs t → α (t, x) = 0)
    {p : ℝ × E} (hpU : p.2 ∈ U) (hpa : a ≤ abs p.1) :
    fiberCompactHomotopy1D a e α p = 0 := by
  obtain ⟨hE_le, hE_ge, _⟩ := bumpCum1D_props ha he_cd he_nn he_supp he_int
  have hcont : Continuous (fun s : ℝ ↦ iotaT E k (α (s, p.2))) :=
    (iotaT E k).continuous.comp
      (hα.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun s ↦ ⟨Set.mem_univ s, hpU⟩)
  suffices hsub : fiberPrim1D a α p - (bumpCum1D a e p.1 : ℂ) • fiberIntegral1D a α p.2 = 0 by
    dsimp only [fiberCompactHomotopy1D]
    rw [hsub]; ext _; rfl
  rw [fiberPrim1D_eq_intervalIntegral a hα hpU p.1]
  rcases le_or_gt p.1 (-a) with h1 | h1
  · rw [hE_le p.1 h1, Complex.ofReal_zero, zero_smul, sub_zero, intervalIntegral.integral_symm]
    suffices ∫ s in p.1..(-a), iotaT E k (α (s, p.2)) = 0 by rw [this, neg_zero]
    rw [intervalIntegral.integral_of_le h1]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    rw [hα_supp s p.2 hpU (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]), map_zero]
  · have h2 : a ≤ p.1 := by
      rcases le_abs.mp hpa with hpos | hneg
      · exact hpos
      · linarith
    rw [hE_ge p.1 h2, Complex.ofReal_one, one_smul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-a) a) (hcont.intervalIntegrable a p.1)]
    have htail : ∫ s in a..p.1, iotaT E k (α (s, p.2)) = 0 := by
      rw [intervalIntegral.integral_of_le h2]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [hα_supp s p.2 hpU (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]), map_zero]
    rw [htail, add_zero, intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact sub_self _

/-- Explicit `L^∞` operator-norm bound for `fiberCompactHomotopy1D`:
`‖K_a(α)(t, x)‖ ≤ 4 · a · M` (ZERO derivatives of `α`!). -/
private lemma fiberCompactHomotopy1D_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {U : Set E} {a : ℝ} (ha : 0 < a) {e : ℝ → ℝ}
    (he_cd : ContDiff ℝ ∞ e) (he_nn : ∀ t, 0 ≤ e t) (he_supp : ∀ t, a / 2 ≤ abs t → e t = 0)
    (he_int : ∫ t : ℝ, e t = 1)
    {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (hα_supp : ∀ t x, x ∈ U → a ≤ abs t → α (t, x) = 0)
    {x : E} (hx : x ∈ U) {M : ℝ} (hM : 0 ≤ M)
    (hα_le : ∀ s ∈ Set.Icc (-a) a, ‖α (s, x)‖ ≤ M) (t : ℝ) :
    ‖fiberCompactHomotopy1D a e α (t, x)‖ ≤ 4 * a * M := by
  by_cases hta : a ≤ abs t
  · rw [fiberCompactHomotopy1D_eq_zero_of_abs_ge ha he_cd he_nn he_supp he_int hα hα_supp hx hta,
      norm_zero]
    positivity
  · push Not at hta
    have htIcc : t ∈ Set.Icc (-a) a := abs_le.mp hta.le
    obtain ⟨_, _, hE_bnd⟩ := bumpCum1D_props ha he_cd he_nn he_supp he_int
    have hiota_le : ∀ ξ : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ, ‖iotaT E k ξ‖ ≤ ‖ξ‖ := fun ξ ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg ξ)]
      intro v
      rw [iotaT_apply]
      let w : Fin (k + 1) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, v j))
      calc ‖ξ w‖
          ≤ ‖ξ‖ * ∏ i : Fin (k + 1), ‖w i‖ := ξ.le_opNorm w
        _ = ‖ξ‖ * ∏ j : Fin k, ‖v j‖ := by
            congr 1
            rw [Fin.prod_univ_succ (n := k)]
            simp [w, Fin.cons_zero, Fin.cons_succ, Prod.norm_def]
    have hcomp_le : ∀ η : E [⋀^Fin k]→L[ℝ] ℂ,
        ‖η.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E)‖ ≤ ‖η‖ := fun η ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg η)]
      intro v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      calc ‖η (fun j ↦ (v j).2)‖
          ≤ ‖η‖ * ∏ j : Fin k, ‖(v j).2‖ := η.le_opNorm _
        _ ≤ ‖η‖ * ∏ j : Fin k, ‖v j‖ := by
            gcongr; exact norm_snd_le _
    have hF_le : ‖fiberPrim1D a α (t, x)‖ ≤ 2 * a * M := by
      rw [fiberPrim1D_eq_intervalIntegral a hα hx t]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := t) (C := M)
        (fun s hs ↦ by
          have hsI : s ∈ Set.Icc (-a) a := by
            rw [Set.uIoc_of_le htIcc.1] at hs
            exact ⟨hs.1.le, hs.2.trans htIcc.2⟩
          exact (hiota_le _).trans (hα_le s hsI))
      have hdist : abs (t - (-a)) ≤ 2 * a := by
        rw [abs_of_nonneg (by linarith [htIcc.1])]; linarith [htIcc.2]
      calc ‖∫ s in (-a)..t, iotaT E k (α (s, x))‖
          ≤ M * abs (t - (-a)) := h1
        _ ≤ M * (2 * a) := mul_le_mul_of_nonneg_left hdist hM
        _ = 2 * a * M := by ring
    have hI_le : ‖fiberIntegral1D a α x‖ ≤ 2 * a * M := by
      dsimp only [fiberIntegral1D]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a) (C := M)
        (fun s hs ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hs
          exact (hiota_le _).trans (hα_le s ⟨hs.1.le, hs.2⟩))
      have hdist : abs (a - (-a)) = 2 * a := by rw [abs_of_nonneg (by linarith)]; ring
      rw [hdist] at h1; linarith
    have hE_norm : ‖(bumpCum1D a e t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hE_bnd t).1]; exact (hE_bnd t).2
    calc ‖fiberCompactHomotopy1D a e α (t, x)‖
        ≤ ‖fiberPrim1D a α (t, x) - (bumpCum1D a e t : ℂ) • fiberIntegral1D a α x‖ := hcomp_le _
      _ ≤ ‖fiberPrim1D a α (t, x)‖ + ‖(bumpCum1D a e t : ℂ)‖ * ‖fiberIntegral1D a α x‖ :=
          (norm_sub_le _ _).trans (by rw [norm_smul])
      _ ≤ 2 * a * M + 1 * (2 * a * M) := by
          gcongr
      _ = 4 * a * M := by ring

/-- Closedness of `fiberIntegral1D`: if `extDeriv α = 0` on `univ ×ˢ U` and `α = 0` for `abs t ≥ a`,
then `extDeriv (fiberIntegral1D a α) = 0` on `U`! -/
private lemma setIntegral_finset_sum_loc {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {s : Set α} (t : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a u, f i x) = fun x ↦ f a x + ∑ i ∈ u, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    have hint_u : IntegrableOn (fun x ↦ ∑ i ∈ u, f i x) s μ := by
      have hfu : ∀ i ∈ u, IntegrableOn (f i) s μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih h1 ha hf
      induction u using Finset.induction_on with
      | empty => simp
      | insert b v hb ihv =>
        have hEq : (fun x ↦ ∑ i ∈ insert b v, f i x) = fun x ↦ f b x + ∑ i ∈ v, f i x :=
          funext fun x ↦ Finset.sum_insert hb
        rw [hEq]
        exact (hfu b (Finset.mem_insert_self b v)).add
          (ihv fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi))
    rw [h1, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a u)) hint_u,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma extDeriv_fiberIntegral1D_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {U : Set E} (hU : IsOpen U) {a : ℝ}
    (ha : 0 < a) {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (hα_supp : ∀ t x, x ∈ U → a ≤ abs t → α (t, x) = 0)
    (hα_cl : ∀ p ∈ Set.univ ×ˢ U, extDeriv α p = 0) {x : E} (hx : x ∈ U) :
    extDeriv (fiberIntegral1D a α) x = 0 := by
  let g : E → ℝ → (E [⋀^Fin k]→L[ℝ] ℂ) := fun y s ↦ iotaT E k (α (s, y))
  have hg_cd : ContDiffOn ℝ 1 g.uncurry (U ×ˢ Set.Icc (-a) a) :=
    ((iotaT E k).contDiff.comp_contDiffOn
      (hα.comp (contDiffOn_snd.prodMk contDiffOn_fst)
        fun p (hp : p ∈ U ×ˢ Set.Icc (-a) a) ↦ ⟨Set.mem_univ _, hp.1⟩)).of_le
      (by simp)
  have hfd : HasFDerivAt (fiberIntegral1D a α)
      (∫ s in Set.Icc (-a) a, fderiv ℝ (fun y ↦ g y s) x) x :=
    hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hx) isCompact_Icc (by simp) Subset.rfl hg_cd
  have hfd_g : ∀ s : ℝ, fderiv ℝ (fun y ↦ g y s) x =
      (iotaT E k).comp ((fderiv ℝ α (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := fun s ↦ by
    have hα_d : HasFDerivAt α (fderiv ℝ α (s, x)) (s, x) :=
      ((hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ s, hx⟩)).differentiableAt
        (by simp)).hasFDerivAt
    exact ((iotaT E k).hasFDerivAt.comp x
      (hα_d.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)))).fderiv
  have hα_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ α) (Set.univ ×ˢ U) :=
    (hα.fderivWithin (isOpen_univ.prod hU).uniqueDiffOn (by simp)).congr
      fun p hp ↦ (fderivWithin_of_isOpen (isOpen_univ.prod hU) hp).symm
  have hfd_int : IntegrableOn (fun s : ℝ ↦ fderiv ℝ (fun y ↦ g y s) x)
      (Set.Icc (-a) a) volume := by
    have hEq : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ g y s) x) = fun s ↦
        (iotaT E k).comp ((fderiv ℝ α (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      funext hfd_g
    rw [hEq]
    let compL : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ]
        (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) :=
      (ContinuousLinearMap.compL ℝ E _ _ (iotaT E k)).comp
        ((ContinuousLinearMap.compL ℝ E (ℝ × E) _).flip (ContinuousLinearMap.inr ℝ ℝ E))
    exact (compL.continuous.comp_continuousOn
      (hα_fd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s _ ↦ ⟨Set.mem_univ s, hx⟩)).integrableOn_compact isCompact_Icc
  ext v
  change extDeriv (fiberIntegral1D a α) x v = 0
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd.fderiv]
  have hterm : ∀ j : Fin (k + 1),
      ((-1 : ℤ) ^ j.val) •
        ((∫ s in Set.Icc (-a) a, fderiv ℝ (fun y ↦ g y s) x) (v j)) (Fin.removeNth j v) =
      ∫ s in Set.Icc (-a) a, ((-1 : ℤ) ^ j.val) •
        (fderiv ℝ α (s, x) ((0 : ℝ), v j))
          (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) := fun j ↦ by
    let evj : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
      ((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.removeNth j v)).comp
        (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (v j)))
    change evj (∫ s in Set.Icc (-a) a, fderiv ℝ (fun y ↦ g y s) x) = _
    rw [← evj.integral_comp_comm hfd_int]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp [evj]; rw [hfd_g s]; exact congrArg (((-1 : ℤ) ^ j.val) • ·) (iotaT_apply _ _)
  simp_rw [hterm]
  have hint_j : ∀ j : Fin (k + 1), IntegrableOn (fun s : ℝ ↦ ((-1 : ℤ) ^ j.val) •
      (fderiv ℝ α (s, x) ((0 : ℝ), v j))
        (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
      (Set.Icc (-a) a) volume := fun j ↦ by
    let evj : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
      ((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ
        (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))).comp
        (ContinuousLinearMap.apply ℝ _ ((0 : ℝ), v j)))
    exact (evj.continuous.comp_continuousOn
      (hα_fd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s _ ↦ ⟨Set.mem_univ s, hx⟩)).integrableOn_compact isCompact_Icc
  rw [← setIntegral_finset_sum_loc _ fun j _ ↦ hint_j j]
  -- Pointwise: `∑_j (-1)^j (Dα(0, v_j))(e_t, v_{\hat j}) = (Dα(e_t))(v) - (dα)(e_t, v)`:
  have hpt : ∀ s ∈ Set.Icc (-a) a,
      (∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
        (fderiv ℝ α (s, x) ((0 : ℝ), v j))
          (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) =
      (fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)) := fun s _ ↦ by
    let w : Fin (k + 2) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ ((0 : ℝ), v j))
    have h0 := congrArg (fun ξ ↦ ξ w) (hα_cl (s, x) ⟨Set.mem_univ s, hx⟩)
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, one_smul] at h0
    change ((fderiv ℝ α (s, x) (w 0)) (Fin.removeNth 0 w)) + _ = 0 at h0
    have hw0 : w 0 = ((1 : ℝ), (0 : E)) := Fin.cons_zero _ _
    have hrem0 : Fin.removeNth 0 w = fun j ↦ ((0 : ℝ), v j) := by
      rw [Fin.removeNth_zero]; exact Fin.tail_cons _ _
    rw [hw0, hrem0] at h0
    have htail : ∀ j : Fin (k + 1),
        ((-1 : ℤ) ^ j.succ.val) • (fderiv ℝ α (s, x) (w j.succ)) (Fin.removeNth j.succ w) =
        - (((-1 : ℤ) ^ j.val) •
          (fderiv ℝ α (s, x) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) := fun j ↦ by
      dsimp only [w]
      rw [Fin.cons_succ, fin_removeNth_succ_cons, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      rfl
    simp_rw [htail, Finset.sum_neg_distrib] at h0
    exact (sub_eq_zero.mp h0).symm
  rw [setIntegral_congr_fun measurableSet_Icc hpt, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ s ∈ Set.uIcc (-a) a,
      HasDerivAt (fun r : ℝ ↦ α (r, x) (fun j ↦ (0, v j)))
        ((fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j))) s := fun s _ ↦ by
    have hα_d : HasFDerivAt α (fderiv ℝ α (s, x)) (s, x) :=
      ((hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ s, hx⟩)).differentiableAt
        (by simp)).hasFDerivAt
    exact (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ
      (fun j ↦ (0, v j))).hasFDerivAt.comp_hasDerivAt s
      (hα_d.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)))
  have hcont : ContinuousOn (fun s : ℝ ↦ (fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)))
      (Set.uIcc (-a) a) := by
    let ev0 : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
      (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (fun j ↦ (0, v j))).comp
        (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : E)))
    exact ev0.continuous.comp_continuousOn
      (hα_fd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s _ ↦ ⟨Set.mem_univ s, hx⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    hα_supp a x hx (by rw [abs_of_pos ha]),
    hα_supp (-a) x hx (by rw [abs_neg, abs_of_pos ha])]
  simp

/-- **1D Fiberwise Homotopy Identity for Closed Forms**:
if `extDeriv α = 0` on `univ ×ˢ U` and `α = 0` for `abs t ≥ a`, then for every `(t, x) ∈ univ ×ˢ U`:
`extDeriv (fiberCompactHomotopy1D a e α) (t, x) = α (t, x) - dtWedge1D e (fiberIntegral1D a α)`! -/
private lemma fiberCompactHomotopy1D_extDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {U : Set E} (hU : IsOpen U) {a : ℝ}
    (ha : 0 < a) {e : ℝ → ℝ} (he_cd : ContDiff ℝ ∞ e)
    {α : ℝ × E → ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (hα_supp : ∀ t x, x ∈ U → a ≤ abs t → α (t, x) = 0)
    (hα_cl : ∀ p ∈ Set.univ ×ˢ U, extDeriv α p = 0) {p : ℝ × E} (hp : p.2 ∈ U) :
    extDeriv (fiberCompactHomotopy1D a e α) p =
      α p - dtWedge1D e (fiberIntegral1D a α) p := by
  rcases p with ⟨t, x⟩
  dsimp only at hp
  -- Compute `fderiv` of `H(s, y) = fiberPrim1D a α (s, y) - bumpCum1D(s) • fiberIntegral1D a α y`
  -- separately in `s` (by FTC!) and in `y` (by `hasFDerivAt_integral_of_contDiffOn`!):
  let H : ℝ × E → (E [⋀^Fin k]→L[ℝ] ℂ) :=
    fun q ↦ fiberPrim1D a α q - (bumpCum1D a e q.1 : ℂ) • fiberIntegral1D a α q.2
  have hH_cd : ContDiffOn ℝ ∞ H (Set.univ ×ˢ U) :=
    (fiberPrim1D_contDiffOn hU hα).sub
      (((Complex.ofRealCLM.contDiff.comp
        ((bumpCum1D_contDiff he_cd).comp contDiff_fst)).contDiffOn).smul
        ((fiberIntegral1D_contDiffOn hU hα).comp contDiffOn_snd fun _ hq ↦ hq.2))
  have hH_diff : DifferentiableAt ℝ H (t, x) :=
    (hH_cd.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ t, hp⟩)).differentiableAt
      (by simp)
  -- (A) `∂_t H(t, x) = iotaT E k (α (t, x)) - (e t : ℂ) • fiberIntegral1D a α x`:
  have hdt_H : fderiv ℝ H (t, x) ((1 : ℝ), (0 : E)) =
      iotaT E k (α (t, x)) - (e t : ℂ) • fiberIntegral1D a α x := by
    have hF_t : HasDerivAt (fun s : ℝ ↦ fiberPrim1D a α (s, x)) (iotaT E k (α (t, x))) t := by
      have hEq : (fun s : ℝ ↦ fiberPrim1D a α (s, x)) =
          fun s ↦ ∫ r in (-a)..s, iotaT E k (α (r, x)) :=
        funext (fiberPrim1D_eq_intervalIntegral a hα hp)
      rw [hEq]
      have hcont : Continuous (fun r : ℝ ↦ iotaT E k (α (r, x))) :=
        (iotaT E k).continuous.comp
          (hα.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
            fun s ↦ ⟨Set.mem_univ s, hp⟩)
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hE_t : HasDerivAt (fun s : ℝ ↦ (bumpCum1D a e s : ℂ) • fiberIntegral1D a α x)
        ((e t : ℂ) • fiberIntegral1D a α x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (bumpCum1D a e s : ℂ)) (e t : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (bumpCum1D_hasDerivAt he_cd t)
      exact h1.smul_const (fiberIntegral1D a α x)
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hcomp : HasDerivAt (fun s : ℝ ↦ H (s, x))
        (fderiv ℝ H (t, x) ((1 : ℝ), (0 : E))) t :=
      hH_diff.hasFDerivAt.comp_hasDerivAt t hline
    exact hcomp.unique (hF_t.sub hE_t)
  -- (B) `d_x H(t, x)` evaluated on `u : Fin (k + 1) → E` equals `α (t, x) (fun j ↦ (0, u j))`:
  have hdx_H : ∀ u : Fin (k + 1) → E,
      (∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
        (fderiv ℝ H (t, x) ((0 : ℝ), u j)) (Fin.removeNth j u)) =
      α (t, x) (fun j ↦ (0, u j)) := by
    intro u
    have hI_cl := congrArg (fun ξ ↦ ξ u)
      (extDeriv_fiberIntegral1D_eq_zero hU ha hα hα_supp hα_cl hp)
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at hI_cl
    change _ = 0 at hI_cl
    -- Relate `fderiv ℝ H (t, x) (0, w)` to `fderiv (fun y ↦ fiberPrim1D a α (t, y)) x w` and
    -- `fderiv (fiberIntegral1D a α) x w`:
    have hF_y : DifferentiableAt ℝ (fun y ↦ fiberPrim1D a α (t, y)) x :=
      ((fiberPrim1D_contDiffOn hU hα).contDiffAt
        ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ t, hp⟩)).differentiableAt (by simp) |>.comp x
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have hI_y : DifferentiableAt ℝ (fiberIntegral1D a α) x :=
      ((fiberIntegral1D_contDiffOn hU hα).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hdy_split : ∀ w : E, fderiv ℝ H (t, x) ((0 : ℝ), w) =
        fderiv ℝ (fun y ↦ fiberPrim1D a α (t, y)) x w -
          (bumpCum1D a e t : ℂ) • fderiv ℝ (fiberIntegral1D a α) x w := fun w ↦ by
      have h1 : HasFDerivAt (fun y ↦ H (t, y))
          ((fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        hH_diff.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      have h2 : HasFDerivAt (fun y ↦ H (t, y))
          (fderiv ℝ (fun y ↦ fiberPrim1D a α (t, y)) x -
            (bumpCum1D a e t : ℂ) • fderiv ℝ (fiberIntegral1D a α) x) x :=
        hF_y.hasFDerivAt.sub (hI_y.hasFDerivAt.const_smul (bumpCum1D a e t : ℂ))
      have heq := congrArg (fun L ↦ L w) (h1.unique h2)
      exact heq
    have hsum_split : (∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
        (fderiv ℝ H (t, x) ((0 : ℝ), u j)) (Fin.removeNth j u)) =
        (∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
          (fderiv ℝ (fun y ↦ fiberPrim1D a α (t, y)) x (u j)) (Fin.removeNth j u)) -
        (bumpCum1D a e t : ℂ) * (∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
          (fderiv ℝ (fiberIntegral1D a α) x (u j)) (Fin.removeNth j u)) := by
      simp_rw [hdy_split, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        smul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; ring
    rw [hsum_split, hI_cl, mul_zero, sub_zero]
    -- Now compute `d_x (fiberPrim1D a α (t, ·))` via `hasFDerivAt_integral_of_contDiffOn`:
    let g_u : E → ℝ → (E [⋀^Fin k]→L[ℝ] ℂ) :=
      fun y r ↦ (t + a) • iotaT E k (α (-a + r * (t + a), y))
    have hgu_cd : ContDiffOn ℝ 1 g_u.uncurry (U ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hmap : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ (-a + q.2 * (t + a), q.1))
          (U ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((contDiff_const.add (contDiff_snd.mul contDiff_const)).prodMk contDiff_fst).contDiffOn
      have hinf : ContDiffOn ℝ ∞ g_u.uncurry (U ×ˢ Set.Icc (0 : ℝ) 1) :=
        (contDiffOn_const (n := ∞) (c := t + a)).smul ((iotaT E k).contDiff.comp_contDiffOn
          (hα.comp hmap fun q (hq : q ∈ U ×ˢ Set.Icc (0 : ℝ) 1) ↦ ⟨Set.mem_univ _, hq.1⟩))
      exact hinf.of_le (by simp)
    have hFy_eq : (fun y ↦ fiberPrim1D a α (t, y)) =
        fun y ↦ ∫ r in Set.Icc (0 : ℝ) 1, g_u y r := funext fun y ↦ by
      dsimp only [fiberPrim1D, g_u]
      rw [MeasureTheory.integral_smul]
    have hfd_F : HasFDerivAt (fun y ↦ fiberPrim1D a α (t, y))
        (∫ r in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g_u y r) x) x := by
      rw [hFy_eq]
      exact hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hp) isCompact_Icc (by simp)
        Subset.rfl hgu_cd
    have hα_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ α) (Set.univ ×ˢ U) :=
      (hα.fderivWithin (isOpen_univ.prod hU).uniqueDiffOn (by simp)).congr
        fun p hp' ↦ (fderivWithin_of_isOpen (isOpen_univ.prod hU) hp').symm
    have hfd_gu : ∀ r : ℝ, fderiv ℝ (fun y ↦ g_u y r) x =
        (t + a) • ((iotaT E k).comp
          ((fderiv ℝ α (-a + r * (t + a), x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) := fun r ↦ by
      have hα_d : HasFDerivAt α (fderiv ℝ α (-a + r * (t + a), x)) (-a + r * (t + a), x) :=
        ((hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hp⟩)).differentiableAt
          (by simp)).hasFDerivAt
      exact ((((iotaT E k).hasFDerivAt.comp x
        (hα_d.comp x ((hasFDerivAt_const _ x).prodMk (hasFDerivAt_id x)))).const_smul
        (t + a))).fderiv
    have hfd_gu_int : IntegrableOn (fun r : ℝ ↦ fderiv ℝ (fun y ↦ g_u y r) x)
        (Set.Icc (0 : ℝ) 1) volume := by
      rw [show (fun r : ℝ ↦ fderiv ℝ (fun y ↦ g_u y r) x) = _ from funext hfd_gu]
      let compL : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ]
          (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) :=
        (t + a) • ((ContinuousLinearMap.compL ℝ E _ _ (iotaT E k)).comp
          ((ContinuousLinearMap.compL ℝ E (ℝ × E) _).flip (ContinuousLinearMap.inr ℝ ℝ E)))
      exact (compL.continuous.comp_continuousOn
        (hα_fd_cd.continuousOn.comp
          ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
            continuous_const).continuousOn
          fun r _ ↦ ⟨Set.mem_univ _, hp⟩)).integrableOn_compact isCompact_Icc
    rw [hfd_F.fderiv]
    have hterm : ∀ j : Fin (k + 1),
        ((-1 : ℤ) ^ j.val) •
          ((∫ r in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g_u y r) x) (u j)) (Fin.removeNth j u) =
        ∫ r in Set.Icc (0 : ℝ) 1, (t + a) • (((-1 : ℤ) ^ j.val) •
          (fderiv ℝ α (-a + r * (t + a), x) ((0 : ℝ), u j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun l ↦ (0, Fin.removeNth j u l)))) := fun j ↦ by
      let evj : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
        ((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.removeNth j u)).comp
          (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (u j)))
      change evj (∫ r in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g_u y r) x) = _
      rw [← evj.integral_comp_comm hfd_gu_int]
      refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
      dsimp only [evj]; rw [hfd_gu r]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousAlternatingMap.apply_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.inr_apply, ContinuousAlternatingMap.smul_apply,
        iotaT_apply, zsmul_eq_mul, Complex.real_smul]
      ring
    simp_rw [hterm]
    have hint_j : ∀ j : Fin (k + 1), IntegrableOn (fun r : ℝ ↦ (t + a) • (((-1 : ℤ) ^ j.val) •
        (fderiv ℝ α (-a + r * (t + a), x) ((0 : ℝ), u j))
          (Fin.cons ((1 : ℝ), (0 : E)) (fun l ↦ (0, Fin.removeNth j u l)))))
        (Set.Icc (0 : ℝ) 1) volume := fun j ↦ by
      let evj : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
        (t + a) • (((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ
          (Fin.cons ((1 : ℝ), (0 : E)) (fun l ↦ (0, Fin.removeNth j u l)))).comp
          (ContinuousLinearMap.apply ℝ _ ((0 : ℝ), u j))))
      exact (evj.continuous.comp_continuousOn
        (hα_fd_cd.continuousOn.comp
          ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
            continuous_const).continuousOn
          fun r _ ↦ ⟨Set.mem_univ _, hp⟩)).integrableOn_compact isCompact_Icc
    rw [← setIntegral_finset_sum_loc _ fun j _ ↦ hint_j j]
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (∑ j : Fin (k + 1), (t + a) • (((-1 : ℤ) ^ j.val) •
          (fderiv ℝ α (-a + r * (t + a), x) ((0 : ℝ), u j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun l ↦ (0, Fin.removeNth j u l))))) =
        (t + a) • ((fderiv ℝ α (-a + r * (t + a), x) ((1 : ℝ), (0 : E)))
          (fun j ↦ (0, u j))) := fun r _ ↦ by
      rw [← Finset.smul_sum]
      congr 1
      let w : Fin (k + 2) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ ((0 : ℝ), u j))
      have h0 := congrArg (fun ξ ↦ ξ w) (hα_cl (-a + r * (t + a), x) ⟨Set.mem_univ _, hp⟩)
      rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
        Fin.val_zero, pow_zero, one_smul] at h0
      change ((fderiv ℝ α (-a + r * (t + a), x) (w 0)) (Fin.removeNth 0 w)) + _ = 0 at h0
      have hw0 : w 0 = ((1 : ℝ), (0 : E)) := Fin.cons_zero _ _
      have hrem0 : Fin.removeNth 0 w = fun j ↦ ((0 : ℝ), u j) := by
        rw [Fin.removeNth_zero]; exact Fin.tail_cons _ _
      rw [hw0, hrem0] at h0
      have htail : ∀ j : Fin (k + 1),
          ((-1 : ℤ) ^ j.succ.val) •
            (fderiv ℝ α (-a + r * (t + a), x) (w j.succ)) (Fin.removeNth j.succ w) =
          - (((-1 : ℤ) ^ j.val) •
            (fderiv ℝ α (-a + r * (t + a), x) ((0 : ℝ), u j))
              (Fin.cons ((1 : ℝ), (0 : E)) (fun l ↦ (0, Fin.removeNth j u l)))) := fun j ↦ by
        dsimp only [w]
        rw [Fin.cons_succ, fin_removeNth_succ_cons, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
        rfl
      simp_rw [htail, Finset.sum_neg_distrib] at h0
      exact (sub_eq_zero.mp h0).symm
    rw [setIntegral_congr_fun measurableSet_Icc hpt, MeasureTheory.integral_smul]
    have hcont_s : Continuous (fun s : ℝ ↦
        (fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) (fun j ↦ (0, u j))) := by
      let ev0 : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
        (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (fun j ↦ (0, u j))).comp
          (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : E)))
      exact ev0.continuous.comp
        (hα_fd_cd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun s ↦ ⟨Set.mem_univ s, hp⟩)
    rw [smul_integral_Icc_zero_one_eq_intervalIntegral hcont_s a t]
    have hderiv : ∀ s ∈ Set.uIcc (-a) t,
        HasDerivAt (fun r : ℝ ↦ α (r, x) (fun j ↦ (0, u j)))
          ((fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) (fun j ↦ (0, u j))) s := fun s _ ↦ by
      have hα_d : HasFDerivAt α (fderiv ℝ α (s, x)) (s, x) :=
        ((hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ s, hp⟩)).differentiableAt
          (by simp)).hasFDerivAt
      exact (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ
        (fun j ↦ (0, u j))).hasFDerivAt.comp_hasDerivAt s
        (hα_d.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_s.intervalIntegrable _ _),
      hα_supp (-a) x hp (by rw [abs_neg, abs_of_pos ha])]
    simp
  -- (C) Combine (A) and (B) on an arbitrary tuple `v : Fin (k + 1) → ℝ × E`!
  -- Every `v i = (v i).1 • (1, 0) + (0, (v i).2)`; expand `extDeriv` and `α` directly!
  have hcomp_fderiv : fderiv ℝ (fiberCompactHomotopy1D a e α) (t, x) =
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (ContinuousLinearMap.snd ℝ ℝ E)).comp (fderiv ℝ H (t, x)) := by
    change fderiv ℝ ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.snd ℝ ℝ E)) ∘ H) (t, x) = _
    exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.snd ℝ ℝ E)).hasFDerivAt.comp (t, x) hH_diff.hasFDerivAt).fderiv
  -- Helper: alternating `(k + 1)`-forms on `ℝ × E` agree iff they agree on `fun j ↦ (0, u j)`
  -- AND on `Fin.cons (1, 0) (fun j ↦ (0, u j))`!
  have halt_eq : ∀ (ξ₁ ξ₂ : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
      (∀ u : Fin (k + 1) → E, ξ₁ (fun j ↦ (0, u j)) = ξ₂ (fun j ↦ (0, u j))) →
      (∀ u : Fin k → E, ξ₁ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, u j))) =
        ξ₂ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, u j)))) →
      ξ₁ = ξ₂ := by
    intro ξ₁ ξ₂ hpure hmix
    suffices hdiff : ξ₁ - ξ₂ = 0 from sub_eq_zero.mp hdiff
    ext v
    have hsplit : v = (fun i ↦ ((v i).1, (0 : E))) + (fun i ↦ ((0 : ℝ), (v i).2)) :=
      funext fun i ↦ by ext <;> simp
    change (ξ₁ - ξ₂) v = 0
    rw [hsplit, ContinuousAlternatingMap.map_add_univ (ξ₁ - ξ₂)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs0 : s.card = 0
    · rw [Finset.card_eq_zero.mp hs0]
      change (ξ₁ - ξ₂) (fun j ↦ ((0 : ℝ), (v j).2)) = 0
      rw [ContinuousAlternatingMap.sub_apply, hpure, sub_self]
    · by_cases hs1 : s.card = 1
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hs1
        let w : Fin (k + 1) → ℝ × E :=
          fun j ↦ if j ∈ ({i₀} : Finset (Fin (k + 1))) then ((v j).1, 0) else (0, (v j).2)
        -- Move index `i₀` to slot `0` using `Equiv.swap 0 i₀` (or `Fin.succAbove` permutation):
        let e_perm : Fin (k + 1) ≃ Fin (k + 1) :=
          Equiv.ofBijective (Fin.cons i₀ i₀.succAbove)
            (Finite.injective_iff_bijective.mp fun a b hab ↦ by
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => rfl
                | succ b' =>
                  simp only [Fin.cons_zero, Fin.cons_succ] at hab
                  exact (Fin.succAbove_ne i₀ b' hab.symm).elim
              | succ a' =>
                cases b using Fin.cases with
                | zero =>
                  simp only [Fin.cons_zero, Fin.cons_succ] at hab
                  exact (Fin.succAbove_ne i₀ a' hab).elim
                | succ b' =>
                  simp only [Fin.cons_succ] at hab
                  exact congrArg Fin.succ (Fin.succAbove_right_injective hab))
        have hw_perm : w ∘ e_perm =
            Fin.cons ((v i₀).1 • ((1 : ℝ), (0 : E)))
              (fun j ↦ ((0 : ℝ), (Fin.removeNth i₀ (fun l ↦ (v l).2)) j)) := by
          funext r
          refine Fin.cases ?_ (fun j ↦ ?_) r
          · simp [w, e_perm, Prod.smul_mk]
          · have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
            simp [w, e_perm, hne, Fin.removeNth]
        have hsign : (ξ₁ - ξ₂) (w ∘ e_perm) = Equiv.Perm.sign e_perm • (ξ₁ - ξ₂) w :=
          (ξ₁ - ξ₂).map_perm w e_perm
        have hpw : ({i₀} : Finset (Fin (k + 1))).piecewise (fun i ↦ ((v i).1, (0 : E)))
            (fun i ↦ ((0 : ℝ), (v i).2)) = w := funext fun _ ↦ rfl
        rw [hpw]
        suffices h0 : (ξ₁ - ξ₂) (w ∘ e_perm) = 0 by
          have hmul := congrArg (fun z ↦ Equiv.Perm.sign e_perm • z) hsign
          rw [h0, smul_zero, ← mul_smul, Int.units_mul_self, one_smul] at hmul
          exact hmul.symm
        rw [hw_perm]
        let w0 : Fin (k + 1) → ℝ × E :=
          Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ ((0 : ℝ), Fin.removeNth i₀ (fun l ↦ (v l).2) j))
        have hupd : (Fin.cons ((v i₀).1 • ((1 : ℝ), (0 : E)))
              (fun j ↦ ((0 : ℝ), Fin.removeNth i₀ (fun l ↦ (v l).2) j)) : Fin (k + 1) → ℝ × E) =
            Function.update w0 0 ((v i₀).1 • ((1 : ℝ), (0 : E))) := by
          funext r; refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [w0]
        have hw0_upd : Function.update w0 0 ((1 : ℝ), (0 : E)) = w0 := by
          funext r; by_cases hr : r = 0 <;> simp [hr, w0]
        rw [hupd, (ξ₁ - ξ₂).map_update_smul, hw0_upd, ContinuousAlternatingMap.sub_apply, hmix,
          sub_self, smul_zero]
      · -- `s.card ≥ 2`: two slots hold scalar multiples of `(1, 0)`, so alternating map vanishes!
        have hgt : 1 < s.card := by omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt
        let w : Fin (k + 1) → ℝ × E :=
          fun j ↦ if j ∈ s then ((v j).1, 0) else (0, (v j).2)
        have hw1 : w i₁ = (v i₁).1 • ((1 : ℝ), (0 : E)) := by simp [w, hi₁, Prod.smul_mk]
        have hw2 : w i₂ = (v i₂).1 • ((1 : ℝ), (0 : E)) := by simp [w, hi₂, Prod.smul_mk]
        have hupd1 : w = Function.update w i₁ ((v i₁).1 • ((1 : ℝ), (0 : E))) := by
          funext j; by_cases hj : j = i₁ <;> simp [hj, hw1]
        have hpw : s.piecewise (fun i ↦ ((v i).1, (0 : E))) (fun i ↦ ((0 : ℝ), (v i).2)) = w :=
          funext fun _ ↦ rfl
        rw [hpw, hupd1, (ξ₁ - ξ₂).map_update_smul]
        let w' := Function.update w i₁ ((1 : ℝ), (0 : E))
        have hw'2 : w' i₂ = (v i₂).1 • ((1 : ℝ), (0 : E)) := by
          simp [w', hne.symm, hw2]
        have hupd2 : w' = Function.update w' i₂ ((v i₂).1 • ((1 : ℝ), (0 : E))) := by
          funext j; by_cases hj : j = i₂ <;> simp [hj, hw'2]
        rw [show Function.update w i₁ ((1 : ℝ), (0 : E)) = w' from rfl, hupd2,
          (ξ₁ - ξ₂).map_update_smul,
          (ξ₁ - ξ₂).map_eq_zero_of_eq _ (i := i₁) (j := i₂) (by simp [w', hne]) hne,
          smul_zero, smul_zero]
  apply halt_eq
  · -- Purely spatial vectors `fun j ↦ (0, u j)`:
    intro u
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hcomp_fderiv,
      ContinuousAlternatingMap.sub_apply, dtWedge1D_apply]
    have hzero_rhs : (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
        (((0 : ℝ), u i).1 • fiberIntegral1D a α x
          (fun j ↦ (Fin.removeNth i (fun r ↦ ((0 : ℝ), u r)) j).2))) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [hzero_rhs, mul_zero, sub_zero]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact hdx_H u
  · -- Mixed vectors `Fin.cons (1, 0) (fun j ↦ (0, u j))`:
    intro u
    let w : Fin (k + 1) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ ((0 : ℝ), u r))
    change extDeriv (fiberCompactHomotopy1D a e α) (t, x) w =
      (α (t, x) - dtWedge1D e (fiberIntegral1D a α) (t, x)) w
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hcomp_fderiv,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, ContinuousAlternatingMap.sub_apply,
      dtWedge1D_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    have hw0 : w 0 = ((1 : ℝ), (0 : E)) := Fin.cons_zero _ _
    have hrem0 : Fin.removeNth 0 w = fun r ↦ ((0 : ℝ), u r) := by
      rw [Fin.removeNth_zero]; exact Fin.tail_cons _ _
    have hw_succ : ∀ j : Fin k, w j.succ = ((0 : ℝ), u j) := fun j ↦ Fin.cons_succ _ _ j
    have hkill_lhs : ∀ j : Fin k,
        ((-1 : ℤ) ^ j.succ.val) •
          (((ContinuousAlternatingMap.compContinuousLinearMapCLM
            (ContinuousLinearMap.snd ℝ ℝ E)).comp (fderiv ℝ H (t, x))) (w j.succ))
            (Fin.removeNth j.succ w) = 0 := by
      intro j
      cases k with
      | zero => exact Fin.elim0 j
      | succ k' =>
        rw [ContinuousLinearMap.comp_apply,
          ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have hz0 : (ContinuousLinearMap.snd ℝ ℝ E ∘ Fin.removeNth j.succ w) (0 : Fin (k' + 1)) =
            0 := by
          change (w (j.succ.succAbove 0)).2 = 0
          rw [Fin.succ_succAbove_zero, hw0]
        rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (k' + 1)) hz0, smul_zero]
    have hkill_rhs : ∀ j : Fin k,
        ((-1 : ℤ) ^ j.succ.val) •
          ((w j.succ).1 • fiberIntegral1D a α x (fun r ↦ (Fin.removeNth j.succ w r).2)) = 0 :=
      fun j ↦ by rw [hw_succ j]; simp
    simp only [hkill_lhs, hkill_rhs, Finset.sum_const_zero, add_zero, hw0, hrem0, one_smul]
    change (fderiv ℝ H (t, x) ((1 : ℝ), (0 : E))) u =
      α (t, x) w - (e t : ℂ) * fiberIntegral1D a α x u
    rw [hdt_H, ContinuousAlternatingMap.sub_apply, iotaT_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- Closed compactly supported `0`-form on `ℝ × E` vanishes identically! -/
private lemma closed_zeroForm_eq_zero_of_compact_fiber {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {a : ℝ} (ha : 0 < a)
    {α : ℝ × E → ((ℝ × E) [⋀^Fin 0]→L[ℝ] ℂ)}
    (hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (hα_supp : ∀ t x, x ∈ U → a ≤ abs t → α (t, x) = 0)
    (hα_cl : ∀ p ∈ Set.univ ×ˢ U, extDeriv α p = 0) {p : ℝ × E} (hp : p.2 ∈ U) :
    α p = 0 := by
  rcases p with ⟨t, x⟩
  dsimp only at hp
  ext v
  change α (t, x) v = 0
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ α (r, x) v) 0 s := fun s ↦ by
    have hα_d : HasFDerivAt α (fderiv ℝ α (s, x)) (s, x) :=
      ((hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ s, hp⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have h1 : HasDerivAt (fun r : ℝ ↦ α (r, x) v) ((fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) v) s :=
      (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ v).hasFDerivAt.comp_hasDerivAt s
        (hα_d.comp_hasDerivAt s hline)
    have h0 := congrArg (fun ξ ↦ ξ (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : E))))
      (hα_cl (s, x) ⟨Set.mem_univ s, hp⟩)
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one,
      Fin.val_zero, pow_zero, one_smul] at h0
    change _ = 0 at h0
    have heq : (fderiv ℝ α (s, x) ((1 : ℝ), (0 : E))) v = 0 := by
      convert h0 using 2
    rwa [heq] at h1
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t a
  rw [hconst, hα_supp a x hp (by rw [abs_of_pos ha])]
  rfl

/-- Rescaled unit 1D bump `e_a(t) = a⁻¹ * e₀(t / a)` with universal `L^∞` bound `C₀ / a`. -/
private lemma exists_rescaled_unitBump1D :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a : ℝ), 0 < a →
      ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ t, 0 ≤ e t) ∧ (∀ t, a / 2 ≤ abs t → e t = 0) ∧
        (∫ t : ℝ, e t = 1) ∧ (∀ t, abs (e t) ≤ C₀ / a) := by
  obtain ⟨e₀, he₀_cd, he₀_nn, he₀_supp, he₀_int⟩ := exists_unitBump1D zero_lt_one
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn he₀_cd.continuous.continuousOn
  refine ⟨max M₀ 1, by positivity, fun a ha ↦ ?_⟩
  let e : ℝ → ℝ := fun t ↦ a⁻¹ * e₀ (t / a)
  refine ⟨e, contDiff_const.mul (he₀_cd.comp (contDiff_id.div_const a)),
    fun t ↦ mul_nonneg (inv_nonneg.mpr ha.le) (he₀_nn _), fun t ht ↦ ?_, ?_, fun t ↦ ?_⟩
  · have h1 : (1 : ℝ) / 2 ≤ abs (t / a) := by
      rw [abs_div, abs_of_pos ha, div_le_div_iff₀ zero_lt_two ha]; linarith
    change a⁻¹ * e₀ (t / a) = 0
    rw [he₀_supp _ h1, mul_zero]
  · change ∫ t : ℝ, a⁻¹ * e₀ (t / a) = 1
    rw [MeasureTheory.integral_const_mul]
    have hsc := Measure.integral_comp_div e₀ a
    rw [hsc, smul_eq_mul, abs_of_pos ha, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, he₀_int]
  · change abs (a⁻¹ * e₀ (t / a)) ≤ max M₀ 1 / a
    rw [abs_mul, abs_inv, abs_of_pos ha]
    have hdiv : max M₀ 1 / a = a⁻¹ * max M₀ 1 := by ring
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
    by_cases hmem : t / a ∈ Set.Icc (-1 : ℝ) 1
    · exact (by simpa [Real.norm_eq_abs] using hM₀ (t / a) hmem : abs (e₀ (t / a)) ≤ M₀).trans
        (le_max_left M₀ 1)
    · have h0 : e₀ (t / a) = 0 := by
        apply he₀_supp
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [h0, abs_zero]; positivity

/-- Linear map `γ ↦ dt ∧ π^* γ` as a `ContinuousLinearMap` with explicit operator norm bound
`k + 1`. -/
private def dtWedgeCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
          (γ.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E)))
      map_add' := fun γ₁ γ₂ ↦ by
        ext v; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib]
      map_smul' := fun c γ ↦ by
        ext v; simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, RingHom.id_apply,
          Finset.smul_sum, zsmul_eq_mul, Complex.real_smul]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }
    (k + 1 : ℝ) fun γ ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro v
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply]
      calc ‖∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
              ((v i).1 • γ (fun j ↦ (Fin.removeNth i v j).2))‖
          ≤ ∑ i : Fin (k + 1), ‖((-1 : ℤ) ^ i.val) •
              ((v i).1 • γ (fun j ↦ (Fin.removeNth i v j).2))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (k + 1), ‖γ‖ * ∏ j : Fin (k + 1), ‖v j‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hsign1 : ‖(((-1 : ℤ) ^ i.val : ℤ) : ℂ)‖ = 1 := by
              rw [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
            rw [zsmul_eq_mul, norm_mul, hsign1, one_mul, norm_smul, Real.norm_eq_abs]
            have hγ_le : ‖γ (fun j ↦ (Fin.removeNth i v j).2)‖ ≤
                ‖γ‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖ :=
              γ.le_opNorm _ |>.trans (by gcongr; exact norm_snd_le _)
            have hfst : abs (v i).1 ≤ ‖v i‖ := by
              simpa [Real.norm_eq_abs] using norm_fst_le (v i)
            have hprod : ‖v i‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖ =
                ∏ j : Fin (k + 1), ‖v j‖ := by
              change ‖v i‖ * ∏ j : Fin k, ‖v (i.succAbove j)‖ = ∏ j : Fin (k + 1), ‖v j‖
              exact (Fin.prod_univ_succAbove (fun j : Fin (k + 1) ↦ ‖v j‖) i).symm
            calc abs (v i).1 * ‖γ (fun j ↦ (Fin.removeNth i v j).2)‖
                ≤ ‖v i‖ * (‖γ‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖) :=
                  mul_le_mul hfst hγ_le (norm_nonneg _) (norm_nonneg _)
              _ = ‖γ‖ * (‖v i‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖) := by ring
              _ = ‖γ‖ * ∏ j : Fin (k + 1), ‖v j‖ := by rw [hprod]
        _ = (k + 1 : ℝ) * ‖γ‖ * ∏ j : Fin (k + 1), ‖v j‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            ring

/-- Smoothness of `dtWedge1D e β` on `univ ×ˢ U`. -/
private lemma dtWedge1D_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {U : Set E} {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) {β : E → (E [⋀^Fin k]→L[ℝ] ℂ)}
    (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (dtWedge1D e β) (Set.univ ×ˢ U) := by
  let L := dtWedgeCLM E k
  have hEq : dtWedge1D e β = fun p : ℝ × E ↦ (e p.1 : ℂ) • L (β p.2) := funext fun p ↦ by
    ext v
    simp only [dtWedge1D, L, dtWedgeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
  rw [hEq]
  exact ((Complex.ofRealCLM.contDiff.comp (he.comp contDiff_fst)).contDiffOn).smul
    (L.contDiff.comp_contDiffOn (hβ.comp contDiffOn_snd fun _ hp ↦ hp.2))

/-- `extDeriv (dtWedge1D e β) (t, x) = - dtWedge1D e (extDeriv β) (t, x)`! -/
private lemma extDeriv_dtWedge1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {U : Set E} (hU : IsOpen U) {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e)
    {β : E → (E [⋀^Fin k]→L[ℝ] ℂ)} (hβ : ContDiffOn ℝ ∞ β U) {p : ℝ × E} (hp : p.2 ∈ U) :
    extDeriv (dtWedge1D e β) p = - dtWedge1D e (extDeriv β) p := by
  rcases p with ⟨t, x⟩
  dsimp only at hp
  let L := dtWedgeCLM E k
  have hβ_d : HasFDerivAt β (fderiv ℝ β x) x :=
    ((hβ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have he_d : HasFDerivAt (fun q : ℝ × E ↦ (e q.1 : ℂ))
      ((Complex.ofRealCLM.comp (fderiv ℝ e t)).comp (ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp t
      ((he.differentiable (by simp) t).hasFDerivAt)).comp (t, x)
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
  have hLβ_d : HasFDerivAt (fun q : ℝ × E ↦ L (β q.2))
      (L.comp ((fderiv ℝ β x).comp (ContinuousLinearMap.snd ℝ ℝ E))) (t, x) :=
    L.hasFDerivAt.comp (t, x) (hβ_d.comp (t, x) (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt)
  have hEq : dtWedge1D e β = fun q : ℝ × E ↦ (e q.1 : ℂ) • L (β q.2) := funext fun q ↦ by
    ext v
    simp only [dtWedge1D, L, dtWedgeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
  have hfd : fderiv ℝ (dtWedge1D e β) (t, x) =
      ((e t : ℂ) • (L.comp ((fderiv ℝ β x).comp (ContinuousLinearMap.snd ℝ ℝ E)))) +
      ((Complex.ofRealCLM.comp (fderiv ℝ e t)).comp (ContinuousLinearMap.fst ℝ ℝ E)).smulRight
        (L (β x)) := by
    rw [hEq]
    exact (he_d.smul hLβ_d).fderiv
  -- Check equality on purely spatial vectors and mixed vectors (same decomposition as above):
  have halt_eq : ∀ (ξ₁ ξ₂ : (ℝ × E) [⋀^Fin (k + 2)]→L[ℝ] ℂ),
      (∀ u : Fin (k + 2) → E, ξ₁ (fun j ↦ (0, u j)) = ξ₂ (fun j ↦ (0, u j))) →
      (∀ u : Fin (k + 1) → E, ξ₁ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, u j))) =
        ξ₂ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, u j)))) →
      ξ₁ = ξ₂ := by
    intro ξ₁ ξ₂ hpure hmix
    suffices hdiff : ξ₁ - ξ₂ = 0 from sub_eq_zero.mp hdiff
    ext v
    have hsplit : v = (fun i ↦ ((v i).1, (0 : E))) + (fun i ↦ ((0 : ℝ), (v i).2)) :=
      funext fun i ↦ by ext <;> simp
    change (ξ₁ - ξ₂) v = 0
    rw [hsplit, ContinuousAlternatingMap.map_add_univ (ξ₁ - ξ₂)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs0 : s.card = 0
    · rw [Finset.card_eq_zero.mp hs0]
      change (ξ₁ - ξ₂) (fun j ↦ ((0 : ℝ), (v j).2)) = 0
      rw [ContinuousAlternatingMap.sub_apply, hpure, sub_self]
    · by_cases hs1 : s.card = 1
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hs1
        let w : Fin (k + 2) → ℝ × E :=
          fun j ↦ if j ∈ ({i₀} : Finset (Fin (k + 2))) then ((v j).1, 0) else (0, (v j).2)
        let e_perm : Fin (k + 2) ≃ Fin (k + 2) :=
          Equiv.ofBijective (Fin.cons i₀ i₀.succAbove)
            (Finite.injective_iff_bijective.mp fun a b ↦ by
              refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
              · intro _; rfl
              · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact (Fin.succAbove_ne i₀ b' h.symm).elim
              · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact (Fin.succAbove_ne i₀ a' h).elim
              · intro h; simp only [Fin.cons_succ] at h
                exact congrArg Fin.succ (Fin.succAbove_right_injective h))
        have hw_perm : w ∘ e_perm =
            Fin.cons ((v i₀).1 • ((1 : ℝ), (0 : E)))
              (fun j ↦ ((0 : ℝ), (Fin.removeNth i₀ (fun l ↦ (v l).2)) j)) := by
          funext r
          refine Fin.cases ?_ (fun j ↦ ?_) r
          · simp [w, e_perm, Prod.smul_mk]
          · have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
            simp [w, e_perm, hne, Fin.removeNth]
        have hsign : (ξ₁ - ξ₂) (w ∘ e_perm) = Equiv.Perm.sign e_perm • (ξ₁ - ξ₂) w :=
          (ξ₁ - ξ₂).map_perm w e_perm
        have hpw : ({i₀} : Finset (Fin (k + 2))).piecewise (fun i ↦ ((v i).1, (0 : E)))
            (fun i ↦ ((0 : ℝ), (v i).2)) = w := funext fun _ ↦ rfl
        rw [hpw]
        suffices h0 : (ξ₁ - ξ₂) (w ∘ e_perm) = 0 by
          have hmul := congrArg (fun z ↦ Equiv.Perm.sign e_perm • z) hsign
          rw [h0, smul_zero, ← mul_smul, Int.units_mul_self, one_smul] at hmul
          exact hmul.symm
        rw [hw_perm]
        let w0 : Fin (k + 2) → ℝ × E :=
          Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ ((0 : ℝ), Fin.removeNth i₀ (fun l ↦ (v l).2) j))
        have hupd : (Fin.cons ((v i₀).1 • ((1 : ℝ), (0 : E)))
              (fun j ↦ ((0 : ℝ), Fin.removeNth i₀ (fun l ↦ (v l).2) j)) : Fin (k + 2) → ℝ × E) =
            Function.update w0 0 ((v i₀).1 • ((1 : ℝ), (0 : E))) := by
          funext r; refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [w0]
        have hw0_upd : Function.update w0 0 ((1 : ℝ), (0 : E)) = w0 := by
          funext r; by_cases hr : r = 0 <;> simp [hr, w0]
        rw [hupd, (ξ₁ - ξ₂).map_update_smul, hw0_upd, ContinuousAlternatingMap.sub_apply, hmix,
          sub_self, smul_zero]
      · have hgt : 1 < s.card := by omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt
        let w : Fin (k + 2) → ℝ × E :=
          fun j ↦ if j ∈ s then ((v j).1, 0) else (0, (v j).2)
        have hw1 : w i₁ = (v i₁).1 • ((1 : ℝ), (0 : E)) := by simp [w, hi₁, Prod.smul_mk]
        have hw2 : w i₂ = (v i₂).1 • ((1 : ℝ), (0 : E)) := by simp [w, hi₂, Prod.smul_mk]
        have hupd1 : w = Function.update w i₁ ((v i₁).1 • ((1 : ℝ), (0 : E))) := by
          funext j; by_cases hj : j = i₁ <;> simp [hj, hw1]
        have hpw : s.piecewise (fun i ↦ ((v i).1, (0 : E))) (fun i ↦ ((0 : ℝ), (v i).2)) = w :=
          funext fun _ ↦ rfl
        rw [hpw, hupd1, (ξ₁ - ξ₂).map_update_smul]
        let w' := Function.update w i₁ ((1 : ℝ), (0 : E))
        have hw'2 : w' i₂ = (v i₂).1 • ((1 : ℝ), (0 : E)) := by simp [w', hne.symm, hw2]
        have hupd2 : w' = Function.update w' i₂ ((v i₂).1 • ((1 : ℝ), (0 : E))) := by
          funext j; by_cases hj : j = i₂ <;> simp [hj, hw'2]
        rw [show Function.update w i₁ ((1 : ℝ), (0 : E)) = w' from rfl, hupd2,
          (ξ₁ - ξ₂).map_update_smul,
          (ξ₁ - ξ₂).map_eq_zero_of_eq _ (i := i₁) (j := i₂) (by simp [w', hne]) hne,
          smul_zero, smul_zero]
  have hL_pure : ∀ (γ : E [⋀^Fin k]→L[ℝ] ℂ) (u : Fin (k + 1) → E),
      L γ (fun j ↦ ((0 : ℝ), u j)) = 0 := fun γ u ↦ by
    simp [L, dtWedgeCLM, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hL_mix : ∀ (γ : E [⋀^Fin k]→L[ℝ] ℂ) (u : Fin k → E),
      L γ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ ((0 : ℝ), u j))) = γ u := fun γ u ↦ by
    simp only [L, dtWedgeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.cons_zero,
      Fin.removeNth_zero, Fin.tail_cons, Fin.cons_succ]
    simp; rfl
  apply halt_eq
  · -- Purely spatial: BOTH sides are `0`!
    intro u
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd,
      ContinuousAlternatingMap.neg_apply, dtWedge1D_apply]
    have hrhs : (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) •
        (((0 : ℝ), u i).1 • extDeriv β x
          (fun j ↦ (Fin.removeNth i (fun r ↦ ((0 : ℝ), u r)) j).2))) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [hrhs, mul_zero, neg_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply,
      map_zero, zero_smul, add_zero, ContinuousAlternatingMap.smul_apply]
    have hrem : Fin.removeNth i (fun r ↦ ((0 : ℝ), u r)) =
        fun j ↦ ((0 : ℝ), Fin.removeNth i u j) := funext fun _ ↦ rfl
    rw [hrem, hL_pure, smul_zero, smul_zero]
  · -- Mixed: `Fin.cons (1, 0) (fun j ↦ (0, u j))`:
    intro u
    let w : Fin (k + 2) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ ((0 : ℝ), u r))
    change extDeriv (dtWedge1D e β) (t, x) w = - dtWedge1D e (extDeriv β) (t, x) w
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd, dtWedge1D_apply]
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hw0 : w 0 = ((1 : ℝ), (0 : E)) := Fin.cons_zero _ _
    have hrem0 : Fin.removeNth 0 w = fun r ↦ ((0 : ℝ), u r) := by
      rw [Fin.removeNth_zero]; exact Fin.tail_cons _ _
    have hw_succ : ∀ j : Fin (k + 1), w j.succ = ((0 : ℝ), u j) := fun j ↦ Fin.cons_succ _ _ j
    have hkill_rhs : ∀ j : Fin (k + 1),
        ((-1 : ℤ) ^ j.succ.val) •
          ((w j.succ).1 • extDeriv β x (fun r ↦ (Fin.removeNth j.succ w r).2)) = 0 :=
      fun j ↦ by rw [hw_succ j]; simp
    rw [Finset.sum_eq_zero (fun j _ ↦ hkill_rhs j), add_zero, hw0, hrem0]
    simp only [one_smul, FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
    have h0_term :
        (e t : ℂ) * L (fderiv ℝ β x 0) (fun r ↦ ((0 : ℝ), u r)) +
          (fderiv ℝ e t 1 : ℂ) * L (β x) (fun r ↦ ((0 : ℝ), u r)) = 0 := by
      rw [hL_pure, hL_pure, mul_zero, mul_zero, add_zero]
    change ((e t : ℂ) * L (fderiv ℝ β x 0) (fun r ↦ ((0 : ℝ), u r)) +
      (fderiv ℝ e t 1 : ℂ) * L (β x) (fun r ↦ ((0 : ℝ), u r))) + _ = _
    rw [h0_term, zero_add]
    have hterm : ∀ j : Fin (k + 1),
        ((-1 : ℤ) ^ j.succ.val) •
          ((e t : ℂ) • L (fderiv ℝ β x (w j.succ).2) (Fin.removeNth j.succ w) +
            ((Complex.ofRealCLM (fderiv ℝ e t (w j.succ).1)) • L (β x) (Fin.removeNth j.succ w))) =
        - ((e t : ℂ) * (((-1 : ℤ) ^ j.val) • (fderiv ℝ β x (u j)) (Fin.removeNth j u))) := by
      intro j
      rw [hw_succ j]
      simp only [map_zero, zero_smul, add_zero]
      have hrem_j : Fin.removeNth j.succ w =
          Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ ((0 : ℝ), Fin.removeNth j u r)) := by
        dsimp only [w]
        rw [fin_removeNth_succ_cons]; rfl
      rw [hrem_j, hL_mix, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, zsmul_eq_mul,
        zsmul_eq_mul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Operator-norm bound for `dtWedge1D e β`: `‖dtWedge1D e β (t, x)‖ ≤ (k + 1) * |e t| * ‖β x‖`. -/
private lemma dtWedge1D_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (e : ℝ → ℝ) (β : E → (E [⋀^Fin k]→L[ℝ] ℂ)) (t : ℝ) (x : E) :
    ‖dtWedge1D e β (t, x)‖ ≤ (k + 1 : ℝ) * abs (e t) * ‖β x‖ := by
  rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
  intro v
  rw [dtWedge1D_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ‖∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
      ((v i).1 • β x (fun j ↦ (Fin.removeNth i v j).2))‖ ≤
      (k + 1 : ℝ) * ‖β x‖ * ∏ j : Fin (k + 1), ‖v j‖ := by
    calc ‖∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
            ((v i).1 • β x (fun j ↦ (Fin.removeNth i v j).2))‖
        ≤ ∑ i : Fin (k + 1), ‖((-1 : ℤ) ^ i.val) •
            ((v i).1 • β x (fun j ↦ (Fin.removeNth i v j).2))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (k + 1), ‖β x‖ * ∏ j : Fin (k + 1), ‖v j‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsign1 : ‖(((-1 : ℤ) ^ i.val : ℤ) : ℂ)‖ = 1 := by
            rw [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
          rw [zsmul_eq_mul, norm_mul, hsign1, one_mul, norm_smul, Real.norm_eq_abs]
          have hβ_le : ‖β x (fun j ↦ (Fin.removeNth i v j).2)‖ ≤
              ‖β x‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖ :=
            (β x).le_opNorm _ |>.trans (by gcongr; exact norm_snd_le _)
          have hfst : abs (v i).1 ≤ ‖v i‖ := by
            simpa [Real.norm_eq_abs] using norm_fst_le (v i)
          have hprod : ‖v i‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖ = ∏ j : Fin (k + 1), ‖v j‖ := by
            change ‖v i‖ * ∏ j : Fin k, ‖v (i.succAbove j)‖ = ∏ j : Fin (k + 1), ‖v j‖
            exact (Fin.prod_univ_succAbove (fun j : Fin (k + 1) ↦ ‖v j‖) i).symm
          calc abs (v i).1 * ‖β x (fun j ↦ (Fin.removeNth i v j).2)‖
              ≤ ‖v i‖ * (‖β x‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖) :=
                mul_le_mul hfst hβ_le (norm_nonneg _) (norm_nonneg _)
            _ = ‖β x‖ * (‖v i‖ * ∏ j : Fin k, ‖Fin.removeNth i v j‖) := by ring
            _ = ‖β x‖ * ∏ j : Fin (k + 1), ‖v j‖ := by rw [hprod]
      _ = (k + 1 : ℝ) * ‖β x‖ * ∏ j : Fin (k + 1), ‖v j‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one]
          ring
  calc abs (e t) * ‖∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
          ((v i).1 • β x (fun j ↦ (Fin.removeNth i v j).2))‖
      ≤ abs (e t) * ((k + 1 : ℝ) * ‖β x‖ * ∏ j : Fin (k + 1), ‖v j‖) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = (k + 1 : ℝ) * abs (e t) * ‖β x‖ * ∏ j : Fin (k + 1), ‖v j‖ := by ring

/-- Linear isometric equivalence splitting off the first coordinate of `(Fin (m + 1) → ℝ) × E` as
`ℝ × ((Fin m → ℝ) × E)`. -/
private def splitFirstCoord (m : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((Fin (m + 1) → ℝ) × E) ≃L[ℝ] (ℝ × ((Fin m → ℝ) × E)) where
  toFun p := (p.1 0, (Fin.tail p.1, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext (Fin.cons_self_tail p.1) rfl
  right_inv q := by
    rcases q with ⟨t, y, x⟩
    change ((Fin.cons t y : Fin (m + 1) → ℝ) 0, (Fin.tail (Fin.cons t y : Fin (m + 1) → ℝ), x)) =
      (t, (y, x))
    rw [Fin.cons_zero, Fin.tail_cons]
  continuous_toFun := ((continuous_apply 0).comp continuous_fst).prodMk
    (((continuous_pi fun i : Fin m ↦ continuous_apply i.succ).comp continuous_fst).prodMk
      continuous_snd)
  continuous_invFun := (continuous_pi fun i ↦ Fin.cases continuous_fst
    (fun j ↦ (continuous_apply j).comp (continuous_fst.comp continuous_snd)) i).prodMk
    (continuous_snd.comp continuous_snd)

private lemma splitFirstCoord_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : (Fin (m + 1) → ℝ) × E) : splitFirstCoord m E p = (p.1 0, (Fin.tail p.1, p.2)) := rfl

private lemma splitFirstCoord_symm_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ × ((Fin m → ℝ) × E)) :
    (splitFirstCoord m E).symm q = (Fin.cons q.1 q.2.1, q.2.2) := rfl

private lemma splitFirstCoord_norm {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : (Fin (m + 1) → ℝ) × E) : ‖splitFirstCoord m E p‖ = ‖p‖ := by
  have hpi : ‖p.1‖ = max ‖p.1 0‖ ‖Fin.tail p.1‖ := by
    rw [Pi.norm_def, Pi.norm_def]
    have h0 : Finset.univ.sup (fun i : Fin (m + 1) ↦ ‖p.1 i‖₊) =
        ‖p.1 0‖₊ ⊔ Finset.univ.sup (fun j : Fin m ↦ ‖p.1 j.succ‖₊) := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl
    rw [h0, NNReal.coe_max]; rfl
  rw [splitFirstCoord_apply, Prod.norm_def, Prod.norm_def, Prod.norm_def, hpi, max_assoc]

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

/-- **`m`-Dimensional Fiberwise Compactly Supported Poincaré Lemma (Lower Degrees `k < m`)**:
any closed `C^∞` `k`-form `α` on `(-a, a)^m × U` (`k < m`) vanishing for `max_i |y_i| ≥ a` is
exact via a `C^∞` `(k - 1)`-form vanishing for `max_i |y_i| ≥ a` (or `α = 0` when `k = 0`)! -/
private theorem fiberBox_zeroForm_eq_zero : ∀ (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (_hU : IsOpen U) {a : ℝ} (_ha : 0 < a)
    (_hm : 0 < m)
    {α : (Fin m → ℝ) × E → (((Fin m → ℝ) × E) [⋀^Fin 0]→L[ℝ] ℂ)}
    (_hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (_hα_supp : ∀ y x, x ∈ U → (∃ i, a ≤ abs (y i)) → α (y, x) = 0)
    (_hα_cl : ∀ p ∈ Set.univ ×ˢ U, extDeriv α p = 0),
    ∀ p ∈ Set.univ ×ˢ U, α p = 0 := by
  intro m
  cases m with
  | zero => intro _ _ _ _ _ _ _ _ hm; omega
  | succ m' =>
    intro E _ _ _ U hU a ha _ α hα hα_supp hα_cl p hp
    let L := splitFirstCoord m' E
    let α' : (ℝ × ((Fin m' → ℝ) × E)) → ((ℝ × ((Fin m' → ℝ) × E)) [⋀^Fin 0]→L[ℝ] ℂ) :=
      fun q ↦ (α (L.symm.toContinuousLinearMap q)).compContinuousLinearMap
        L.symm.toContinuousLinearMap
    let U' : Set ((Fin m' → ℝ) × E) := Set.univ ×ˢ U
    have hU' : IsOpen U' := isOpen_univ.prod hU
    have hα'_cd : ContDiffOn ℝ ∞ α' (Set.univ ×ˢ U') :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hα.comp (L.symm.contDiff.contDiffOn (s := Set.univ ×ˢ U')) fun q hq ↦
          ⟨Set.mem_univ _, hq.2.2⟩)
    have hα'_supp : ∀ t z, z ∈ U' → a ≤ abs t → α' (t, z) = 0 := fun t z hz ht ↦ by
      dsimp only [α']
      change (α (L.symm (t, z))).compContinuousLinearMap L.symm.toContinuousLinearMap = 0
      rw [splitFirstCoord_symm_apply,
        hα_supp (Fin.cons t z.1) z.2 hz.2 ⟨0, by simpa using ht⟩]
      ext _; rfl
    have hα'_cl : ∀ q ∈ Set.univ ×ˢ U', extDeriv α' q = 0 := fun q hq ↦ by
      have hd : DifferentiableAt ℝ α (L.symm.toContinuousLinearMap q) :=
        (hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hq.2.2⟩)).differentiableAt
          (by simp)
      change extDeriv (fun y ↦ (α (L.symm.toContinuousLinearMap y)).compContinuousLinearMap
        L.symm.toContinuousLinearMap) q = 0
      rw [extDeriv_pullback_clm L.symm.toContinuousLinearMap hd,
        hα_cl (L.symm.toContinuousLinearMap q) ⟨Set.mem_univ _, hq.2.2⟩]
      ext _; rfl
    have h0 := closed_zeroForm_eq_zero_of_compact_fiber hU' ha hα'_cd hα'_supp hα'_cl
      (p := L p) ⟨Set.mem_univ _, hp.2⟩
    have hback : α p = (α' (L p)).compContinuousLinearMap L.toContinuousLinearMap := by
      dsimp only [α']; change α p = ((α (L.symm (L p))).compContinuousLinearMap
        L.symm.toContinuousLinearMap).compContinuousLinearMap L.toContinuousLinearMap
      rw [L.symm_apply_apply]; ext v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext i; exact Fin.elim0 i
    rw [hback, h0]; ext _; rfl

/-- **`m`-Dimensional Fiberwise Compactly Supported Poincaré Lemma (Lower Positive Degrees
`k + 1 < m`)**: any closed `C^∞` `(k + 1)`-form `α` on `(-a, a)^m × U` (`k + 1 < m`) vanishing for
`max_i |y_i| ≥ a` is exact via a `C^∞` `k`-form vanishing for `max_i |y_i| ≥ a`! -/
private theorem fiberBox_exact_of_lt : ∀ (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (_hU : IsOpen U) {a : ℝ} (_ha : 0 < a)
    {k : ℕ} (_hk : k + 1 < m)
    {α : (Fin m → ℝ) × E → (((Fin m → ℝ) × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)}
    (_hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
    (_hα_supp : ∀ y x, x ∈ U → (∃ i, a ≤ abs (y i)) → α (y, x) = 0)
    (_hα_cl : ∀ p ∈ Set.univ ×ˢ U, extDeriv α p = 0),
    ∃ β : (Fin m → ℝ) × E → (((Fin m → ℝ) × E) [⋀^Fin k]→L[ℝ] ℂ),
      ContDiffOn ℝ ∞ β (Set.univ ×ˢ U) ∧
      (∀ y x, x ∈ U → (∃ i, a ≤ abs (y i)) → β (y, x) = 0) ∧
      (∀ p ∈ Set.univ ×ˢ U, extDeriv β p = α p) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ hk; omega
  | succ m' ih =>
    intro E _ _ _ U hU a ha k hk α hα hα_supp hα_cl
    let L := splitFirstCoord m' E
    let α' : (ℝ × ((Fin m' → ℝ) × E)) → ((ℝ × ((Fin m' → ℝ) × E)) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
      fun q ↦ (α (L.symm.toContinuousLinearMap q)).compContinuousLinearMap
        L.symm.toContinuousLinearMap
    let U' : Set ((Fin m' → ℝ) × E) := Set.univ ×ˢ U
    have hU' : IsOpen U' := isOpen_univ.prod hU
    have hα'_cd : ContDiffOn ℝ ∞ α' (Set.univ ×ˢ U') :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hα.comp (L.symm.contDiff.contDiffOn (s := Set.univ ×ˢ U')) fun q hq ↦
          ⟨Set.mem_univ _, hq.2.2⟩)
    have hα'_supp : ∀ t z, z ∈ U' → a ≤ abs t → α' (t, z) = 0 := fun t z hz ht ↦ by
      dsimp only [α']
      have h0 : α (L.symm.toContinuousLinearMap (t, z)) = 0 := by
        change α (L.symm (t, z)) = 0
        rw [splitFirstCoord_symm_apply]
        exact hα_supp (Fin.cons t z.1) z.2 hz.2 ⟨0, by simpa using ht⟩
      rw [h0]; ext _; rfl
    have hα'_cl : ∀ q ∈ Set.univ ×ˢ U', extDeriv α' q = 0 := fun q hq ↦ by
      have hd : DifferentiableAt ℝ α (L.symm.toContinuousLinearMap q) :=
        (hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hq.2.2⟩)).differentiableAt
          (by simp)
      change extDeriv (fun y ↦ (α (L.symm.toContinuousLinearMap y)).compContinuousLinearMap
        L.symm.toContinuousLinearMap) q = 0
      rw [extDeriv_pullback_clm L.symm.toContinuousLinearMap hd,
        hα_cl (L.symm.toContinuousLinearMap q) ⟨Set.mem_univ _, hq.2.2⟩]
      ext _; rfl
    obtain ⟨e, he_cd, he_nn, he_supp, he_int⟩ := exists_unitBump1D ha
    let β₁ := fiberCompactHomotopy1D a e α'
    have hβ₁_cd := fiberCompactHomotopy1D_contDiffOn (a := a) hU' he_cd hα'_cd
    have hβ₁_d : ∀ q ∈ Set.univ ×ˢ U', extDeriv β₁ q =
        α' q - dtWedge1D e (fiberIntegral1D a α') q :=
      fun q hq ↦ fiberCompactHomotopy1D_extDeriv hU' ha he_cd hα'_cd hα'_supp hα'_cl hq.2
    have hI₁_cd : ContDiffOn ℝ ∞ (fiberIntegral1D a α') U' :=
      fiberIntegral1D_contDiffOn (a := a) hU' hα'_cd
    have hI₁_supp : ∀ y x, x ∈ U → (∃ i : Fin m', a ≤ abs (y i)) →
        fiberIntegral1D a α' (y, x) = 0 := fun y x hx ⟨i, hi⟩ ↦ by
      dsimp only [fiberIntegral1D]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
      have h0 : α' (s, (y, x)) = 0 := by
        dsimp only [α']
        change (α (L.symm (s, (y, x)))).compContinuousLinearMap L.symm.toContinuousLinearMap = 0
        rw [splitFirstCoord_symm_apply,
          hα_supp (Fin.cons s y) x hx ⟨i.succ, by simpa using hi⟩]
        ext _; rfl
      rw [h0, map_zero]
    have hI₁_cl : ∀ z ∈ U', extDeriv (fiberIntegral1D a α') z = 0 := fun z hz ↦
      extDeriv_fiberIntegral1D_eq_zero hU' ha hα'_cd hα'_supp hα'_cl hz
    have hβ₁_supp_full : ∀ t (y : Fin m' → ℝ) (x : E), x ∈ U →
        (a ≤ abs t ∨ ∃ i, a ≤ abs (y i)) → β₁ (t, (y, x)) = 0 := fun t y x hx hcond ↦ by
      rcases hcond with ht | ⟨i, hi⟩
      · exact fiberCompactHomotopy1D_eq_zero_of_abs_ge ha he_cd he_nn he_supp he_int
          hα'_cd hα'_supp ⟨Set.mem_univ y, hx⟩ ht
      · dsimp only [β₁, fiberCompactHomotopy1D, fiberPrim1D, fiberIntegral1D]
        have hz1 : ∀ u, iotaT _ k (α' (-a + u * (t + a), (y, x))) = 0 := fun u ↦ by
          have h0 : α' (-a + u * (t + a), (y, x)) = 0 := by
            dsimp only [α']
            change (α (L.symm (-a + u * (t + a), (y, x)))).compContinuousLinearMap
              L.symm.toContinuousLinearMap = 0
            rw [splitFirstCoord_symm_apply,
              hα_supp (Fin.cons _ y) x hx ⟨i.succ, by simpa using hi⟩]
            ext _; rfl
          rw [h0, map_zero]
        have hz2 : ∀ s, iotaT _ k (α' (s, (y, x))) = 0 := fun s ↦ by
          have h0 : α' (s, (y, x)) = 0 := by
            dsimp only [α']
            change (α (L.symm (s, (y, x)))).compContinuousLinearMap
              L.symm.toContinuousLinearMap = 0
            rw [splitFirstCoord_symm_apply,
              hα_supp (Fin.cons _ y) x hx ⟨i.succ, by simpa using hi⟩]
            ext _; rfl
          rw [h0, map_zero]
        simp_rw [hz1, hz2]; simp only [MeasureTheory.integral_zero, smul_zero, sub_self]; ext _; rfl
    cases k with
    | zero =>
      have hI0_all := fiberBox_zeroForm_eq_zero m' hU ha (by omega) hI₁_cd hI₁_supp hI₁_cl
      refine ⟨fun p ↦ (β₁ (L.toContinuousLinearMap p)).compContinuousLinearMap
          L.toContinuousLinearMap,
        (ContinuousAlternatingMap.compContinuousLinearMapCLM
          L.toContinuousLinearMap).contDiff.comp_contDiffOn
          (hβ₁_cd.comp (L.contDiff.contDiffOn (s := Set.univ ×ˢ U)) fun p hp ↦
            ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩),
        fun y x hx ⟨i, hi⟩ ↦ ?_, fun p hp ↦ ?_⟩
      · have hcond : a ≤ abs (y 0) ∨ ∃ j : Fin m', a ≤ abs (Fin.tail y j) :=
          Fin.cases (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi
        change (β₁ (y 0, (Fin.tail y, x))).compContinuousLinearMap L.toContinuousLinearMap = 0
        rw [hβ₁_supp_full _ _ _ hx hcond]; ext _; rfl
      · have hd : DifferentiableAt ℝ β₁ (L.toContinuousLinearMap p) :=
          (hβ₁_cd.contDiffAt ((isOpen_univ.prod hU').mem_nhds
            ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩)).differentiableAt (by simp)
        rw [extDeriv_pullback_clm L.toContinuousLinearMap hd]
        change (extDeriv β₁ (L p)).compContinuousLinearMap L.toContinuousLinearMap = α p
        rw [hβ₁_d (L p) ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩]
        have hI0 : dtWedge1D e (fiberIntegral1D a α') (L p) = 0 := by
          ext v; rw [dtWedge1D_apply, hI0_all (L p).2 ⟨Set.mem_univ _, hp.2⟩]
          simp
        rw [hI0, sub_zero]
        dsimp only [α']; change ((α (L.symm (L p))).compContinuousLinearMap
          L.symm.toContinuousLinearMap).compContinuousLinearMap L.toContinuousLinearMap = α p
        rw [L.symm_apply_apply]; ext v
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; funext j; exact L.symm_apply_apply (v j)
    | succ k'' =>
      obtain ⟨γ, hγ_cd, hγ_supp, hγ_d⟩ := ih hU ha (k := k'') (by omega) hI₁_cd hI₁_supp hI₁_cl
      let β' : (ℝ × ((Fin m' → ℝ) × E)) →
          ((ℝ × ((Fin m' → ℝ) × E)) [⋀^Fin (k'' + 1)]→L[ℝ] ℂ) :=
        fun q ↦ β₁ q - dtWedge1D e γ q
      have hβ'_cd : ContDiffOn ℝ ∞ β' (Set.univ ×ˢ U') :=
        hβ₁_cd.sub (dtWedge1D_contDiffOn he_cd hγ_cd)
      refine ⟨fun p ↦ (β' (L.toContinuousLinearMap p)).compContinuousLinearMap
          L.toContinuousLinearMap,
        (ContinuousAlternatingMap.compContinuousLinearMapCLM
          L.toContinuousLinearMap).contDiff.comp_contDiffOn
          (hβ'_cd.comp (L.contDiff.contDiffOn (s := Set.univ ×ˢ U)) fun p hp ↦
            ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩),
        fun y x hx ⟨i, hi⟩ ↦ ?_, fun p hp ↦ ?_⟩
      · have hcond : a ≤ abs (y 0) ∨ ∃ j : Fin m', a ≤ abs (Fin.tail y j) :=
          Fin.cases (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi
        change (β₁ (y 0, (Fin.tail y, x)) -
          dtWedge1D e γ (y 0, (Fin.tail y, x))).compContinuousLinearMap
            L.toContinuousLinearMap = 0
        rw [hβ₁_supp_full _ _ _ hx hcond, zero_sub]
        have hdt0 : dtWedge1D e γ (y 0, (Fin.tail y, x)) = 0 := by
          rcases hcond with h0 | ⟨j, hj⟩
          · ext v; rw [dtWedge1D_apply, he_supp _ (by linarith), Complex.ofReal_zero, zero_mul]
            rfl
          · ext v; rw [dtWedge1D_apply, hγ_supp _ _ hx ⟨j, hj⟩]; simp
        rw [hdt0, neg_zero]; ext _; rfl
      · have hd1 : DifferentiableAt ℝ β₁ (L.toContinuousLinearMap p) :=
          (hβ₁_cd.contDiffAt ((isOpen_univ.prod hU').mem_nhds
            ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (dtWedge1D e γ) (L.toContinuousLinearMap p) :=
          ((dtWedge1D_contDiffOn he_cd hγ_cd).contDiffAt ((isOpen_univ.prod hU').mem_nhds
            ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩)).differentiableAt (by simp)
        have hd : DifferentiableAt ℝ β' (L.toContinuousLinearMap p) := hd1.sub hd2
        rw [extDeriv_pullback_clm L.toContinuousLinearMap hd]
        change (extDeriv β' (L p)).compContinuousLinearMap L.toContinuousLinearMap = α p
        have hsub_d : extDeriv β' (L p) = extDeriv β₁ (L p) - extDeriv (dtWedge1D e γ) (L p) := by
          have hfd : fderiv ℝ β' (L p) = fderiv ℝ β₁ (L p) - fderiv ℝ (dtWedge1D e γ) (L p) :=
            (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
          ext v
          rw [extDeriv, extDeriv, extDeriv, ContinuousAlternatingMap.sub_apply,
            ContinuousAlternatingMap.alternatizeUncurryFin_apply,
            ContinuousAlternatingMap.alternatizeUncurryFin_apply,
            ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd]
          simp only [sub_apply, ContinuousAlternatingMap.sub_apply, smul_sub,
            Finset.sum_sub_distrib]
        rw [hsub_d, hβ₁_d (L p) ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩,
          extDeriv_dtWedge1D hU' he_cd hγ_cd ⟨Set.mem_univ _, hp.2⟩, sub_neg_eq_add]
        have hdt_eq : dtWedge1D e (extDeriv γ) (L p) =
            dtWedge1D e (fiberIntegral1D a α') (L p) := by
          ext v; rw [dtWedge1D_apply, dtWedge1D_apply, hγ_d (L p).2 ⟨Set.mem_univ _, hp.2⟩]
        rw [hdt_eq, sub_add_cancel]
        dsimp only [α']; change ((α (L.symm (L p))).compContinuousLinearMap
          L.symm.toContinuousLinearMap).compContinuousLinearMap L.toContinuousLinearMap = α p
        rw [L.symm_apply_apply]; ext v
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; funext j; exact L.symm_apply_apply (v j)

/-- **`m`-Dimensional Fiberwise Top-Degree Primitive with Explicit `C_m · a · M` Bound**:
for EVERY `m ≥ 1`, there exists a universal constant `C_m > 0` (independent of `E`, `U`, `a`, `α`)
such that ANY closed `C^∞` `m`-form `α` on `(Fin m → ℝ) × U` vanishing for `max_i |y_i| ≥ a`
whose fiberwise integral `∫_{[-a,a]^m} α(y, x)(e_1, ..., e_m) dy = 0` for all `x ∈ U` admits a
`C^∞` `(m - 1)`-form primitive `β` vanishing for `max_i |y_i| ≥ a`, with `extDeriv β = α` AND
pointwise norm bound `‖β(y, x)‖ ≤ C_m * a * M` whenever `∀ y ∈ [-a,a]^m, ‖α(y, x)‖ ≤ M`! -/
theorem fiberBox_exact_of_integral_zero :
    ∀ (m : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {U : Set E} (_hU : IsOpen U) {a : ℝ} (_ha : 0 < a)
        {α : (Fin (m + 1) → ℝ) × E → (((Fin (m + 1) → ℝ) × E) [⋀^Fin (m + 1)]→L[ℝ] ℂ)}
        (_hα : ContDiffOn ℝ ∞ α (Set.univ ×ˢ U))
        (_hα_supp : ∀ y x, x ∈ U → (∃ i, a ≤ abs (y i)) → α (y, x) = 0)
        (_hα_cl : ∀ p ∈ Set.univ ×ˢ U, extDeriv α p = 0)
        (_hα_int0 : ∀ x ∈ U,
          ∫ y in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Icc (-a) a),
            α (y, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E))) = 0),
        ∃ β : (Fin (m + 1) → ℝ) × E → (((Fin (m + 1) → ℝ) × E) [⋀^Fin m]→L[ℝ] ℂ),
          ContDiffOn ℝ ∞ β (Set.univ ×ˢ U) ∧
          (∀ y x, x ∈ U → (∃ i, a ≤ abs (y i)) → β (y, x) = 0) ∧
          (∀ p ∈ Set.univ ×ˢ U, extDeriv β p = α p) ∧
          (∀ x ∈ U, ∀ M : ℝ, 0 ≤ M →
            (∀ y ∈ Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Icc (-a) a), ‖α (y, x)‖ ≤ M) →
            ∀ y, ‖β (y, x)‖ ≤ C * a * M) := by
  obtain ⟨C₀, hC₀_pos, hbump⟩ := exists_rescaled_unitBump1D
  intro m
  induction m with
  | zero =>
    refine ⟨4, by norm_num, fun {E} _ _ _ U hU a ha α hα hα_supp hα_cl hα_int0 ↦ ?_⟩
    obtain ⟨e, he_cd, he_nn, he_supp, he_int, _⟩ := hbump a ha
    let L := splitFirstCoord 0 E
    let α' : (ℝ × ((Fin 0 → ℝ) × E)) → ((ℝ × ((Fin 0 → ℝ) × E)) [⋀^Fin 1]→L[ℝ] ℂ) :=
      fun q ↦ (α (L.symm.toContinuousLinearMap q)).compContinuousLinearMap
        L.symm.toContinuousLinearMap
    let U' : Set ((Fin 0 → ℝ) × E) := Set.univ ×ˢ U
    have hU' : IsOpen U' := isOpen_univ.prod hU
    have hα'_cd : ContDiffOn ℝ ∞ α' (Set.univ ×ˢ U') :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hα.comp (L.symm.contDiff.contDiffOn (s := Set.univ ×ˢ U')) fun q hq ↦
          ⟨Set.mem_univ _, hq.2.2⟩)
    have hα'_supp : ∀ t z, z ∈ U' → a ≤ abs t → α' (t, z) = 0 := fun t z hz ht ↦ by
      dsimp only [α']
      change (α (L.symm (t, z))).compContinuousLinearMap L.symm.toContinuousLinearMap = 0
      rw [splitFirstCoord_symm_apply, hα_supp (Fin.cons t z.1) z.2 hz.2 ⟨0, by simpa using ht⟩]
      ext _; rfl
    have hα'_cl : ∀ q ∈ Set.univ ×ˢ U', extDeriv α' q = 0 := fun q hq ↦ by
      have hd : DifferentiableAt ℝ α (L.symm.toContinuousLinearMap q) :=
        (hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hq.2.2⟩)).differentiableAt
          (by simp)
      change extDeriv (fun y ↦ (α (L.symm.toContinuousLinearMap y)).compContinuousLinearMap
        L.symm.toContinuousLinearMap) q = 0
      rw [extDeriv_pullback_clm L.symm.toContinuousLinearMap hd,
        hα_cl (L.symm.toContinuousLinearMap q) ⟨Set.mem_univ _, hq.2.2⟩]
      ext _; rfl
    have hI0 : ∀ z ∈ U', fiberIntegral1D a α' z = 0 := fun z hz ↦ by
      ext v
      change (∫ s in Set.Icc (-a) a, iotaT _ 0 (α' (s, z))) v = 0
      let ev0 : (((Fin 0 → ℝ) × E) [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousAlternatingMap.apply ℝ _ ℂ v
      have hint : IntegrableOn (fun s : ℝ ↦ iotaT ((Fin 0 → ℝ) × E) 0 (α' (s, z)))
          (Set.Icc (-a) a) volume :=
        ((iotaT ((Fin 0 → ℝ) × E) 0).continuous.comp_continuousOn
          (hα'_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            fun s _ ↦ ⟨Set.mem_univ s, hz⟩)).integrableOn_compact isCompact_Icc
      change ev0 (∫ s in Set.Icc (-a) a, _) = 0
      rw [← ev0.integral_comp_comm hint]
      have hmeas : MeasurePreserving (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) volume volume :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ |>.symm
      have hset : (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) ⁻¹'
          (Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-a) a)) = Set.Icc (-a) a := by
        ext s; simp [Pi.le_def]
      have hpt : ∀ s : ℝ, ev0 (iotaT _ 0 (α' (s, z))) =
          α (fun _ ↦ s, z.2) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E))) := fun s ↦ by
        dsimp only [ev0, ContinuousAlternatingMap.apply_apply, α']
        rw [iotaT_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have hEq1 : L.symm.toContinuousLinearMap (s, z) = (fun _ ↦ s, z.2) := by
          change L.symm (s, z) = _; rw [splitFirstCoord_symm_apply]
          exact Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl
        rw [hEq1]; congr 1; funext i; fin_cases i
        change L.symm ((1 : ℝ), ((0 : Fin 0 → ℝ), (0 : E))) = _
        rw [splitFirstCoord_symm_apply]
        refine Prod.ext (funext fun r ↦ by fin_cases r; rfl) rfl
      simp_rw [hpt]
      have hpull := hmeas.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
        (fun y : Fin 1 → ℝ ↦ α (y, z.2) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E))))
        (Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-a) a))
      rw [hset] at hpull
      rw [hpull, hα_int0 z.2 hz.2]
    let β₁ := fiberCompactHomotopy1D a e α'
    have hβ₁_cd := fiberCompactHomotopy1D_contDiffOn (a := a) hU' he_cd hα'_cd
    refine ⟨fun p ↦ (β₁ (L.toContinuousLinearMap p)).compContinuousLinearMap
        L.toContinuousLinearMap,
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        L.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hβ₁_cd.comp (L.contDiff.contDiffOn (s := Set.univ ×ˢ U)) fun p hp ↦
          ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩),
      fun y x hx ⟨i, hi⟩ ↦ ?_, fun p hp ↦ ?_, fun x hx M hM hα_le y ↦ ?_⟩
    · fin_cases i
      change (fiberCompactHomotopy1D a e α' (y 0, (Fin.tail y, x))).compContinuousLinearMap
        L.toContinuousLinearMap = 0
      rw [fiberCompactHomotopy1D_eq_zero_of_abs_ge ha he_cd he_nn he_supp he_int hα'_cd hα'_supp
        ⟨Set.mem_univ _, hx⟩ (by simpa using hi)]; ext _; rfl
    · have hd : DifferentiableAt ℝ β₁ (L.toContinuousLinearMap p) :=
        (hβ₁_cd.contDiffAt ((isOpen_univ.prod hU').mem_nhds
          ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩)).differentiableAt (by simp)
      rw [extDeriv_pullback_clm L.toContinuousLinearMap hd]
      change (extDeriv β₁ (L p)).compContinuousLinearMap L.toContinuousLinearMap = α p
      rw [fiberCompactHomotopy1D_extDeriv hU' ha he_cd hα'_cd hα'_supp hα'_cl
        ⟨Set.mem_univ _, hp.2⟩]
      have hdt0 : dtWedge1D e (fiberIntegral1D a α') (L p) = 0 := by
        ext v; rw [dtWedge1D_apply, hI0 (L p).2 ⟨Set.mem_univ _, hp.2⟩]; simp
      rw [hdt0, sub_zero]
      dsimp only [α']; change ((α (L.symm (L p))).compContinuousLinearMap
        L.symm.toContinuousLinearMap).compContinuousLinearMap L.toContinuousLinearMap = α p
      rw [L.symm_apply_apply]; ext v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext j; exact L.symm_apply_apply (v j)
    · have hα'_le : ∀ s ∈ Set.Icc (-a) a, ‖α' (s, (Fin.tail y, x))‖ ≤ M := fun s hs ↦ by
        rw [ContinuousAlternatingMap.opNorm_le_iff hM]
        intro v
        dsimp only [α']
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have hmem : Fin.cons s (Fin.tail y) ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-a) a) := by
          intro i _; fin_cases i; exact hs
        have hle := (α (L.symm.toContinuousLinearMap (s, (Fin.tail y, x)))).le_opNorm
          (fun j ↦ L.symm (v j))
        have hnorm : ∀ j, ‖L.symm (v j)‖ = ‖v j‖ := fun j ↦ by
          rw [← splitFirstCoord_norm (L.symm (v j)), L.apply_symm_apply]
        simp_rw [hnorm] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (hα_le _ hmem)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      have hβ₁_le := fiberCompactHomotopy1D_norm_le ha he_cd he_nn he_supp he_int hα'_cd hα'_supp
        ⟨Set.mem_univ (Fin.tail y), hx⟩ hM hα'_le (y 0)
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hle := (β₁ (L (y, x))).le_opNorm (fun j ↦ L (v j))
      have hnormL : ∀ j, ‖L (v j)‖ = ‖v j‖ := fun j ↦ splitFirstCoord_norm (v j)
      simp_rw [hnormL] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hβ₁_le
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  | succ m' ih =>
    obtain ⟨C_prev, hC_prev_pos, hih⟩ := ih
    refine ⟨4 + 2 * ((m' + 2 : ℝ) * C₀ * C_prev), by positivity,
      fun {E} _ _ _ U hU a ha α hα hα_supp hα_cl hα_int0 ↦ ?_⟩
    obtain ⟨e, he_cd, he_nn, he_supp, he_int, he_bnd⟩ := hbump a ha
    let L := splitFirstCoord (m' + 1) E
    let α' : (ℝ × ((Fin (m' + 1) → ℝ) × E)) →
        ((ℝ × ((Fin (m' + 1) → ℝ) × E)) [⋀^Fin (m' + 2)]→L[ℝ] ℂ) :=
      fun q ↦ (α (L.symm.toContinuousLinearMap q)).compContinuousLinearMap
        L.symm.toContinuousLinearMap
    let U' : Set ((Fin (m' + 1) → ℝ) × E) := Set.univ ×ˢ U
    have hU' : IsOpen U' := isOpen_univ.prod hU
    have hα'_cd : ContDiffOn ℝ ∞ α' (Set.univ ×ˢ U') :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hα.comp (L.symm.contDiff.contDiffOn (s := Set.univ ×ˢ U')) fun q hq ↦
          ⟨Set.mem_univ _, hq.2.2⟩)
    have hα'_supp : ∀ t z, z ∈ U' → a ≤ abs t → α' (t, z) = 0 := fun t z hz ht ↦ by
      dsimp only [α']
      change (α (L.symm (t, z))).compContinuousLinearMap L.symm.toContinuousLinearMap = 0
      rw [splitFirstCoord_symm_apply, hα_supp (Fin.cons t z.1) z.2 hz.2 ⟨0, by simpa using ht⟩]
      ext _; rfl
    have hα'_cl : ∀ q ∈ Set.univ ×ˢ U', extDeriv α' q = 0 := fun q hq ↦ by
      have hd : DifferentiableAt ℝ α (L.symm.toContinuousLinearMap q) :=
        (hα.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hq.2.2⟩)).differentiableAt
          (by simp)
      change extDeriv (fun y ↦ (α (L.symm.toContinuousLinearMap y)).compContinuousLinearMap
        L.symm.toContinuousLinearMap) q = 0
      rw [extDeriv_pullback_clm L.symm.toContinuousLinearMap hd,
        hα_cl (L.symm.toContinuousLinearMap q) ⟨Set.mem_univ _, hq.2.2⟩]
      ext _; rfl
    let I₁ := fiberIntegral1D a α'
    have hI₁_cd : ContDiffOn ℝ ∞ I₁ U' := fiberIntegral1D_contDiffOn (a := a) hU' hα'_cd
    have hI₁_supp : ∀ y x, x ∈ U → (∃ i : Fin (m' + 1), a ≤ abs (y i)) → I₁ (y, x) = 0 :=
      fun y x hx ⟨i, hi⟩ ↦ by
        dsimp only [I₁, fiberIntegral1D]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        have h0 : α' (s, (y, x)) = 0 := by
          dsimp only [α']
          change (α (L.symm (s, (y, x)))).compContinuousLinearMap L.symm.toContinuousLinearMap = 0
          rw [splitFirstCoord_symm_apply,
            hα_supp (Fin.cons s y) x hx ⟨i.succ, by simpa using hi⟩]
          ext _; rfl
        rw [h0, map_zero]
    have hI₁_cl : ∀ z ∈ U', extDeriv I₁ z = 0 := fun z hz ↦
      extDeriv_fiberIntegral1D_eq_zero hU' ha hα'_cd hα'_supp hα'_cl hz
    -- Fiberwise integral of `I₁` vanishes by Fubini (`volume_preserving_finCons`)!
    have hI₁_int0 : ∀ x ∈ U,
        ∫ y in Set.univ.pi (fun _ : Fin (m' + 1) ↦ Set.Icc (-a) a),
          I₁ (y, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E))) = 0 := fun x hx ↦ by
      let ev : (((Fin (m' + 1) → ℝ) × E) [⋀^Fin (m' + 1)]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousAlternatingMap.apply ℝ _ ℂ (fun i ↦ (Pi.single i (1 : ℝ), (0 : E)))
      have hpt : ∀ y : Fin (m' + 1) → ℝ,
          I₁ (y, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E))) =
            ∫ s in Set.Icc (-a) a,
              α (Fin.cons s y, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E))) := fun y ↦ by
        have hint : IntegrableOn (fun s : ℝ ↦
              iotaT ((Fin (m' + 1) → ℝ) × E) (m' + 1) (α' (s, (y, x))))
            (Set.Icc (-a) a) volume :=
          ((iotaT ((Fin (m' + 1) → ℝ) × E) (m' + 1)).continuous.comp_continuousOn
            (hα'_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun s _ ↦ ⟨Set.mem_univ s, Set.mem_univ y, hx⟩)).integrableOn_compact isCompact_Icc
        change ev (∫ s in Set.Icc (-a) a, _) = _
        rw [← ev.integral_comp_comm hint]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        dsimp only [ev, ContinuousAlternatingMap.apply_apply, α']
        rw [iotaT_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        change α (L.symm (s, (y, x))) _ = _
        rw [splitFirstCoord_symm_apply]
        congr 1; funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · change L.symm ((1 : ℝ), ((0 : Fin (m' + 1) → ℝ), (0 : E))) = _
          rw [splitFirstCoord_symm_apply]
          refine Prod.ext (funext fun r ↦ ?_) rfl
          refine Fin.cases rfl (fun r' ↦ ?_) r
          simp
        · change L.symm ((0 : ℝ), (Pi.single j (1 : ℝ), (0 : E))) = _
          rw [splitFirstCoord_symm_apply]
          refine Prod.ext (funext fun r ↦ ?_) rfl
          refine Fin.cases ?_ (fun r' ↦ ?_) r
          · simp
          · simp [Pi.single_apply]
      simp_rw [hpt]
      let B_tail : Set (Fin (m' + 1) → ℝ) := Set.univ.pi (fun _ : Fin (m' + 1) ↦ Set.Icc (-a) a)
      let B_full : Set (Fin (m' + 2) → ℝ) := Set.univ.pi (fun _ : Fin (m' + 2) ↦ Set.Icc (-a) a)
      let f_full : (Fin (m' + 2) → ℝ) → ℂ :=
        fun z ↦ α (z, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : E)))
      have hf_cont : Continuous f_full :=
        (ContinuousAlternatingMap.apply ℝ _ ℂ _).continuous.comp
          (hα.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
            fun z ↦ ⟨Set.mem_univ z, hx⟩)
      have hmeas_cons : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0).symm
          volume volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0).symm
      have hbox_pre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0).symm ⁻¹'
          B_full = Set.Icc (-a) a ×ˢ B_tail := by
        ext ⟨s, y⟩
        simp only [Set.mem_preimage, Set.mem_prod, B_full, B_tail, Set.mem_univ_pi]
        constructor
        · intro h
          refine ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩
        · rintro ⟨hs, hy⟩ i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using hs
          · simpa using hy j
      have hcomp_int : IntegrableOn (fun p : ℝ × (Fin (m' + 1) → ℝ) ↦ f_full (Fin.cons p.1 p.2))
          (Set.Icc (-a) a ×ˢ B_tail) volume :=
        (hf_cont.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
      have hswap_int : (∫ y in B_tail, ∫ s in Set.Icc (-a) a, f_full (Fin.cons s y)) =
          ∫ p in Set.Icc (-a) a ×ˢ B_tail, f_full (Fin.cons p.1 p.2) := by
        have hprod : (volume : Measure (ℝ × (Fin (m' + 1) → ℝ))).restrict
            (Set.Icc (-a) a ×ˢ B_tail) =
            (volume.restrict (Set.Icc (-a) a)).prod (volume.restrict B_tail) :=
          Measure.prod_restrict (Set.Icc (-a) a) B_tail |>.symm
        change ∫ y, (∫ s, f_full (Fin.cons s y) ∂(volume.restrict (Set.Icc (-a) a)))
            ∂(volume.restrict B_tail) =
          ∫ p, f_full (Fin.cons p.1 p.2) ∂(volume.restrict (Set.Icc (-a) a ×ˢ B_tail))
        rw [hprod]
        exact (MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin (m' + 1) → ℝ) ↦
          f_full (Fin.cons p.1 p.2)) (by rwa [← hprod])).symm
      rw [hswap_int]
      have hpull := hmeas_cons.setIntegral_preimage_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0).symm.measurableEmbedding
        f_full B_full
      rw [hbox_pre] at hpull
      have heq_cons : ∀ p : ℝ × (Fin (m' + 1) → ℝ),
          f_full ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0).symm p) =
            f_full (Fin.cons p.1 p.2) := fun ⟨s, y⟩ ↦ by
        congr 1; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      simp_rw [← heq_cons]
      rw [hpull]
      exact hα_int0 x hx
    obtain ⟨γ, hγ_cd, hγ_supp, hγ_d, hγ_bnd⟩ := hih hU ha hI₁_cd hI₁_supp hI₁_cl hI₁_int0
    let β₁ := fiberCompactHomotopy1D a e α'
    have hβ₁_cd := fiberCompactHomotopy1D_contDiffOn (a := a) hU' he_cd hα'_cd
    let β' : (ℝ × ((Fin (m' + 1) → ℝ) × E)) →
        ((ℝ × ((Fin (m' + 1) → ℝ) × E)) [⋀^Fin (m' + 1)]→L[ℝ] ℂ) :=
      fun q ↦ β₁ q - dtWedge1D e γ q
    have hβ'_cd : ContDiffOn ℝ ∞ β' (Set.univ ×ˢ U') :=
      hβ₁_cd.sub (dtWedge1D_contDiffOn he_cd hγ_cd)
    have hβ₁_supp_full : ∀ t (y : Fin (m' + 1) → ℝ) (x : E), x ∈ U →
        (a ≤ abs t ∨ ∃ i, a ≤ abs (y i)) → β₁ (t, (y, x)) = 0 := fun t y x hx hcond ↦ by
      rcases hcond with ht | ⟨i, hi⟩
      · exact fiberCompactHomotopy1D_eq_zero_of_abs_ge ha he_cd he_nn he_supp he_int
          hα'_cd hα'_supp ⟨Set.mem_univ y, hx⟩ ht
      · dsimp only [β₁, fiberCompactHomotopy1D, fiberPrim1D, fiberIntegral1D]
        have hz1 : ∀ u, iotaT _ (m' + 1) (α' (-a + u * (t + a), (y, x))) = 0 := fun u ↦ by
          have h0 : α' (-a + u * (t + a), (y, x)) = 0 := by
            dsimp only [α']
            change (α (L.symm (-a + u * (t + a), (y, x)))).compContinuousLinearMap
              L.symm.toContinuousLinearMap = 0
            rw [splitFirstCoord_symm_apply,
              hα_supp (Fin.cons _ y) x hx ⟨i.succ, by simpa using hi⟩]
            ext _; rfl
          rw [h0, map_zero]
        have hz2 : ∀ s, iotaT _ (m' + 1) (α' (s, (y, x))) = 0 := fun s ↦ by
          have h0 : α' (s, (y, x)) = 0 := by
            dsimp only [α']
            change (α (L.symm (s, (y, x)))).compContinuousLinearMap
              L.symm.toContinuousLinearMap = 0
            rw [splitFirstCoord_symm_apply,
              hα_supp (Fin.cons _ y) x hx ⟨i.succ, by simpa using hi⟩]
            ext _; rfl
          rw [h0, map_zero]
        simp_rw [hz1, hz2]; simp only [MeasureTheory.integral_zero, smul_zero, sub_self]; ext _; rfl
    refine ⟨fun p ↦ (β' (L.toContinuousLinearMap p)).compContinuousLinearMap
        L.toContinuousLinearMap,
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        L.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hβ'_cd.comp (L.contDiff.contDiffOn (s := Set.univ ×ˢ U)) fun p hp ↦
          ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩),
      fun y x hx ⟨i, hi⟩ ↦ ?_, fun p hp ↦ ?_, fun x hx M hM hα_le y ↦ ?_⟩
    · have hcond : a ≤ abs (y 0) ∨ ∃ j : Fin (m' + 1), a ≤ abs (Fin.tail y j) :=
        Fin.cases (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi
      change (β₁ (y 0, (Fin.tail y, x)) -
        dtWedge1D e γ (y 0, (Fin.tail y, x))).compContinuousLinearMap L.toContinuousLinearMap = 0
      rw [hβ₁_supp_full _ _ _ hx hcond, zero_sub]
      have hdt0 : dtWedge1D e γ (y 0, (Fin.tail y, x)) = 0 := by
        rcases hcond with h0 | ⟨j, hj⟩
        · ext v; rw [dtWedge1D_apply, he_supp _ (by linarith), Complex.ofReal_zero, zero_mul]; rfl
        · ext v; rw [dtWedge1D_apply, hγ_supp _ _ hx ⟨j, hj⟩]; simp
      rw [hdt0, neg_zero]; ext _; rfl
    · have hd1 : DifferentiableAt ℝ β₁ (L.toContinuousLinearMap p) :=
        (hβ₁_cd.contDiffAt ((isOpen_univ.prod hU').mem_nhds
          ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (dtWedge1D e γ) (L.toContinuousLinearMap p) :=
        ((dtWedge1D_contDiffOn he_cd hγ_cd).contDiffAt ((isOpen_univ.prod hU').mem_nhds
          ⟨Set.mem_univ _, Set.mem_univ _, hp.2⟩)).differentiableAt (by simp)
      have hd : DifferentiableAt ℝ β' (L.toContinuousLinearMap p) := hd1.sub hd2
      rw [extDeriv_pullback_clm L.toContinuousLinearMap hd]
      change (extDeriv β' (L p)).compContinuousLinearMap L.toContinuousLinearMap = α p
      have hsub_d : extDeriv β' (L p) = extDeriv β₁ (L p) - extDeriv (dtWedge1D e γ) (L p) := by
        have hfd : fderiv ℝ β' (L p) = fderiv ℝ β₁ (L p) - fderiv ℝ (dtWedge1D e γ) (L p) :=
          (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
        ext v
        rw [extDeriv, extDeriv, extDeriv, ContinuousAlternatingMap.sub_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd]
        simp only [sub_apply, ContinuousAlternatingMap.sub_apply, smul_sub,
          Finset.sum_sub_distrib]
      rw [hsub_d, fiberCompactHomotopy1D_extDeriv hU' ha he_cd hα'_cd hα'_supp hα'_cl
        ⟨Set.mem_univ _, hp.2⟩, extDeriv_dtWedge1D hU' he_cd hγ_cd ⟨Set.mem_univ _, hp.2⟩,
        sub_neg_eq_add]
      have hdt_eq : dtWedge1D e (extDeriv γ) (L p) = dtWedge1D e I₁ (L p) := by
        ext v; rw [dtWedge1D_apply, dtWedge1D_apply, hγ_d (L p).2 ⟨Set.mem_univ _, hp.2⟩]
      rw [hdt_eq, sub_add_cancel]
      dsimp only [α']; change ((α (L.symm (L p))).compContinuousLinearMap
        L.symm.toContinuousLinearMap).compContinuousLinearMap L.toContinuousLinearMap = α p
      rw [L.symm_apply_apply]; ext v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext j; exact L.symm_apply_apply (v j)
    · -- Quantitative `L^∞` bound: `‖β₁‖ ≤ 4 a M` + `‖dtWedge1D e γ‖ ≤ (m'+2)(C₀/a)(C_prev a 2aM)`!
      have hα'_le : ∀ z ∈ Set.univ.pi (fun _ : Fin (m' + 1) ↦ Set.Icc (-a) a),
          ∀ s ∈ Set.Icc (-a) a, ‖α' (s, (z, x))‖ ≤ M := fun z hz s hs ↦ by
        rw [ContinuousAlternatingMap.opNorm_le_iff hM]
        intro v; dsimp only [α']
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have hmem : Fin.cons s z ∈ Set.univ.pi (fun _ : Fin (m' + 2) ↦ Set.Icc (-a) a) := by
          intro i _; refine Fin.cases hs (fun j ↦ hz j trivial) i
        have hle := (α (L.symm.toContinuousLinearMap (s, (z, x)))).le_opNorm
          (fun j ↦ L.symm (v j))
        have hnorm : ∀ j, ‖L.symm (v j)‖ = ‖v j‖ := fun j ↦ by
          rw [← splitFirstCoord_norm (L.symm (v j)), L.apply_symm_apply]
        simp_rw [hnorm] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (hα_le _ hmem)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      have hI₁_le : ∀ z ∈ Set.univ.pi (fun _ : Fin (m' + 1) ↦ Set.Icc (-a) a),
          ‖I₁ (z, x)‖ ≤ 2 * a * M := fun z hz ↦ by
        dsimp only [I₁, fiberIntegral1D]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        have hiota_le : ∀ ξ : (ℝ × ((Fin (m' + 1) → ℝ) × E)) [⋀^Fin (m' + 2)]→L[ℝ] ℂ,
            ‖iotaT _ (m' + 1) ξ‖ ≤ ‖ξ‖ := fun ξ ↦ by
          rw [ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg ξ)]
          intro v; rw [iotaT_apply]
          let w : Fin (m' + 2) → ℝ × ((Fin (m' + 1) → ℝ) × E) :=
            Fin.cons ((1 : ℝ), (0 : (Fin (m' + 1) → ℝ) × E)) (fun j ↦ (0, v j))
          calc ‖ξ w‖ ≤ ‖ξ‖ * ∏ i : Fin (m' + 2), ‖w i‖ := ξ.le_opNorm w
            _ = ‖ξ‖ * ∏ j : Fin (m' + 1), ‖v j‖ := by
                congr 1; rw [Fin.prod_univ_succ (n := m' + 1)]
                simp [w, Fin.cons_zero, Fin.cons_succ, Prod.norm_def]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a) (C := M)
          (fun s hs ↦ by
            rw [Set.uIoc_of_le (by linarith)] at hs
            exact (hiota_le _).trans (hα'_le z hz s ⟨hs.1.le, hs.2⟩))
        have hdist : abs (a - (-a)) = 2 * a := by rw [abs_of_pos (by linarith)]; ring
        rw [hdist] at h1; linarith
      have hγ_le : ‖γ (Fin.tail y, x)‖ ≤ C_prev * a * (2 * a * M) :=
        hγ_bnd x hx (2 * a * M) (by positivity) hI₁_le (Fin.tail y)
      have hβ₁_le : ‖β₁ (y 0, (Fin.tail y, x))‖ ≤ 4 * a * M := by
        by_cases htail : Fin.tail y ∈ Set.univ.pi (fun _ : Fin (m' + 1) ↦ Set.Icc (-a) a)
        · exact fiberCompactHomotopy1D_norm_le ha he_cd he_nn he_supp he_int hα'_cd hα'_supp
            ⟨Set.mem_univ _, hx⟩ hM (hα'_le (Fin.tail y) htail) (y 0)
        · have hex : ∃ j : Fin (m' + 1), a ≤ abs (Fin.tail y j) := by
            by_contra hnot; push Not at hnot
            exact htail fun j _ ↦ abs_le.mp (hnot j).le
          rw [hβ₁_supp_full _ _ _ hx (Or.inr hex), norm_zero]; positivity
      have hdt_le : ‖dtWedge1D e γ (y 0, (Fin.tail y, x))‖ ≤
          2 * ((m' + 2 : ℝ) * C₀ * C_prev) * a * M := by
        have h1 := dtWedge1D_norm_le e γ (y 0) (Fin.tail y, x)
        have h2 : abs (e (y 0)) ≤ C₀ / a := he_bnd (y 0)
        have hmle : ((m' : ℝ) + 1) ≤ (m' + 2 : ℝ) := by linarith
        calc ‖dtWedge1D e γ (y 0, (Fin.tail y, x))‖
            ≤ ((m' : ℝ) + 1) * abs (e (y 0)) * ‖γ (Fin.tail y, x)‖ := h1
          _ ≤ (m' + 2 : ℝ) * (C₀ / a) * (C_prev * a * (2 * a * M)) := by
              gcongr
          _ = 2 * ((m' + 2 : ℝ) * C₀ * C_prev) * a * M := by
              field_simp [ha.ne']
      have hβ'_le : ‖β' (L (y, x))‖ ≤ (4 + 2 * ((m' + 2 : ℝ) * C₀ * C_prev)) * a * M := by
        calc ‖β' (L (y, x))‖
            ≤ ‖β₁ (y 0, (Fin.tail y, x))‖ + ‖dtWedge1D e γ (y 0, (Fin.tail y, x))‖ :=
              norm_sub_le _ _
          _ ≤ 4 * a * M + 2 * ((m' + 2 : ℝ) * C₀ * C_prev) * a * M := add_le_add hβ₁_le hdt_le
          _ = (4 + 2 * ((m' + 2 : ℝ) * C₀ * C_prev)) * a * M := by ring
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hle := (β' (L (y, x))).le_opNorm (fun j ↦ L (v j))
      have hnormL : ∀ j, ‖L (v j)‖ = ‖v j‖ := fun j ↦ splitFirstCoord_norm (v j)
      simp_rw [hnormL] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hβ'_le
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

end ExcisionAndFiberPoincare

-- === SECTION 3B: H*_c,dR on Chart-Convex Open Sets and the Standard Holomorphic ℚ-Thom Class ===

section ChartConvexCompactDeRhamAndThom

/-- Complex manifold structure on `ULift.{u} (Fin n → ℂ)` matching `instChartedSpaceULift`. -/
instance instIsComplexManifoldULift (n : ℕ) :
    IsManifold (𝓘(ℂ, Fin n → ℂ)) ω (ULift.{u} (Fin n → ℂ)) := by
  have : HasGroupoid (ULift.{u} (Fin n → ℂ)) (contDiffGroupoid ω (𝓘(ℂ, Fin n → ℂ))) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    have h1 : e₁ = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he₁
    have h2 : e₂ = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he₂
    subst h1; subst h2
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
      Set.inter_univ, Function.id_comp, Function.comp_id]
    exact ⟨contDiffOn_id, contDiffOn_id⟩
  exact ⟨⟩

/-- Standard constant complex-valued top alternating form on `Fin n → ℂ`, normalized so
`topAltFormC n (stdRealBasis n) = 1`. -/
def topAltFormC (n : ℕ) : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ :=
  let a : (Fin n → ℂ) [⋀^Fin (2 * n)]→ₗ[ℝ] ℂ :=
    Complex.ofRealCLM.toLinearMap.compAlternatingMap (stdRealBasis n).det
  a.mkContinuous
    ((Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) *
      ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ ^ (2 * n))
    (fun v ↦ by
      change ‖(((stdRealBasis n).det v : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Module.Basis.det_apply, Matrix.det_apply]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin (2 * n)),
          ‖Equiv.Perm.sign σ • ∏ i : Fin (2 * n), (stdRealBasis n).toMatrix v (σ i) i‖ ≤
            ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ ^ (2 * n) * ∏ i : Fin (2 * n), ‖v i‖ :=
        fun σ ↦ by
          rw [Units.smul_def, zsmul_eq_mul, norm_mul,
            show ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
            one_mul, norm_prod]
          have hpow : ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ ^ (2 * n) *
              ∏ i : Fin (2 * n), ‖v i‖ =
              ∏ i : Fin (2 * n), (‖(realCoordEquiv n).symm.toContinuousLinearMap‖ * ‖v i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow]
          have hle : ∀ i : Fin (2 * n),
              ‖(stdRealBasis n).toMatrix v (σ i) i‖ ≤
                ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ * ‖v i‖ := fun i ↦ by
            change ‖(realCoordEquiv n).symm (v i) (σ i)‖ ≤ _
            exact (norm_le_pi_norm _ (σ i)).trans
              ((realCoordEquiv n).symm.toContinuousLinearMap.le_opNorm (v i))
          gcongr with i _
          exact hle i
      refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])

lemma topAltFormC_stdRealBasis (n : ℕ) : topAltFormC n (stdRealBasis n) = 1 := by
  change (((stdRealBasis n).det (stdRealBasis n) : ℝ) : ℂ) = 1
  rw [Module.Basis.det_self, Complex.ofReal_one]

open Classical in
/-- Build a `RealCInfForm` on `ULift.{u} (Fin n → ℂ)` from a globally `C^∞` Euclidean `k`-form. -/
def realCInfFormOfULift {n k : ℕ}
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α) :
    RealCInfForm (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) k where
  inChart e _ w := if w ∈ e.target then α w else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn e _ := hα.contDiffOn.congr fun _ hw ↦ by simp [hw]
  pullback_compat e₁ he₁ e₂ he₂ w _ := by
    have h1 : e₁ = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he₁
    have h2 : e₂ = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he₂
    subst h1; subst h2
    have hfd : fderiv ℝ ((uliftRealChart.{u} (Fin n → ℂ)).symm.trans
        (uliftRealChart.{u} (Fin n → ℂ))) w = ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
      change fderiv ℝ (fun y : Fin n → ℂ ↦ y) w = _
      exact fderiv_id
    rw [hfd]
    have ht1 : w ∈ (uliftRealChart.{u} (Fin n → ℂ)).target := Set.mem_univ w
    change (if w ∈ (uliftRealChart.{u} (Fin n → ℂ)).target then α w else 0).compContinuousLinearMap
        (ContinuousLinearMap.id ℝ (Fin n → ℂ)) =
      if w ∈ (uliftRealChart.{u} (Fin n → ℂ)).target then α w else 0
    simp only [ht1, ↓reduceIte]
    ext v; rfl

lemma realCInfFormOfULift_inChart {n k : ℕ}
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α) (w : Fin n → ℂ) :
    (realCInfFormOfULift.{u} α hα).inChart (uliftRealChart.{u} (Fin n → ℂ))
      (Set.mem_singleton _) w = α w := by
  have hw : w ∈ (uliftRealChart.{u} (Fin n → ℂ)).target := Set.mem_univ w
  simp [realCInfFormOfULift, hw]

lemma contDiff_extDeriv_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α : E → (E [⋀^Fin k]→L[ℝ] ℂ)} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (extDeriv α) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp
    (hα.fderiv_right (by simp))

lemma realCInfExtDeriv_realCInfFormOfULift {n k : ℕ}
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α) :
    realCInfExtDeriv (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) k (realCInfFormOfULift.{u} α hα) =
      realCInfFormOfULift.{u} (extDeriv α) (contDiff_extDeriv_univ hα) := by
  apply RealCInfForm.ext; intro e he w
  have h1 : e = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he
  subst h1
  have hw : w ∈ (uliftRealChart.{u} (Fin n → ℂ)).target := Set.mem_univ w
  rw [realCInfExtDeriv_inChart_of_mem _ _ he hw, realCInfFormOfULift_inChart.{u}]
  have hfn : (realCInfFormOfULift.{u} α hα).inChart (uliftRealChart.{u} (Fin n → ℂ))
      (Set.mem_singleton _) = α := funext (realCInfFormOfULift_inChart.{u} α hα)
  rw [hfn]

/-- Inclusion of an open `W : Opens (ULift.{u} E)` into `ULift.{u} E` as a `RealSmoothMap`. -/
def uliftOpenInclMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Opens (ULift.{u} E)) : RealSmoothMap E E W (ULift.{u} E) :=
  RealSmoothMap.ofLocalChart (Subtype.val : W → ULift.{u} E) continuous_subtypeVal fun x ↦ by
    let e₁ := chartAt E x
    let e₂ := uliftRealChart.{u} E
    refine ⟨e₁, chart_mem_atlas E x, e₂, Set.mem_singleton _, mem_chart_source E x, trivial, ?_⟩
    have hev : (e₂ ∘ Subtype.val ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] id := by
      filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source E x))] with z hz
      exact e₁.right_inv hz
    exact contDiffAt_id.congr_of_eventuallyEq hev

/-- Helper: lift a compact set `K ⊆ ULift.up ⁻¹' W` to a compact subset of `W`. -/
lemma isCompact_uliftOpen_preimage {E : Type} [TopologicalSpace E]
    (W : Opens (ULift.{u} E)) {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} E))) :
    IsCompact ((fun x : W ↦ x.val.down) ⁻¹' K) := by
  have himg : (Subtype.val : W → ULift.{u} E) '' ((fun x : W ↦ x.val.down) ⁻¹' K) =
      ULift.up '' K := by
    ext ⟨w⟩; constructor
    · rintro ⟨⟨⟨y⟩, _⟩, hy, hEq⟩; exact ⟨y, hy, congrArg ULift.up (congrArg ULift.down hEq)⟩
    · rintro ⟨y, hy, hEq⟩
      have hw : w = y := (congrArg ULift.down hEq).symm
      subst hw
      exact ⟨⟨ULift.up w, hKW hy⟩, hy, rfl⟩
  exact (W.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff).mpr
    (himg.symm ▸ hK.image continuous_uliftUp)

/-- Pullback of a globally `C^∞` Euclidean form vanishing outside compact `K ⊆ W` to a
`CompactCInfForm` on `W : Opens (ULift.{u} (Fin n → ℂ))`. -/
def compactCInfFormOfULiftOpen {n k : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (hα_supp : ∀ w, w ∉ K → α w = 0) :
    letI := isManifold_real_infty n W
    CompactCInfForm (Fin n → ℂ) W k :=
  letI := isManifold_real_infty n W
  ⟨realCInfPullbackForm (uliftOpenInclMap.{u} W) k (realCInfFormOfULift.{u} α hα),
    ⟨(fun x : W ↦ x.val.down) ⁻¹' K, isCompact_uliftOpen_preimage W hK hKW,
      fun x hx e he hxe ↦ by
        rw [realCInfPullbackForm_inChart_of_mem (uliftOpenInclMap.{u} W) _ he
          (Set.mem_singleton _) (e.map_source hxe) (Set.mem_univ _), e.left_inv hxe,
          realCInfFormOfULift_inChart]
        have hnotK : x.val.down ∉ K := hx
        rw [show (uliftRealChart.{u} (Fin n → ℂ)) ((uliftOpenInclMap.{u} W).toFun x) = x.val.down
          from rfl, hα_supp _ hnotK]
        ext _; rfl⟩⟩

lemma compactCInfFormOfULiftOpen_inChart {n k : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (hα_supp : ∀ w, w ∉ K → α w = 0)
    (x₀ : W) {w : Fin n → ℂ} (hw : w ∈ (chartAt (Fin n → ℂ) x₀).target) :
    letI := isManifold_real_infty n W
    (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp).val.inChart
      (chartAt (Fin n → ℂ) x₀) (chart_mem_atlas _ x₀) w = α w := by
  let _ := isManifold_real_infty n W
  let e := chartAt (Fin n → ℂ) x₀
  have he : e ∈ atlas (Fin n → ℂ) W := chart_mem_atlas _ x₀
  rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem (uliftOpenInclMap.{u} W) _
    he (Set.mem_singleton _) hw (Set.mem_univ _)]
  have hev : (uliftRealChart.{u} (Fin n → ℂ) ∘ (uliftOpenInclMap.{u} W).toFun ∘ e.symm) =ᶠ[𝓝 w]
      id := by
    filter_upwards [e.open_target.mem_nhds hw] with z hz
    exact e.right_inv hz
  have hfd : fderiv ℝ (uliftRealChart.{u} (Fin n → ℂ) ∘ (uliftOpenInclMap.{u} W).toFun ∘ e.symm) w =
      ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
    rw [hev.fderiv_eq]; exact fderiv_id
  have hpt : (uliftRealChart.{u} (Fin n → ℂ)) ((uliftOpenInclMap.{u} W).toFun (e.symm w)) = w :=
    e.right_inv hw
  rw [hfd, hpt, realCInfFormOfULift_inChart]
  ext _; rfl

/-- `compactCInfFormOfULiftOpen W α` vanishes in EVERY chart `e ∈ atlas` at points outside `K`. -/
lemma compactCInfFormOfULiftOpen_eq_zero_of_notMem {n k : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (hα_supp : ∀ w, w ∉ K → α w = 0)
    {x : W} (hx : x.val.down ∉ K)
    (e : OpenPartialHomeomorph W (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) W)
    (hxe : x ∈ e.source) :
    letI := isManifold_real_infty n W
    (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp).val.inChart e he (e x) = 0 := by
  let _ := isManifold_real_infty n W
  rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem (uliftOpenInclMap.{u} W) _
    he (Set.mem_singleton _) (e.map_source hxe) (Set.mem_univ _), e.left_inv hxe,
    realCInfFormOfULift_inChart]
  rw [show (uliftRealChart.{u} (Fin n → ℂ)) ((uliftOpenInclMap.{u} W).toFun x) = x.val.down
    from rfl, hα_supp _ hx]
  ext _; rfl

lemma compactCInfExtDeriv_ofULiftOpen {n k : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (hα_supp : ∀ w, w ∉ K → α w = 0) :
    letI := isManifold_real_infty n W
    compactCInfExtDeriv (Fin n → ℂ) W k
        (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp) =
      compactCInfFormOfULiftOpen.{u} W (extDeriv α) (contDiff_extDeriv_univ hα) hK hKW
        (fun w hw ↦ by
          have hev : α =ᶠ[𝓝 w] 0 := by
            filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with z hz
            exact hα_supp z hz
          rw [hev.extDeriv_eq]; ext v
          simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]) := by
  let _ := isManifold_real_infty n W
  apply Subtype.ext
  change realCInfExtDeriv (Fin n → ℂ) W k (realCInfPullbackForm (uliftOpenInclMap.{u} W) k
    (realCInfFormOfULift.{u} α hα)) = _
  rw [realCInfExtDeriv_pullbackForm, realCInfExtDeriv_realCInfFormOfULift]
  rfl

/-- Extract the underlying globally `C^∞` Euclidean form from any `CompactCInfForm` on an open
`W : Opens (ULift.{u} (Fin n → ℂ))`. -/
lemma exists_euclideanForm_of_compactCInfForm {n k : ℕ}
    (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : letI := isManifold_real_infty n W; CompactCInfForm (Fin n → ℂ) W k) :
    letI := isManifold_real_infty n W
    ∃ (f : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) (hf : ContDiff ℝ ∞ f)
      (K : Set (Fin n → ℂ)) (hK : IsCompact K)
      (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
      (hf_supp : ∀ w, w ∉ K → f w = 0),
      α = compactCInfFormOfULiftOpen.{u} W f hf hK hKW hf_supp := by
  let _ := isManifold_real_infty n W
  let αExt := compactCInfExtendByZeroForm (Fin n → ℂ) W k α
  let e₀ := uliftRealChart.{u} (Fin n → ℂ)
  have he₀ : e₀ ∈ atlas (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) := Set.mem_singleton _
  let f : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := αExt.val.inChart e₀ he₀
  have hf : ContDiff ℝ ∞ f := by
    have hcd := αExt.val.contDiffOn e₀ he₀
    have htgt : e₀.target = Set.univ := rfl
    rwa [htgt, contDiffOn_univ] at hcd
  obtain ⟨K_W, hK_W, hαK⟩ := α.prop
  let K : Set (Fin n → ℂ) := (fun x : W ↦ x.val.down) '' K_W
  have hK : IsCompact K := hK_W.image (continuous_uliftDown.comp continuous_subtypeVal)
  have hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))) := by
    rintro _ ⟨x, _, rfl⟩; exact x.prop
  have hf_supp : ∀ w, w ∉ K → f w = 0 := fun w hw ↦ by
    have hnot : e₀.symm w ∉ (Subtype.val : W → ULift.{u} (Fin n → ℂ)) '' K_W := by
      rintro ⟨x, hx, hEq⟩
      exact hw ⟨x, hx, congrArg ULift.down hEq⟩
    exact compactCInfExtendByZeroForm_vanish_of_notMem_image W α hαK he₀ (Set.mem_univ w) hnot
  refine ⟨f, hf, K, hK, hKW, hf_supp, ?_⟩
  apply Subtype.ext
  have heq_ext : αExt.val = realCInfFormOfULift.{u} f hf := by
    apply RealCInfForm.ext; intro e he w
    have h1 : e = e₀ := Set.mem_singleton_iff.mp he
    subst h1; exact (realCInfFormOfULift_inChart.{u} f hf w).symm
  have hpb := realCInfPullbackForm_compactCInfExtendByZeroForm (E := Fin n → ℂ) W α
  change α.val = realCInfPullbackForm (uliftOpenInclMap.{u} W) k (realCInfFormOfULift.{u} f hf)
  rw [← heq_ext, ← hpb]
  -- Both `uliftOpenInclMap W` and `opensInclMap W` have `toFun = Subtype.val`:
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [realCInfPullbackForm_inChart_of_mem _ _ he he₀ hw (Set.mem_univ _),
      realCInfPullbackForm_inChart_of_mem _ _ he he₀ hw (Set.mem_univ _)]
    rfl
  · rw [(realCInfPullbackForm _ k _).zero_outside e he w hw,
      (realCInfPullbackForm _ k _).zero_outside e he w hw]

/-- Integral of `compactCInfFormOfULiftOpen W α` equals `∫ w, α w (stdRealBasis n)`. -/
lemma compactManifoldIntegral_ofULiftOpen {n : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (hα_supp : ∀ w, w ∉ K → α w = 0) :
    letI := isManifold_real_infty n W
    compactManifoldIntegral n W (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp) =
      ∫ w : Fin n → ℂ, α w (stdRealBasis n) := by
  let _ := isManifold_real_infty n W
  by_cases hne : Nonempty W
  · obtain ⟨x₀⟩ := hne
    let e := chartAt (Fin n → ℂ) x₀
    have he : e ∈ atlas (Fin n → ℂ) W := chart_mem_atlas _ x₀
    have hK_W_sub : ((fun x : W ↦ x.val.down) ⁻¹' K) ⊆ e.source := fun x _ ↦ by
      change x ∈ ((uliftRealChart.{u} (Fin n → ℂ)).subtypeRestr ⟨x₀⟩).source
      rw [(uliftRealChart.{u} (Fin n → ℂ)).subtypeRestr_source ⟨x₀⟩]; trivial
    rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset he _
      (isCompact_uliftOpen_preimage W hK hKW) hK_W_sub (fun e' he' w hw hnot ↦ by
        have hnotK : (e'.symm w).val.down ∉ K := hnot
        rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem
          (uliftOpenInclMap.{u} W) _ he' (Set.mem_singleton _) hw (Set.mem_univ _),
          realCInfFormOfULift_inChart.{u}]
        rw [show (uliftRealChart.{u} (Fin n → ℂ)) ((uliftOpenInclMap.{u} W).toFun (e'.symm w)) =
          (e'.symm w).val.down from rfl, hα_supp _ hnotK]
        ext _; rfl)]
    dsimp only [chartIntegral]
    have hcongr : ∀ w ∈ e.target,
        ((cinfFormEquivReal n W (2 * n)).symm
          (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp).val).inChart e he w
            (stdRealBasis n) = α w (stdRealBasis n) := fun w hw ↦ by
      change (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp).val.inChart e he w
        (stdRealBasis n) = _
      rw [compactCInfFormOfULiftOpen_inChart W α hα hK hKW hα_supp x₀ hw]
    rw [MeasureTheory.setIntegral_congr_fun e.open_target.measurableSet hcongr]
    have hzero_out : ∀ w ∉ e.target, α w (stdRealBasis n) = 0 := fun w hw ↦ by
      have hnotK : w ∉ K := fun hmem ↦ by
        have hxW : ULift.up w ∈ W := hKW hmem
        have hsrc : (⟨ULift.up w, hxW⟩ : W) ∈ e.source := by
          change _ ∈ ((uliftRealChart.{u} (Fin n → ℂ)).subtypeRestr ⟨x₀⟩).source
          rw [(uliftRealChart.{u} (Fin n → ℂ)).subtypeRestr_source ⟨x₀⟩]; trivial
        have htgt := e.map_source hsrc
        have heq : e ⟨ULift.up w, hxW⟩ = w := rfl
        exact hw (heq ▸ htgt)
      rw [hα_supp w hnotK]; rfl
    symm
    rw [← MeasureTheory.setIntegral_univ]
    exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      MeasurableSet.univ.nullMeasurableSet (Set.subset_univ _)
      (Filter.Eventually.of_forall fun w hw ↦ hzero_out w hw.2)
  · have : IsEmpty W := not_nonempty_iff.mp hne
    have hK_emp : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
      IsEmpty.elim ‹IsEmpty W› ⟨ULift.up w, hKW hw⟩
    have hα0 : ∀ w, α w = 0 := fun w ↦ hα_supp w (by rw [hK_emp]; exact Set.notMem_empty w)
    have hRHS : ∫ w : Fin n → ℂ, α w (stdRealBasis n) = 0 := by
      simp [hα0]
    rw [hRHS]
    have h0 : compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp = 0 := by
      apply Subtype.ext; apply RealCInfForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · exact IsEmpty.elim ‹IsEmpty W› (e.symm w)
      · exact (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp).val.zero_outside e he w hw
    rw [h0, map_zero]

/-- **Box-Support Exactness on Any Open `W ⊆ ULift (Fin n → ℂ)`** (via our already-proved
`fiberBox_zeroForm_eq_zero`, `fiberBox_exact_of_lt`, `fiberBox_exact_of_integral_zero`!). -/
private lemma uliftOpen_compactDeRham_exact_of_box {n k : ℕ} (hn : 1 ≤ n)
    (W : Opens (ULift.{u} (Fin n → ℂ))) {x₀ : Fin n → ℂ} {a : ℝ} (ha : 0 < a)
    (hbox_sub : (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
      (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a) ⊆
      ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    (hα_supp : ∀ w, w ∉ (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
      (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a) → α w = 0)
    (hα_cl : ∀ w, extDeriv α w = 0)
    (hcond : k < 2 * n ∨ ∃ hk : k = 2 * n,
      ∫ w : Fin n → ℂ, α w (stdRealBasis n ∘ finCongr hk) = 0) :
    letI := isManifold_real_infty n W
    let K := (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
      (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a)
    have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (continuous_const.add (realCoordEquiv n).continuous)
    compactCInfDeRhamClass (compactCInfFormOfULiftOpen.{u} W α hα hK hbox_sub hα_supp)
      (by rw [compactCInfExtDeriv_ofULiftOpen]; apply Subtype.ext; apply RealCInfForm.ext
          intro e he w
          by_cases hw : w ∈ e.target
          · rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem
              (uliftOpenInclMap.{u} W) _ he (Set.mem_singleton _) hw (Set.mem_univ _),
              realCInfFormOfULift_inChart, hα_cl]
            ext _; rfl
          · exact (compactCInfFormOfULiftOpen.{u} _ _ _ _ _ _).val.zero_outside e he w hw) = 0 := by
  let _ := isManifold_real_infty n W
  let Bbox : Set (Fin (2 * n) → ℝ) := Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a
  let K : Set (Fin n → ℂ) := (fun y ↦ x₀ + realCoordEquiv n y) '' Bbox
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (continuous_const.add (realCoordEquiv n).continuous)
  let Lφ : ((Fin (2 * n) → ℝ) × (Fin 0 → ℝ)) ≃L[ℝ] (Fin n → ℂ) :=
    { toFun := fun p ↦ realCoordEquiv n p.1
      invFun := fun w ↦ ((realCoordEquiv n).symm w, 0)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      left_inv := fun ⟨y, z⟩ ↦ Prod.ext ((realCoordEquiv n).symm_apply_apply y)
        (Subsingleton.elim _ _)
      right_inv := fun w ↦ (realCoordEquiv n).apply_symm_apply w
      continuous_toFun := (realCoordEquiv n).continuous.comp continuous_fst
      continuous_invFun := (realCoordEquiv n).symm.continuous.prodMk continuous_const }
  let α' : (Fin (2 * n) → ℝ) × (Fin 0 → ℝ) →
      (((Fin (2 * n) → ℝ) × (Fin 0 → ℝ)) [⋀^Fin k]→L[ℝ] ℂ) :=
    fun p ↦ (α (x₀ + Lφ p)).compContinuousLinearMap Lφ.toContinuousLinearMap
  have hα'_cd : ContDiffOn ℝ ∞ α' (Set.univ ×ˢ (Set.univ : Set (Fin 0 → ℝ))) := by
    have h1 : ContDiff ℝ ∞ ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        Lφ.toContinuousLinearMap) ∘ α ∘ (fun p ↦ x₀ + Lφ p)) :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM Lφ.toContinuousLinearMap).contDiff.comp
        (hα.comp (contDiff_const.add Lφ.contDiff))
    exact h1.contDiffOn
  have hα'_supp : ∀ (y : Fin (2 * n) → ℝ) (x : Fin 0 → ℝ), x ∈ (Set.univ : Set (Fin 0 → ℝ)) →
      (∃ i, a ≤ abs (y i)) → α' (y, x) = 0 := fun y x _ ⟨i, hi⟩ ↦ by
    have hzero : α (x₀ + Lφ (y, x)) = 0 := by
      have hcont : Continuous α := hα.continuous
      have hlim : Filter.Tendsto (fun r : ℕ ↦ α (x₀ + realCoordEquiv n
          ((1 + 1 / ((r + 1 : ℕ) : ℝ)) • y))) Filter.atTop (𝓝 (α (x₀ + realCoordEquiv n y))) := by
        have ht : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) + 1 / ((r + 1 : ℕ) : ℝ))
            Filter.atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact hcont.continuousAt.tendsto.comp (tendsto_const_nhds.add
          ((realCoordEquiv n).continuous.continuousAt.tendsto.comp
            ((ht.smul_const y).trans (by simp))))
      have hev : ∀ r : ℕ, α (x₀ + realCoordEquiv n ((1 + 1 / ((r + 1 : ℕ) : ℝ)) • y)) = 0 := by
        intro r
        apply hα_supp
        rintro ⟨z, hz, hEq⟩
        have hz_eq : z = (1 + 1 / ((r + 1 : ℕ) : ℝ)) • y :=
          (realCoordEquiv n).injective (add_left_cancel hEq)
        have hzi : abs (z i) ≤ a := abs_le.mpr (hz i trivial)
        have hpos : (1 : ℝ) < 1 + 1 / ((r + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hgt : a < abs (z i) := by
          rw [hz_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith)]
          nlinarith
        linarith
      simp_rw [hev] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    dsimp only [α']; rw [hzero]; ext _; rfl
  have hα'_cl : ∀ p ∈ Set.univ ×ˢ (Set.univ : Set (Fin 0 → ℝ)), extDeriv α' p = 0 := fun p _ ↦ by
    have hdiff : DifferentiableAt ℝ (fun w ↦ α (x₀ + w)) (Lφ.toContinuousLinearMap p) :=
      (hα.differentiable (by simp) _).comp _ (differentiableAt_const x₀ |>.add differentiableAt_id)
    have h1 := extDeriv_pullback_clm Lφ.toContinuousLinearMap hdiff (x := p)
    have h2 : extDeriv (fun w ↦ α (x₀ + w)) (Lφ.toContinuousLinearMap p) =
        extDeriv α (x₀ + Lφ.toContinuousLinearMap p) := by
      ext v; rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_comp_add_left]
    change extDeriv (fun q ↦ ((fun w ↦ α (x₀ + w))
      (Lφ.toContinuousLinearMap q)).compContinuousLinearMap Lφ.toContinuousLinearMap) p = 0
    rw [h1, h2, hα_cl]; ext _; rfl
  cases k with
  | zero =>
    have hα'0 := fiberBox_zeroForm_eq_zero (2 * n) isOpen_univ ha (by omega)
      hα'_cd hα'_supp hα'_cl
    have hα0 : ∀ w, α w = 0 := fun w ↦ by
      let p : (Fin (2 * n) → ℝ) × (Fin 0 → ℝ) := Lφ.symm (w - x₀)
      have h0 := hα'0 p ⟨trivial, trivial⟩
      have hpt : x₀ + Lφ p = w := by simp [p]
      have hcomp : α w = (α' p).compContinuousLinearMap Lφ.symm.toContinuousLinearMap := by
        dsimp only [α']; rw [hpt]; ext v
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; funext j; exact Fin.elim0 j
      rw [hcomp, h0]; ext _; rfl
    have hform0 : compactCInfFormOfULiftOpen.{u} W α hα hK hbox_sub hα_supp = 0 := by
      apply Subtype.ext; apply RealCInfForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem
          (uliftOpenInclMap.{u} W) _ he (Set.mem_singleton _) hw (Set.mem_univ _),
          realCInfFormOfULift_inChart, hα0]
        ext _; rfl
      · exact (compactCInfFormOfULiftOpen.{u} W α hα hK hbox_sub hα_supp).val.zero_outside e he w hw
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    convert Submodule.zero_mem _
    exact Subtype.ext hform0
  | succ k' =>
    have hex_prim : ∃ β' : (Fin (2 * n) → ℝ) × (Fin 0 → ℝ) →
        (((Fin (2 * n) → ℝ) × (Fin 0 → ℝ)) [⋀^Fin k']→L[ℝ] ℂ),
        ContDiffOn ℝ ∞ β' (Set.univ ×ˢ (Set.univ : Set (Fin 0 → ℝ))) ∧
        (∀ y x, x ∈ (Set.univ : Set (Fin 0 → ℝ)) → (∃ i, a ≤ abs (y i)) → β' (y, x) = 0) ∧
        (∀ p ∈ Set.univ ×ˢ (Set.univ : Set (Fin 0 → ℝ)), extDeriv β' p = α' p) := by
      rcases hcond with hlt | ⟨heq, hint0⟩
      · exact fiberBox_exact_of_lt (2 * n) isOpen_univ ha hlt hα'_cd hα'_supp hα'_cl
      · cases n with
        | zero => omega
        | succ n' =>
          have hk'_eq : k' = 2 * n' + 1 := by omega
          subst hk'_eq
          have hvol_eq : ∀ x : Fin 0 → ℝ, x ∈ (Set.univ : Set (Fin 0 → ℝ)) →
              ∫ y in Bbox, α' (y, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : Fin 0 → ℝ))) = 0 := by
            intro x _
            have hpt : ∀ y : Fin (2 * (n' + 1)) → ℝ,
                α' (y, x) (fun i ↦ (Pi.single i (1 : ℝ), (0 : Fin 0 → ℝ))) =
                  α (x₀ + realCoordEquiv (n' + 1) y) (stdRealBasis (n' + 1) ∘ finCongr heq) :=
              fun y ↦ by
                dsimp only [α']
                rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
                have h1 : Lφ (y, x) = realCoordEquiv (n' + 1) y := rfl
                rw [h1]; congr 1; funext i
                exact (stdRealBasis_eq_realCoordEquiv_single (n' + 1) i).symm
            simp_rw [hpt]
            have hmp := (MeasureTheory.measurePreserving_add_left
              (volume : Measure (Fin (n' + 1) → ℂ)) x₀).comp
              (measurePreserving_realCoordEquiv (n' + 1))
            have hpre : (fun y : Fin (2 * (n' + 1)) → ℝ ↦ x₀ + realCoordEquiv (n' + 1) y) ⁻¹' K =
                Bbox := by
              ext y; simp only [Set.mem_preimage, K, Set.mem_image]
              exact ⟨fun ⟨z, hz, hEq⟩ ↦
                ((realCoordEquiv (n' + 1)).injective (add_left_cancel hEq)) ▸ hz,
                fun hy ↦ ⟨y, hy, rfl⟩⟩
            have hemb : MeasurableEmbedding
                (fun y : Fin (2 * (n' + 1)) → ℝ ↦ x₀ + realCoordEquiv (n' + 1) y) :=
              (Homeomorph.addLeft x₀).measurableEmbedding.comp
                (realCoordEquiv (n' + 1)).toHomeomorph.measurableEmbedding
            have hpull := hmp.setIntegral_preimage_emb hemb
              (fun w ↦ α w (stdRealBasis (n' + 1) ∘ finCongr heq)) K
            change ∫ y in (fun y : Fin (2 * (n' + 1)) → ℝ ↦
                x₀ + realCoordEquiv (n' + 1) y) ⁻¹' K,
              α (x₀ + realCoordEquiv (n' + 1) y) (stdRealBasis (n' + 1) ∘ finCongr heq) = _ at hpull
            rw [hpre] at hpull
            rw [hpull]
            have hK_eq : ∫ w in K, α w (stdRealBasis (n' + 1) ∘ finCongr heq) =
                ∫ w : Fin (n' + 1) → ℂ, α w (stdRealBasis (n' + 1) ∘ finCongr heq) := by
              symm
              rw [← MeasureTheory.setIntegral_univ]
              exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
                MeasurableSet.univ.nullMeasurableSet (Set.subset_univ _)
                (Filter.Eventually.of_forall fun w hw ↦ by
                  change α w (stdRealBasis (n' + 1) ∘ finCongr heq) = 0
                  rw [hα_supp w hw.2]; rfl)
            rw [hK_eq, hint0]
          obtain ⟨_, _, hsol⟩ := fiberBox_exact_of_integral_zero (2 * n' + 1)
          obtain ⟨β', hβ'_cd, hβ'_supp, hβ'_d, _⟩ :=
            hsol (E := Fin 0 → ℝ) isOpen_univ ha hα'_cd hα'_supp hα'_cl hvol_eq
          exact ⟨β', hβ'_cd, hβ'_supp, hβ'_d⟩
    obtain ⟨β', hβ'_cd, hβ'_supp, hβ'_d⟩ := hex_prim
    let β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k']→L[ℝ] ℂ) :=
      fun w ↦ (β' (Lφ.symm (w - x₀))).compContinuousLinearMap Lφ.symm.toContinuousLinearMap
    have hβ_cd : ContDiff ℝ ∞ β := by
      have hcd_all : ContDiff ℝ ∞ β' := by
        rw [← contDiffOn_univ]; convert hβ'_cd; ext p; simp
      exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
        Lφ.symm.toContinuousLinearMap).contDiff.comp
        (hcd_all.comp (Lφ.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
    have hβ_supp : ∀ w, w ∉ K → β w = 0 := fun w hw ↦ by
      have hex : ∃ i, a ≤ abs ((Lφ.symm (w - x₀)).1 i) := by
        by_contra hnot; push Not at hnot
        apply hw
        refine ⟨(Lφ.symm (w - x₀)).1, fun i _ ↦ abs_le.mp (hnot i).le, ?_⟩
        change x₀ + Lφ (Lφ.symm (w - x₀)) = w; simp
      dsimp only [β]; rw [hβ'_supp _ _ trivial hex]; ext _; rfl
    have hβ_d : ∀ w, extDeriv β w = α w := fun w ↦ by
      have hcd_all : ContDiff ℝ ∞ β' := by
        rw [← contDiffOn_univ]; convert hβ'_cd; ext p; simp
      have hdiff : DifferentiableAt ℝ β' (Lφ.symm.toContinuousLinearMap (w - x₀)) :=
        hcd_all.differentiable (by simp) _
      have hshift : extDeriv (fun u ↦ (β' (Lφ.symm.toContinuousLinearMap u)).compContinuousLinearMap
          Lφ.symm.toContinuousLinearMap) (w - x₀) = extDeriv β w := by
        ext v; rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsub_fd : fderiv ℝ β w =
            fderiv ℝ (fun u ↦ (β' (Lφ.symm.toContinuousLinearMap u)).compContinuousLinearMap
              Lφ.symm.toContinuousLinearMap) (w - x₀) := by
          let g := fun u ↦ (β' (Lφ.symm.toContinuousLinearMap u)).compContinuousLinearMap
            Lφ.symm.toContinuousLinearMap
          have hg_eq : g = fun u ↦ β (x₀ + u) := funext fun u ↦ by
            dsimp only [g, β]; simp [add_sub_cancel_left]
          have hg_d : DifferentiableAt ℝ g (w - x₀) := by
            rw [hg_eq]
            exact (hβ_cd.differentiable (by simp) (x₀ + (w - x₀))).comp (w - x₀)
              ((differentiableAt_const x₀).fun_add differentiableAt_id)
          have h1 : HasFDerivAt (g ∘ fun x ↦ x - x₀) ((fderiv ℝ g (w - x₀)).comp
              (ContinuousLinearMap.id ℝ (Fin n → ℂ) - 0)) w :=
            hg_d.hasFDerivAt.comp w ((hasFDerivAt_id w).fun_sub (hasFDerivAt_const x₀ w))
          rw [sub_zero, ContinuousLinearMap.comp_id] at h1
          exact h1.fderiv
        rw [hsub_fd]
      rw [← hshift, extDeriv_pullback_clm Lφ.symm.toContinuousLinearMap hdiff,
        hβ'_d _ ⟨trivial, trivial⟩]
      dsimp only [α']
      have hpt : x₀ + Lφ (Lφ.symm.toContinuousLinearMap (w - x₀)) = w := by simp
      rw [hpt]; ext v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext j; exact Lφ.apply_symm_apply (v j)
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨compactCInfFormOfULiftOpen.{u} W β hβ_cd hK hbox_sub hβ_supp, ?_⟩
    change compactCInfExtDeriv (Fin n → ℂ) W k'
        (compactCInfFormOfULiftOpen.{u} W β hβ_cd hK hbox_sub hβ_supp) =
      compactCInfFormOfULiftOpen.{u} W α hα hK hbox_sub hα_supp
    rw [compactCInfExtDeriv_ofULiftOpen]
    apply Subtype.ext; apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [compactCInfFormOfULiftOpen, compactCInfFormOfULiftOpen,
        realCInfPullbackForm_inChart_of_mem (uliftOpenInclMap.{u} W) _ he
          (Set.mem_singleton _) hw (Set.mem_univ _),
        realCInfPullbackForm_inChart_of_mem (uliftOpenInclMap.{u} W) _ he
          (Set.mem_singleton _) hw (Set.mem_univ _),
        realCInfFormOfULift_inChart, realCInfFormOfULift_inChart, hβ_d]
    · rw [(compactCInfFormOfULiftOpen.{u} _ _ _ _ _ _).val.zero_outside e he w hw,
        (compactCInfFormOfULiftOpen.{u} _ _ _ _ _ _).val.zero_outside e he w hw]

/-- **Compactly Supported Radial Dilation Homotopy on Any Convex Open `W ⊆ ULift (Fin n → ℂ)`**:
for any closed `α` supported in compact `K ⊆ W`, `x₀ ∈ W`, and `λ ∈ (0, 1]`, the radially contracted
form `α_λ(w) := α(x₀ + λ⁻¹ (w - x₀)) ∘ (λ⁻¹ • id)` is supported in `x₀ + λ • (K - x₀) ⊆ W` and
defines the **EXACT SAME** class in `CompactCInfDeRhamCohomology (Fin n → ℂ) W k`! -/
private lemma convexOpen_radialDilation_compactDeRham_eq {n k : ℕ}
    (W : Opens (ULift.{u} (Fin n → ℂ)))
    (hW_conv : Convex ℝ (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ)))))
    {x₀ : Fin n → ℂ} (hx₀ : ULift.up x₀ ∈ W)
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiff ℝ ∞ α)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
    (hα_supp : ∀ w, w ∉ K → α w = 0)
    (hα_cl : ∀ w, extDeriv α w = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    letI := isManifold_real_infty n W
    let K_r : Set (Fin n → ℂ) := (fun y ↦ x₀ + r • (y - x₀)) '' K
    let α_r : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := fun w ↦
      (α (x₀ + r⁻¹ • (w - x₀))).compContinuousLinearMap
        (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))
    have hK_r : IsCompact K_r :=
      hK.image (continuous_const.add ((continuous_id.sub continuous_const).const_smul r))
    have hKrW : K_r ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))) := by
      rintro _ ⟨y, hy, rfl⟩
      have hconv := hW_conv hx₀ (hKW hy) (by linarith : 0 ≤ 1 - r) hr0.le (by ring)
      have heq : (1 - r) • x₀ + r • y = x₀ + r • (y - x₀) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rwa [heq] at hconv
    have hαr_cd : ContDiff ℝ ∞ α_r := by
      change ContDiff ℝ ∞ ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))) ∘ α ∘
          (fun w ↦ x₀ + r⁻¹ • (w - x₀)))
      exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))).contDiff.comp
        (hα.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
    have hαr_supp : ∀ w, w ∉ K_r → α_r w = 0 := fun w hw ↦ by
      have hnot : x₀ + r⁻¹ • (w - x₀) ∉ K := fun hmem ↦ by
        apply hw; refine ⟨x₀ + r⁻¹ • (w - x₀), hmem, ?_⟩
        dsimp only
        rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
      dsimp only [α_r]; rw [hα_supp _ hnot]; ext _; rfl
    have hcl_mk : ∀ (g : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) (hg : ContDiff ℝ ∞ g)
        {L : Set (Fin n → ℂ)} (hL : IsCompact L)
        (hLW : L ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))
        (hg_s : ∀ w, w ∉ L → g w = 0),
        (∀ w, extDeriv g w = 0) →
        compactCInfExtDeriv (Fin n → ℂ) W k (compactCInfFormOfULiftOpen.{u} W g hg hL hLW hg_s) =
          0 := fun g hg _ hL hLW hg_s hg_cl ↦ by
      rw [compactCInfExtDeriv_ofULiftOpen]; apply Subtype.ext; apply RealCInfForm.ext
      intro e he w
      by_cases hw : w ∈ e.target
      · rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem
          (uliftOpenInclMap.{u} W) _ he (Set.mem_singleton _) hw (Set.mem_univ _),
          realCInfFormOfULift_inChart.{u}, hg_cl]
        ext _; rfl
      · exact (compactCInfFormOfULiftOpen.{u} _ _ _ _ _ _).val.zero_outside e he w hw
    have hαr_cl : ∀ w, extDeriv α_r w = 0 := fun w ↦ by
      let Lr : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ)
      have hdiff : DifferentiableAt ℝ (fun u ↦ α (x₀ + u)) (Lr (w - x₀)) :=
        (hα.differentiable (by simp) _).comp _
          ((differentiableAt_const x₀).add differentiableAt_id)
      have hshift : extDeriv (fun u ↦ ((fun y ↦ α (x₀ + y)) (Lr u)).compContinuousLinearMap Lr)
          (w - x₀) = extDeriv α_r w := by
        ext v; rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfd : fderiv ℝ α_r w = fderiv ℝ
            (fun u ↦ ((fun y ↦ α (x₀ + y)) (Lr u)).compContinuousLinearMap Lr) (w - x₀) := by
          let g := fun u ↦ ((fun y ↦ α (x₀ + y)) (Lr u)).compContinuousLinearMap Lr
          have hg_eq : g = fun u ↦ α_r (x₀ + u) := funext fun u ↦ by
            dsimp only [g, α_r, Lr]; simp [add_sub_cancel_left]
          have hg_d : DifferentiableAt ℝ g (w - x₀) := by
            rw [hg_eq]
            exact (hαr_cd.differentiable (by simp) (x₀ + (w - x₀))).comp (w - x₀)
              ((differentiableAt_const x₀).fun_add differentiableAt_id)
          have h1 : HasFDerivAt (g ∘ fun x ↦ x - x₀) ((fderiv ℝ g (w - x₀)).comp
              (ContinuousLinearMap.id ℝ (Fin n → ℂ) - 0)) w :=
            hg_d.hasFDerivAt.comp w ((hasFDerivAt_id w).fun_sub (hasFDerivAt_const x₀ w))
          rw [sub_zero, ContinuousLinearMap.comp_id] at h1
          exact h1.fderiv
        rw [hfd]
      rw [← hshift, extDeriv_pullback_clm Lr hdiff]
      have h2 : extDeriv (fun y ↦ α (x₀ + y)) (Lr (w - x₀)) = extDeriv α (x₀ + Lr (w - x₀)) := by
        ext v; rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_comp_add_left]
      rw [h2, hα_cl]; ext _; rfl
    compactCInfDeRhamClass (compactCInfFormOfULiftOpen.{u} W α hα hK hKW hα_supp)
        (hcl_mk α hα hK hKW hα_supp hα_cl) =
      compactCInfDeRhamClass (compactCInfFormOfULiftOpen.{u} W α_r hαr_cd hK_r hKrW hαr_supp)
        (hcl_mk α_r hαr_cd hK_r hKrW hαr_supp hαr_cl) := by
  let _ := isManifold_real_infty n W
  let := realProdChartedSpace ℝ (Fin n → ℂ) ℝ (ULift.{u} (Fin n → ℂ))
  have := isManifold_real_prod ℝ (Fin n → ℂ) ℝ (ULift.{u} (Fin n → ℂ))
  -- Smooth homotopy `s(t) = r + (1 - r) * smoothTransition t ∈ [r, 1]` on ALL of `ℝ`:
  let s : ℝ → ℝ := fun t ↦ r + (1 - r) * Real.smoothTransition t
  have hs_pos : ∀ t, 0 < s t := fun t ↦ by
    have h0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    dsimp only [s]; nlinarith
  have hs_le1 : ∀ t, s t ≤ 1 := fun t ↦ by
    have h1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    dsimp only [s]; nlinarith
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hsinv_cd : ContDiff ℝ ∞ (fun t ↦ (s t)⁻¹) := hs_cd.inv fun t ↦ (hs_pos t).ne'
  let Hfun : ℝ × (Fin n → ℂ) → Fin n → ℂ := fun p ↦ x₀ + (s p.1)⁻¹ • (p.2 - x₀)
  have hH_cd : ContDiff ℝ ∞ Hfun :=
    contDiff_const.add ((hsinv_cd.comp contDiff_fst).smul (contDiff_snd.sub contDiff_const))
  let Hmap : RealSmoothMap (ℝ × (Fin n → ℂ)) (Fin n → ℂ)
      (ℝ × ULift.{u} (Fin n → ℂ)) (ULift.{u} (Fin n → ℂ)) :=
    RealSmoothMap.ofLocalChart (fun p ↦ ULift.up (Hfun (p.1, p.2.down)))
      (continuous_uliftUp.comp (hH_cd.continuous.comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))))
      fun p ↦ ⟨(OpenPartialHomeomorph.refl ℝ).prod (uliftRealChart.{u} (Fin n → ℂ)),
        prodChart_refl_mem_atlas (Set.mem_singleton _), uliftRealChart.{u} (Fin n → ℂ),
        Set.mem_singleton _, ⟨trivial, trivial⟩, trivial, hH_cd.contDiffAt⟩
  let αG : RealCInfForm (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) k := realCInfFormOfULift.{u} α hα
  have hαG_cl : realCInfExtDeriv (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) k αG = 0 := by
    rw [realCInfExtDeriv_realCInfFormOfULift]
    apply RealCInfForm.ext; intro e he w
    have h1 : e = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he
    subst h1; rw [realCInfFormOfULift_inChart, hα_cl]; rfl
  let βG := realCInfPullbackForm Hmap k αG
  have hβG_cl : realCInfExtDeriv (ℝ × (Fin n → ℂ)) (ℝ × ULift.{u} (Fin n → ℂ)) k βG = 0 := by
    rw [realCInfExtDeriv_pullbackForm, hαG_cl, map_zero]
  -- Compact hull `K_all = {x₀ + t • (y - x₀) | t ∈ [r, 1], y ∈ K} ⊆ W`:
  let K_all : Set (Fin n → ℂ) :=
    (fun p : ℝ × (Fin n → ℂ) ↦ x₀ + p.1 • (p.2 - x₀)) '' (Set.Icc r 1 ×ˢ K)
  have hK_all : IsCompact K_all :=
    (isCompact_Icc.prod hK).image
      (continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const)))
  have hKallW : K_all ⊆ ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))) := by
    rintro _ ⟨⟨t, y⟩, ⟨⟨ht1, ht2⟩, hy⟩, rfl⟩
    have hconv := hW_conv hx₀ (hKW hy) (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ t) (by ring)
    have heq : (1 - t) • x₀ + t • y = x₀ + t • (y - x₀) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rwa [heq] at hconv
  -- Show `i₁^* βG = αG` and `i₀^* βG = realCInfFormOfULift α_r`:
  have hslice1 : realCInfPullbackForm (RealSmoothMap.prodSlice 1) k βG = αG := by
    rw [← realCInfPullbackForm_comp]
    apply RealCInfForm.ext; intro e he w
    have h1 : e = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he
    subst h1
    rw [realCInfPullbackForm_inChart_of_mem _ _ he he (Set.mem_univ w) (Set.mem_univ _)]
    have hEq_fun : ((uliftRealChart.{u} (Fin n → ℂ)) ∘ (Hmap.comp (RealSmoothMap.prodSlice 1)).toFun
        ∘ (uliftRealChart.{u} (Fin n → ℂ)).symm) = id := funext fun y ↦ by
      change x₀ + (s 1)⁻¹ • (y - x₀) = y
      have hs1 : s 1 = 1 := by dsimp only [s]; rw [Real.smoothTransition.one]; ring
      rw [hs1, inv_one, one_smul, add_sub_cancel]
    have hpt : (uliftRealChart.{u} (Fin n → ℂ))
        ((Hmap.comp (RealSmoothMap.prodSlice 1)).toFun ((uliftRealChart.{u} (Fin n → ℂ)).symm w)) =
        w := congrFun hEq_fun w
    rw [hEq_fun, hpt, fderiv_id]
    ext v; rfl
  have hαr_cd' : ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦
      (α (x₀ + r⁻¹ • (w - x₀))).compContinuousLinearMap
        (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))) := by
    change ContDiff ℝ ∞ ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))) ∘ α ∘ (fun w ↦ x₀ + r⁻¹ • (w - x₀)))
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))).contDiff.comp
      (hα.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
  have hslice0 : realCInfPullbackForm (RealSmoothMap.prodSlice 0) k βG =
      realCInfFormOfULift.{u}
        (fun w ↦ (α (x₀ + r⁻¹ • (w - x₀))).compContinuousLinearMap
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))) hαr_cd' := by
    rw [← realCInfPullbackForm_comp]
    apply RealCInfForm.ext; intro e he w
    have h1 : e = uliftRealChart.{u} (Fin n → ℂ) := Set.mem_singleton_iff.mp he
    subst h1
    rw [realCInfPullbackForm_inChart_of_mem _ _ he he (Set.mem_univ w) (Set.mem_univ _)]
    have hs0 : s 0 = r := by dsimp only [s]; rw [Real.smoothTransition.zero]; ring
    have hEq_fun : ((uliftRealChart.{u} (Fin n → ℂ)) ∘ (Hmap.comp (RealSmoothMap.prodSlice 0)).toFun
        ∘ (uliftRealChart.{u} (Fin n → ℂ)).symm) = fun y ↦ x₀ + r⁻¹ • (y - x₀) := funext fun y ↦ by
      change x₀ + (s 0)⁻¹ • (y - x₀) = _; rw [hs0]
    have hpt : (uliftRealChart.{u} (Fin n → ℂ))
        ((Hmap.comp (RealSmoothMap.prodSlice 0)).toFun ((uliftRealChart.{u} (Fin n → ℂ)).symm w)) =
        x₀ + r⁻¹ • (w - x₀) := congrFun hEq_fun w
    have hfd : fderiv ℝ (fun y : Fin n → ℂ ↦ x₀ + r⁻¹ • (y - x₀)) w =
        r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
      have h1 : HasFDerivAt (fun y : Fin n → ℂ ↦ x₀ + r⁻¹ • (y - x₀))
          (0 + r⁻¹ • (ContinuousLinearMap.id ℝ (Fin n → ℂ) - 0)) w :=
        (hasFDerivAt_const x₀ w).add
          (((hasFDerivAt_id w).sub (hasFDerivAt_const x₀ w)).const_smul r⁻¹)
      have h2 : (0 + r⁻¹ • (ContinuousLinearMap.id ℝ (Fin n → ℂ) - 0)) =
          r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ) := by simp
      rw [h2] at h1
      exact h1.fderiv
    rw [hEq_fun, hpt, hfd, realCInfFormOfULift_inChart.{u}, realCInfFormOfULift_inChart.{u}]
  cases k with
  | zero =>
    have hdiff := cartanHomotopyOp_zero βG
    rw [hβG_cl, map_zero, hslice1, hslice0] at hdiff
    have heqG := sub_eq_zero.mp hdiff.symm
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; apply Subtype.ext
    change realCInfPullbackForm (uliftOpenInclMap.{u} W) 0 αG = _
    rw [heqG]; rfl
  | succ k' =>
    have hcartan := cartanHomotopyOp_succ k' βG
    rw [hβG_cl, map_zero, add_zero, hslice1, hslice0] at hcartan
    let γG := cartanHomotopyOp (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) k' βG
    let e₀ := uliftRealChart.{u} (Fin n → ℂ)
    have he₀ : e₀ ∈ atlas (Fin n → ℂ) (ULift.{u} (Fin n → ℂ)) := Set.mem_singleton _
    let γ_euc := γG.inChart e₀ he₀
    have hγ_cd : ContDiff ℝ ∞ γ_euc := by
      have hcd := γG.contDiffOn e₀ he₀
      have htgt : e₀.target = Set.univ := rfl
      rwa [htgt, contDiffOn_univ] at hcd
    have hγ_supp : ∀ w, w ∉ K_all → γ_euc w = 0 := fun w hw ↦ by
      dsimp only [γ_euc, γG]
      rw [cartanHomotopyOp_inChart_of_mem βG he₀ (Set.mem_univ w)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hβ0 : βG.inChart ((OpenPartialHomeomorph.refl ℝ).prod e₀)
          (prodChart_refl_mem_atlas he₀) (t, w) = 0 := by
        rw [realCInfPullbackForm_inChart_of_mem Hmap αG (prodChart_refl_mem_atlas he₀) he₀
          ⟨Set.mem_univ t, Set.mem_univ w⟩ (Set.mem_univ _)]
        have hnotK : Hfun (t, w) ∉ K := fun hmem ↦ by
          apply hw
          refine ⟨(s t, Hfun (t, w)), ⟨⟨?_, hs_le1 t⟩, hmem⟩, ?_⟩
          · dsimp only [s]; have := Real.smoothTransition.nonneg t; nlinarith
          · dsimp only [Hfun]
            rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hs_pos t).ne', one_smul,
              add_sub_cancel]
        rw [realCInfFormOfULift_inChart]
        rw [show (uliftRealChart.{u} (Fin n → ℂ)) (Hmap.toFun (((OpenPartialHomeomorph.refl ℝ).prod
          e₀).symm (t, w))) = Hfun (t, w) from rfl, hα_supp _ hnotK]
        ext _; rfl
      rw [hβ0, map_zero]
    have hγG_eq : γG = realCInfFormOfULift.{u} γ_euc hγ_cd := by
      apply RealCInfForm.ext; intro e he w
      have h1 : e = e₀ := Set.mem_singleton_iff.mp he
      subst h1; exact (realCInfFormOfULift_inChart.{u} γ_euc hγ_cd w).symm
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    refine ⟨compactCInfFormOfULiftOpen.{u} W γ_euc hγ_cd hK_all hKallW hγ_supp, ?_⟩
    apply Subtype.ext
    change realCInfExtDeriv (Fin n → ℂ) W k'
        (realCInfPullbackForm (uliftOpenInclMap.{u} W) k' (realCInfFormOfULift.{u} γ_euc hγ_cd)) =
      realCInfPullbackForm (uliftOpenInclMap.{u} W) (k' + 1) αG -
        realCInfPullbackForm (uliftOpenInclMap.{u} W) (k' + 1) _
    rw [← hγG_eq, realCInfExtDeriv_pullbackForm, hcartan, map_sub]

/-- **Full Compactly Supported de Rham Profile of ANY Nonempty Convex Open
`W : Opens (ULift.{u} (Fin n → ℂ))`**:
`H^k_{c,dR}(W) = 0` for all `k ≠ 2 * n`, and `compactDeRhamTraceTop n W : H^{2n}_{c,dR}(W) ≃ ℂ`! -/
private theorem convexOpen_compactDeRham_props {n : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (hW_conv : Convex ℝ (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ)))))
    {x₀ : Fin n → ℂ} (hx₀ : ULift.up x₀ ∈ W) :
    letI := isManifold_real_infty n W
    (∀ k, k ≠ 2 * n → Subsingleton (CompactCInfDeRhamCohomology (Fin n → ℂ) W k)) ∧
    Function.Bijective (compactDeRhamTraceTop n W) := by
  let _ := isManifold_real_infty n W
  -- Pick `a > 0` so `x₀ + realCoordEquiv n '' [-a, a]^{2n} ⊆ W`:
  have hopenU : IsOpen (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ)))) :=
    W.isOpen.preimage continuous_uliftUp
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopenU x₀ hx₀
  have hbox_a : ∃ a > 0, (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
      (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a) ⊆
      ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))) := by
    let Ceq : ℝ := ‖(realCoordEquiv n).toContinuousLinearMap‖ + 1
    have hCeq : 0 < Ceq := by dsimp only [Ceq]; positivity
    refine ⟨ε / (2 * Ceq), by positivity, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    apply hε_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hy_norm : ‖y‖ ≤ ε / (2 * Ceq) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [Real.norm_eq_abs]; exact abs_le.mpr (hy i trivial)
    calc ‖realCoordEquiv n y‖
        ≤ ‖(realCoordEquiv n).toContinuousLinearMap‖ * ‖y‖ :=
          (realCoordEquiv n).toContinuousLinearMap.le_opNorm y
      _ ≤ Ceq * (ε / (2 * Ceq)) :=
          mul_le_mul (by linarith) hy_norm (norm_nonneg y) hCeq.le
      _ = ε / 2 := by field_simp [hCeq.ne']
      _ < ε := half_lt_self hε_pos
  obtain ⟨a, ha_pos, hbox_sub⟩ := hbox_a
  -- Helper: given any compact `K ⊆ W`, find `r ∈ (0, 1]` contracting `K` into the `a`-box!
  have hshrink : ∀ {K : Set (Fin n → ℂ)}, IsCompact K →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (fun y ↦ x₀ + r • (y - x₀)) '' K ⊆
        (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
          (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a) := fun {K} hK ↦ by
    obtain ⟨R, hR⟩ := (hK.image (continuous_id.sub continuous_const)).isBounded.subset_closedBall 0
    let M : ℝ := max R 0 + 1
    let Cinv : ℝ := ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right R 0]
    have hCinv_pos : 0 < Cinv := by dsimp only [Cinv]; positivity
    let r : ℝ := min 1 (a / (M * Cinv))
    refine ⟨r, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(realCoordEquiv n).symm (r • (y - x₀)), fun i _ ↦ ?_, by simp⟩
    have hyR : ‖y - x₀‖ ≤ M := by
      have h1 : y - x₀ ∈ Metric.closedBall (0 : Fin n → ℂ) R := hR ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (by dsimp only [M]; linarith [le_max_left R 0])
    have hr_le : r ≤ a / (M * Cinv) := min_le_right _ _
    have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
    have hnorm_le : ‖(realCoordEquiv n).symm (r • (y - x₀))‖ ≤ a := by
      calc ‖(realCoordEquiv n).symm (r • (y - x₀))‖
          ≤ Cinv * ‖r • (y - x₀)‖ :=
            ((realCoordEquiv n).symm.toContinuousLinearMap.le_opNorm (r • (y - x₀))).trans
              (mul_le_mul_of_nonneg_right (by dsimp only [Cinv]; linarith) (norm_nonneg _))
        _ = Cinv * (r * ‖y - x₀‖) := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        _ ≤ Cinv * ((a / (M * Cinv)) * M) := by gcongr
        _ = a := by field_simp [hM_pos.ne', hCinv_pos.ne']
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans hnorm_le)
  -- Helper: construct a compactly supported top `2n`-form on `W` with integral `1`!
  have hex_unit : ∃ η : CompactCInfForm (Fin n → ℂ) W (2 * n),
      compactManifoldIntegral n W η = 1 := by
    obtain ⟨e, he_cd, _, he_supp, he_int⟩ := exists_unitBump1D ha_pos
    let f : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) :=
      fun w ↦ ((∏ i : Fin (2 * n), e ((realCoordEquiv n).symm (w - x₀) i) : ℝ) : ℂ) •
        topAltFormC n
    have hprod_cd : ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦
        ∏ i : Fin (2 * n), e ((realCoordEquiv n).symm (w - x₀) i)) := by
      have hind : ∀ s : Finset (Fin (2 * n)), ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦
          ∏ i ∈ s, e ((realCoordEquiv n).symm (w - x₀) i)) := by
        intro s
        induction s using Finset.induction with
        | empty => simp only [Finset.prod_empty]; exact contDiff_const
        | insert b t hb ih =>
          simp_rw [Finset.prod_insert hb]
          exact (he_cd.comp ((contDiff_apply ℝ (fun _ : Fin (2 * n) ↦ ℝ) b).comp
            ((realCoordEquiv n).symm.contDiff.comp (contDiff_id.sub contDiff_const)))).mul ih
      exact hind Finset.univ
    have hf_cd : ContDiff ℝ ∞ f :=
      (Complex.ofRealCLM.contDiff.comp hprod_cd).smul contDiff_const
    let Kbox := (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
      (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a)
    have hKbox : IsCompact Kbox := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (continuous_const.add (realCoordEquiv n).continuous)
    have hf_supp : ∀ w, w ∉ Kbox → f w = 0 := fun w hw ↦ by
      have hex : ∃ i, a / 2 ≤ abs ((realCoordEquiv n).symm (w - x₀) i) := by
        by_contra hnot; push Not at hnot
        apply hw; refine ⟨(realCoordEquiv n).symm (w - x₀), fun i _ ↦ ?_, by simp⟩
        have hlt := hnot i; exact abs_le.mp (by linarith)
      obtain ⟨i, hi⟩ := hex
      have hp0 : ∏ j : Fin (2 * n), e ((realCoordEquiv n).symm (w - x₀) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (he_supp _ hi)
      dsimp only [f]; rw [hp0, Complex.ofReal_zero, zero_smul]
    refine ⟨compactCInfFormOfULiftOpen.{u} W f hf_cd hKbox hbox_sub hf_supp, ?_⟩
    rw [compactManifoldIntegral_ofULiftOpen]
    have hpt : ∀ w : Fin n → ℂ, f w (stdRealBasis n) =
        Complex.ofRealCLM (∏ i : Fin (2 * n), e ((realCoordEquiv n).symm (w - x₀) i)) := fun w ↦ by
      dsimp only [f]
      rw [ContinuousAlternatingMap.smul_apply, topAltFormC_stdRealBasis, smul_eq_mul, mul_one]; rfl
    simp_rw [hpt]
    have hint_prod : Integrable (fun w : Fin n → ℂ ↦
        ∏ i : Fin (2 * n), e ((realCoordEquiv n).symm (w - x₀) i)) volume := by
      refine hprod_cd.continuous.integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.of_support_subset_isCompact hKbox fun w hw ↦ by
        by_contra hnot
        have hf0 := hf_supp w hnot
        have h1 := congrArg (fun ξ : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦ ξ (stdRealBasis n)) hf0
        rw [hpt w] at h1
        exact hw (Complex.ofReal_eq_zero.mp h1)
    rw [Complex.ofRealCLM.integral_comp_comm hint_prod]
    have hmp := (MeasureTheory.measurePreserving_add_left (volume : Measure (Fin n → ℂ)) x₀).comp
      (measurePreserving_realCoordEquiv n)
    have hemb : MeasurableEmbedding (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) :=
      (Homeomorph.addLeft x₀).measurableEmbedding.comp
        (realCoordEquiv n).toHomeomorph.measurableEmbedding
    have hpull := hmp.integral_comp hemb
      (fun w : Fin n → ℂ ↦ ∏ i : Fin (2 * n), e ((realCoordEquiv n).symm (w - x₀) i))
    rw [← hpull]
    have hsimp : (fun x : Fin (2 * n) → ℝ ↦
        ∏ i : Fin (2 * n), e ((realCoordEquiv n).symm
          (((fun u ↦ x₀ + u) ∘ realCoordEquiv n) x - x₀) i)) =
        fun y ↦ ∏ i : Fin (2 * n), e (y i) := funext fun y ↦ by simp
    have hprod_int : ∀ m : ℕ, ∫ y : Fin m → ℝ, ∏ i : Fin m, e (y i) = (∫ t : ℝ, e t) ^ m := by
      intro m; induction m with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero,
          MeasureTheory.integral_const, smul_eq_mul, mul_one]
        change (MeasureTheory.Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
        simp
      | succ m ih =>
        have hmp' := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
        have hcongr : (fun y : Fin (m + 1) → ℝ ↦
            e (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 y).1 *
              ∏ i : Fin m, e ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 y).2 i))
            = fun y : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), e (y i) :=
          funext fun y ↦ (Fin.prod_univ_succ (fun i ↦ e (y i))).symm
        have hcomp := hmp'.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
          (fun p : ℝ × (Fin m → ℝ) ↦ e p.1 * ∏ i : Fin m, e (p.2 i))
        rw [hcongr] at hcomp
        rw [hcomp, MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.integral_prod_mul (f := e) (g := fun z : Fin m → ℝ ↦ ∏ i : Fin m, e (z i)),
          ih, pow_succ']
    rw [hsimp, hprod_int, he_int, one_pow]
    simp [Complex.ofRealCLM_apply]
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · -- Vanishing for `k ≠ 2 * n`:
    refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z : CompactCInfDeRhamCohomology (Fin n → ℂ) W k, z = 0 by rw [h0 x, h0 y]
    intro z
    obtain ⟨⟨α, hα_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    by_cases hgt : 2 * n < k
    · have hα0 : α = 0 := by
        apply Subtype.ext; apply RealCInfForm.ext; intro e he w
        exact alt_eq_zero_of_gt_two_mul hgt _
      have hz0 : (⟨α, hα_cl⟩ : (compactCInfDeRhamComplex (Fin n → ℂ) W).Z k) = 0 :=
        Subtype.ext hα0
      change Submodule.Quotient.mk _ = 0; rw [hz0]; rfl
    · have hlt : k < 2 * n := lt_of_le_of_ne (not_lt.mp hgt) hk
      have hn : 1 ≤ n := by omega
      obtain ⟨f, hf, K, hK, hKW, hf_supp, hα_eq⟩ := exists_euclideanForm_of_compactCInfForm W α
      have hf_cl : ∀ w, extDeriv f w = 0 := fun w ↦ by
        by_cases hw : w ∈ K
        · have hxW : ULift.up w ∈ W := hKW hw
          let xW : W := ⟨ULift.up w, hxW⟩
          have h0 : (compactCInfExtDeriv (Fin n → ℂ) W k
              (compactCInfFormOfULiftOpen.{u} W f hf hK hKW hf_supp)).val.inChart
              (chartAt (Fin n → ℂ) xW) (chart_mem_atlas _ xW) w = 0 := by
            have hcl' : compactCInfExtDeriv (Fin n → ℂ) W k
                (compactCInfFormOfULiftOpen.{u} W f hf hK hKW hf_supp) = 0 := by
              rw [← hα_eq]; exact hα_cl
            rw [hcl']; rfl
          rw [compactCInfExtDeriv_ofULiftOpen, compactCInfFormOfULiftOpen_inChart W _ _ _ _ _ xW
            (by exact (chartAt (Fin n → ℂ) xW).map_source (mem_chart_source _ xW))] at h0
          exact h0
        · have hev : f =ᶠ[𝓝 w] 0 := by
            filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with z hz
            exact hf_supp z hz
          rw [hev.extDeriv_eq]; ext v
          simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      obtain ⟨r, hr0, hr1, hr_box⟩ := hshrink hK
      have hcls_eq : Submodule.Quotient.mk ⟨α, hα_cl⟩ =
          compactCInfDeRhamClass (compactCInfFormOfULiftOpen.{u} W f hf hK hKW hf_supp)
            (by rw [← hα_eq]; exact hα_cl) := by
        congr 1; exact Subtype.ext hα_eq
      rw [hcls_eq, convexOpen_radialDilation_compactDeRham_eq W hW_conv hx₀ f hf hK hKW hf_supp
        hf_cl hr0 hr1]
      -- The contracted form `f_r` vanishes outside the `a`-box, so apply `exact_of_box`:
      let f_r : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := fun w ↦
        (f (x₀ + r⁻¹ • (w - x₀))).compContinuousLinearMap
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))
      have hfr_cd : ContDiff ℝ ∞ f_r := by
        change ContDiff ℝ ∞ ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))) ∘ f ∘ (fun w ↦ x₀ + r⁻¹ • (w - x₀)))
        exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))).contDiff.comp
          (hf.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
      have hfr_box : ∀ w, w ∉ (fun y : Fin (2 * n) → ℝ ↦ x₀ + realCoordEquiv n y) ''
          (Set.univ.pi fun _ : Fin (2 * n) ↦ Set.Icc (-a) a) → f_r w = 0 := fun w hw ↦ by
        have hnotKr : w ∉ (fun y ↦ x₀ + r • (y - x₀)) '' K := fun h ↦ hw (hr_box h)
        have hnotK : x₀ + r⁻¹ • (w - x₀) ∉ K := fun hmem ↦ by
          apply hnotKr; refine ⟨x₀ + r⁻¹ • (w - x₀), hmem, ?_⟩
          dsimp only
          rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
        dsimp only [f_r]; rw [hf_supp _ hnotK]; ext _; rfl
      have hfr_cl : ∀ w, extDeriv f_r w = 0 := fun w ↦ by
        let Lr : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ)
        have hdiff : DifferentiableAt ℝ (fun u ↦ f (x₀ + u)) (Lr (w - x₀)) :=
          (hf.differentiable (by simp) _).comp _
            (differentiableAt_const x₀ |>.add differentiableAt_id)
        have hshift : extDeriv (fun u ↦ ((fun y ↦ f (x₀ + y)) (Lr u)).compContinuousLinearMap Lr)
            (w - x₀) = extDeriv f_r w := by
          ext v; rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
            ContinuousAlternatingMap.alternatizeUncurryFin_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfd : fderiv ℝ f_r w = fderiv ℝ
              (fun u ↦ ((fun y ↦ f (x₀ + y)) (Lr u)).compContinuousLinearMap Lr) (w - x₀) := by
            let g := fun u ↦ ((fun y ↦ f (x₀ + y)) (Lr u)).compContinuousLinearMap Lr
            have hg_eq : g = fun u ↦ f_r (x₀ + u) := funext fun u ↦ by
              dsimp only [g, f_r, Lr]; simp [add_sub_cancel_left]
            have hg_d : DifferentiableAt ℝ g (w - x₀) := by
              rw [hg_eq]
              exact (hfr_cd.differentiable (by simp) (x₀ + (w - x₀))).comp (w - x₀)
                ((differentiableAt_const x₀).fun_add differentiableAt_id)
            have h1 : HasFDerivAt (g ∘ fun x ↦ x - x₀) ((fderiv ℝ g (w - x₀)).comp
                (ContinuousLinearMap.id ℝ (Fin n → ℂ) - 0)) w :=
              hg_d.hasFDerivAt.comp w ((hasFDerivAt_id w).fun_sub (hasFDerivAt_const x₀ w))
            rw [sub_zero, ContinuousLinearMap.comp_id] at h1
            exact h1.fderiv
          rw [hfd]
        rw [← hshift, extDeriv_pullback_clm Lr hdiff]
        have h2 : extDeriv (fun y ↦ f (x₀ + y)) (Lr (w - x₀)) = extDeriv f (x₀ + Lr (w - x₀)) := by
          ext v; rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
            ContinuousAlternatingMap.alternatizeUncurryFin_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fderiv_comp_add_left]
        rw [h2, hf_cl]; ext _; rfl
      have hfr_K : ∀ w, w ∉ (fun y ↦ x₀ + r • (y - x₀)) '' K → f_r w = 0 := fun w hw ↦ by
        have hnotK : x₀ + r⁻¹ • (w - x₀) ∉ K := fun hmem ↦ by
          apply hw; refine ⟨x₀ + r⁻¹ • (w - x₀), hmem, ?_⟩
          dsimp only
          rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
        dsimp only [f_r]; rw [hf_supp _ hnotK]; ext _; rfl
      have hsame : compactCInfFormOfULiftOpen.{u} W f_r hfr_cd
            (hK.image (continuous_const.add
              ((continuous_id.sub continuous_const).const_smul r)))
            (by rintro _ ⟨y, hy, rfl⟩; exact hbox_sub (hr_box ⟨y, hy, rfl⟩)) hfr_K =
          compactCInfFormOfULiftOpen.{u} W f_r hfr_cd
            ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
              (continuous_const.add (realCoordEquiv n).continuous))
            hbox_sub hfr_box := by
        apply Subtype.ext; rfl
      refine Eq.trans ?_ (uliftOpen_compactDeRham_exact_of_box hn W ha_pos hbox_sub f_r hfr_cd
        hfr_box hfr_cl (Or.inl hlt))
      congr 1
  · -- Injectivity of `compactDeRhamTraceTop n W`:
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨α, hα_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨f, hf, K, hK, hKW, hf_supp, hα_eq⟩ := exists_euclideanForm_of_compactCInfForm W α
    have hint0 : ∫ w : Fin n → ℂ, f w (stdRealBasis n) = 0 := by
      have h1 : compactDeRhamTraceTop n W (Submodule.Quotient.mk ⟨α, hα_cl⟩) =
          compactManifoldIntegral n W α := rfl
      rw [h1, hα_eq, compactManifoldIntegral_ofULiftOpen] at hz
      exact hz
    cases n with
    | zero =>
      have hf0 : ∀ w : Fin 0 → ℂ, f w = 0 := fun w ↦ by
        ext v
        have hconst : ∀ y : Fin 0 → ℂ, f y (stdRealBasis 0) = f w v := fun y ↦ by
          rw [Subsingleton.elim y w]; exact congrArg (f w) (Subsingleton.elim _ _)
        have hint' : ∫ y : Fin 0 → ℂ, f y (stdRealBasis 0) = f w v := by
          simp_rw [hconst]
          rw [MeasureTheory.integral_const]
          have hvol : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
            have huniv : (Set.univ : Set (Fin 0 → ℂ)) =
                Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) := by ext x; simp
            rw [huniv]
            change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ)) _ = 1
            rw [Measure.pi_pi]; simp
          rw [Measure.real, hvol, ENNReal.toReal_one, one_smul]
        exact hint'.symm.trans hint0
      have hα0 : α = 0 := by
        rw [hα_eq]; apply Subtype.ext; apply RealCInfForm.ext; intro e he w
        by_cases hw : w ∈ e.target
        · rw [compactCInfFormOfULiftOpen, realCInfPullbackForm_inChart_of_mem
            (uliftOpenInclMap.{u} W) _ he (Set.mem_singleton _) hw (Set.mem_univ _),
            realCInfFormOfULift_inChart, hf0]
          ext _; rfl
        · exact (compactCInfFormOfULiftOpen.{u} _ _ _ _ _ _).val.zero_outside e he w hw
      have hz0 : (⟨α, hα_cl⟩ : (compactCInfDeRhamComplex (Fin 0 → ℂ) W).Z 0) = 0 := Subtype.ext hα0
      change Submodule.Quotient.mk _ = 0; rw [hz0]; rfl
    | succ n' =>
      have hf_cl : ∀ w, extDeriv f w = 0 := fun w ↦
        alt_eq_zero_of_gt_two_mul (by omega : 2 * (n' + 1) < 2 * (n' + 1) + 1) _
      obtain ⟨r, hr0, hr1, hr_box⟩ := hshrink hK
      have hcls_eq : Submodule.Quotient.mk ⟨α, hα_cl⟩ =
          compactCInfDeRhamClass (compactCInfFormOfULiftOpen.{u} W f hf hK hKW hf_supp)
            (by rw [← hα_eq]; exact hα_cl) := by
        congr 1; exact Subtype.ext hα_eq
      rw [hcls_eq, convexOpen_radialDilation_compactDeRham_eq W hW_conv hx₀ f hf hK hKW hf_supp
        hf_cl hr0 hr1]
      let f_r : (Fin (n' + 1) → ℂ) → ((Fin (n' + 1) → ℂ) [⋀^Fin (2 * (n' + 1))]→L[ℝ] ℂ) :=
        fun w ↦ (f (x₀ + r⁻¹ • (w - x₀))).compContinuousLinearMap
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin (n' + 1) → ℂ))
      have hfr_cd : ContDiff ℝ ∞ f_r := by
        change ContDiff ℝ ∞ ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin (n' + 1) → ℂ))) ∘ f ∘ (fun w ↦ x₀ + r⁻¹ • (w - x₀)))
        exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
          (r⁻¹ • ContinuousLinearMap.id ℝ (Fin (n' + 1) → ℂ))).contDiff.comp
          (hf.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
      have hfr_box : ∀ w, w ∉ (fun y : Fin (2 * (n' + 1)) → ℝ ↦ x₀ + realCoordEquiv (n' + 1) y) ''
          (Set.univ.pi fun _ : Fin (2 * (n' + 1)) ↦ Set.Icc (-a) a) → f_r w = 0 := fun w hw ↦ by
        have hnotKr : w ∉ (fun y ↦ x₀ + r • (y - x₀)) '' K := fun h ↦ hw (hr_box h)
        have hnotK : x₀ + r⁻¹ • (w - x₀) ∉ K := fun hmem ↦ by
          apply hnotKr; refine ⟨x₀ + r⁻¹ • (w - x₀), hmem, ?_⟩
          dsimp only
          rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
        dsimp only [f_r]; rw [hf_supp _ hnotK]; ext _; rfl
      have hfr_cl : ∀ w, extDeriv f_r w = 0 := fun w ↦
        alt_eq_zero_of_gt_two_mul (by omega : 2 * (n' + 1) < 2 * (n' + 1) + 1) _
      -- Integral of `f_r` ALSO vanishes because `[f_r] = [f]` in `H^{2n}_{c,dR}(W)`!
      have hfr_int0 : ∫ w : Fin (n' + 1) → ℂ, f_r w (stdRealBasis (n' + 1)) = 0 := by
        have htr := congrArg (compactDeRhamTraceTop (n' + 1) W)
          (convexOpen_radialDilation_compactDeRham_eq W hW_conv hx₀ f hf hK hKW hf_supp
            hf_cl hr0 hr1)
        simp only [compactDeRhamTraceTop_mkClass] at htr
        rw [compactManifoldIntegral_ofULiftOpen] at htr
        have htr2 := compactManifoldIntegral_ofULiftOpen (n := n' + 1) W f_r hfr_cd
          (hK.image (continuous_const.add ((continuous_id.sub continuous_const).const_smul r)))
          (by rintro _ ⟨y, hy, rfl⟩; exact hbox_sub (hr_box ⟨y, hy, rfl⟩))
          (fun w hw ↦ by
            have hnotK : x₀ + r⁻¹ • (w - x₀) ∉ K := fun hmem ↦ by
              apply hw; refine ⟨x₀ + r⁻¹ • (w - x₀), hmem, ?_⟩
              change x₀ + r • ((x₀ + r⁻¹ • (w - x₀)) - x₀) = w
              rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
                add_sub_cancel]
            dsimp only [f_r]; rw [hf_supp _ hnotK]; ext _; rfl)
        exact (htr2.symm.trans (htr.symm.trans hint0))
      have hfr_K : ∀ w, w ∉ (fun y ↦ x₀ + r • (y - x₀)) '' K → f_r w = 0 := fun w hw ↦ by
        have hnotK : x₀ + r⁻¹ • (w - x₀) ∉ K := fun hmem ↦ by
          apply hw; refine ⟨x₀ + r⁻¹ • (w - x₀), hmem, ?_⟩
          dsimp only
          rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
        dsimp only [f_r]; rw [hf_supp _ hnotK]; ext _; rfl
      have hsame : compactCInfFormOfULiftOpen.{u} W f_r hfr_cd
            (hK.image (continuous_const.add
              ((continuous_id.sub continuous_const).const_smul r)))
            (by rintro _ ⟨y, hy, rfl⟩; exact hbox_sub (hr_box ⟨y, hy, rfl⟩)) hfr_K =
          compactCInfFormOfULiftOpen.{u} W f_r hfr_cd
            ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
              (continuous_const.add (realCoordEquiv (n' + 1)).continuous))
            hbox_sub hfr_box := by
        apply Subtype.ext; rfl
      refine Eq.trans ?_ (uliftOpen_compactDeRham_exact_of_box (Nat.succ_pos n') W ha_pos hbox_sub
        f_r hfr_cd hfr_box hfr_cl (Or.inr ⟨rfl, hfr_int0⟩))
      congr 1
  · -- Surjectivity of `compactDeRhamTraceTop n W`:
    intro c
    obtain ⟨η, hη⟩ := hex_unit
    refine ⟨c • compactCInfDeRhamClass η (compactCInfExtDeriv_top_eq_zero η), ?_⟩
    rw [map_smul, compactDeRhamTraceTop_mkClass, hη, smul_eq_mul, mul_one]

/-- Mutual smooth inverse pair inducing an isomorphism on `CompactCInfDeRhamCohomology`. -/
private def realDiffeoCompactDeRhamEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [T2Space M₁] [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    [T2Space M₂]
    (toFun : RealSmoothMap E₁ E₂ M₁ M₂) (invFun : RealSmoothMap E₂ E₁ M₂ M₁)
    (left_inv : ∀ x, invFun.toFun (toFun.toFun x) = x)
    (right_inv : ∀ y, toFun.toFun (invFun.toFun y) = y) (k : ℕ) :
    CompactCInfDeRhamCohomology E₂ M₂ k ≃ₗ[ℂ] CompactCInfDeRhamCohomology E₁ M₁ k :=
  let fwdForm (m : ℕ) : CompactCInfForm E₂ M₂ m →ₗ[ℂ] CompactCInfForm E₁ M₁ m :=
    { toFun := fun α ↦ ⟨realCInfPullbackForm toFun m α.val, by
        obtain ⟨K, hK, hαK⟩ := α.prop
        refine ⟨invFun.toFun '' K, hK.image invFun.continuous, fun x hx c₁ hc₁ hxc₁ ↦ ?_⟩
        let y := toFun.toFun x
        have hyK : y ∉ K := fun hmem ↦ hx ⟨y, hmem, left_inv x⟩
        let c₂ := chartAt E₂ y
        have hyc₂ : toFun.toFun (c₁.symm (c₁ x)) ∈ c₂.source := by
          rw [c₁.left_inv hxc₁]; exact mem_chart_source E₂ y
        rw [realCInfPullbackForm_inChart_of_mem toFun α.val hc₁ (chart_mem_atlas E₂ y)
          (c₁.map_source hxc₁) hyc₂, c₁.left_inv hxc₁,
          hαK y hyK c₂ (chart_mem_atlas E₂ y) (mem_chart_source E₂ y)]
        ext _; rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let bwdForm (m : ℕ) : CompactCInfForm E₁ M₁ m →ₗ[ℂ] CompactCInfForm E₂ M₂ m :=
    { toFun := fun α ↦ ⟨realCInfPullbackForm invFun m α.val, by
        obtain ⟨K, hK, hαK⟩ := α.prop
        refine ⟨toFun.toFun '' K, hK.image toFun.continuous, fun y hy c₂ hc₂ hyc₂ ↦ ?_⟩
        let x := invFun.toFun y
        have hxK : x ∉ K := fun hmem ↦ hy ⟨x, hmem, right_inv y⟩
        let c₁ := chartAt E₁ x
        have hxc₁ : invFun.toFun (c₂.symm (c₂ y)) ∈ c₁.source := by
          rw [c₂.left_inv hyc₂]; exact mem_chart_source E₁ x
        rw [realCInfPullbackForm_inChart_of_mem invFun α.val hc₂ (chart_mem_atlas E₁ x)
          (c₂.map_source hyc₂) hxc₁, c₂.left_inv hyc₂,
          hαK x hxK c₁ (chart_mem_atlas E₁ x) (mem_chart_source E₁ x)]
        ext _; rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let fwdHom : SimpleCochainHom (compactCInfDeRhamComplex E₂ M₂)
      (compactCInfDeRhamComplex E₁ M₁) :=
    { f := fwdForm
      comm := fun m α ↦ Subtype.ext (realCInfExtDeriv_pullbackForm toFun m α.val) }
  let bwdHom : SimpleCochainHom (compactCInfDeRhamComplex E₁ M₁)
      (compactCInfDeRhamComplex E₂ M₂) :=
    { f := bwdForm
      comm := fun m α ↦ Subtype.ext (realCInfExtDeriv_pullbackForm invFun m α.val) }
  LinearEquiv.ofLinearMap (fwdHom.cohom k) (bwdHom.cohom k)
    (LinearMap.ext fun z ↦ by
      obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext
      change realCInfPullbackForm toFun k (realCInfPullbackForm invFun k α.val) = α.val
      rw [← realCInfPullbackForm_comp]
      have hid : invFun.comp toFun = RealSmoothMap.id E₁ M₁ :=
        RealSmoothMap.ext left_inv
      rw [hid, realCInfPullbackForm_id])
    (LinearMap.ext fun z ↦ by
      obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext
      change realCInfPullbackForm invFun k (realCInfPullbackForm toFun k α.val) = α.val
      rw [← realCInfPullbackForm_comp]
      have hid : toFun.comp invFun = RealSmoothMap.id E₂ M₂ :=
        RealSmoothMap.ext right_inv
      rw [hid, realCInfPullbackForm_id])

/-- **Full Compactly Supported de Rham Profile of ANY Nonempty Chart-Convex Open `W ⊆ M`**:
`H^k_{c,dR}(W) = 0` for all `k ≠ 2 * d`, and `compactDeRhamTraceTop d W : H^{2d}_{c,dR}(W) ≃ ℂ`! -/
theorem chartConvex_compactDeRham_props {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M]
    (W : Opens M) (hW : IsChartConvexOpen d M W) {z₀ : M} (hz₀ : z₀ ∈ W) :
    letI := isManifold_real_infty d M
    (∀ k, k ≠ 2 * d → Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) W k)) ∧
    Function.Bijective (compactDeRhamTraceTop d W) := by
  let _ := isManifold_real_infty d M
  obtain ⟨c, hc, hW_sub, hconv⟩ := hW
  let Ω : Opens (ULift.{u} (Fin d → ℂ)) :=
    ⟨{w | w.down ∈ c.target ∩ c.symm ⁻¹' (W : Set M)},
      (c.isOpen_inter_preimage_symm W.isOpen).preimage continuous_uliftDown⟩
  have hΩ_conv : Convex ℝ (ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ)))) := hconv
  have hz₀_Ω : ULift.up (c z₀) ∈ Ω :=
    ⟨c.map_source (hW_sub hz₀), by
      change c.symm (c z₀) ∈ W; rw [c.left_inv (hW_sub hz₀)]; exact hz₀⟩
  let toΩFun : W → Ω := fun p ↦ ⟨ULift.up (c p.val), ⟨c.map_source (hW_sub p.prop), by
    change c.symm (c p.val) ∈ W; rw [c.left_inv (hW_sub p.prop)]; exact p.prop⟩⟩
  let toΩ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W Ω :=
    RealSmoothMap.ofLocalChart toΩFun
      (Continuous.subtype_mk
        (continuous_uliftUp.comp (c.continuousOn_toFun.comp_continuous continuous_subtypeVal
          fun p ↦ hW_sub p.prop)) _)
      fun p ↦ by
        let eW := chartAt (Fin d → ℂ) p
        let eM := chartAt (Fin d → ℂ) p.val
        let q : Ω := toΩFun p
        let eΩ := chartAt (Fin d → ℂ) q
        refine ⟨eW, chart_mem_atlas _ p, eΩ, chart_mem_atlas _ q,
          mem_chart_source _ p, mem_chart_source _ q, ?_⟩
        have hopen : IsOpen (eW.target ∩ eW.symm ⁻¹' (Subtype.val ⁻¹' eM.source)) :=
          eW.isOpen_inter_preimage_symm (eM.open_source.preimage continuous_subtypeVal)
        have htr : ContDiffAt ℝ ∞ (eM.symm.trans c) (eW p) :=
          (hc eM (chart_mem_atlas _ p.val)).2.contDiffAt
            ((eM.symm.trans c).open_source.mem_nhds
              ⟨eM.map_source (mem_chart_source _ p.val), by
                change eM.symm (eM p.val) ∈ c.source
                rw [eM.left_inv (mem_chart_source _ p.val)]; exact hW_sub p.prop⟩)
        have hev : (eΩ ∘ toΩFun ∘ eW.symm) =ᶠ[𝓝 (eW p)] (eM.symm.trans c) := by
          filter_upwards [hopen.mem_nhds ⟨eW.map_source (mem_chart_source _ p),
            by change (eW.symm (eW p)).val ∈ eM.source; rw [eW.left_inv (mem_chart_source _ p)]
               exact mem_chart_source _ p.val⟩] with w hw
          have hval : (eW.symm w).val = eM.symm w := eM.subtypeRestr_symm_apply ⟨p⟩ hw.1
          change c (eW.symm w).val = c (eM.symm w); rw [hval]
        exact htr.congr_of_eventuallyEq hev
  let fromΩ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) Ω W :=
    RealSmoothMap.ofLocalChart
      (fun q ↦ ⟨c.symm q.val.down, q.prop.2⟩)
      (Continuous.subtype_mk
        (c.continuousOn_invFun.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
          fun q ↦ q.prop.1) _)
      fun q ↦ by
        let eΩ := chartAt (Fin d → ℂ) q
        let p : W := ⟨c.symm q.val.down, q.prop.2⟩
        let eW := chartAt (Fin d → ℂ) p
        let eM := chartAt (Fin d → ℂ) p.val
        refine ⟨eΩ, chart_mem_atlas _ q, eW, chart_mem_atlas _ p,
          mem_chart_source _ q, mem_chart_source _ p, ?_⟩
        have hopen : IsOpen (eΩ.target ∩ eΩ.symm ⁻¹'
            ((fun x : Ω ↦ (⟨c.symm x.val.down, x.prop.2⟩ : W)) ⁻¹' eW.source)) :=
          eΩ.isOpen_inter_preimage_symm (eW.open_source.preimage (Continuous.subtype_mk
            (c.continuousOn_invFun.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
              fun x ↦ x.prop.1) _))
        have htr : ContDiffAt ℝ ∞ (c.symm.trans eM) (eΩ q) :=
          (hc eM (chart_mem_atlas _ p.val)).1.contDiffAt
            ((c.symm.trans eM).open_source.mem_nhds ⟨q.prop.1, mem_chart_source _ p.val⟩)
        have hev : (eW ∘ (fun x : Ω ↦ (⟨c.symm x.val.down, x.prop.2⟩ : W)) ∘ eΩ.symm) =ᶠ[𝓝 (eΩ q)]
            (c.symm.trans eM) := by
          filter_upwards [hopen.mem_nhds ⟨eΩ.map_source (mem_chart_source _ q), by
            have hinv : eΩ.symm (eΩ q) = q := eΩ.left_inv (mem_chart_source _ q)
            change (⟨c.symm (eΩ.symm (eΩ q)).val.down, _⟩ : W) ∈ eW.source
            rw [hinv]; exact mem_chart_source _ p⟩] with w hw
          have hval : (eΩ.symm w).val.down = w := eΩ.right_inv hw.1
          change eM (c.symm (eΩ.symm w).val.down) = eM (c.symm w); rw [hval]
        exact htr.congr_of_eventuallyEq hev
  have hleft_inv : ∀ p : W, fromΩ.toFun (toΩ.toFun p) = p :=
    fun p ↦ Subtype.ext (c.left_inv (hW_sub p.prop))
  have hright_inv : ∀ q : Ω, toΩ.toFun (fromΩ.toFun q) = q :=
    fun q ↦ Subtype.ext (ULift.ext (c.right_inv q.prop.1))
  obtain ⟨hΩ_van, hΩ_tr⟩ := convexOpen_compactDeRham_props Ω hΩ_conv hz₀_Ω
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have := hΩ_van k hk
    exact (realDiffeoCompactDeRhamEquiv toΩ fromΩ hleft_inv hright_inv
      k).symm.injective.subsingleton
  · -- `H^{2d}_{c,dR}(W) ≃ ℂ` (1-dimensional) and `compactDeRhamTraceTop d W ≠ 0` → bijective!
    let eTop : CompactCInfDeRhamCohomology (Fin d → ℂ) W (2 * d) ≃ₗ[ℂ] ℂ :=
      (realDiffeoCompactDeRhamEquiv toΩ fromΩ hleft_inv hright_inv (2 * d)).symm.trans
        (LinearEquiv.ofBijective _ hΩ_tr)
    obtain ⟨η, _, hη_int, _⟩ := chartConvex_exists_unitBump_and_ratScalar hc W hW_sub hconv hz₀ 0
    let u : CompactCInfDeRhamCohomology (Fin d → ℂ) W (2 * d) :=
      compactCInfDeRhamClass η (compactCInfExtDeriv_top_eq_zero η)
    have htr_u : compactDeRhamTraceTop d W u = 1 := by
      rw [compactDeRhamTraceTop_mkClass, hη_int]
    have htr_eq : ∀ x, compactDeRhamTraceTop d W x = (eTop x / eTop u) := fun x ↦ by
      have hu_ne : eTop u ≠ 0 := fun h0 ↦ by
        have hu0 : u = 0 := eTop.injective (h0.trans (map_zero eTop).symm)
        rw [hu0, map_zero] at htr_u; exact zero_ne_one htr_u
      have hx_eq : x = (eTop x / eTop u) • u := eTop.injective <| by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu_ne]
      conv_lhs => rw [hx_eq]
      rw [map_smul, htr_u, smul_eq_mul, mul_one]
    have hu_ne : eTop u ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := eTop.injective (h0.trans (map_zero eTop).symm)
      rw [hu0, map_zero] at htr_u; exact zero_ne_one htr_u
    constructor
    · intro x y hxy
      rw [htr_eq x, htr_eq y] at hxy
      exact eTop.injective ((div_left_inj₀ hu_ne).mp hxy)
    · intro a
      exact ⟨a • u, by rw [map_smul, htr_u, smul_eq_mul, mul_one]⟩

end ChartConvexCompactDeRhamAndThom

-- === SECTION 3B: Standard Top ℚ-Thom Class and Holomorphic Pullback Invariance ===

section StandardBallThomClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Open complex ball `B_ℂ(0, r)` lifted to universe `u` as an `Opens (ULift.{u} (Fin p → ℂ))`. -/
def uliftBall (p : ℕ) (r : ℝ) : Opens (ULift.{u} (Fin p → ℂ)) :=
  ⟨{w | w.down ∈ Metric.ball (0 : Fin p → ℂ) r},
    (Metric.isOpen_ball (x := (0 : Fin p → ℂ)) (ε := r)).preimage continuous_uliftDown⟩

lemma uliftBall_zero_mem {p : ℕ} {r : ℝ} (hr : 0 < r) :
    ULift.up (0 : Fin p → ℂ) ∈ uliftBall.{u} p r :=
  Metric.mem_ball_self hr

private lemma uliftBall_convex (p : ℕ) (r : ℝ) :
    Convex ℝ (ULift.up ⁻¹' (uliftBall.{u} p r : Set (ULift.{u} (Fin p → ℂ)))) :=
  convex_ball (0 : Fin p → ℂ) r

lemma uliftBall_chartAt_source {N : ℕ} {r : ℝ} (x0 x : uliftBall.{u} N r) :
    x ∈ (chartAt (Fin N → ℂ) x0).source := by
  change x ∈ ((chartAt (Fin N → ℂ) x0.val).subtypeRestr ⟨x0⟩).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact Set.mem_univ _

lemma uliftBall_chartAt_target {N : ℕ} {r : ℝ} (x0 : uliftBall.{u} N r) :
    (chartAt (Fin N → ℂ) x0).target = Metric.ball (0 : Fin N → ℂ) r := by
  ext w
  simp only [chartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr,
    OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage,
    Opens.openPartialHomeomorphSubtypeCoe_target]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ _, h⟩⟩

/-- Closed ball of radius `ρ` in the standard `0`-th affine chart `D₊(X_0) ⊆ ℙ^N_ℂ(ℂ)`. -/
def projChartClosedBall (N : ℕ) (ρ : ℝ) :
    Set (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  (projSpaceOpenChart.{u} N 0).symm '' Metric.closedBall (0 : Fin N → ℂ) ρ

lemma isCompact_projChartClosedBall (N : ℕ) (ρ : ℝ) :
    IsCompact (projChartClosedBall.{u} N ρ) :=
  (isCompact_closedBall (0 : Fin N → ℂ) ρ).image_of_continuousOn
    ((projSpaceOpenChart.{u} N 0).continuousOn_symm.mono (Set.subset_univ _))

/-- Open complement `ℙ^N_ℂ(ℂ) \ K_ρ` of the closed ball `K_ρ ⊆ D₊(X_0)`. -/
def projSpaceComplBall (N : ℕ) (ρ : ℝ) :
    Opens (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  ⟨(projChartClosedBall.{u} N ρ)ᶜ, (isCompact_projChartClosedBall.{u} N ρ).isClosed.isOpen_compl⟩

private lemma projSpace_mem_complBall_iff {N : ℕ} {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    x ∈ projSpaceComplBall.{u} N ρ ↔
      x ∉ projChartSet.{u} N 0 ∨ ρ < ‖projSpaceOpenChart.{u} N 0 x‖ := by
  change x ∉ (projSpaceOpenChart.{u} N 0).symm '' Metric.closedBall (0 : Fin N → ℂ) ρ ↔ _
  by_cases hx0 : x ∈ projChartSet.{u} N 0
  · simp only [hx0, not_true_eq_false, false_or]
    constructor
    · intro hnot
      by_contra hle; push Not at hle
      apply hnot
      refine ⟨projSpaceOpenChart.{u} N 0 x, ?_, (projSpaceOpenChart.{u} N 0).left_inv hx0⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hle
    · rintro hgt ⟨w, hw, rfl⟩
      rw [(projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)] at hgt
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      linarith
  · simp only [hx0, not_false_eq_true, true_or, iff_true]
    rintro ⟨w, _, rfl⟩
    exact hx0 ((projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w))

/-- Every point of `projSpaceComplBall (p' + 1) ρ` (`0 ≤ ρ`) lies in some affine chart
`D₊(X_{j.succ})` (`j : Fin (p' + 1)`). -/
private lemma projSpaceComplBall_mem_succ_chart {p' : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : projSpaceComplBall.{u} (p' + 1) ρ) :
    ∃ j : Fin (p' + 1), x.val ∈ projChartSet.{u} (p' + 1) j.succ := by
  let eH := projSpaceCanonicalHomeomorph.{u} (p' + 1)
  let q := eH x.val
  let v := q.rep
  have hv_ne : v ≠ 0 := Projectivization.rep_ne_zero q
  have hx_eq : x.val = cpnToProjComplexPoints.{u} (p' + 1) (Projectivization.mk ℂ v hv_ne) := by
    rw [Projectivization.mk_rep]; exact (eH.symm_apply_apply x.val).symm
  have hex : ∃ j : Fin (p' + 1), v j.succ ≠ 0 := by
    by_contra hall; push Not at hall
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun k ↦ Fin.cases h0 hall k)
    have hsm : v = v 0 • Fin.insertNth (0 : Fin (p' + 2)) (1 : ℂ) (0 : Fin (p' + 1) → ℂ) := by
      ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp
      · simp [hall j]
    have hpt0 : x.val = (projSpaceOpenChart.{u} (p' + 1) 0).symm 0 := by
      rw [hx_eq, projSpaceOpenChart_symm_apply]
      congr 1
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (v 0) hv0, hsm.symm⟩
    have hmem : x.val ∈ projChartClosedBall.{u} (p' + 1) ρ :=
      ⟨0, Metric.mem_closedBall_self hρ, hpt0.symm⟩
    exact x.prop hmem
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  rw [hx_eq]
  change (cpnToProjComplexPoints.{u} (p' + 1) (Projectivization.mk ℂ v hv_ne)).toSchemePoint ∈
    Proj.basicOpen (projGrading.{u} (p' + 1)) (MvPolynomial.X j.succ)
  intro hmem
  exact hj (by
    have h0 := (mem_toSchemePoint_cpnToProj_iff v hv_ne (mem_projGrading_X (p' + 1) j.succ)).mp hmem
    rw [evalProjRing_X] at h0
    exact congrArg ULift.down h0)

/-- **Smooth Deformation Retraction `ℙ^{p'+1}_ℂ \ K_ρ ≃ ℙ^{p'}_ℂ`** for every `p' : ℕ` and `ρ ≥ 0`:
scaling the `0`-th homogeneous coordinate by `1 - smoothTransition t` stays strictly outside `K_ρ`
for ALL `t ∈ ℝ` and is `C^∞` in every chart `D₊(X_{j.succ})`! -/
private def projSpaceComplBallHomotopyEquiv (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    letI := isManifold_real_infty p' (ComplexPoints (projSpaceToSpecC.{u} p'))
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    RealSmoothHomotopyEquiv (Fin p' → ℂ) (Fin (p' + 1) → ℂ)
      (ComplexPoints (projSpaceToSpecC.{u} p')) (projSpaceComplBall.{u} (p' + 1) ρ) := by
  let _ := isManifold_real_infty p' (ComplexPoints (projSpaceToSpecC.{u} p'))
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  let N := p' + 1
  let P_prev := ComplexPoints (projSpaceToSpecC.{u} p')
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let U_ρ := projSpaceComplBall.{u} N ρ
  let eH_prev := projSpaceCanonicalHomeomorph.{u} p'
  let eH_N := projSpaceCanonicalHomeomorph.{u} N
  -- Define `iFun : P_prev → U_ρ` via `[w] ↦ [0 : w]`:
  let consZeroLM : (Fin (p' + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun v ↦ Fin.cons (0 : ℂ) v
      map_add' := fun u v ↦ by ext k; refine Fin.cases (by simp) (fun j ↦ by simp) k
      map_smul' := fun c v ↦ by ext k; refine Fin.cases (by simp) (fun j ↦ by simp) k }
  have hcons_inj : Function.Injective consZeroLM := fun u v h ↦ funext fun j ↦ by
    have := congrFun h j.succ; simpa [consZeroLM] using this
  let iRaw : ComplexProjectiveSpace p' → ComplexProjectiveSpace N :=
    Projectivization.map consZeroLM hcons_inj
  have hi_not0 : ∀ q : ComplexProjectiveSpace p',
      cpnToProjComplexPoints.{u} N (iRaw q) ∉ projChartSet.{u} N 0 := by
    intro q
    induction q using Projectivization.ind with
    | h v hv =>
      change (cpnToProjComplexPoints.{u} N (iRaw (Projectivization.mk ℂ v hv))).toSchemePoint ∉
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X 0)
      rw [show iRaw (Projectivization.mk ℂ v hv) =
        Projectivization.mk ℂ (Fin.cons 0 v) (fun h0 ↦ hv (hcons_inj (h0.trans (map_zero _).symm)))
        from Projectivization.map_mk consZeroLM hcons_inj v hv]
      intro hmem
      exact hmem ((mem_toSchemePoint_cpnToProj_iff (Fin.cons 0 v) _
        (mem_projGrading_X N 0)).mpr (by rw [evalProjRing_X]; rfl))
  let iFun : P_prev → U_ρ := fun x ↦
    ⟨cpnToProjComplexPoints.{u} N (iRaw (eH_prev x)),
      (projSpace_mem_complBall_iff hρ _).mpr (Or.inl (hi_not0 _))⟩
  -- Chart formula for `iFun` on `D₊(X_j) → D₊(X_{j.succ})`: `u ↦ Fin.cons 0 u`!
  have hi_chart : ∀ (j : Fin N) (u : Fin p' → ℂ),
      (iFun ((projSpaceOpenChart.{u} p' j).symm u)).val =
        (projSpaceOpenChart.{u} N j.succ).symm (Fin.cons 0 u) := fun j u ↦ by
    change cpnToProjComplexPoints.{u} N (iRaw (eH_prev
        (eH_prev.symm (Projectivization.mk ℂ (Fin.insertNth j 1 u) _)))) =
      cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (Fin.insertNth j.succ 1 (Fin.cons 0 u)) _)
    rw [eH_prev.apply_symm_apply]
    congr 1; dsimp only [iRaw]
    rw [Projectivization.map_mk]
    congr 1; ext k; refine Fin.cases ?_ (fun r ↦ ?_) k
    · simp [consZeroLM]
    · simp [consZeroLM, Fin.cons_succ]
  -- Define `rFun : U_ρ → P_prev` via `[z_0 : z_1 : ... : z_N] ↦ [z_1 : ... : z_N]`:
  have hrep_succ : ∀ x : U_ρ, (eH_N x.val).rep ∘ Fin.succ ≠ 0 := by
    intro x h0
    obtain ⟨j, hj⟩ := projSpaceComplBall_mem_succ_chart hρ x
    let q := eH_N x.val
    have hx_eq : x.val = cpnToProjComplexPoints.{u} N
        (Projectivization.mk ℂ q.rep q.rep_ne_zero) := by
      rw [Projectivization.mk_rep]; exact (eH_N.symm_apply_apply x.val).symm
    rw [hx_eq] at hj
    have h0j : q.rep j.succ = 0 := congrFun h0 j
    exact hj ((mem_toSchemePoint_cpnToProj_iff q.rep q.rep_ne_zero
      (mem_projGrading_X N j.succ)).mpr (by rw [evalProjRing_X, h0j]; rfl))
  let rFun : U_ρ → P_prev := fun x ↦
    cpnToProjComplexPoints.{u} p'
      (Projectivization.mk ℂ ((eH_N x.val).rep ∘ Fin.succ) (hrep_succ x))
  have hr_mk : ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) (hv' : v ∘ Fin.succ ≠ 0)
      (hmem : cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv) ∈ U_ρ),
      rFun ⟨cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv), hmem⟩ =
        cpnToProjComplexPoints.{u} p' (Projectivization.mk ℂ (v ∘ Fin.succ) hv') := by
    intro v hv hv' hmem
    dsimp only [rFun]; congr 1
    let q := Projectivization.mk ℂ v hv
    have hq : eH_N (cpnToProjComplexPoints.{u} N q) = q := eH_N.apply_symm_apply q
    have hmk : Projectivization.mk ℂ q.rep q.rep_ne_zero = q := Projectivization.mk_rep q
    rw [Projectivization.mk_eq_mk_iff] at hmk
    obtain ⟨a, ha⟩ := hmk
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨a, ?_⟩; ext k
    change (a • (v ∘ Fin.succ)) k = ((eH_N (cpnToProjComplexPoints.{u} N q)).rep ∘ Fin.succ) k
    rw [hq]
    exact congrFun ha k.succ
  -- Chart formula for `rFun` on `D₊(X_{j.succ}) → D₊(X_j)`: `w ↦ w ∘ Fin.succ`!
  have hr_chart : ∀ (j : Fin N) (w : Fin N → ℂ)
      (hw : (projSpaceOpenChart.{u} N j.succ).symm w ∈ U_ρ),
      rFun ⟨(projSpaceOpenChart.{u} N j.succ).symm w, hw⟩ =
        (projSpaceOpenChart.{u} p' j).symm (w ∘ Fin.succ) := fun j w hw ↦ by
    have hv : Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w ≠ 0 := fun h0 ↦ by
      have := congrFun h0 j.succ; simp at this
    have hv' : (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w) ∘ Fin.succ ≠ 0 := fun h0 ↦ by
      have := congrFun h0 j; simp at this
    have hw' : cpnToProjComplexPoints.{u} N
        (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) j.succ 1 w) hv) ∈ U_ρ := by
      rwa [← projSpaceOpenChart_symm_apply]
    have hsub : (⟨(projSpaceOpenChart.{u} N j.succ).symm w, hw⟩ : U_ρ) =
        ⟨cpnToProjComplexPoints.{u} N
          (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) j.succ 1 w) hv), hw'⟩ :=
      Subtype.ext (projSpaceOpenChart_symm_apply N j.succ w)
    rw [hsub, hr_mk _ hv hv' hw', projSpaceOpenChart_symm_apply]
    congr 1; congr 1; ext k
    refine Fin.succAboveCases j (by simp) (fun r ↦ ?_) k
    change (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w) (j.succAbove r).succ = _
    rw [← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rfl
  -- Homotopy `HFun : ℝ × U_ρ → U_ρ`, `(t, [z_0 : z']) ↦ [(1 - smoothTransition t) z_0 : z']`:
  let s : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition t
  have hs_0 : s 0 = 1 := by simp [s, Real.smoothTransition.zero]
  have hs_1 : s 1 = 0 := by simp [s, Real.smoothTransition.one]
  have hs_nn : ∀ t, 0 ≤ s t := fun t ↦ by dsimp only [s]; linarith [Real.smoothTransition.le_one t]
  have hs_le1 : ∀ t, s t ≤ 1 := fun t ↦ by dsimp only [s]; linarith [Real.smoothTransition.nonneg t]
  have hs_cd : ContDiff ℝ ∞ s := contDiff_const.sub Real.smoothTransition.contDiff
  have hH_ne : ∀ (t : ℝ) (x : U_ρ),
      Function.update ((eH_N x.val).rep) 0 ((s t : ℂ) * ((eH_N x.val).rep 0)) ≠ 0 := by
    intro t x h0
    apply hrep_succ x; ext k
    have := congrFun h0 k.succ
    simpa [Function.update_of_ne (Fin.succ_ne_zero k)] using this
  have hH_mem : ∀ (t : ℝ) (x : U_ρ),
      cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ
        (Function.update ((eH_N x.val).rep) 0 ((s t : ℂ) * ((eH_N x.val).rep 0)))
        (hH_ne t x)) ∈ U_ρ := by
    intro t x
    rw [projSpace_mem_complBall_iff hρ]
    let v := (eH_N x.val).rep
    let v' := Function.update v 0 ((s t : ℂ) * v 0)
    by_cases h0 : (s t : ℂ) * v 0 = 0
    · left
      change (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v' _)).toSchemePoint ∉
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X 0)
      intro hmem
      exact hmem ((mem_toSchemePoint_cpnToProj_iff v' _ (mem_projGrading_X N 0)).mpr (by
        rw [evalProjRing_X]; simp [v', h0]; rfl))
    · right
      have hst_ne : s t ≠ 0 := fun h ↦ h0 (by simp [h])
      have hst_pos : 0 < s t := lt_of_le_of_ne (hs_nn t) hst_ne.symm
      have hv0_ne : v 0 ≠ 0 := fun h ↦ h0 (by simp [h])
      have hx_in0 : x.val ∈ projChartSet.{u} N 0 := by
        have hx_eq : x.val = cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v
            (eH_N x.val).rep_ne_zero) := by
          rw [Projectivization.mk_rep]; exact (eH_N.symm_apply_apply x.val).symm
        rw [hx_eq]
        intro hmem
        exact hv0_ne (by
          have := (mem_toSchemePoint_cpnToProj_iff v _ (mem_projGrading_X N 0)).mp hmem
          rw [evalProjRing_X] at this; exact congrArg ULift.down this)
      have hx_gt : ρ < ‖projSpaceOpenChart.{u} N 0 x.val‖ :=
        ((projSpace_mem_complBall_iff hρ x.val).mp x.prop).resolve_left (not_not.mpr hx_in0)
      have hchart_x : (projSpaceOpenChart.{u} N 0).symm (projSpaceOpenChart.{u} N 0 x.val) =
          x.val := (projSpaceOpenChart.{u} N 0).left_inv hx_in0
      let w0 := projSpaceOpenChart.{u} N 0 x.val
      have hv_prop : Projectivization.mk ℂ v (eH_N x.val).rep_ne_zero =
          Projectivization.mk ℂ (Fin.insertNth 0 (1 : ℂ) w0) (fun h ↦ by
            have := congrFun h 0; simp at this) := by
        apply eH_N.symm.injective
        rw [Projectivization.mk_rep, eH_N.symm_apply_apply]
        exact hchart_x.symm
      rw [Projectivization.mk_eq_mk_iff] at hv_prop
      obtain ⟨a, ha⟩ := hv_prop
      have hv'_eq : Projectivization.mk ℂ v' (hH_ne t x) =
          Projectivization.mk ℂ (Fin.insertNth 0 (1 : ℂ) (((s t : ℂ)⁻¹) • w0)) (fun h ↦ by
            have := congrFun h 0; simp at this) := by
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 ((s t : ℂ) * (a : ℂ)) (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr hst_ne) a.ne_zero), ?_⟩
        ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
        · have h0a := congrFun ha 0
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.insertNth_apply_same,
            mul_one] at h0a
          simp only [v', Function.update_self, Pi.smul_apply, Units.smul_def, smul_eq_mul,
            Fin.insertNth_apply_same, mul_one, Units.val_mk0, ← h0a]
        · have hja := congrFun ha j.succ
          have hsj : j.succ = (0 : Fin (N + 1)).succAbove j := rfl
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hsj,
            Fin.insertNth_apply_succAbove] at hja
          have hupd : v' j.succ = v j.succ := Function.update_of_ne (Fin.succ_ne_zero j) _ _
          rw [hupd, hsj]
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
            Fin.insertNth_apply_succAbove, Units.val_mk0]
          have hneC : (s t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst_ne
          rw [← hja]; field_simp [hneC]
      rw [hv'_eq, ← projSpaceOpenChart_symm_apply,
        (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _), norm_smul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hst_pos.le]
      have hge1 : 1 ≤ (s t)⁻¹ := (one_le_inv₀ hst_pos).mpr (hs_le1 t)
      calc ρ < ‖w0‖ := hx_gt
        _ = 1 * ‖w0‖ := (one_mul _).symm
        _ ≤ (s t)⁻¹ * ‖w0‖ := mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
  let HFun : ℝ × U_ρ → U_ρ := fun p ↦
    ⟨cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ
      (Function.update ((eH_N p.2.val).rep) 0 ((s p.1 : ℂ) * ((eH_N p.2.val).rep 0)))
      (hH_ne p.1 p.2)), hH_mem p.1 p.2⟩
  have hH_chart : ∀ (j : Fin N) (t : ℝ) (w : Fin N → ℂ)
      (hw : (projSpaceOpenChart.{u} N j.succ).symm w ∈ U_ρ),
      (HFun (t, ⟨(projSpaceOpenChart.{u} N j.succ).symm w, hw⟩)).val =
        (projSpaceOpenChart.{u} N j.succ).symm (Function.update w 0 ((s t : ℂ) * w 0)) := by
    intro j t w hw
    dsimp only [HFun]
    rw [projSpaceOpenChart_symm_apply (w := Function.update w 0 ((s t : ℂ) * w 0))]
    congr 1
    let v := Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w
    have hv : v ≠ 0 := fun h0 ↦ by have := congrFun h0 j.succ; simp [v] at this
    have hmk : Projectivization.mk ℂ ((eH_N ((projSpaceOpenChart.{u} N j.succ).symm w)).rep)
        (eH_N _).rep_ne_zero = Projectivization.mk ℂ v hv := by
      rw [Projectivization.mk_rep, projSpaceOpenChart_symm_apply]
      exact eH_N.apply_symm_apply (Projectivization.mk ℂ v hv)
    rw [Projectivization.mk_eq_mk_iff] at hmk
    obtain ⟨a, ha⟩ := hmk
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨a, ?_⟩
    ext k; refine Fin.cases ?_ (fun r ↦ ?_) k
    · have h0a := congrFun ha 0
      simp only [v, Pi.smul_apply, Units.smul_def, smul_eq_mul,
        show (0 : Fin (N + 1)) = j.succ.succAbove 0 from rfl,
        Fin.insertNth_apply_succAbove] at h0a ⊢
      simp only [Function.update_self, ← h0a]; ring
    · have hra := congrFun ha r.succ
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
        Function.update_of_ne (Fin.succ_ne_zero r)] at hra ⊢
      rw [← hra]
      by_cases hrj : r.succ = j.succ
      · rw [hrj]; simp [v]
      · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hrj
        have hr'_ne : r' ≠ 0 := fun h0 ↦ Fin.succ_ne_zero r (by rw [← hr', h0]; rfl)
        rw [← hr']; simp [v, Function.update_of_ne hr'_ne]
  have hi_cont : Continuous iFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x ↦ ?_) _
    obtain ⟨j, hj⟩ : ∃ j : Fin N, x ∈ (projSpaceOpenChart.{u} p' j).source := by
      let q := eH_prev x
      have ⟨j, hj⟩ : ∃ j : Fin N, q.rep j ≠ 0 := by
        by_contra h; push Not at h; exact q.rep_ne_zero (funext h)
      refine ⟨j, ?_⟩
      have hx : x = cpnToProjComplexPoints.{u} p' (Projectivization.mk ℂ q.rep q.rep_ne_zero) := by
        rw [Projectivization.mk_rep]; exact (eH_prev.symm_apply_apply x).symm
      rw [hx]; intro hmem
      exact hj (by
        have := (mem_toSchemePoint_cpnToProj_iff q.rep q.rep_ne_zero
          (mem_projGrading_X p' j)).mp hmem
        rw [evalProjRing_X] at this; exact congrArg ULift.down this)
    let consZeroChartLM : (Fin p' → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
      { toFun := fun u ↦ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u
        map_add' := fun u v ↦ by ext k; refine Fin.cases (by simp) (fun r ↦ by simp) k
        map_smul' := fun c u ↦ by ext k; refine Fin.cases (by simp) (fun r ↦ by simp) k }
    have hcons_c : Continuous (fun u : Fin p' → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u) :=
      LinearMap.continuous_of_finiteDimensional consZeroChartLM
    have hloc : ContinuousAt
        (fun y ↦ (projSpaceOpenChart.{u} N j.succ).symm
          (Fin.cons (0 : ℂ) (projSpaceOpenChart.{u} p' j y))) x :=
      ((projSpaceOpenChart.{u} N j.succ).continuousOn_symm.continuousAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).comp
        (hcons_c.continuousAt.comp
          ((projSpaceOpenChart.{u} p' j).continuousOn.continuousAt
            ((projSpaceOpenChart.{u} p' j).open_source.mem_nhds hj)))
    refine hloc.congr ?_
    filter_upwards [(projSpaceOpenChart.{u} p' j).open_source.mem_nhds hj] with y hy
    change _ = (iFun y).val
    rw [← hi_chart j (projSpaceOpenChart.{u} p' j y), (projSpaceOpenChart.{u} p' j).left_inv hy]
  have hr_cont : Continuous rFun := by
    rw [continuous_iff_continuousAt]; intro x
    obtain ⟨j, hj⟩ := projSpaceComplBall_mem_succ_chart hρ x
    have hopen : IsOpen ((Subtype.val : U_ρ → P_N) ⁻¹' (projSpaceOpenChart.{u} N j.succ).source) :=
      (projSpaceOpenChart.{u} N j.succ).open_source.preimage continuous_subtypeVal
    have hsucc_c : Continuous (fun w : Fin N → ℂ ↦ w ∘ Fin.succ) :=
      continuous_pi fun r : Fin p' ↦ continuous_apply r.succ
    have hloc : ContinuousAt
        (fun y : U_ρ ↦ (projSpaceOpenChart.{u} p' j).symm
          (projSpaceOpenChart.{u} N j.succ y.val ∘ Fin.succ)) x :=
      ((projSpaceOpenChart.{u} p' j).continuousOn_symm.continuousAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).comp
        (hsucc_c.continuousAt.comp
          (((projSpaceOpenChart.{u} N j.succ).continuousOn.continuousAt
            ((projSpaceOpenChart.{u} N j.succ).open_source.mem_nhds hj)).comp
            continuous_subtypeVal.continuousAt))
    refine hloc.congr ?_
    filter_upwards [hopen.mem_nhds hj] with y hy
    have hinv : (projSpaceOpenChart.{u} N j.succ).symm (projSpaceOpenChart.{u} N j.succ y.val) =
        y.val := (projSpaceOpenChart.{u} N j.succ).left_inv hy
    have hw : (projSpaceOpenChart.{u} N j.succ).symm (projSpaceOpenChart.{u} N j.succ y.val) ∈
        U_ρ := hinv.symm ▸ y.prop
    rw [← hr_chart j (projSpaceOpenChart.{u} N j.succ y.val) hw]
    congr 1; exact Subtype.ext hinv
  have hH_cont : Continuous HFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun ⟨t, x⟩ ↦ ?_) _
    obtain ⟨j, hj⟩ := projSpaceComplBall_mem_succ_chart hρ x
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ
        ((Subtype.val : U_ρ → P_N) ⁻¹' (projSpaceOpenChart.{u} N j.succ).source)) :=
      isOpen_univ.prod
        ((projSpaceOpenChart.{u} N j.succ).open_source.preimage continuous_subtypeVal)
    have hupd : Continuous (fun q : ℝ × (Fin N → ℂ) ↦
        Function.update q.2 0 ((s q.1 : ℂ) * q.2 0)) :=
      continuous_pi fun k ↦ by
        by_cases hk : k = 0
        · subst hk; simp only [Function.update_self]
          exact (Complex.continuous_ofReal.comp (hs_cd.continuous.comp continuous_fst)).mul
            ((continuous_apply 0).comp continuous_snd)
        · simp only [Function.update_of_ne hk]; exact (continuous_apply k).comp continuous_snd
    have h_snd : ContinuousAt (fun p : ℝ × U_ρ ↦ p.2.val) (t, x) :=
      (continuous_subtypeVal.comp continuous_snd).continuousAt
    have h_comp : ContinuousAt (fun p : ℝ × U_ρ ↦ projSpaceOpenChart.{u} N j.succ p.2.val) (t, x) :=
      ContinuousAt.comp (g := projSpaceOpenChart.{u} N j.succ) (f := fun p : ℝ × U_ρ ↦ p.2.val)
        (x := (t, x))
        ((projSpaceOpenChart.{u} N j.succ).continuousOn.continuousAt
          ((projSpaceOpenChart.{u} N j.succ).open_source.mem_nhds hj)) h_snd
    have hloc : ContinuousAt
        (fun p : ℝ × U_ρ ↦ (projSpaceOpenChart.{u} N j.succ).symm
          (Function.update (projSpaceOpenChart.{u} N j.succ p.2.val) 0
            ((s p.1 : ℂ) * projSpaceOpenChart.{u} N j.succ p.2.val 0))) (t, x) :=
      ((projSpaceOpenChart.{u} N j.succ).continuousOn_symm.continuousAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).comp
        (hupd.continuousAt.comp (continuousAt_fst.prodMk h_comp))
    refine hloc.congr ?_
    filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t, hj⟩] with p hp
    have hinv : (projSpaceOpenChart.{u} N j.succ).symm
        (projSpaceOpenChart.{u} N j.succ p.2.val) = p.2.val :=
      (projSpaceOpenChart.{u} N j.succ).left_inv hp.2
    have hw : (projSpaceOpenChart.{u} N j.succ).symm
        (projSpaceOpenChart.{u} N j.succ p.2.val) ∈ U_ρ := hinv.symm ▸ p.2.prop
    change _ = (HFun p).val
    rw [← hH_chart j p.1 (projSpaceOpenChart.{u} N j.succ p.2.val) hw]
    exact congrArg (fun q : ℝ × U_ρ ↦ (HFun q).val) (Prod.ext rfl (Subtype.ext hinv))
  have hchart_mem_N : ∀ j : Fin (N + 1),
      projSpaceOpenChart.{u} N j ∈ atlas (Fin N → ℂ) P_N := fun j ↦ ⟨j, rfl⟩
  have hchart_mem_prev : ∀ j : Fin (p' + 1),
      projSpaceOpenChart.{u} p' j ∈ atlas (Fin p' → ℂ) P_prev := fun j ↦ ⟨j, rfl⟩
  let iMap : RealSmoothMap (Fin p' → ℂ) (Fin N → ℂ) P_prev U_ρ :=
    RealSmoothMap.ofLocalChart iFun hi_cont fun x ↦ by
      obtain ⟨j, hj⟩ : ∃ j : Fin N, x ∈ (projSpaceOpenChart.{u} p' j).source := by
        let q := eH_prev x
        have ⟨j, hj⟩ : ∃ j : Fin N, q.rep j ≠ 0 := by
          by_contra h; push Not at h; exact q.rep_ne_zero (funext h)
        refine ⟨j, ?_⟩
        have hx : x = cpnToProjComplexPoints.{u} p'
            (Projectivization.mk ℂ q.rep q.rep_ne_zero) := by
          rw [Projectivization.mk_rep]; exact (eH_prev.symm_apply_apply x).symm
        rw [hx]; intro hmem
        exact hj (by
          have := (mem_toSchemePoint_cpnToProj_iff q.rep q.rep_ne_zero
            (mem_projGrading_X p' j)).mp hmem
          rw [evalProjRing_X] at this; exact congrArg ULift.down this)
      let e₁ := projSpaceOpenChart.{u} p' j
      let e₂ := chartAt (Fin N → ℂ) (iFun x)
      let eM := chartAt (Fin N → ℂ) (iFun x).val
      refine ⟨e₁, hchart_mem_prev j, e₂, chart_mem_atlas _ (iFun x), hj, mem_chart_source _ _, ?_⟩
      have hsrc : Fin.cons (0 : ℂ) (e₁ x) ∈
          ((projSpaceOpenChart.{u} N j.succ).symm.trans eM).source := by
        refine ⟨Set.mem_univ _, ?_⟩
        change (projSpaceOpenChart.{u} N j.succ).symm (Fin.cons 0 (e₁ x)) ∈ eM.source
        rw [← hi_chart j (e₁ x), e₁.left_inv hj]; exact mem_chart_source _ _
      have htr : ContDiffAt ℝ ∞ ((projSpaceOpenChart.{u} N j.succ).symm.trans eM)
          (Fin.cons 0 (e₁ x)) :=
        (realChartTransition_contDiffOn (hchart_mem_N j.succ) (chart_mem_atlas _ _)).contDiffAt
          (((projSpaceOpenChart.{u} N j.succ).symm.trans eM).open_source.mem_nhds hsrc)
      let consZeroChartLM : (Fin p' → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
        { toFun := fun u ↦ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u
          map_add' := fun u v ↦ by ext k; refine Fin.cases (by simp) (fun r ↦ by simp) k
          map_smul' := fun c u ↦ by ext k; refine Fin.cases (by simp) (fun r ↦ by simp) k }
      have hcons_cd : ContDiff ℝ ∞ (fun u : Fin p' → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u) :=
        (consZeroChartLM.toContinuousLinearMap.restrictScalars ℝ).contDiff
      have hev : (e₂ ∘ iFun ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
          (((projSpaceOpenChart.{u} N j.succ).symm.trans eM) ∘
            (fun u : Fin p' → ℂ ↦ Fin.cons 0 u)) := by
        filter_upwards [Filter.univ_mem] with u _
        change eM (iFun (e₁.symm u)).val =
          eM ((projSpaceOpenChart.{u} N j.succ).symm (Fin.cons 0 u))
        rw [hi_chart j u]
      exact (htr.comp (e₁ x) hcons_cd.contDiffAt).congr_of_eventuallyEq hev
  let rMap : RealSmoothMap (Fin N → ℂ) (Fin p' → ℂ) U_ρ P_prev :=
    RealSmoothMap.ofLocalChart rFun hr_cont fun x ↦ by
      obtain ⟨j, hj⟩ := projSpaceComplBall_mem_succ_chart hρ x
      let e₁ := chartAt (Fin N → ℂ) x
      let eM := chartAt (Fin N → ℂ) x.val
      let e₂ := projSpaceOpenChart.{u} p' j
      have hx₂ : rFun x ∈ e₂.source := by
        have hinv : (projSpaceOpenChart.{u} N j.succ).symm (projSpaceOpenChart.{u} N j.succ x.val) =
            x.val := (projSpaceOpenChart.{u} N j.succ).left_inv hj
        have hw : (projSpaceOpenChart.{u} N j.succ).symm (projSpaceOpenChart.{u} N j.succ x.val) ∈
            U_ρ := hinv.symm ▸ x.prop
        have h1 : rFun x = e₂.symm (projSpaceOpenChart.{u} N j.succ x.val ∘ Fin.succ) := by
          rw [← hr_chart j _ hw]; congr 1; exact Subtype.ext hinv.symm
        rw [h1]; exact e₂.map_target (Set.mem_univ _)
      refine ⟨e₁, chart_mem_atlas _ x, e₂, hchart_mem_prev j, mem_chart_source _ x, hx₂, ?_⟩
      have hsrc : e₁ x ∈ (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).source := by
        refine ⟨eM.map_source (mem_chart_source _ x.val), ?_⟩
        change eM.symm (eM x.val) ∈ (projSpaceOpenChart.{u} N j.succ).source
        rw [eM.left_inv (mem_chart_source _ x.val)]; exact hj
      have htr : ContDiffAt ℝ ∞ (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)) (e₁ x) :=
        (realChartTransition_contDiffOn (chart_mem_atlas _ _) (hchart_mem_N j.succ)).contDiffAt
          ((eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).open_source.mem_nhds hsrc)
      have hsucc_cd : ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦ w ∘ Fin.succ) :=
        contDiff_pi.mpr fun r ↦ contDiff_apply ℝ _ r.succ
      have hopen : IsOpen (e₁.target ∩ (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).source) :=
        e₁.open_target.inter (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).open_source
      have hev : (e₂ ∘ rFun ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
          ((fun w : Fin N → ℂ ↦ w ∘ Fin.succ) ∘
            (eM.symm.trans (projSpaceOpenChart.{u} N j.succ))) := by
        filter_upwards [hopen.mem_nhds ⟨e₁.map_source (mem_chart_source _ x), hsrc⟩] with w hw
        have hval : (e₁.symm w).val = eM.symm w := eM.subtypeRestr_symm_apply ⟨x⟩ hw.1
        have hjsrc : eM.symm w ∈ (projSpaceOpenChart.{u} N j.succ).source := hw.2.2
        have hinv : (projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ (eM.symm w)) = (e₁.symm w).val := by
          rw [hval, (projSpaceOpenChart.{u} N j.succ).left_inv hjsrc]
        have hmem : (projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ (eM.symm w)) ∈ U_ρ := hinv ▸ (e₁.symm w).prop
        have hsub : e₁.symm w = ⟨(projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ (eM.symm w)), hmem⟩ := Subtype.ext hinv.symm
        change e₂ (rFun (e₁.symm w)) = projSpaceOpenChart.{u} N j.succ (eM.symm w) ∘ Fin.succ
        rw [hsub, hr_chart j _ hmem, e₂.right_inv (Set.mem_univ _)]
      exact (hsucc_cd.contDiffAt.comp (e₁ x) htr).congr_of_eventuallyEq hev
  letI := realProdChartedSpace ℝ (Fin N → ℂ) ℝ U_ρ
  letI := isManifold_real_prod ℝ (Fin N → ℂ) ℝ U_ρ
  let HMap : RealSmoothMap (ℝ × (Fin N → ℂ)) (Fin N → ℂ) (ℝ × U_ρ) U_ρ :=
    RealSmoothMap.ofLocalChart HFun hH_cont fun p ↦ by
      obtain ⟨j, hj⟩ := projSpaceComplBall_mem_succ_chart hρ p.2
      let eU := chartAt (Fin N → ℂ) p.2
      let eM := chartAt (Fin N → ℂ) p.2.val
      let e₂ := chartAt (Fin N → ℂ) (HFun p)
      let eM₂ := chartAt (Fin N → ℂ) (HFun p).val
      let e₁ := (OpenPartialHomeomorph.refl ℝ).prod eU
      refine ⟨e₁, prodChart_refl_mem_atlas (chart_mem_atlas _ p.2), e₂, chart_mem_atlas _ _,
        ⟨Set.mem_univ _, mem_chart_source _ p.2⟩, mem_chart_source _ _, ?_⟩
      have hsrc1 : eU p.2 ∈ (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).source := by
        refine ⟨eM.map_source (mem_chart_source _ p.2.val), ?_⟩
        change eM.symm (eM p.2.val) ∈ (projSpaceOpenChart.{u} N j.succ).source
        rw [eM.left_inv (mem_chart_source _ p.2.val)]; exact hj
      have htr1 : ContDiffAt ℝ ∞ (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)) (eU p.2) :=
        (realChartTransition_contDiffOn (chart_mem_atlas _ _) (hchart_mem_N j.succ)).contDiffAt
          ((eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).open_source.mem_nhds hsrc1)
      let upd : ℝ × (Fin N → ℂ) → Fin N → ℂ := fun q ↦
        Function.update q.2 0 ((s q.1 : ℂ) * q.2 0)
      have hupd_cd : ContDiff ℝ ∞ upd :=
        contDiff_pi.mpr fun k ↦ by
          by_cases hk : k = 0
          · subst hk; simp only [upd, Function.update_self]
            exact (Complex.ofRealCLM.contDiff.comp (hs_cd.comp contDiff_fst)).mul
              ((contDiff_apply ℝ _ 0).comp contDiff_snd)
          · simp only [upd, Function.update_of_ne hk]
            exact (contDiff_apply ℝ _ k).comp contDiff_snd
      have hsrc2 : upd (p.1, projSpaceOpenChart.{u} N j.succ p.2.val) ∈
          ((projSpaceOpenChart.{u} N j.succ).symm.trans eM₂).source := by
        refine ⟨Set.mem_univ _, ?_⟩
        change (projSpaceOpenChart.{u} N j.succ).symm (upd (p.1, _)) ∈ eM₂.source
        have hinv : (projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ p.2.val) =
            p.2.val := (projSpaceOpenChart.{u} N j.succ).left_inv hj
        have hw : (projSpaceOpenChart.{u} N j.succ).symm (projSpaceOpenChart.{u} N j.succ p.2.val) ∈
            U_ρ := hinv.symm ▸ p.2.prop
        have hsub : p = (p.1, ⟨(projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ p.2.val), hw⟩) :=
          Prod.ext rfl (Subtype.ext hinv.symm)
        have hEq : (HFun p).val = (projSpaceOpenChart.{u} N j.succ).symm
            (upd (p.1, projSpaceOpenChart.{u} N j.succ p.2.val)) := by
          conv_lhs => rw [hsub]
          exact hH_chart j p.1 (projSpaceOpenChart.{u} N j.succ p.2.val) hw
        rw [← hEq]; exact mem_chart_source _ _
      have htr2 : ContDiffAt ℝ ∞ ((projSpaceOpenChart.{u} N j.succ).symm.trans eM₂)
          (upd (p.1, (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)) (eU p.2))) := by
        have hpt : (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)) (eU p.2) =
            projSpaceOpenChart.{u} N j.succ p.2.val := by
          change projSpaceOpenChart.{u} N j.succ (eM.symm (eM p.2.val)) = _
          rw [eM.left_inv (mem_chart_source _ p.2.val)]
        rw [hpt]
        exact (realChartTransition_contDiffOn (hchart_mem_N j.succ)
          (chart_mem_atlas _ _)).contDiffAt
          (((projSpaceOpenChart.{u} N j.succ).symm.trans eM₂).open_source.mem_nhds hsrc2)
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ
          (eU.target ∩ (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).source)) :=
        isOpen_univ.prod (eU.open_target.inter
          (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)).open_source)
      have hev : (e₂ ∘ HFun ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)]
          (fun q : ℝ × (Fin N → ℂ) ↦ ((projSpaceOpenChart.{u} N j.succ).symm.trans eM₂)
            (upd (q.1, (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)) q.2))) := by
        filter_upwards [hopen.mem_nhds ⟨Set.mem_univ _, eU.map_source (mem_chart_source _ p.2),
          hsrc1⟩] with q hq
        have hval : (eU.symm q.2).val = eM.symm q.2 := eM.subtypeRestr_symm_apply ⟨p.2⟩ hq.2.1
        have hjsrc : eM.symm q.2 ∈ (projSpaceOpenChart.{u} N j.succ).source := hq.2.2.2
        have hinv : (projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ (eM.symm q.2)) = (eU.symm q.2).val := by
          rw [hval, (projSpaceOpenChart.{u} N j.succ).left_inv hjsrc]
        have hmem : (projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ (eM.symm q.2)) ∈ U_ρ := hinv ▸ (eU.symm q.2).prop
        have hsub : eU.symm q.2 = ⟨(projSpaceOpenChart.{u} N j.succ).symm
            (projSpaceOpenChart.{u} N j.succ (eM.symm q.2)), hmem⟩ := Subtype.ext hinv.symm
        change eM₂ (HFun (q.1, eU.symm q.2)).val = eM₂ _
        rw [hsub, hH_chart j q.1 _ hmem]; rfl
      have hcd_comp : ContDiffAt ℝ ∞
          (fun q : ℝ × (Fin N → ℂ) ↦ ((projSpaceOpenChart.{u} N j.succ).symm.trans eM₂)
            (upd (q.1, (eM.symm.trans (projSpaceOpenChart.{u} N j.succ)) q.2))) (e₁ p) :=
        htr2.comp (e₁ p) (hupd_cd.contDiffAt.comp (e₁ p)
          (contDiffAt_fst.prodMk (htr1.comp (e₁ p) contDiffAt_snd)))
      exact hcd_comp.congr_of_eventuallyEq hev
  have hri : ∀ x : P_prev, rFun (iFun x) = x := fun x ↦ by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, x ∈ (projSpaceOpenChart.{u} p' j).source := by
      let q := eH_prev x
      have ⟨j, hj⟩ : ∃ j : Fin N, q.rep j ≠ 0 := by
        by_contra h; push Not at h; exact q.rep_ne_zero (funext h)
      refine ⟨j, ?_⟩
      have hx : x = cpnToProjComplexPoints.{u} p' (Projectivization.mk ℂ q.rep q.rep_ne_zero) := by
        rw [Projectivization.mk_rep]; exact (eH_prev.symm_apply_apply x).symm
      rw [hx]; intro hmem
      exact hj (by
        have := (mem_toSchemePoint_cpnToProj_iff q.rep q.rep_ne_zero
          (mem_projGrading_X p' j)).mp hmem
        rw [evalProjRing_X] at this; exact congrArg ULift.down this)
    have hx_eq : x = (projSpaceOpenChart.{u} p' j).symm (projSpaceOpenChart.{u} p' j x) :=
      ((projSpaceOpenChart.{u} p' j).left_inv hj).symm
    conv_lhs => rw [hx_eq]
    have hval := hi_chart j (projSpaceOpenChart.{u} p' j x)
    have hmem : (projSpaceOpenChart.{u} N j.succ).symm
        (Fin.cons 0 (projSpaceOpenChart.{u} p' j x)) ∈ U_ρ := hval ▸ (iFun _).prop
    have hsub : iFun ((projSpaceOpenChart.{u} p' j).symm (projSpaceOpenChart.{u} p' j x)) =
        ⟨(projSpaceOpenChart.{u} N j.succ).symm (Fin.cons 0 (projSpaceOpenChart.{u} p' j x)),
          hmem⟩ := Subtype.ext hval
    rw [hsub, hr_chart j _ hmem]
    have hcomp : Fin.cons (0 : ℂ) (projSpaceOpenChart.{u} p' j x) ∘ Fin.succ =
        projSpaceOpenChart.{u} p' j x := funext fun r ↦ rfl
    rw [hcomp, (projSpaceOpenChart.{u} p' j).left_inv hj]
  have hH0 : ∀ x : U_ρ, HFun (0, x) = x := fun x ↦ by
    apply Subtype.ext; dsimp only [HFun]
    have hv : Function.update ((eH_N x.val).rep) 0 ((s 0 : ℂ) * (eH_N x.val).rep 0) =
        (eH_N x.val).rep := by
      rw [hs_0, Complex.ofReal_one, one_mul, Function.update_eq_self]
    have hmk : Projectivization.mk ℂ
        (Function.update ((eH_N x.val).rep) 0 ((s 0 : ℂ) * (eH_N x.val).rep 0)) (hH_ne 0 x) =
        Projectivization.mk ℂ (eH_N x.val).rep (eH_N x.val).rep_ne_zero := by congr 1
    rw [hmk, Projectivization.mk_rep]
    exact eH_N.symm_apply_apply x.val
  have hH1 : ∀ x : U_ρ, HFun (1, x) = iFun (rFun x) := fun x ↦ by
    apply Subtype.ext; dsimp only [HFun, iFun, rFun]
    change cpnToProjComplexPoints.{u} N _ =
      cpnToProjComplexPoints.{u} N (iRaw (eH_prev (eH_prev.symm _)))
    rw [eH_prev.apply_symm_apply]
    congr 1; dsimp only [iRaw]; rw [Projectivization.map_mk]
    congr 1; ext k; refine Fin.cases ?_ (fun r ↦ ?_) k
    · simp [consZeroLM, hs_1]
    · simp [consZeroLM]
  exact
    { toFun := iMap
      invFun := rMap
      left_inv :=
        { homotopy :=
            letI := realProdChartedSpace ℝ (Fin p' → ℂ) ℝ P_prev
            letI := isManifold_real_prod ℝ (Fin p' → ℂ) ℝ P_prev
            RealSmoothMap.ofLocalChart (fun q : ℝ × P_prev ↦ q.2) continuous_snd fun q ↦ by
              let e := chartAt (Fin p' → ℂ) q.2
              refine ⟨(OpenPartialHomeomorph.refl ℝ).prod e,
                prodChart_refl_mem_atlas (chart_mem_atlas _ _), e, chart_mem_atlas _ _,
                ⟨Set.mem_univ _, mem_chart_source _ _⟩, mem_chart_source _ _, ?_⟩
              have hev : (e ∘ (fun y : ℝ × P_prev ↦ y.2) ∘
                  ((OpenPartialHomeomorph.refl ℝ).prod e).symm) =ᶠ[𝓝 (q.1, e q.2)] Prod.snd := by
                filter_upwards [isOpen_univ.prod e.open_target |>.mem_nhds
                  ⟨Set.mem_univ _, e.map_source (mem_chart_source _ _)⟩] with z hz
                exact e.right_inv hz.2
              exact contDiffAt_snd.congr_of_eventuallyEq hev
          map_zero := fun x ↦ (hri x).symm
          map_one := fun _ ↦ rfl }
      right_inv :=
        { homotopy :=
            letI := realProdChartedSpace ℝ (Fin N → ℂ) ℝ U_ρ
            letI := isManifold_real_prod ℝ (Fin N → ℂ) ℝ U_ρ
            HMap.comp (RealSmoothMap.ofLocalChart (fun q : ℝ × U_ρ ↦ (1 - q.1, q.2))
              ((continuous_const.sub continuous_fst).prodMk continuous_snd) fun q ↦ by
                let e := chartAt (Fin N → ℂ) q.2
                let ep := (OpenPartialHomeomorph.refl ℝ).prod e
                refine ⟨ep, prodChart_refl_mem_atlas (chart_mem_atlas _ _),
                  ep, prodChart_refl_mem_atlas (chart_mem_atlas _ _),
                  ⟨Set.mem_univ _, mem_chart_source _ _⟩,
                  ⟨Set.mem_univ _, mem_chart_source _ _⟩, ?_⟩
                have hev : (ep ∘ (fun y : ℝ × U_ρ ↦ (1 - y.1, y.2)) ∘ ep.symm) =ᶠ[𝓝 (ep q)]
                    (fun z : ℝ × (Fin N → ℂ) ↦ (1 - z.1, z.2)) := by
                  filter_upwards [ep.open_target.mem_nhds (ep.map_source
                    ⟨Set.mem_univ _, mem_chart_source _ _⟩)] with z hz
                  exact Prod.ext rfl (e.right_inv hz.2)
                exact ((contDiffAt_const.sub contDiffAt_fst).prodMk
                  contDiffAt_snd).congr_of_eventuallyEq hev)
          map_zero := fun x ↦ by change HFun (1 - 0, x) = iFun (rFun x); rw [sub_zero]; exact hH1 x
          map_one := fun x ↦ by change HFun (1 - 1, x) = x; rw [sub_self]; exact hH0 x } }

/-- **Top-Degree Rational Trace Isomorphism on `ℙ^p_ℂ`**:
`smoothProjective_canonicalTraceTop : H^{2p}_{sing}(ℙ^p_ℂ(ℂ), ℚ) ≃ₗ[ℚ] ℚ` for ALL `p : ℕ`! -/
lemma projSpace_topTraceEquiv_bijective (p : ℕ) :
    Function.Bijective
      (smoothProjective_canonicalTraceTop (d := p) (toSpecC := projSpaceToSpecC.{u} p)) := by
  let tr := smoothProjective_canonicalTraceTop (d := p) (toSpecC := projSpaceToSpecC.{u} p)
  have hsurj : Function.Surjective tr := by
    have hne : tr ≠ 0 := smoothProjective_canonicalTraceTop_ne_zero
    obtain ⟨v, hv⟩ : ∃ v, tr v ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
    intro q
    exact ⟨(q * (tr v)⁻¹) • v,
      by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  have hfin_sm : Module.finrank ℂ
      (SmoothSingularCohomology p (ComplexPoints (projSpaceToSpecC.{u} p)) (2 * p)) = 1 := by
    rw [projSpace_smoothSingularCohomology_finrank p (2 * p)]
    simp
  have hfin_C : Module.finrank ℂ (Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p))) =
      1 := by
    let e2 := LinearEquiv.ofBijective _ (projSpace_singularToSmoothSingular_bijective.{u} p (2 * p))
    exact e2.finrank_eq.trans hfin_sm
  have hfin_Q : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p)) =
      1 := by
    have hbc : Module.finrank ℂ (Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p))) =
        Module.finrank ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p)))
            (2 * p)) :=
      Module.finrank_baseChange
    exact hbc.symm.trans hfin_C
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p)) :=
    Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective tr := by
    have hdim : Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p)) =
        Module.finrank ℚ ℚ := by rw [hfin_Q, Module.finrank_self]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

def projSpace_topTraceEquiv (p : ℕ) :
    RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p) ≃ₗ[ℚ]
      ℚ :=
  LinearEquiv.ofBijective
    (smoothProjective_canonicalTraceTop (d := p) (toSpecC := projSpaceToSpecC.{u} p))
    (projSpace_topTraceEquiv_bijective.{u} p)

/-- **Excision & Pair Isomorphism `H^{2p}(B(0, r), B(0, r) \ K_ρ) ≃ H^{2p}(ℙ^p_ℂ)`**
for `ℚ`-singular and `ℂ`-smooth-singular cohomology, for every `p ≥ 1`, `0 < r`, `0 ≤ ρ < r`. -/
private def uliftBallToProjSpaceSmoothMap (p : ℕ) (r : ℝ) :
    letI := isManifold_real_infty p (ULift.{u} (Fin p → ℂ))
    letI := isManifold_real_infty p (ComplexPoints (projSpaceToSpecC.{u} p))
    RealSmoothMap (Fin p → ℂ) (Fin p → ℂ) (uliftBall.{u} p r)
      (ComplexPoints (projSpaceToSpecC.{u} p)) :=
  let _ := isManifold_real_infty p (ULift.{u} (Fin p → ℂ))
  let _ := isManifold_real_infty p (ComplexPoints (projSpaceToSpecC.{u} p))
  RealSmoothMap.ofLocalChart (fun x ↦ (projSpaceOpenChart.{u} p 0).symm x.val.down)
    (((projSpaceOpenChart.{u} p 0).continuousOn_symm.comp_continuous
      (continuous_uliftDown.comp continuous_subtypeVal) fun _ ↦ Set.mem_univ _))
    fun x ↦ by
      let e₁ := chartAt (Fin p → ℂ) x
      let e₂ := projSpaceOpenChart.{u} p 0
      have he₂ : e₂ ∈ atlas (Fin p → ℂ) (ComplexPoints (projSpaceToSpecC.{u} p)) := ⟨0, rfl⟩
      refine ⟨e₁, chart_mem_atlas _ x, e₂, he₂, mem_chart_source _ x,
        e₂.map_target (Set.mem_univ _), ?_⟩
      have hev : (e₂ ∘ (fun y : uliftBall.{u} p r ↦ e₂.symm y.val.down) ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
          id := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))] with w hw
        have hval : (e₁.symm w).val.down = w := e₁.right_inv hw
        change e₂ (e₂.symm (e₁.symm w).val.down) = w
        rw [hval, e₂.right_inv (Set.mem_univ w)]
      exact contDiffAt_id.congr_of_eventuallyEq hev

/-- Pair isomorphism `H^{2(p'+1)}(ℙ^{p'+1}_ℂ, ℙ^{p'+1}_ℂ \ K_ρ; ℚ) ≃ₗ[ℚ] H^{2(p'+1)}(ℙ^{p'+1}_ℂ; ℚ)`
and its `ℂ`-smooth-singular analogue, for ALL `p' : ℕ` and `0 ≤ ρ`! -/
lemma projSpaceRelComplBallEquivRat_bijective (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Function.Bijective
      (((contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativePairSES ℚ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).i.cohom (2 * (p' + 1))) := by
  let _ := isManifold_real_infty p' (ComplexPoints (projSpaceToSpecC.{u} p'))
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  let N := p' + 1
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let U_ρ := projSpaceComplBall.{u} N ρ
  let F := contSimplexFamily P_N
  let S := F.relativePairSES ℚ (U_ρ : Set P_N)
  let eHom := projSpaceComplBallHomotopyEquiv.{u} p' hρ
  have hvan1 : Subsingleton ((F.subsetCochainComplex ℚ (U_ρ : Set P_N)).H (2 * N - 1)) := by
    have hgt : 2 * p' < 2 * N - 1 := by omega
    have : Subsingleton (RationalSingularCohomology
        (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p'))) (2 * N - 1)) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt
        (d := p') (toSpecC := projSpaceToSpecC.{u} p') hgt
    have : Subsingleton (RationalSingularCohomology (TopCat.of U_ρ) (2 * N - 1)) :=
      (eHom.rationalSingularEquiv (2 * N - 1)).injective.subsingleton
    have : Subsingleton (((contSimplexFamily U_ρ).cochainComplex ℚ).H (2 * N - 1)) :=
      (contCohomEquivRationalSingular U_ρ (2 * N - 1)).injective.subsingleton
    have : Subsingleton (((F.restrictOpens U_ρ).cochainComplex ℚ).H (2 * N - 1)) := by
      let fwd : SimplexFamilyMap (contSimplexFamily U_ρ) (F.restrictOpens U_ρ) :=
        { toFun := id, continuous := continuous_id, map_mem := fun _ ↦ trivial }
      let bwd : SimplexFamilyMap (F.restrictOpens U_ρ) (contSimplexFamily U_ρ) :=
        { toFun := id, continuous := continuous_id, map_mem := fun _ ↦ trivial }
      exact (Function.LeftInverse.injective
        (f := (fwd.pullbackCochainHom ℚ).cohom (2 * N - 1))
        (g := (bwd.pullbackCochainHom ℚ).cohom (2 * N - 1))
        fun z ↦ by obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl).subsingleton
    exact (F.subsetOpensCohomEquiv ℚ U_ρ (2 * N - 1)).injective.subsingleton
  have hvan2 : Subsingleton ((F.subsetCochainComplex ℚ (U_ρ : Set P_N)).H (2 * N)) := by
    have hgt : 2 * p' < 2 * N := by omega
    have : Subsingleton (RationalSingularCohomology
        (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p'))) (2 * N)) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt
        (d := p') (toSpecC := projSpaceToSpecC.{u} p') hgt
    have : Subsingleton (RationalSingularCohomology (TopCat.of U_ρ) (2 * N)) :=
      (eHom.rationalSingularEquiv (2 * N)).injective.subsingleton
    have : Subsingleton (((contSimplexFamily U_ρ).cochainComplex ℚ).H (2 * N)) :=
      (contCohomEquivRationalSingular U_ρ (2 * N)).injective.subsingleton
    have : Subsingleton (((F.restrictOpens U_ρ).cochainComplex ℚ).H (2 * N)) := by
      let fwd : SimplexFamilyMap (contSimplexFamily U_ρ) (F.restrictOpens U_ρ) :=
        { toFun := id, continuous := continuous_id, map_mem := fun _ ↦ trivial }
      let bwd : SimplexFamilyMap (F.restrictOpens U_ρ) (contSimplexFamily U_ρ) :=
        { toFun := id, continuous := continuous_id, map_mem := fun _ ↦ trivial }
      exact (Function.LeftInverse.injective
        (f := (fwd.pullbackCochainHom ℚ).cohom (2 * N))
        (g := (bwd.pullbackCochainHom ℚ).cohom (2 * N))
        fun z ↦ by obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl).subsingleton
    exact (F.subsetOpensCohomEquiv ℚ U_ρ (2 * N)).injective.subsingleton
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx
    have hsucc : 2 * N = (2 * N - 1) + 1 := by omega
    have hδ : x ∈ LinearMap.range (S.δ (2 * N - 1)) := by
      have hx' : S.i.cohom ((2 * N - 1) + 1) (hsucc ▸ x) = 0 := by cases hsucc; exact hx
      have hmem := (S.exact_δ_i (2 * N - 1) (hsucc ▸ x)).mp hx'
      cases hsucc; exact hmem
    obtain ⟨y, hy⟩ := hδ
    rw [← hy, Subsingleton.elim y 0, map_zero]
  · intro y
    have hp0 : S.p.cohom (2 * N) y = 0 := Subsingleton.elim _ _
    exact (S.exact_i_p (2 * N) y).mp hp0

def projSpaceRelComplBallEquivRat (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℚ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} (p' + 1))))
        (2 * (p' + 1)) :=
  (LinearEquiv.ofBijective
    (((contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativePairSES ℚ
      (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).i.cohom (2 * (p' + 1)))
    (projSpaceRelComplBallEquivRat_bijective.{u} p' hρ)).trans
    (contCohomEquivRationalSingular (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      (2 * (p' + 1)))

private lemma projSpaceRelComplBallEquivSmooth_bijective (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    Function.Bijective
      (((smoothSimplexFamily (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativePairSES ℂ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).i.cohom (2 * (p' + 1))) := by
  have := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  have := isManifold_real_infty p' (ComplexPoints (projSpaceToSpecC.{u} p'))
  let N := p' + 1
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let U_ρ := projSpaceComplBall.{u} N ρ
  let F := smoothSimplexFamily (Fin N → ℂ) P_N
  let S := F.relativePairSES ℂ (U_ρ : Set P_N)
  let eHom := projSpaceComplBallHomotopyEquiv.{u} p' hρ
  have hvan_prev : ∀ k, 2 * p' < k →
      Subsingleton (RealSmoothSingularCohomology (Fin p' → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} p')) k) := fun k hk ↦ by
    have hsubQ := smoothProjective_rationalSingularCohomology_subsingleton_of_gt
      (d := p') (toSpecC := projSpaceToSpecC.{u} p') hk
    have hsubC : Subsingleton (Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p'))) k)) :=
      subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
    exact (LinearEquiv.ofBijective _ (projSpace_singularToSmoothSingular_bijective.{u} p'
      k)).symm.injective.subsingleton
  have hvan1 : Subsingleton ((F.subsetCochainComplex ℂ (U_ρ : Set P_N)).H (2 * N - 1)) := by
    have := hvan_prev (2 * N - 1) (by omega)
    have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) U_ρ (2 * N - 1)) :=
      (eHom.smoothSingularEquiv (2 * N - 1)).injective.subsingleton
    have : Subsingleton (((smoothSimplexFamily (Fin N → ℂ) U_ρ).cochainComplex ℂ).H (2 * N - 1)) :=
      (realSmoothSingularCohomologyEquivFamily (Fin N → ℂ) U_ρ
        (2 * N - 1)).symm.injective.subsingleton
    have : Subsingleton (((F.restrictOpens U_ρ).cochainComplex ℂ).H (2 * N - 1)) :=
      (smoothRestrictOpensCohomEquiv U_ρ (2 * N - 1)).injective.subsingleton
    exact (F.subsetOpensCohomEquiv ℂ U_ρ (2 * N - 1)).injective.subsingleton
  have hvan2 : Subsingleton ((F.subsetCochainComplex ℂ (U_ρ : Set P_N)).H (2 * N)) := by
    have := hvan_prev (2 * N) (by omega)
    have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) U_ρ (2 * N)) :=
      (eHom.smoothSingularEquiv (2 * N)).injective.subsingleton
    have : Subsingleton (((smoothSimplexFamily (Fin N → ℂ) U_ρ).cochainComplex ℂ).H (2 * N)) :=
      (realSmoothSingularCohomologyEquivFamily (Fin N → ℂ) U_ρ
        (2 * N)).symm.injective.subsingleton
    have : Subsingleton (((F.restrictOpens U_ρ).cochainComplex ℂ).H (2 * N)) :=
      (smoothRestrictOpensCohomEquiv U_ρ (2 * N)).injective.subsingleton
    exact (F.subsetOpensCohomEquiv ℂ U_ρ (2 * N)).injective.subsingleton
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx
    have hsucc : 2 * N = (2 * N - 1) + 1 := by omega
    have hδ : x ∈ LinearMap.range (S.δ (2 * N - 1)) := by
      have hx' : S.i.cohom ((2 * N - 1) + 1) (hsucc ▸ x) = 0 := by cases hsucc; exact hx
      have hmem := (S.exact_δ_i (2 * N - 1) (hsucc ▸ x)).mp hx'
      cases hsucc; exact hmem
    obtain ⟨y, hy⟩ := hδ
    rw [← hy, Subsingleton.elim y 0, map_zero]
  · intro y
    have hp0 : S.p.cohom (2 * N) y = 0 := Subsingleton.elim _ _
    exact (S.exact_i_p (2 * N) y).mp hp0

private def projSpaceRelComplBallEquivSmooth (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    (smoothSimplexFamily (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℂ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) ≃ₗ[ℂ]
      SmoothSingularCohomology (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (2 * (p' + 1)) :=
  letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  (LinearEquiv.ofBijective
    (((smoothSimplexFamily (Fin (p' + 1) → ℂ)
      (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativePairSES ℂ
      (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).i.cohom (2 * (p' + 1)))
    (projSpaceRelComplBallEquivSmooth_bijective.{u} p' hρ)).trans
    (realSmoothSingularCohomologyEquivFamily (Fin (p' + 1) → ℂ)
      (ComplexPoints (projSpaceToSpecC.{u} (p' + 1))) (2 * (p' + 1))).symm

/-- Open ball image `W_B = e₀⁻¹(B(0, r))` inside `ℙ^N_ℂ(ℂ)`. -/
private def projChartOpenBall (N : ℕ) (r : ℝ) : Opens (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  ⟨(projSpaceOpenChart.{u} N 0).symm '' Metric.ball (0 : Fin N → ℂ) r,
    (projSpaceOpenChart.{u} N 0).isOpen_image_symm_of_subset_target
      (Metric.isOpen_ball (x := (0 : Fin N → ℂ)) (ε := r)) (Set.subset_univ _)⟩

private lemma projChartClosedBall_subset_openBall (N : ℕ) {r ρ : ℝ} (hρr : ρ < r) :
    projChartClosedBall.{u} N ρ ⊆ (projChartOpenBall.{u} N r : Set _) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w, ?_, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  linarith

private def uliftBallHomeoProjOpenBall (N : ℕ) (r : ℝ) :
    uliftBall.{u} N r ≃ₜ projChartOpenBall.{u} N r where
  toFun x := ⟨(projSpaceOpenChart.{u} N 0).symm x.val.down, ⟨x.val.down, x.prop, rfl⟩⟩
  invFun y := ⟨ULift.up (projSpaceOpenChart.{u} N 0 y.val), by
    obtain ⟨w, hw, hw_eq⟩ := y.prop
    change projSpaceOpenChart.{u} N 0 y.val ∈ Metric.ball 0 r
    rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)]; exact hw⟩
  left_inv x := Subtype.ext (ULift.ext
    ((projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _)))
  right_inv y := Subtype.ext <| by
    obtain ⟨w, _, hw_eq⟩ := y.prop
    change (projSpaceOpenChart.{u} N 0).symm (projSpaceOpenChart.{u} N 0 y.val) = y.val
    rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)]
  continuous_toFun := Continuous.subtype_mk
    ((projSpaceOpenChart.{u} N 0).continuousOn_symm.comp_continuous
      (continuous_uliftDown.comp continuous_subtypeVal) fun _ ↦ Set.mem_univ _) _
  continuous_invFun := Continuous.subtype_mk (continuous_uliftUp.comp
    ((projSpaceOpenChart.{u} N 0).continuousOn.comp_continuous continuous_subtypeVal fun y ↦ by
      obtain ⟨w, _, hw_eq⟩ := y.prop
      rw [← hw_eq]; exact (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w)))
    (fun y ↦ by
      obtain ⟨w, hw, hw_eq⟩ := y.prop
      change projSpaceOpenChart.{u} N 0 y.val ∈ Metric.ball 0 r
      rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)]; exact hw)

def uliftBallToProjSpaceContMap (N : ℕ) (r : ℝ) :
    SimplexFamilyMap (contSimplexFamily (uliftBall.{u} N r))
      (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} N))) :=
  SimplexFamilyMap.ofContinuous
    (fun x : uliftBall.{u} N r ↦ (projSpaceOpenChart.{u} N 0).symm x.val.down)
    ((projSpaceOpenChart.{u} N 0).continuousOn_symm.comp_continuous
      (continuous_uliftDown.comp continuous_subtypeVal) fun _ ↦ Set.mem_univ _)

lemma uliftBallToProjSpaceContMap_mapsTo (N : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    Set.MapsTo (uliftBallToProjSpaceContMap.{u} N r).toFun
      (Set.ofPred fun x : uliftBall.{u} N r ↦ ρ < ‖x.val.down‖)
      (projSpaceComplBall.{u} N ρ : Set (ComplexPoints (projSpaceToSpecC.{u} N))) := fun x hx ↦
  (projSpace_mem_complBall_iff hρ0 _).mpr (Or.inr (by
    change ρ < ‖projSpaceOpenChart.{u} N 0 ((projSpaceOpenChart.{u} N 0).symm x.val.down)‖
    rwa [(projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _)]))

lemma uliftBallExcisionEquivRat_bijective (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) :
    Function.Bijective
      (((uliftBallToProjSpaceContMap.{u} (p' + 1) r).pullbackRelativeHom ℚ
        (uliftBallToProjSpaceContMap_mapsTo.{u} (p' + 1) hρ0)).cohom (2 * (p' + 1))) := by
  let N := p' + 1
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let B := uliftBall.{u} N r
  let W_B : Opens P_N := projChartOpenBall.{u} N r
  let eExc := (contSimplexFamily P_N).excisionEquiv ℚ W_B
    (isCompact_projChartClosedBall.{u} N ρ).isClosed
    (projChartClosedBall_subset_openBall.{u} N hρr) (2 * N)
  let eRes := SimplexFamily.contRestrictOpensRelativeEquiv ℚ W_B
    (projChartClosedBall.{u} N ρ)ᶜ (2 * N)
  let hHomeo := uliftBallHomeoProjOpenBall.{u} N r
  have hA : ∀ x : B, x ∈ Set.ofPred (fun x : B ↦ ρ < ‖x.val.down‖) ↔
      hHomeo x ∈ Subtype.val ⁻¹' (projChartClosedBall.{u} N ρ)ᶜ := fun x ↦ by
    change ρ < ‖x.val.down‖ ↔
      (projSpaceOpenChart.{u} N 0).symm x.val.down ∈ projSpaceComplBall.{u} N ρ
    rw [projSpace_mem_complBall_iff hρ0, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _)]
    have hin : (projSpaceOpenChart.{u} N 0).symm x.val.down ∈ projChartSet.{u} N 0 :=
      (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ _)
    simp only [hin, not_true_eq_false, false_or]
  have hset : (projSpaceComplBall.{u} N ρ : Set P_N) = (projChartClosedBall.{u} N ρ)ᶜ := rfl
  let eCast := (contSimplexFamily P_N).relativeCast ℚ hset (2 * N)
  let eTotal := eCast.trans (eExc.trans (eRes.trans
    (contRelativeCohomologyEquivOfHomeomorph ℚ hHomeo hA (2 * N))))
  have heq : (((uliftBallToProjSpaceContMap.{u} N r).pullbackRelativeHom ℚ
      (uliftBallToProjSpaceContMap_mapsTo.{u} N hρ0)).cohom (2 * N) : _ → _) = eTotal := by
    funext w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    dsimp only [eTotal]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      SimplexFamily.excisionEquiv_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦ ?_)))
    refine congrArg z.val.val (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of P_N) (op ⦋2 * N⦌)).injective
    ext t; rfl
  rw [heq]
  exact eTotal.bijective

/-- Excision isomorphism from `(ℙ^{p'+1}_ℂ, ℙ^{p'+1}_ℂ \ K_ρ)` to `(B_ℂ(0, r), B_ℂ(0, r) \ K_ρ)`
for BOTH `ℚ`-singular and `ℂ`-smooth-singular cohomology (`0 ≤ ρ < r`)! -/
def uliftBallExcisionEquivRat (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) :
    (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℚ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) ≃ₗ[ℚ]
      (contSimplexFamily (uliftBall.{u} (p' + 1) r)).RelativeCohomology ℚ
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) (2 * (p' + 1)) :=
  LinearEquiv.ofBijective
    (((uliftBallToProjSpaceContMap.{u} (p' + 1) r).pullbackRelativeHom ℚ
      (uliftBallToProjSpaceContMap_mapsTo.{u} (p' + 1) hρ0)).cohom (2 * (p' + 1)))
    (uliftBallExcisionEquivRat_bijective.{u} p' hρ0 hρr)

/-- Smooth diffeomorphism `B_ℂ(0, r) → W_B ⊆ ℙ^N_ℂ(ℂ)`. -/
private def uliftBallToProjOpenBall (N : ℕ) (r : ℝ) :
    letI := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    RealSmoothMap (Fin N → ℂ) (Fin N → ℂ) (uliftBall.{u} N r) (projChartOpenBall.{u} N r) :=
  let _ := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
  let _ := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  RealSmoothMap.ofLocalChart
    (fun x ↦ ⟨(projSpaceOpenChart.{u} N 0).symm x.val.down, ⟨x.val.down, x.prop, rfl⟩⟩)
    (Continuous.subtype_mk ((projSpaceOpenChart.{u} N 0).continuousOn_symm.comp_continuous
      (continuous_uliftDown.comp continuous_subtypeVal) fun _ ↦ Set.mem_univ _) _)
    fun x ↦ by
      let e₁ := chartAt (Fin N → ℂ) x
      let y : projChartOpenBall.{u} N r :=
        ⟨(projSpaceOpenChart.{u} N 0).symm x.val.down, ⟨x.val.down, x.prop, rfl⟩⟩
      let e₂ := chartAt (Fin N → ℂ) y
      let eM := chartAt (Fin N → ℂ) y.val
      have h0_mem : projSpaceOpenChart.{u} N 0 ∈
          atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨0, rfl⟩
      refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ y,
        mem_chart_source _ x, mem_chart_source _ y, ?_⟩
      have hsrc : e₁ x ∈ ((projSpaceOpenChart.{u} N 0).symm.trans eM).source :=
        ⟨Set.mem_univ _, show (projSpaceOpenChart.{u} N 0).symm (e₁ x) ∈ eM.source from
          mem_chart_source _ y.val⟩
      have htr : ContDiffAt ℝ ∞ ((projSpaceOpenChart.{u} N 0).symm.trans eM) (e₁ x) :=
        (realChartTransition_contDiffOn h0_mem (chart_mem_atlas _ y.val)).contDiffAt
          (((projSpaceOpenChart.{u} N 0).symm.trans eM).open_source.mem_nhds hsrc)
      have hev : (e₂ ∘ (fun z : uliftBall.{u} N r ↦
            (⟨(projSpaceOpenChart.{u} N 0).symm z.val.down, ⟨z.val.down, z.prop, rfl⟩⟩ :
              projChartOpenBall.{u} N r)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
          ((projSpaceOpenChart.{u} N 0).symm.trans eM) := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))] with w hw
        have hval : (e₁.symm w).val.down = w := e₁.right_inv hw
        change eM ((projSpaceOpenChart.{u} N 0).symm (e₁.symm w).val.down) =
          eM ((projSpaceOpenChart.{u} N 0).symm w)
        rw [hval]
      exact htr.congr_of_eventuallyEq hev

/-- Inverse smooth diffeomorphism `W_B ⊆ ℙ^N_ℂ(ℂ) → B_ℂ(0, r)`. -/
private def uliftBallFromProjOpenBall (N : ℕ) (r : ℝ) :
    letI := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    RealSmoothMap (Fin N → ℂ) (Fin N → ℂ) (projChartOpenBall.{u} N r) (uliftBall.{u} N r) :=
  let _ := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
  let _ := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  let toB : projChartOpenBall.{u} N r → uliftBall.{u} N r := fun y ↦
    ⟨ULift.up (projSpaceOpenChart.{u} N 0 y.val), by
      obtain ⟨w, hw, hw_eq⟩ := y.prop
      change projSpaceOpenChart.{u} N 0 y.val ∈ Metric.ball 0 r
      rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)]; exact hw⟩
  RealSmoothMap.ofLocalChart toB
    (Continuous.subtype_mk (continuous_uliftUp.comp
      ((projSpaceOpenChart.{u} N 0).continuousOn.comp_continuous continuous_subtypeVal fun y ↦ by
        obtain ⟨w, _, hw_eq⟩ := y.prop
        rw [← hw_eq]; exact (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w))) _)
    fun y ↦ by
      let e₁ := chartAt (Fin N → ℂ) y
      let eM := chartAt (Fin N → ℂ) y.val
      let x : uliftBall.{u} N r := toB y
      let e₂ := chartAt (Fin N → ℂ) x
      refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ x,
        mem_chart_source _ y, mem_chart_source _ x, ?_⟩
      have hy0 : y.val ∈ (projSpaceOpenChart.{u} N 0).source := by
        obtain ⟨w, _, hw_eq⟩ := y.prop
        rw [← hw_eq]; exact (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w)
      have hsrc : e₁ y ∈ (eM.symm.trans (projSpaceOpenChart.{u} N 0)).source := by
        refine ⟨eM.map_source (mem_chart_source _ y.val), ?_⟩
        change eM.symm (eM y.val) ∈ (projSpaceOpenChart.{u} N 0).source
        rw [eM.left_inv (mem_chart_source _ y.val)]; exact hy0
      have h0_mem : projSpaceOpenChart.{u} N 0 ∈
          atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨0, rfl⟩
      have htr : ContDiffAt ℝ ∞ (eM.symm.trans (projSpaceOpenChart.{u} N 0)) (e₁ y) :=
        (realChartTransition_contDiffOn (chart_mem_atlas _ y.val) h0_mem).contDiffAt
          ((eM.symm.trans (projSpaceOpenChart.{u} N 0)).open_source.mem_nhds hsrc)
      have hev : (e₂ ∘ toB ∘ e₁.symm)
          =ᶠ[𝓝 (e₁ y)] (eM.symm.trans (projSpaceOpenChart.{u} N 0)) := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))] with w hw
        have hval : (e₁.symm w).val = eM.symm w := eM.subtypeRestr_symm_apply ⟨y⟩ hw
        change projSpaceOpenChart.{u} N 0 (e₁.symm w).val = projSpaceOpenChart.{u} N 0 (eM.symm w)
        rw [hval]
      exact htr.congr_of_eventuallyEq hev

/-- Helper: pushing a compactly supported `2N`-form on `B_ℂ(0, r)` to `ℙ^N_ℂ(ℂ)` via
`W_B = e₀⁻¹(B_ℂ(0, r))` preserves `compactManifoldIntegral`! -/
private lemma compactManifoldIntegral_extendByZero_uliftBall (N : ℕ) {r : ℝ} (hr : 0 < r)
    (η : letI := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
      CompactCInfForm (Fin N → ℂ) (uliftBall.{u} N r) (2 * N)) :
    letI := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    let fromW := uliftBallFromProjOpenBall.{u} N r
    let toW := uliftBallToProjOpenBall.{u} N r
    let η_W : CompactCInfForm (Fin N → ℂ) (projChartOpenBall.{u} N r) (2 * N) :=
      ⟨realCInfPullbackForm fromW (2 * N) η.val, by
        obtain ⟨K₀, hK₀, hηK₀⟩ := η.prop
        refine ⟨toW.toFun '' K₀, hK₀.image toW.continuous, fun y hy eW heW hyeW ↦ ?_⟩
        have hnotK : fromW.toFun y ∉ K₀ := fun hmem ↦ hy ⟨fromW.toFun y, hmem, by
          apply Subtype.ext; obtain ⟨w, _, hw_eq⟩ := y.prop
          change (projSpaceOpenChart.{u} N 0).symm (projSpaceOpenChart.{u} N 0 y.val) = y.val
          rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)]⟩
        let eB := chartAt (Fin N → ℂ) (fromW.toFun y)
        rw [realCInfPullbackForm_inChart_of_mem fromW η.val heW (chart_mem_atlas _ _)
          (eW.map_source hyeW) (by rw [eW.left_inv hyeW]; exact mem_chart_source _ _),
          eW.left_inv hyeW, hηK₀ _ hnotK eB (chart_mem_atlas _ _) (mem_chart_source _ _)]
        ext _; rfl⟩
    compactManifoldIntegral N (ComplexPoints (projSpaceToSpecC.{u} N))
        (compactCInfExtendByZeroForm (Fin N → ℂ) (projChartOpenBall.{u} N r) (2 * N) η_W) =
      compactManifoldIntegral N (uliftBall.{u} N r) η := by
  let _ := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
  let _ := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  intro fromW toW η_W
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let W_B := projChartOpenBall.{u} N r
  let B := uliftBall.{u} N r
  let η_P := compactCInfExtendByZeroForm (Fin N → ℂ) W_B (2 * N) η_W
  obtain ⟨K₀, hK₀, hηK₀⟩ := η.prop
  let K_P : Set P_N := (Subtype.val ∘ toW.toFun) '' K₀
  have hKP_comp : IsCompact K_P := hK₀.image (continuous_subtypeVal.comp toW.continuous)
  have hKP_src : K_P ⊆ (projSpaceOpenChart.{u} N 0).source := by
    rintro _ ⟨z, _, rfl⟩; exact (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ _)
  have hηP_K : ∀ x ∉ K_P, ∀ (e : OpenPartialHomeomorph P_N (Fin N → ℂ))
      (he : e ∈ atlas (Fin N → ℂ) P_N),
      x ∈ e.source → η_P.val.inChart e he (e x) = 0 := by
    intro x hx e he hxe
    by_cases hxW : x ∈ W_B
    · rw [compactCInfExtendByZeroForm_inChart_of_mem W_B η_W he (e.map_source hxe)
        (by rwa [e.left_inv hxe])]
      have hsym : e.symm (e x) = x := e.left_inv hxe
      let y : W_B := ⟨e.symm (e x), by rwa [hsym]⟩
      have hnotK : fromW.toFun y ∉ K₀ := fun hmem ↦ hx ⟨fromW.toFun y, hmem, by
        obtain ⟨w, _, hw_eq⟩ := y.prop
        have hwy : (projSpaceOpenChart.{u} N 0).symm w = y.val := hw_eq
        change (projSpaceOpenChart.{u} N 0).symm (projSpaceOpenChart.{u} N 0 y.val) = x
        rw [← hwy, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w), hwy]; exact hsym⟩
      let eW := chartAt (Fin N → ℂ) y
      let eB := chartAt (Fin N → ℂ) (fromW.toFun y)
      change ((realCInfPullbackForm fromW (2 * N) η.val).inChart eW (chart_mem_atlas _ y)
        (eW y)).compContinuousLinearMap _ = 0
      rw [realCInfPullbackForm_inChart_of_mem fromW η.val (chart_mem_atlas _ y)
        (chart_mem_atlas _ _)
        (eW.map_source (mem_chart_source _ y))
        (by rw [eW.left_inv (mem_chart_source _ y)]; exact mem_chart_source _ _),
        eW.left_inv (mem_chart_source _ y),
        hηK₀ _ hnotK eB (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
    · exact compactCInfExtendByZeroForm_inChart_of_notMem W_B η_W he (by rwa [e.left_inv hxe])
  have h0_mem : projSpaceOpenChart.{u} N 0 ∈ atlas (Fin N → ℂ) P_N := ⟨0, rfl⟩
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset h0_mem η_P
    hKP_comp hKP_src (fun e' he' w hwt hnotK ↦ by
      have hpt : w = e' (e'.symm w) := (e'.right_inv hwt).symm
      rw [hpt]; exact hηP_K _ hnotK e' he' (e'.map_target hwt))]
  let x0B : B := ⟨ULift.up 0, uliftBall_zero_mem hr⟩
  let eB0 := chartAt (Fin N → ℂ) x0B
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset (chart_mem_atlas _ x0B) η
    hK₀ (fun x _ ↦ uliftBall_chartAt_source x0B x) (fun e' he' w hwt hnotK ↦ by
      have hpt : w = e' (e'.symm w) := (e'.right_inv hwt).symm
      rw [hpt]; exact hηK₀ _ hnotK e' he' (e'.map_target hwt))]
  have htgtB : eB0.target = Metric.ball (0 : Fin N → ℂ) r := uliftBall_chartAt_target x0B
  dsimp only [chartIntegral]
  rw [projSpaceOpenChart_target, htgtB]
  rw [MeasureTheory.setIntegral_univ,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.ball (0 : Fin N → ℂ) r) (fun w hw ↦ by
      have hnotW : (projSpaceOpenChart.{u} N 0).symm w ∉ W_B := by
        rintro ⟨u, hu, hu_eq⟩
        have hwu : u = w := by
          have := congrArg (projSpaceOpenChart.{u} N 0) hu_eq
          rwa [(projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ u),
            (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)] at this
        exact hw (hwu ▸ hu)
      change (η_P.val.inChart (projSpaceOpenChart.{u} N 0) h0_mem w) (stdRealBasis N) = 0
      rw [compactCInfExtendByZeroForm_inChart_of_notMem W_B η_W h0_mem hnotW]; rfl)]
  refine MeasureTheory.setIntegral_congr_fun
    (Metric.isOpen_ball (x := (0 : Fin N → ℂ)) (ε := r)).measurableSet fun w hw ↦ ?_
  have hwW : (projSpaceOpenChart.{u} N 0).symm w ∈ W_B := ⟨w, hw, rfl⟩
  change (η_P.val.inChart (projSpaceOpenChart.{u} N 0) h0_mem w) (stdRealBasis N) =
    (η.val.inChart eB0 (chart_mem_atlas _ x0B) w) (stdRealBasis N)
  rw [compactCInfExtendByZeroForm_inChart_of_mem W_B η_W h0_mem (Set.mem_univ w) hwW]
  let y : W_B := ⟨(projSpaceOpenChart.{u} N 0).symm w, hwW⟩
  let eM := chartAt (Fin N → ℂ) y.val
  let eW := chartAt (Fin N → ℂ) y
  have hy_from : fromW.toFun y = eB0.symm w := by
    apply Subtype.ext; apply ULift.ext
    have h2 : (eB0.symm w).val.down = w := eB0.right_inv (htgtB.symm ▸ hw)
    change projSpaceOpenChart.{u} N 0 ((projSpaceOpenChart.{u} N 0).symm w) = (eB0.symm w).val.down
    rw [(projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w), h2]
  change ((realCInfPullbackForm fromW (2 * N) η.val).inChart eW (chart_mem_atlas _ y)
      (eW y)).compContinuousLinearMap (fderiv ℝ (eM ∘ (projSpaceOpenChart.{u} N 0).symm) w)
      (stdRealBasis N) = _
  rw [realCInfPullbackForm_inChart_of_mem fromW η.val (chart_mem_atlas _ y) (chart_mem_atlas _ x0B)
    (eW.map_source (mem_chart_source _ y)) (uliftBall_chartAt_source x0B _),
    eW.left_inv (mem_chart_source _ y), hy_from, eB0.right_inv (htgtB.symm ▸ hw),
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  -- Chain rule: `fderiv (eB0 ∘ fromW ∘ eW.symm) (eW y) ∘ fderiv (eM ∘ e₀.symm) w = id`!
  have hcomp_fd : (fderiv ℝ (eB0 ∘ fromW.toFun ∘ eW.symm) (eW y)).comp
      (fderiv ℝ (eM ∘ (projSpaceOpenChart.{u} N 0).symm) w) =
      ContinuousLinearMap.id ℝ (Fin N → ℂ) := by
    have hd2 : DifferentiableAt ℝ (eM ∘ (projSpaceOpenChart.{u} N 0).symm) w :=
      ((realChartTransition_contDiffOn h0_mem (chart_mem_atlas _ y.val)).contDiffAt
        (((projSpaceOpenChart.{u} N 0).symm.trans eM).open_source.mem_nhds
          ⟨Set.mem_univ w, show (projSpaceOpenChart.{u} N 0).symm w ∈ eM.source from
            mem_chart_source _ y.val⟩)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (eB0 ∘ fromW.toFun ∘ eW.symm) (eW y) := by
      have hev1 : (eB0 ∘ fromW.toFun ∘ eW.symm) =ᶠ[𝓝 (eW y)]
          (eM.symm.trans (projSpaceOpenChart.{u} N 0)) := by
        filter_upwards [eW.open_target.mem_nhds (eW.map_source (mem_chart_source _ y))] with z hz
        have hval : (eW.symm z).val = eM.symm z := eM.subtypeRestr_symm_apply ⟨y⟩ hz
        change projSpaceOpenChart.{u} N 0 (eW.symm z).val = projSpaceOpenChart.{u} N 0 (eM.symm z)
        rw [hval]
      have htr1 : DifferentiableAt ℝ (eM.symm.trans (projSpaceOpenChart.{u} N 0)) (eW y) :=
        ((realChartTransition_contDiffOn (chart_mem_atlas _ y.val) h0_mem).contDiffAt
          ((eM.symm.trans (projSpaceOpenChart.{u} N 0)).open_source.mem_nhds
            ⟨eM.map_source (mem_chart_source _ y.val), by
              change eM.symm (eM y.val) ∈ (projSpaceOpenChart.{u} N 0).source
              rw [eM.left_inv (mem_chart_source _ y.val)]
              exact (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w)⟩)).differentiableAt
          (by simp)
      exact htr1.congr_of_eventuallyEq hev1
    have hpt : (eM ∘ (projSpaceOpenChart.{u} N 0).symm) w = eW y := rfl
    rw [← hpt, ← fderiv_comp w (hpt.symm ▸ hd1) hd2]
    have hev_id : ((eB0 ∘ fromW.toFun ∘ eW.symm) ∘
        (eM ∘ (projSpaceOpenChart.{u} N 0).symm)) =ᶠ[𝓝 w] id := by
      have hopen : IsOpen (Metric.ball (0 : Fin N → ℂ) r ∩
          ((projSpaceOpenChart.{u} N 0).symm.trans eM).source) :=
        (Metric.isOpen_ball (x := (0 : Fin N → ℂ)) (ε := r)).inter
          ((projSpaceOpenChart.{u} N 0).symm.trans eM).open_source
      filter_upwards [hopen.mem_nhds ⟨hw, Set.mem_univ w,
        show (projSpaceOpenChart.{u} N 0).symm w ∈ eM.source from mem_chart_source _ y.val⟩]
        with z hz
      have hz_eM : (projSpaceOpenChart.{u} N 0).symm z ∈ eM.source := hz.2.2
      have hz_t : eM ((projSpaceOpenChart.{u} N 0).symm z) ∈ eW.target := by
        simp only [eW, chartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr,
          OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage,
          Opens.openPartialHomeomorphSubtypeCoe_target]
        refine ⟨eM.map_source hz_eM, ?_⟩
        change eM.symm (eM ((projSpaceOpenChart.{u} N 0).symm z)) ∈ W_B
        rw [eM.left_inv hz_eM]; exact ⟨z, hz.1, rfl⟩
      have hval : (eW.symm (eM ((projSpaceOpenChart.{u} N 0).symm z))).val =
          (projSpaceOpenChart.{u} N 0).symm z := by
        have h1 : (eW.symm (eM ((projSpaceOpenChart.{u} N 0).symm z))).val =
            eM.symm (eM ((projSpaceOpenChart.{u} N 0).symm z)) :=
          eM.subtypeRestr_symm_apply ⟨y⟩ hz_t
        rw [h1, eM.left_inv hz_eM]
      change projSpaceOpenChart.{u} N 0 (eW.symm (eM ((projSpaceOpenChart.{u} N 0).symm z))).val = z
      rw [hval, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ z)]
    rw [hev_id.fderiv_eq, fderiv_id]
  change (η.val.inChart eB0 (chart_mem_atlas _ x0B) w)
      (((fderiv ℝ (eB0 ∘ fromW.toFun ∘ eW.symm) (eW y)).comp
        (fderiv ℝ (eM ∘ (projSpaceOpenChart.{u} N 0).symm) w)) ∘ stdRealBasis N) = _
  rw [hcomp_fd]; rfl

/-- Linear equivalence between relative smooth-singular cohomology of `(smoothSimplexFamily E M)`
restricted to an open `W : Opens M` and that of `smoothSimplexFamily E W`. -/
def smoothRestrictOpensRelativeEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (W : Opens M) (A : Set W) (k : ℕ) :
    ((smoothSimplexFamily E M).restrictOpens W).RelativeCohomology ℂ A k ≃ₗ[ℂ]
      (smoothSimplexFamily E W).RelativeCohomology ℂ A k :=
  let fRes : SimplexFamilyMap (smoothSimplexFamily E W)
      ((smoothSimplexFamily E M).restrictOpens W) :=
    { toFun := id, continuous := continuous_id
      map_mem := fun {m} {σ} hσ ↦ by
        have hid : (TopCat.toSSet.map (TopCat.ofHom ⟨id, continuous_id⟩)).app (op ⦋m⦌) σ = σ := by
          apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌)).injective; ext _; rfl
        rw [hid]; exact ((smoothRestrictOpensEquiv W m).symm ⟨σ, hσ⟩).prop }
  let gRes : SimplexFamilyMap ((smoothSimplexFamily E M).restrictOpens W)
      (smoothSimplexFamily E W) :=
    { toFun := id, continuous := continuous_id
      map_mem := fun {m} {σ} hσ ↦ by
        have hid : (TopCat.toSSet.map (TopCat.ofHom ⟨id, continuous_id⟩)).app (op ⦋m⦌) σ = σ := by
          apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌)).injective; ext _; rfl
        rw [hid]; exact ((smoothRestrictOpensEquiv W m) ⟨σ, hσ⟩).prop }
  LinearEquiv.ofLinearMap ((fRes.pullbackRelativeHom ℂ (fun _ h ↦ h)).cohom k)
    ((gRes.pullbackRelativeHom ℂ (fun _ h ↦ h)).cohom k)
    (LinearMap.ext fun z ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦
        congrArg φ.val.val (Subtype.ext <|
          (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌)).injective (by ext _; rfl))))))
    (LinearMap.ext fun z ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦
        congrArg φ.val.val (Subtype.ext <|
          (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌)).injective (by ext _; rfl))))))

private lemma uliftBallToProjSpaceSmoothMap_mapsTo (N : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    letI := isManifold_real_infty N (ULift.{u} (Fin N → ℂ))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    Set.MapsTo (SimplexFamilyMap.ofRealSmooth (uliftBallToProjSpaceSmoothMap.{u} N r)).toFun
      (Set.ofPred fun x : uliftBall.{u} N r ↦ ρ < ‖x.val.down‖)
      (projSpaceComplBall.{u} N ρ : Set (ComplexPoints (projSpaceToSpecC.{u} N))) :=
  uliftBallToProjSpaceContMap_mapsTo.{u} N hρ0

private lemma uliftBallExcisionEquivSmooth_bijective (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρr : ρ < r) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    Function.Bijective
      (((SimplexFamilyMap.ofRealSmooth
        (uliftBallToProjSpaceSmoothMap.{u} (p' + 1) r)).pullbackRelativeHom
        ℂ (uliftBallToProjSpaceSmoothMap_mapsTo.{u} (p' + 1) hρ0)).cohom (2 * (p' + 1))) := by
  have := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  have := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let N := p' + 1
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let B := uliftBall.{u} N r
  let W_B : Opens P_N := projChartOpenBall.{u} N r
  let eExc := (smoothSimplexFamily (Fin N → ℂ) P_N).excisionEquiv ℂ W_B
    (isCompact_projChartClosedBall.{u} N ρ).isClosed
    (projChartClosedBall_subset_openBall.{u} N hρr) (2 * N)
  let A_W : Set W_B := Subtype.val ⁻¹' (projChartClosedBall.{u} N ρ)ᶜ
  let eRes := smoothRestrictOpensRelativeEquiv (E := Fin N → ℂ) W_B A_W (2 * N)
  let toW := uliftBallToProjOpenBall.{u} N r
  let fromW := uliftBallFromProjOpenBall.{u} N r
  have hA : ∀ x : B, x ∈ Set.ofPred (fun x : B ↦ ρ < ‖x.val.down‖) ↔ toW.toFun x ∈ A_W := fun x ↦ by
    change ρ < ‖x.val.down‖ ↔
      (projSpaceOpenChart.{u} N 0).symm x.val.down ∈ projSpaceComplBall.{u} N ρ
    rw [projSpace_mem_complBall_iff hρ0, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _)]
    have hin : (projSpaceOpenChart.{u} N 0).symm x.val.down ∈ projChartSet.{u} N 0 :=
      (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ _)
    simp only [hin, not_true_eq_false, false_or]
  let eDiffeo := smoothRelativeCohomologyEquivOfDiffeo toW fromW
    (fun x ↦ Subtype.ext (ULift.ext ((projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _))))
    (fun y ↦ Subtype.ext <| by
      obtain ⟨w, _, hw_eq⟩ := y.prop
      change (projSpaceOpenChart.{u} N 0).symm (projSpaceOpenChart.{u} N 0 y.val) = y.val
      rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)])
    hA (2 * N)
  have hset : (projSpaceComplBall.{u} N ρ : Set P_N) = (projChartClosedBall.{u} N ρ)ᶜ := rfl
  let eCast := (smoothSimplexFamily (Fin N → ℂ) P_N).relativeCast ℂ hset (2 * N)
  let eTotal := eCast.trans (eExc.trans (eRes.trans eDiffeo))
  have heq : (((SimplexFamilyMap.ofRealSmooth
      (uliftBallToProjSpaceSmoothMap.{u} N r)).pullbackRelativeHom ℂ
      (uliftBallToProjSpaceSmoothMap_mapsTo.{u} N hρ0)).cohom (2 * N) : _ → _) = eTotal := by
    funext w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    dsimp only [eTotal]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      SimplexFamily.excisionEquiv_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦ ?_)))
    refine congrArg z.val.val (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of P_N) (op ⦋2 * N⦌)).injective
    ext t; rfl
  rw [heq]
  exact eTotal.bijective

private def uliftBallExcisionEquivSmooth (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    (smoothSimplexFamily (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℂ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) ≃ₗ[ℂ]
      (smoothSimplexFamily (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r)).RelativeCohomology ℂ
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) (2 * (p' + 1)) :=
  letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  LinearEquiv.ofBijective
    (((SimplexFamilyMap.ofRealSmooth
      (uliftBallToProjSpaceSmoothMap.{u} (p' + 1) r)).pullbackRelativeHom ℂ
      (uliftBallToProjSpaceSmoothMap_mapsTo.{u} (p' + 1) hρ0)).cohom (2 * (p' + 1)))
    (uliftBallExcisionEquivSmooth_bijective.{u} p' hρ0 hρr)

/-- Explicit cocycle formula: `projSpaceRelComplBallEquivRat` commutes with `relativeMono`! -/
private lemma projSpaceRelComplBallEquivRat_mono (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hK0 : projSpaceComplBall.{u} (p' + 1) ρ ≤ projSpaceComplBall.{u} (p' + 1) 0)
    (w₀ : (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℚ
      (projSpaceComplBall.{u} (p' + 1) 0 : Set _) (2 * (p' + 1))) :
    projSpaceRelComplBallEquivRat.{u} p' hρ
        ((contSimplexFamily _).relativeMono ℚ hK0 (2 * (p' + 1)) w₀) =
      projSpaceRelComplBallEquivRat.{u} p' le_rfl w₀ := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w₀
  rfl

/-- Explicit naturality: `uliftBallExcisionEquivRat` commutes with `relativeMono`! -/
private lemma uliftBallExcisionEquivRat_mono (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r)
    (hsub : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) ⊆
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ (0 : ℝ) < ‖x.val.down‖))
    (hK0 : projSpaceComplBall.{u} (p' + 1) ρ ≤ projSpaceComplBall.{u} (p' + 1) 0)
    (w₀ : (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℚ
      (projSpaceComplBall.{u} (p' + 1) 0 : Set _) (2 * (p' + 1))) :
    (contSimplexFamily (uliftBall.{u} (p' + 1) r)).relativeMono ℚ hsub (2 * (p' + 1))
        (uliftBallExcisionEquivRat.{u} p' le_rfl (lt_of_le_of_lt hρ0 hρr) w₀) =
      uliftBallExcisionEquivRat.{u} p' hρ0 hρr
        ((contSimplexFamily _).relativeMono ℚ hK0 (2 * (p' + 1)) w₀) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w₀
  rfl

/-- General compatibility: `relativeMono` after `relativeCast` equals `relativeMono`. -/
private lemma relativeMono_relativeCast_eq {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {A B C : Set M}
    (heq : A = B) (hCB : C ⊆ B) (hCA : C ⊆ A) (k : ℕ)
    (w : F.RelativeCohomology K A k) :
    F.relativeMono K hCB k (F.relativeCast K heq k w) = F.relativeMono K hCA k w := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun _ ↦ rfl)))

/-- Direct additive comparison map from continuous `ℚ`-relative cohomology to smooth `ℂ`-relative
cohomology (bypassing `TensorProduct` so cocycle naturality holds by `rfl`!). -/
def relativeRatToSmoothSingular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (A : Set M) (k : ℕ) :
    (contSimplexFamily M).RelativeCohomology ℚ A k →+
      (smoothSimplexFamily E M).RelativeCohomology ℂ A k :=
  let fHom (m : ℕ) : ((contSimplexFamily M).relativeCochainComplex ℚ A).obj m →+
      ((smoothSimplexFamily E M).relativeCochainComplex ℂ A).obj m :=
    { toFun := fun φ ↦ ⟨fun σ ↦ (φ.val ⟨σ.val, trivial⟩ : ℂ), fun σ hσ ↦ by
        change (φ.val ⟨σ.val, trivial⟩ : ℂ) = 0
        rw [φ.prop ⟨σ.val, trivial⟩ hσ, Rat.cast_zero]⟩
      map_zero' := Subtype.ext (funext fun _ ↦ Rat.cast_zero)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Rat.cast_add _ _) }
  have hcomm : ∀ (m : ℕ) (φ : ((contSimplexFamily M).relativeCochainComplex ℚ A).obj m),
      ((smoothSimplexFamily E M).relativeCochainComplex ℂ A).d m (fHom m φ) =
        fHom (m + 1) (((contSimplexFamily M).relativeCochainComplex ℚ A).d m φ) :=
    fun m φ ↦ Subtype.ext (funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ.val ((contSimplexFamily M).face i ⟨σ.val, trivial⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      rfl)
  let toZ : ((contSimplexFamily M).relativeCochainComplex ℚ A).Z k →+
      (smoothSimplexFamily E M).RelativeCohomology ℂ A k :=
    { toFun := fun z ↦ ((smoothSimplexFamily E M).relativeCochainComplex ℂ A).mkClass
        (fHom k z.val) (by
          rw [hcomm, show ((contSimplexFamily M).relativeCochainComplex ℚ A).d k z.val = 0
            from z.prop, map_zero])
      map_zero' := by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        convert Submodule.zero_mem _
        apply Subtype.ext
        have h0 : fHom k (0 : ((contSimplexFamily M).relativeCochainComplex ℚ A).Z k).val = 0 := by
          rw [ZeroMemClass.coe_zero, map_zero]
        exact congrArg Subtype.val h0
      map_add' := fun z₁ z₂ ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change fHom k (z₁.val + z₂.val) = fHom k z₁.val + fHom k z₂.val
        exact map_add (fHom k) z₁.val z₂.val }
  QuotientAddGroup.lift (((contSimplexFamily M).relativeCochainComplex ℚ A).B k).toAddSubgroup
    toZ (fun z hz ↦ by
      cases k with
      | zero =>
        change z ∈ ((contSimplexFamily M).relativeCochainComplex ℚ A).B 0 at hz
        rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz
        subst hz; exact map_zero toZ
      | succ k' =>
        rcases hz with ⟨y, hy⟩
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨fHom k' y, by rw [hcomm, hy]; rfl⟩)

/-- Explicit naturality: `relativeRatToSmoothSingular` commutes with
`uliftBallExcisionEquiv`! -/
private lemma uliftBallExcisionEquiv_natural (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r)
    (w : (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℚ
      (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1))) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r)
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) (2 * (p' + 1))
        (uliftBallExcisionEquivRat.{u} p' hρ0 hρr w) =
      uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr
        (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
          (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) w) := by
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  dsimp only [uliftBallExcisionEquivRat, uliftBallExcisionEquivSmooth,
    LinearEquiv.ofBijective_apply, SimpleCochainHom.cohom_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦ ?_)))
  refine congrArg (fun a : ℚ ↦ (a : ℂ)) (congrArg z.val.val (Subtype.ext ?_))
  apply (TopCat.toSSetObjEquiv
    (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} (p' + 1))))
    (op ⦋2 * (p' + 1)⦌)).injective
  ext1 t; rfl

/-- Explicit naturality: `relativeRatToSmoothSingular` commutes with
`projSpaceRelComplBallEquiv`! -/
private lemma projSpaceRelComplBallEquiv_natural (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℚ
      (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1))) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    projSpaceRelComplBallEquivSmooth.{u} p' hρ
        (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
          (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) w) =
      singularToSmoothSingular (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (2 * (p' + 1)) (complexificationMap _ (projSpaceRelComplBallEquivRat.{u} p' hρ w)) := by
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  let N := p' + 1
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  let φ_Q : singularCocycles (TopCat.of P_N) (2 * N) :=
    ⟨fun σ ↦ z.val.val ⟨σ, trivial⟩, by
      change singularCoboundary (TopCat.of P_N) (2 * N) (fun σ ↦ z.val.val ⟨σ, trivial⟩) = 0
      funext σ
      exact congrFun (congrArg Subtype.val z.prop) ⟨σ, trivial⟩⟩
  have hRat : projSpaceRelComplBallEquivRat.{u} p' hρ (Submodule.Quotient.mk z) =
      singularCohomologyEquivRational (TopCat.of P_N) (2 * N) (Submodule.Quotient.mk φ_Q) := by
    dsimp only [projSpaceRelComplBallEquivRat, LinearEquiv.trans_apply,
      LinearEquiv.ofBijective_apply, contCohomEquivRationalSingular]
    rfl
  change projSpaceRelComplBallEquivSmooth.{u} p' hρ
      (relativeRatToSmoothSingular (Fin N → ℂ) P_N
        (projSpaceComplBall.{u} N ρ : Set P_N) (2 * N) (Submodule.Quotient.mk z)) =
    singularToSmoothSingular N P_N (2 * N)
      ((1 : ℂ) ⊗ₜ[ℚ] projSpaceRelComplBallEquivRat.{u} p' hρ (Submodule.Quotient.mk z))
  rw [hRat, singularToSmoothSingular_mk, one_smul]
  dsimp only [projSpaceRelComplBallEquivSmooth, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ ↦ rfl))

private lemma projSpace_topTraceEquiv_apply (p : ℕ)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} p))) (2 * p)) :
    projSpace_topTraceEquiv.{u} p u =
      smoothProjective_canonicalTraceTop (d := p) (toSpecC := projSpaceToSpecC.{u} p) u :=
  rfl

private lemma uliftBallExcisionEquivSmooth_apply (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r)
    (w : letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      (smoothSimplexFamily (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).RelativeCohomology ℂ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1))) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr w =
      (((SimplexFamilyMap.ofRealSmooth
        (uliftBallToProjSpaceSmoothMap.{u} (p' + 1) r)).pullbackRelativeHom ℂ
        (uliftBallToProjSpaceSmoothMap_mapsTo.{u} (p' + 1) hρ0)).cohom (2 * (p' + 1))) w :=
  rfl

private lemma projSpaceRelComplBallEquivSmooth_mkClass (p' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (η_P : letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      RealCInfForm (Fin (p' + 1) → ℂ) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (2 * (p' + 1)))
    (hηP_d : letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      realCInfExtDeriv (Fin (p' + 1) → ℂ) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (2 * (p' + 1)) η_P = 0)
    (φ_P : letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      ((smoothSimplexFamily (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativeCochainComplex ℂ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).obj (2 * (p' + 1)))
    (hφ_val : letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      φ_P.val = realCInfDeRhamCochainMap (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1))) (2 * (p' + 1)) η_P)
    (hφP_d : letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
      ((smoothSimplexFamily (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativeCochainComplex ℂ
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).d (2 * (p' + 1)) φ_P = 0) :
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    projSpaceRelComplBallEquivSmooth.{u} p' hρ
        (((smoothSimplexFamily (Fin (p' + 1) → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativeCochainComplex ℂ
          (projSpaceComplBall.{u} (p' + 1) ρ : Set _)).mkClass φ_P hφP_d) =
      realCInfDeRhamToSmoothSingular (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1))) (2 * (p' + 1))
        (realCInfDeRhamClass η_P hηP_d) := by
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  dsimp only [projSpaceRelComplBallEquivSmooth, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
  exact congrFun hφ_val σ

private lemma relativeCast_symm_apply {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {A B : Set M} (heq : A = B) (k : ℕ)
    (x : F.RelativeCohomology K A k) :
    F.relativeCast K heq.symm k (F.relativeCast K heq k x) = x := by
  subst heq
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

attribute [irreducible] projSpace_topTraceEquiv projSpaceRelComplBallEquivRat
  projSpaceRelComplBallEquivSmooth uliftBallExcisionEquivRat uliftBallExcisionEquivSmooth
attribute [local irreducible] SimplexFamily.relativeCast

/-- **Canonical Local `ℚ`-Thom Class on the Standard Complex Ball `B_ℂ(0, r) ⊆ ℂ^p`** (`p ≥ 1`):
the unique rational relative class in `H^{2p}(B_ℂ(0, r), B_ℂ(0, r) \ {0}; ℚ)` whose canonical
orientation integral (when pushed forward to `ℙ^p_ℂ` or paired with any unit-integral compactly
supported `2p`-form on `B_ℂ(0, r)`) equals **`1`**! -/
def stdBallThomClass (p' : ℕ) {r : ℝ} (hr : 0 < r) :
    (contSimplexFamily (uliftBall.{u} (p' + 1) r)).RelativeCohomology ℚ
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ x.val.down ≠ 0) (2 * (p' + 1)) :=
  have heq : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ (0 : ℝ) < ‖x.val.down‖) =
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ x.val.down ≠ 0) := by
    ext x; simp only [Set.mem_ofPred_eq, norm_pos_iff]
  (contSimplexFamily (uliftBall.{u} (p' + 1) r)).relativeCast ℚ heq (2 * (p' + 1))
    (uliftBallExcisionEquivRat.{u} p' le_rfl hr
      ((projSpaceRelComplBallEquivRat.{u} p' le_rfl).symm
        ((projSpace_topTraceEquiv.{u} (p' + 1)).symm 1)))

private lemma stdBallThomClass_def (p' : ℕ) {r : ℝ} (hr : 0 < r)
    (heq : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ (0 : ℝ) < ‖x.val.down‖) =
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ x.val.down ≠ 0)) :
    stdBallThomClass.{u} p' hr =
      (contSimplexFamily (uliftBall.{u} (p' + 1) r)).relativeCast ℚ heq (2 * (p' + 1))
        (uliftBallExcisionEquivRat.{u} p' le_rfl hr
          ((projSpaceRelComplBallEquivRat.{u} p' le_rfl).symm
            ((projSpace_topTraceEquiv.{u} (p' + 1)).symm 1))) := rfl

attribute [irreducible] stdBallThomClass

private lemma uliftBall_thomClass_to_projSpace (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) :
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    letI := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
    let N := p' + 1
    let B := uliftBall.{u} N r
    let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
    let hsub : (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖) ⊆
        (Set.ofPred fun x : B ↦ x.val.down ≠ 0) :=
      fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ0 hx)
    ((uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr).symm.trans
        (projSpaceRelComplBallEquivSmooth.{u} p' hρ0))
      (relativeRatToSmoothSingular (Fin N → ℂ) B
        (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖) (2 * N)
        ((contSimplexFamily B).relativeMono ℚ hsub (2 * N)
          (stdBallThomClass.{u} p' (lt_of_le_of_lt hρ0 hρr)))) =
      singularToSmoothSingular N P_N (2 * N)
        (complexificationMap _ ((projSpace_topTraceEquiv.{u} N).symm 1)) := by
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  dsimp only
  let u₁ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))) (2 * (p' + 1)) :=
    (projSpace_topTraceEquiv.{u} (p' + 1)).symm 1
  let w₀ := (projSpaceRelComplBallEquivRat.{u} p' le_rfl).symm u₁
  have hK0_sub : projSpaceComplBall.{u} (p' + 1) ρ ≤ projSpaceComplBall.{u} (p' + 1) 0 :=
    fun x hx ↦ by
      rw [projSpace_mem_complBall_iff le_rfl]
      rcases (projSpace_mem_complBall_iff hρ0 x).mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_lt hρ0 h)
  let w_ρ := (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativeMono ℚ
    hK0_sub (2 * (p' + 1)) w₀
  have hw_ρ_eq : projSpaceRelComplBallEquivRat.{u} p' hρ0 w_ρ = u₁ := by
    rw [projSpaceRelComplBallEquivRat_mono p' hρ0 hK0_sub w₀]
    exact (projSpaceRelComplBallEquivRat.{u} p' le_rfl).apply_symm_apply u₁
  have hsub : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) ⊆
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ x.val.down ≠ 0) :=
    fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ0 hx)
  have hmono_comm : (contSimplexFamily (uliftBall.{u} (p' + 1) r)).relativeMono ℚ hsub
      (2 * (p' + 1)) (stdBallThomClass.{u} p' (lt_of_le_of_lt hρ0 hρr)) =
      uliftBallExcisionEquivRat.{u} p' hρ0 hρr w_ρ := by
    have hsub0 : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) ⊆
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ (0 : ℝ) < ‖x.val.down‖) :=
      fun _ hx ↦ lt_of_le_of_lt hρ0 hx
    rw [← uliftBallExcisionEquivRat_mono p' hρ0 hρr hsub0 hK0_sub w₀]
    have heq0 : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ (0 : ℝ) < ‖x.val.down‖) =
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ x.val.down ≠ 0) := by
      ext x; simp only [Set.mem_ofPred_eq, norm_pos_iff]
    rw [stdBallThomClass_def p' (lt_of_le_of_lt hρ0 hρr) heq0]
    exact relativeMono_relativeCast_eq (contSimplexFamily (uliftBall.{u} (p' + 1) r)) ℚ
      heq0 hsub hsub0 (2 * (p' + 1)) _
  rw [hmono_comm]
  have hnat_exc : (uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr).symm
      (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r)
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) (2 * (p' + 1))
        (uliftBallExcisionEquivRat.{u} p' hρ0 hρr w_ρ)) =
      relativeRatToSmoothSingular (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) w_ρ := by
    apply (uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr).injective
    rw [(uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr).apply_symm_apply]
    exact uliftBallExcisionEquiv_natural p' hρ0 hρr w_ρ
  have hnat_pair : projSpaceRelComplBallEquivSmooth.{u} p' hρ0
      (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ)
        (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (projSpaceComplBall.{u} (p' + 1) ρ : Set _) (2 * (p' + 1)) w_ρ) =
      singularToSmoothSingular (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (2 * (p' + 1)) (complexificationMap _ u₁) := by
    rw [← hw_ρ_eq]
    exact projSpaceRelComplBallEquiv_natural p' hρ0 w_ρ
  rw [LinearEquiv.trans_apply, hnat_exc, hnat_pair]

private lemma projSpace_stdTrace_eq_smoothProjectiveTrace (N : ℕ)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * N)) :
    let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
    let eDR := LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular N P_N (2 * N))
      (projSpace_cinfDeRhamToSmoothSingular_bijective.{u} N (2 * N))
    cinfDeRhamTraceTop N P_N (eDR.symm (singularToSmoothSingular N P_N (2 * N)
        (complexificationMap _ u))) =
      (smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N) u : ℂ) := by
  intro P_N eDR
  obtain ⟨⟨η_h, hω_harm⟩, hω_eq⟩ :=
    (projSpace_harmonicSingularComparisonIso.{u} N (2 * N)).harmonic_bijective.2
      (singularToSmoothSingular N P_N (2 * N) (complexificationMap _ u))
  have hω_cl : globalExtDeriv N P_N (2 * N) η_h = 0 :=
    harmonicDeRham_closed (fubiniStudyKahlerMetric.{u} N) hω_harm
  have hω_cinf : eDR.symm (singularToSmoothSingular N P_N (2 * N) (complexificationMap _ u)) =
      deRhamToCInfDeRham N P_N (2 * N) (deRhamClass η_h hω_cl) := by
    apply eDR.injective
    rw [eDR.apply_symm_apply]
    change singularToSmoothSingular N P_N (2 * N) (complexificationMap _ u) =
      cinfDeRhamToSmoothSingular N P_N (2 * N) (deRhamToCInfDeRham N P_N (2 * N)
        (deRhamClass η_h hω_cl))
    have hcomp := LinearMap.congr_fun
      (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham N P_N (2 * N)) (deRhamClass η_h hω_cl)
    rw [LinearMap.comp_apply] at hcomp
    rw [hcomp]
    exact hω_eq.symm
  have hLHS : cinfDeRhamTraceTop N P_N (eDR.symm (singularToSmoothSingular N P_N (2 * N)
      (complexificationMap _ u))) = smoothManifoldIntegral N P_N η_h := by
    rw [hω_cinf]
    have hcomp := LinearMap.congr_fun (cinfDeRhamTraceTop_comp_deRhamToCInfDeRham N P_N)
      (deRhamClass η_h hω_cl)
    simpa only [LinearMap.comp_apply, deRhamTraceTop_deRhamClass] using hcomp
  rw [hLHS]
  let cls_std : DeRhamCohomology N P_N (2 * N) := deRhamClass η_h hω_cl
  let _ := smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N)
  let _ := smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)
  let eId := projSpaceIdEmbedding.{u} N
  let ι := eId.holomorphicImmersion (d := N)
  let f_id : @HolomorphicMap N N P_N P_N inferInstance
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
      inferInstance (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N) :=
    ι.toHolomorphicMap
  let f_toFun : P_N → P_N := @HolomorphicMap.toFun N N P_N P_N inferInstance
    (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
    (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
    inferInstance (instChartedSpaceProjSpaceComplexPoints.{u} N)
    (instIsManifoldProjSpaceComplexPoints.{u} N) f_id
  have hbij : Function.Bijective f_toFun := by
    have heq : f_toFun = id := funext fun x ↦ ComplexPoints.map_id _ x
    rw [heq]; exact Function.bijective_id
  have hint_eq := @smoothManifoldIntegral_pullback_eq_of_holomorphicBijection N
    P_N P_N inferInstance (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
    (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)) inferInstance inferInstance
    inferInstance (instChartedSpaceProjSpaceComplexPoints.{u} N)
    (instIsManifoldProjSpaceComplexPoints.{u} N) inferInstance inferInstance
    f_id hbij η_h
  rw [← hint_eq]
  have hsp_eq : smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) (2 * N)
      (@deRhamToCInfDeRham N P_N _ (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
        (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)) (2 * N)
        (@deRhamCohomologyPullback N N P_N P_N _
          (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
          (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
          _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
          (instIsManifoldProjSpaceComplexPoints.{u} N)
          f_id (2 * N) cls_std)) =
      complexificationMap _ u := by
    apply (smoothProjective_singularToSmoothSingular_bijective (d := N)
      (toSpecC := projSpaceToSpecC.{u} N) (2 * N)).1
    let x_pb := @deRhamCohomologyPullback N N P_N P_N _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N) f_id (2 * N) cls_std
    have hL : singularToSmoothSingular N P_N (2 * N)
        (smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) (2 * N)
          (deRhamToCInfDeRham N P_N (2 * N) x_pb)) =
        cinfDeRhamToSmoothSingular N P_N (2 * N) (deRhamToCInfDeRham N P_N (2 * N) x_pb) := by
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc := (exists_goodCover_smoothProjective (d := N)
        (toSpecC := projSpaceToSpecC.{u} N)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular N P_N (2 * N))
        (singularToSmoothSingular_bijective_of_goodCover (2 * N) hgc)).apply_symm_apply _
    rw [hL]
    have hcomp_sp := LinearMap.congr_fun
      (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham N P_N (2 * N)) x_pb
    rw [LinearMap.comp_apply] at hcomp_sp
    rw [hcomp_sp]
    have hpb1 := @deRhamToSmoothSingular_pullback N N (2 * N) P_N P_N _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N) f_id cls_std
    have hpb2 := @singularToSmoothSingular_pullback N N (2 * N) P_N P_N _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N) f_id (complexificationMap _ u)
    rw [hpb1, show @deRhamToSmoothSingular N P_N _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
        (instIsManifoldProjSpaceComplexPoints.{u} N) (2 * N) cls_std =
        @singularToSmoothSingular N P_N _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
          (instIsManifoldProjSpaceComplexPoints.{u} N) (2 * N) (complexificationMap _ u) from hω_eq,
      ← hpb2]
    have hf_cont : Continuous f_toFun := by
      have heq : f_toFun = id := funext fun x ↦ ComplexPoints.map_id _ x
      rw [heq]; exact continuous_id
    have htop_id : TopCat.ofHom ⟨@HolomorphicMap.toFun N N P_N P_N inferInstance
        (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
        (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
        inferInstance (instChartedSpaceProjSpaceComplexPoints.{u} N)
        (instIsManifoldProjSpaceComplexPoints.{u} N) f_id, hf_cont⟩ =
        𝟙 (TopCat.of P_N) := by
      apply TopCat.ext; intro x; exact ComplexPoints.map_id _ x
    rw [htop_id, singularCohomologyPullback_id]; rfl
  have hcast := smoothProjective_canonicalTraceTop_cast (d := N)
    (toSpecC := projSpaceToSpecC.{u} N) u
  rw [← hsp_eq] at hcast
  dsimp only [smoothProjective_canonicalTraceTopC] at hcast
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hcast
  have hcomp2 := LinearMap.congr_fun
    (@cinfDeRhamTraceTop_comp_deRhamToCInfDeRham N P_N _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)) _ _)
    (@deRhamCohomologyPullback N N P_N P_N _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
      _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
      (instIsManifoldProjSpaceComplexPoints.{u} N)
      f_id (2 * N) cls_std)
  have hcomp2' : (@cinfDeRhamTraceTop N P_N _
      (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
      (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)) _ _)
      ((@deRhamToCInfDeRham N P_N _
        (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
        (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)) (2 * N))
        (@deRhamCohomologyPullback N N P_N P_N _
          (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
          (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
          _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
          (instIsManifoldProjSpaceComplexPoints.{u} N)
          f_id (2 * N) cls_std)) =
      @smoothManifoldIntegral N P_N _
        (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
        (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)) _ _
        (@pullbackForm N N P_N P_N _
          (smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N))
          (smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N))
          _ (instChartedSpaceProjSpaceComplexPoints.{u} N)
          (instIsManifoldProjSpaceComplexPoints.{u} N)
          f_id (2 * N) η_h) := hcomp2
  exact hcomp2'.symm.trans hcast.symm

/-- **Exact de Rham Characterization of `stdBallThomClass`**:
For ANY compactly supported `C^∞` `2(p'+1)`-form `η` on `B = uliftBall (p'+1) r` supported inside
the closed ball `{‖w‖ ≤ ρ}` (`0 ≤ ρ < r`), the smooth-singular relative class of `η` in
`H^{2(p'+1)}_{sm}(B, {‖w‖ > ρ}; ℂ)` equals
`(∫_B η) • relativeRatToSmoothSingular (relativeMono (stdBallThomClass p' hr))`! -/
theorem stdBallThomClass_eq_deRham (p' : ℕ) {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r)
    (η : letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
      CompactCInfForm (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r) (2 * (p' + 1)))
    (hη_supp : ∀ x : uliftBall.{u} (p' + 1) r, ρ < ‖x.val.down‖ →
      ∀ (e : OpenPartialHomeomorph (uliftBall.{u} (p' + 1) r) (Fin (p' + 1) → ℂ))
        (he : e ∈ atlas (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r)),
        x ∈ e.source → η.val.inChart e he (e x) = 0) :
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    let N := p' + 1
    let B := uliftBall.{u} N r
    let hsub : (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖) ⊆
        (Set.ofPred fun x : B ↦ x.val.down ≠ 0) :=
      fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ0 hx)
    let φ_η : ((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ
        (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)).obj (2 * N) :=
      ⟨realCInfDeRhamCochainMap (Fin N → ℂ) B (2 * N) η.val, fun σ hσ ↦
        realCInfSimplexIntegral_eq_zero_of_disjoint
          (C := (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)ᶜ) η.val
          (fun x hx e he hxe ↦ hη_supp x (not_not.mp hx) e he hxe) σ
          (by simpa only [compl_compl] using hσ)⟩
    have hφ_d : ((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ
        (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)).d (2 * N) φ_η = 0 := by
      apply Subtype.ext
      change realSmoothSingularCoboundary (Fin N → ℂ) B (2 * N)
        (realCInfDeRhamCochainMap (Fin N → ℂ) B (2 * N) η.val) = 0
      rw [realSmoothSingularCoboundary_deRhamCochainMap]
      have hd0 : realCInfExtDeriv (Fin N → ℂ) B (2 * N) η.val = 0 :=
        congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero η)
      rw [hd0, map_zero]
    ((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ
        (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)).mkClass φ_η hφ_d =
      compactManifoldIntegral N B η •
        relativeRatToSmoothSingular (Fin N → ℂ) B (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)
          (2 * N) ((contSimplexFamily B).relativeMono ℚ hsub (2 * N)
            (stdBallThomClass.{u} p' (lt_of_le_of_lt hρ0 hρr))) := by
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  intro N B hsub φ_η hφ_d
  let P_N := ComplexPoints (projSpaceToSpecC.{u} N)
  let e_sm := (uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr).symm.trans
    (projSpaceRelComplBallEquivSmooth.{u} p' hρ0)
  apply e_sm.injective
  rw [e_sm.map_smul]
  let u₁ : RationalSingularCohomology (TopCat.of P_N) (2 * N) :=
    (projSpace_topTraceEquiv.{u} N).symm 1
  rw [uliftBall_thomClass_to_projSpace.{u} p' hρ0 hρr]
  -- Compute image of LHS in `H^{2N}_{sm}(ℙ^N_ℂ)`: push `η` by extension-by-zero to `ℙ^N_ℂ`!
  let W_B : Opens P_N := projChartOpenBall.{u} N r
  let fromW := uliftBallFromProjOpenBall.{u} N r
  let toW := uliftBallToProjOpenBall.{u} N r
  let η_W : CompactCInfForm (Fin N → ℂ) W_B (2 * N) :=
    ⟨realCInfPullbackForm fromW (2 * N) η.val, by
      let K_W : Set W_B := Subtype.val ⁻¹' projChartClosedBall.{u} N ρ
      have hKW_comp : IsCompact K_W := isCompact_preimage_opens W_B
        (isCompact_projChartClosedBall.{u} N ρ) (by
          rintro _ ⟨w, hw, rfl⟩; refine ⟨w, ?_, rfl⟩
          rw [Metric.mem_ball, dist_zero_right]
          rw [Metric.mem_closedBall, dist_zero_right] at hw; linarith)
      refine ⟨K_W, hKW_comp, fun y hy eW heW hyeW ↦ ?_⟩
      have hgt : ρ < ‖(fromW.toFun y).val.down‖ := by
        have hnot : y.val ∉ projChartClosedBall.{u} N ρ := hy
        have hmem := (projSpace_mem_complBall_iff hρ0 y.val).mp hnot
        obtain ⟨w, _, hw_eq⟩ := y.prop
        have hin0 : y.val ∈ projChartSet.{u} N 0 :=
          hw_eq ▸ (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w)
        exact hmem.resolve_left (not_not.mpr hin0)
      let eB := chartAt (Fin N → ℂ) (fromW.toFun y)
      rw [realCInfPullbackForm_inChart_of_mem fromW η.val heW (chart_mem_atlas _ _)
        (eW.map_source hyeW) (by rw [eW.left_inv hyeW]; exact mem_chart_source _ _),
        eW.left_inv hyeW, hη_supp _ hgt eB (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl⟩
  let η_P : CompactCInfForm (Fin N → ℂ) P_N (2 * N) :=
    compactCInfExtendByZeroForm (Fin N → ℂ) W_B (2 * N) η_W
  have hηP_supp : ∀ x ∉ projChartClosedBall.{u} N ρ,
      ∀ (e : OpenPartialHomeomorph P_N (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) P_N),
        x ∈ e.source → η_P.val.inChart e he (e x) = 0 := by
    intro x hx e he hxe
    by_cases hxW : x ∈ W_B
    · rw [compactCInfExtendByZeroForm_inChart_of_mem W_B η_W he (e.map_source hxe)
        (by rwa [e.left_inv hxe])]
      have hsym : e.symm (e x) = x := e.left_inv hxe
      let y : W_B := ⟨e.symm (e x), by rwa [hsym]⟩
      have hgt : ρ < ‖(fromW.toFun y).val.down‖ := by
        have hnot : y.val ∉ projChartClosedBall.{u} N ρ := by change e.symm (e x) ∉ _; rwa [hsym]
        obtain ⟨w, _, hw_eq⟩ := y.prop
        have hin0 : y.val ∈ projChartSet.{u} N 0 :=
          hw_eq ▸ (projSpaceOpenChart.{u} N 0).map_target (Set.mem_univ w)
        exact ((projSpace_mem_complBall_iff hρ0 y.val).mp hnot).resolve_left (not_not.mpr hin0)
      let eW := chartAt (Fin N → ℂ) y
      let eB := chartAt (Fin N → ℂ) (fromW.toFun y)
      change ((realCInfPullbackForm fromW (2 * N) η.val).inChart eW (chart_mem_atlas _ y)
        (eW y)).compContinuousLinearMap _ = 0
      rw [realCInfPullbackForm_inChart_of_mem fromW η.val (chart_mem_atlas _ y)
        (chart_mem_atlas _ _)
        (eW.map_source (mem_chart_source _ y))
        (by rw [eW.left_inv (mem_chart_source _ y)]; exact mem_chart_source _ _),
        eW.left_inv (mem_chart_source _ y),
        hη_supp _ hgt eB (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
    · exact compactCInfExtendByZeroForm_inChart_of_notMem W_B η_W he (by rwa [e.left_inv hxe])
  let φ_P : ((smoothSimplexFamily (Fin N → ℂ) P_N).relativeCochainComplex ℂ
      (projSpaceComplBall.{u} N ρ : Set P_N)).obj (2 * N) :=
    ⟨realCInfDeRhamCochainMap (Fin N → ℂ) P_N (2 * N) η_P.val, fun σ hσ ↦
      realCInfSimplexIntegral_eq_zero_of_disjoint η_P.val hηP_supp σ hσ⟩
  have hφP_d : ((smoothSimplexFamily (Fin N → ℂ) P_N).relativeCochainComplex ℂ
      (projSpaceComplBall.{u} N ρ : Set P_N)).d (2 * N) φ_P = 0 := by
    apply Subtype.ext
    change realSmoothSingularCoboundary (Fin N → ℂ) P_N (2 * N)
      (realCInfDeRhamCochainMap (Fin N → ℂ) P_N (2 * N) η_P.val) = 0
    rw [realSmoothSingularCoboundary_deRhamCochainMap]
    have hd0 : realCInfExtDeriv (Fin N → ℂ) P_N (2 * N) η_P.val = 0 :=
      congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero η_P)
    rw [hd0, map_zero]
  have hLHS_exc : (uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr)
      (((smoothSimplexFamily (Fin N → ℂ) P_N).relativeCochainComplex ℂ
        (projSpaceComplBall.{u} N ρ : Set P_N)).mkClass φ_P hφP_d) =
      ((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ
        (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)).mkClass φ_η hφ_d := by
    rw [uliftBallExcisionEquivSmooth_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    let incW := RealSmoothMap.opensSubtypeVal (E := Fin N → ℂ) W_B
    have hmap_eq : uliftBallToProjSpaceSmoothMap.{u} N r = incW.comp toW :=
      RealSmoothMap.ext fun _ ↦ rfl
    have hpb_eq : realCInfPullbackForm (uliftBallToProjSpaceSmoothMap.{u} N r) (2 * N) η_P.val =
        η.val := by
      rw [hmap_eq, realCInfPullbackForm_comp]
      change realCInfPullbackForm toW (2 * N)
        (realCInfPullbackForm incW (2 * N)
          (compactCInfExtendByZeroForm (Fin N → ℂ) W_B (2 * N) η_W).val)
        = η.val
      rw [realCInfPullbackForm_compactCInfExtendByZeroForm]
      change realCInfPullbackForm toW (2 * N) (realCInfPullbackForm fromW (2 * N) η.val) = η.val
      rw [← realCInfPullbackForm_comp]
      have hid : fromW.comp toW = RealSmoothMap.id (Fin N → ℂ) B :=
        RealSmoothMap.ext fun x ↦ Subtype.ext (ULift.ext
          ((projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ _)))
      rw [hid, realCInfPullbackForm_id]
    have hsim := realCInfSimplexIntegral_pullbackForm (uliftBallToProjSpaceSmoothMap.{u} N r)
      σ η_P.val
    rw [hpb_eq] at hsim
    exact hsim.symm
  have hηP_d : realCInfExtDeriv (Fin N → ℂ) P_N (2 * N) η_P.val = 0 :=
    congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero η_P)
  let y_P : SmoothSingularCohomology N P_N (2 * N) :=
    realCInfDeRhamToSmoothSingular (Fin N → ℂ) P_N (2 * N) (realCInfDeRhamClass η_P.val hηP_d)
  have hLHS_P : e_sm (((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ
      (Set.ofPred fun x : B ↦ ρ < ‖x.val.down‖)).mkClass φ_η hφ_d) = y_P := by
    dsimp only [e_sm, LinearEquiv.trans_apply]
    rw [← hLHS_exc, LinearEquiv.symm_apply_apply]
    exact projSpaceRelComplBallEquivSmooth_mkClass.{u} p' hρ0 η_P.val hηP_d φ_P rfl hφP_d
  rw [hLHS_P]
  -- Both sides lie in the 1-dimensional space `SmoothSingularCohomology N P_N (2 * N)`!
  let eDR := LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular N P_N (2 * N))
    (projSpace_cinfDeRhamToSmoothSingular_bijective.{u} N (2 * N))
  have hfin1 : Module.finrank ℂ (CInfDeRhamCohomology N P_N (2 * N)) = 1 := by
    rw [eDR.finrank_eq, projSpace_smoothSingularCohomology_finrank N (2 * N)]
    simp
  have htr_eq : ∀ a b : CInfDeRhamCohomology N P_N (2 * N),
      cinfDeRhamTraceTop N P_N a = cinfDeRhamTraceTop N P_N b → a = b := by
    intro a b hab
    have htr_ne : cinfDeRhamTraceTop N P_N ≠ 0 := by
      intro h0
      obtain ⟨ω₀, hω₀⟩ := (convexOpen_compactDeRham_props.{u} B (uliftBall_convex N r)
        (uliftBall_zero_mem (lt_of_le_of_lt hρ0 hρr))).2.2 1
      obtain ⟨⟨ω₀_f, hω₀_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ω₀
      let ω₀_c : CompactCInfForm (Fin N → ℂ) B (2 * N) := ω₀_f
      have hω₀_d : compactCInfExtDeriv (Fin N → ℂ) B (2 * N) ω₀_c = 0 := hω₀_cl
      change compactDeRhamTraceTop N B (compactCInfDeRhamClass ω₀_c hω₀_d) = 1 at hω₀
      rw [compactDeRhamTraceTop_mkClass] at hω₀
      have hint_P := (compactManifoldIntegral_extendByZero_uliftBall.{u} N
        (lt_of_le_of_lt hρ0 hρr) ω₀_f).trans hω₀
      let ω₀_P := compactCInfExtendByZeroForm (Fin N → ℂ) W_B (2 * N)
        ⟨realCInfPullbackForm fromW (2 * N) ω₀_f.val, by
          obtain ⟨K₀, hK₀, hηK₀⟩ := ω₀_f.prop
          refine ⟨toW.toFun '' K₀, hK₀.image toW.continuous, fun y hy eW heW hyeW ↦ ?_⟩
          have hnotK : fromW.toFun y ∉ K₀ := fun hmem ↦ hy ⟨fromW.toFun y, hmem, by
            apply Subtype.ext; obtain ⟨w, _, hw_eq⟩ := y.prop
            change (projSpaceOpenChart.{u} N 0).symm (projSpaceOpenChart.{u} N 0 y.val) = y.val
            rw [← hw_eq, (projSpaceOpenChart.{u} N 0).right_inv (Set.mem_univ w)]⟩
          let eB := chartAt (Fin N → ℂ) (fromW.toFun y)
          rw [realCInfPullbackForm_inChart_of_mem fromW ω₀_f.val heW (chart_mem_atlas _ _)
            (eW.map_source hyeW) (by rw [eW.left_inv hyeW]; exact mem_chart_source _ _),
            eW.left_inv hyeW, hηK₀ _ hnotK eB (chart_mem_atlas _ _) (mem_chart_source _ _)]
          ext _; rfl⟩
      have h0val := LinearMap.congr_fun h0 ((cinfDeRhamEquivReal N P_N (2 * N)).symm
        (compactCInfDeRhamEquivOfCompact (Fin N → ℂ) P_N (2 * N)
          (compactCInfDeRhamClass ω₀_P (compactCInfExtDeriv_top_eq_zero ω₀_P))))
      have htr_c := LinearMap.congr_fun
        (compactDeRhamTraceTop_eq_cinfDeRhamTraceTop_of_compact N P_N)
        (compactCInfDeRhamClass ω₀_P (compactCInfExtDeriv_top_eq_zero ω₀_P))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, compactDeRhamTraceTop_mkClass]
        at htr_c
      have h0' : cinfDeRhamTraceTop N P_N ((cinfDeRhamEquivReal N P_N (2 * N)).symm
          (compactCInfDeRhamEquivOfCompact (Fin N → ℂ) P_N (2 * N)
            (compactCInfDeRhamClass ω₀_P (compactCInfExtDeriv_top_eq_zero ω₀_P)))) = 0 := h0val
      rw [← htr_c, hint_P] at h0'; exact one_ne_zero h0'
    obtain ⟨v, hv⟩ : ∃ v, cinfDeRhamTraceTop N P_N v ≠ 0 := by
      by_contra h; push Not at h; exact htr_ne (LinearMap.ext h)
    have : Module.Finite ℂ (CInfDeRhamCohomology N P_N (2 * N)) :=
      Module.finite_of_finrank_pos (by omega)
    have hsurj : Function.Surjective (cinfDeRhamTraceTop N P_N) := fun c ↦
      ⟨(c * (cinfDeRhamTraceTop N P_N v)⁻¹) • v, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
    have hinj : Function.Injective (cinfDeRhamTraceTop N P_N) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hfin1, Module.finrank_self])).mpr hsurj
    exact hinj hab
  -- Now compare the traces of both sides in `CInfDeRhamCohomology N P_N (2 * N)`!
  apply eDR.symm.injective
  apply htr_eq
  rw [LinearEquiv.map_smul, map_smul]
  have hLHS_tr : cinfDeRhamTraceTop N P_N (eDR.symm y_P) = compactManifoldIntegral N B η := by
    have h1 : eDR.symm y_P =
        (cinfDeRhamEquivReal N P_N (2 * N)).symm
          (compactCInfDeRhamEquivOfCompact (Fin N → ℂ) P_N (2 * N)
            (compactCInfDeRhamClass η_P (compactCInfExtDeriv_top_eq_zero η_P))) := by
      apply eDR.injective; rw [eDR.apply_symm_apply]
      have hy := (cinfDeRhamEquivReal N P_N (2 * N)).apply_symm_apply
        (compactCInfDeRhamEquivOfCompact (Fin N → ℂ) P_N (2 * N)
          (compactCInfDeRhamClass η_P (compactCInfExtDeriv_top_eq_zero η_P)))
      change y_P = realCInfDeRhamToSmoothSingular (Fin N → ℂ) P_N (2 * N)
        ((cinfDeRhamEquivReal N P_N (2 * N)) ((cinfDeRhamEquivReal N P_N (2 * N)).symm
          (compactCInfDeRhamEquivOfCompact (Fin N → ℂ) P_N (2 * N)
            (compactCInfDeRhamClass η_P (compactCInfExtDeriv_top_eq_zero η_P)))))
      rw [hy]; rfl
    rw [h1]
    have htr_c := LinearMap.congr_fun (compactDeRhamTraceTop_eq_cinfDeRhamTraceTop_of_compact N P_N)
      (compactCInfDeRhamClass η_P (compactCInfExtDeriv_top_eq_zero η_P))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, compactDeRhamTraceTop_mkClass]
      at htr_c
    rw [← htr_c]
    exact compactManifoldIntegral_extendByZero_uliftBall.{u} N (lt_of_le_of_lt hρ0 hρr) η
  have hRHS_tr : cinfDeRhamTraceTop N P_N
      (eDR.symm (singularToSmoothSingular N P_N (2 * N) (complexificationMap _ u₁))) = 1 := by
    rw [projSpace_stdTrace_eq_smoothProjectiveTrace.{u} N u₁]
    have hu1 : smoothProjective_canonicalTraceTop (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) u₁ = 1 := by
      rw [← projSpace_topTraceEquiv_apply.{u} N u₁]
      exact (projSpace_topTraceEquiv.{u} N).apply_symm_apply 1
    rw [hu1, Rat.cast_one]
  rw [hLHS_tr, hRHS_tr, smul_eq_mul, mul_one]

/-- Nonvanishing of the smooth-singular relative image of `stdBallThomClass p' hr` in
`H^{2(p'+1)}_{sm}(B_ℂ(0, r), {‖w‖ > ρ}; ℂ)` for every `0 ≤ ρ < r`. -/
theorem stdBallThomClass_relativeRatToSmoothSingular_ne_zero (p' : ℕ) {r ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρr : ρ < r) :
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r)
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r ↦ ρ < ‖x.val.down‖) (2 * (p' + 1))
      ((contSimplexFamily (uliftBall.{u} (p' + 1) r)).relativeMono ℚ
        (fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ0 hx)) (2 * (p' + 1))
        (stdBallThomClass.{u} p' (lt_of_le_of_lt hρ0 hρr))) ≠ 0 := by
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  intro h0
  have h1 := congrArg ((uliftBallExcisionEquivSmooth.{u} p' hρ0 hρr).symm.trans
    (projSpaceRelComplBallEquivSmooth.{u} p' hρ0)) h0
  rw [map_zero, uliftBall_thomClass_to_projSpace.{u} p' hρ0 hρr] at h1
  let P_N := ComplexPoints (projSpaceToSpecC.{u} (p' + 1))
  let eDR := LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular (p' + 1) P_N (2 * (p' + 1)))
    (projSpace_cinfDeRhamToSmoothSingular_bijective.{u} (p' + 1) (2 * (p' + 1)))
  have htr := congrArg (fun z ↦ cinfDeRhamTraceTop (p' + 1) P_N (eDR.symm z)) h1
  have heDR0 : eDR.symm 0 = 0 := eDR.injective <| by
    rw [eDR.apply_symm_apply]
    exact (LinearMap.map_zero (cinfDeRhamToSmoothSingular (p' + 1) P_N (2 * (p' + 1)))).symm
  have hstd := projSpace_stdTrace_eq_smoothProjectiveTrace.{u} (p' + 1)
    ((projSpace_topTraceEquiv.{u} (p' + 1)).symm 1)
  dsimp only at hstd
  rw [heDR0, LinearMap.map_zero, hstd, ← projSpace_topTraceEquiv_apply.{u} (p' + 1),
    (projSpace_topTraceEquiv.{u} (p' + 1)).apply_symm_apply, Rat.cast_one] at htr
  exact one_ne_zero htr

/-- Helper: `complexificationMap : V →ₗ[ℚ] Complexification V` is injective over `ℚ`. -/
private lemma thomComplexificationMap_injective {V : Type*} [AddCommGroup V] [Module ℚ V] :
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

lemma pullbackRelativeHom_cohom_mkClass_eq {M₁ M₂ : Type u} [TopologicalSpace M₁]
    [TopologicalSpace M₂] {F₁ : SimplexFamily M₁} {F₂ : SimplexFamily M₂}
    (K : Type*) [Field K] {A₁ : Set M₁} {A₂ : Set M₂}
    (f : SimplexFamilyMap F₁ F₂) (hf : Set.MapsTo f.toFun A₁ A₂) (k : ℕ)
    {x₂ : (F₂.relativeCochainComplex K A₂).obj k}
    {hx₂ : (F₂.relativeCochainComplex K A₂).d k x₂ = 0}
    {x₁ : (F₁.relativeCochainComplex K A₁).obj k}
    {hx₁ : (F₁.relativeCochainComplex K A₁).d k x₁ = 0}
    (h : (f.pullbackRelativeHom K hf).f k x₂ = x₁) :
    (f.pullbackRelativeHom K hf).cohom k ((F₂.relativeCochainComplex K A₂).mkClass x₂ hx₂) =
      (F₁.relativeCochainComplex K A₁).mkClass x₁ hx₁ :=
  congrArg Submodule.Quotient.mk (Subtype.ext h)

private lemma exists_pulledBack_unitForm_uliftBall (p' : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (f g : (Fin (p' + 1) → ℂ) → (Fin (p' + 1) → ℂ))
    (hf_cd : ContDiffOn ℂ ω f (Metric.ball (0 : Fin (p' + 1) → ℂ) r₁))
    (hf_maps : Set.MapsTo f (Metric.ball 0 r₁) (Metric.ball 0 r₂))
    (hf_zero : f 0 = 0)
    (hf_open : IsOpen (f '' Metric.ball 0 r₁))
    (hg_cont : ContinuousOn g (f '' Metric.ball 0 r₁))
    (hgf : ∀ w ∈ Metric.ball (0 : Fin (p' + 1) → ℂ) r₁, g (f w) = w) :
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    let N := p' + 1
    let B₁ := uliftBall.{u} N r₁
    let B₂ := uliftBall.{u} N r₂
    let fSmooth : RealSmoothMap (Fin N → ℂ) (Fin N → ℂ) B₁ B₂ :=
      RealSmoothMap.ofULiftOpen f (fun x ↦ hf_maps x.prop)
        ((hf_cd.restrict_scalars ℝ).of_le (by simp))
    ∃ (ρ₁ ρ₂ : ℝ) (_ : 0 < ρ₁) (_ : ρ₁ < r₁) (_ : 0 < ρ₂) (_ : ρ₂ < r₂),
      Set.MapsTo fSmooth.toFun
        (Set.ofPred fun x : B₁ ↦ ρ₁ < ‖x.val.down‖)
        (Set.ofPred fun y : B₂ ↦ ρ₂ < ‖y.val.down‖) ∧
      ∃ (η₁ : CompactCInfForm (Fin N → ℂ) B₁ (2 * N))
        (η₂ : CompactCInfForm (Fin N → ℂ) B₂ (2 * N)),
        η₁.val = realCInfPullbackForm fSmooth (2 * N) η₂.val ∧
        compactManifoldIntegral N B₁ η₁ = 1 ∧
        compactManifoldIntegral N B₂ η₂ = 1 ∧
        (∀ x : B₁, ρ₁ < ‖x.val.down‖ →
          ∀ (e : OpenPartialHomeomorph B₁ (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) B₁),
            x ∈ e.source → η₁.val.inChart e he (e x) = 0) ∧
        (∀ y : B₂, ρ₂ < ‖y.val.down‖ →
          ∀ (e : OpenPartialHomeomorph B₂ (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) B₂),
            y ∈ e.source → η₂.val.inChart e he (e y) = 0) := by
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  intro N B₁ B₂ fSmooth
  let fMap : B₁ → B₂ := fun x ↦ ⟨ULift.up (f x.val.down), hf_maps x.prop⟩
  have hf_inj : Set.InjOn f (Metric.ball (0 : Fin N → ℂ) r₁) := fun a ha b hb hab ↦ by
    have := congrArg g hab; rwa [hgf a ha, hgf b hb] at this
  -- Step 1: Pick `0 < ρ₂ < r₂` with `closedBall 0 ρ₂ ⊆ f '' ball 0 r₁`!
  have h0_img : (0 : Fin N → ℂ) ∈ f '' Metric.ball 0 r₁ :=
    ⟨0, Metric.mem_ball_self hr₁, hf_zero⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hf_open 0 h0_img
  let ρ₂ : ℝ := min (δ₂ / 2) (r₂ / 2)
  have hρ₂_pos : 0 < ρ₂ := lt_min (half_pos hδ₂_pos) (half_pos hr₂)
  have hρ₂_r₂ : ρ₂ < r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)
  have hcb₂_sub : Metric.closedBall (0 : Fin N → ℂ) ρ₂ ⊆ f '' Metric.ball 0 r₁ := fun y hy ↦
    hδ₂_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₂_pos)))
  -- Step 2: `K₁ := g '' closedBall 0 ρ₂` is compact in `ball 0 r₁`, so fits in `closedBall 0 ρ₁`!
  let K₁ : Set (Fin N → ℂ) := g '' Metric.closedBall (0 : Fin N → ℂ) ρ₂
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall (0 : Fin N → ℂ) ρ₂).image_of_continuousOn (hg_cont.mono hcb₂_sub)
  have hK₁_sub : K₁ ⊆ Metric.ball (0 : Fin N → ℂ) r₁ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hcb₂_sub hy
    rwa [hgf w hw]
  have h0_K₁ : (0 : Fin N → ℂ) ∈ K₁ :=
    ⟨0, Metric.mem_closedBall_self hρ₂_pos.le, by
      change g 0 = 0
      conv_lhs => rw [← hf_zero]
      exact hgf 0 (Metric.mem_ball_self hr₁)⟩
  obtain ⟨w_max, hw_max_K₁, hw_max⟩ :=
    hK₁_comp.exists_isMaxOn ⟨0, h0_K₁⟩ continuous_norm.continuousOn
  have hw_max_lt : ‖w_max‖ < r₁ := by
    have := hK₁_sub hw_max_K₁; rwa [Metric.mem_ball, dist_zero_right] at this
  let ρ₁ : ℝ := (‖w_max‖ + r₁) / 2
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith [norm_nonneg w_max]
  have hρ₁_r₁ : ρ₁ < r₁ := by dsimp only [ρ₁]; linarith
  have hK₁_cb : K₁ ⊆ Metric.closedBall (0 : Fin N → ℂ) ρ₁ := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖w‖ ≤ ‖w_max‖ := hw_max hw
    dsimp only [ρ₁]; linarith
  have hf_maps_rho : Set.MapsTo fMap (Set.ofPred fun x : B₁ ↦ ρ₁ < ‖x.val.down‖)
      (Set.ofPred fun y : B₂ ↦ ρ₂ < ‖y.val.down‖) := by
    intro x hx
    change ρ₂ < ‖f x.val.down‖
    by_contra hle; push Not at hle
    have hmem : x.val.down ∈ K₁ :=
      ⟨f x.val.down, by rwa [Metric.mem_closedBall, dist_zero_right], hgf x.val.down x.prop⟩
    have hle1 : ‖x.val.down‖ ≤ ρ₁ := by
      have := hK₁_cb hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
    linarith [show ρ₁ < ‖x.val.down‖ from hx]
  -- Step 3: Build unit-integral `2N`-form `η₂` on `uliftBall N ρ₂`, extend to `B₂`, pull back:
  let Bρ₂ := uliftBall.{u} N ρ₂
  obtain ⟨η₀_cls, hη₀_tr⟩ :=
    (convexOpen_compactDeRham_props.{u} Bρ₂ (uliftBall_convex N ρ₂)
      (uliftBall_zero_mem hρ₂_pos)).2.2 1
  obtain ⟨⟨η₀, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ η₀_cls
  have hη₀_int : compactManifoldIntegral N Bρ₂ η₀ = 1 := hη₀_tr
  obtain ⟨f₂, hf₂_cd, K₂, hK₂_comp, hK₂_sub, hf₂_supp, hη₀_eq⟩ :=
    exists_euclideanForm_of_compactCInfForm Bρ₂ η₀
  have hK₂_B₂ : K₂ ⊆ ULift.up ⁻¹' (B₂ : Set (ULift.{u} (Fin N → ℂ))) := fun w hw ↦ by
    have h1 : w ∈ Metric.ball (0 : Fin N → ℂ) ρ₂ := hK₂_sub hw
    rw [Metric.mem_ball, dist_zero_right] at h1
    change w ∈ Metric.ball 0 r₂; rw [Metric.mem_ball, dist_zero_right]; linarith
  let η₂ : CompactCInfForm (Fin N → ℂ) B₂ (2 * N) :=
    compactCInfFormOfULiftOpen.{u} B₂ f₂ hf₂_cd hK₂_comp hK₂_B₂ hf₂_supp
  have hη₂_int : compactManifoldIntegral N B₂ η₂ = 1 := by
    rw [compactManifoldIntegral_ofULiftOpen]
    rw [hη₀_eq, compactManifoldIntegral_ofULiftOpen] at hη₀_int
    exact hη₀_int
  have hη₂_supp : ∀ y : B₂, ρ₂ < ‖y.val.down‖ →
      ∀ (e : OpenPartialHomeomorph B₂ (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) B₂),
        y ∈ e.source → η₂.val.inChart e he (e y) = 0 := by
    intro y hy e he hye
    have hnotK₂ : y.val.down ∉ K₂ := fun hmem ↦ by
      have h1 : y.val.down ∈ Metric.ball (0 : Fin N → ℂ) ρ₂ := hK₂_sub hmem
      rw [Metric.mem_ball, dist_zero_right] at h1
      linarith
    change (realCInfPullbackForm (uliftOpenInclMap.{u} B₂) (2 * N)
      (realCInfFormOfULift.{u} f₂ hf₂_cd)).inChart e he (e y) = 0
    rw [realCInfPullbackForm_inChart_of_mem (uliftOpenInclMap.{u} B₂) _
      he (Set.mem_singleton _) (e.map_source hye) (Set.mem_univ _),
      realCInfFormOfULift_inChart, e.left_inv hye]
    have hpt : (uliftRealChart.{u} (Fin N → ℂ)) ((uliftOpenInclMap.{u} B₂).toFun y) = y.val.down :=
      rfl
    rw [hpt, hf₂_supp _ hnotK₂]
    ext _; rfl
  -- Pulled-back form `η₁ := fSmooth^* η₂` on `B₁`!
  let η₁ : CompactCInfForm (Fin N → ℂ) B₁ (2 * N) :=
    ⟨realCInfPullbackForm fSmooth (2 * N) η₂.val, by
      let K₁_B₁ : Set B₁ := (fun x : B₁ ↦ x.val.down) ⁻¹' K₁
      have hK₁_B₁_comp : IsCompact K₁_B₁ := isCompact_uliftOpen_preimage B₁ hK₁_comp hK₁_sub
      refine ⟨K₁_B₁, hK₁_B₁_comp, fun x hx e he hxe ↦ ?_⟩
      have hgt₂ : ρ₂ < ‖f x.val.down‖ := by
        by_contra hle; push Not at hle
        apply hx
        exact ⟨f x.val.down, by rwa [Metric.mem_closedBall, dist_zero_right], hgf x.val.down x.prop⟩
      let e₂ := chartAt (Fin N → ℂ) (fSmooth.toFun x)
      rw [realCInfPullbackForm_inChart_of_mem fSmooth η₂.val he (chart_mem_atlas _ _)
        (e.map_source hxe) (by rw [e.left_inv hxe]; exact mem_chart_source _ _),
        e.left_inv hxe, hη₂_supp _ hgt₂ e₂ (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl⟩
  have hη₁_supp : ∀ x : B₁, ρ₁ < ‖x.val.down‖ →
      ∀ (e : OpenPartialHomeomorph B₁ (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) B₁),
        x ∈ e.source → η₁.val.inChart e he (e x) = 0 := by
    intro x hx e he hxe
    have hgt₂ : ρ₂ < ‖f x.val.down‖ := hf_maps_rho hx
    let e₂ := chartAt (Fin N → ℂ) (fSmooth.toFun x)
    rw [realCInfPullbackForm_inChart_of_mem fSmooth η₂.val he (chart_mem_atlas _ _)
      (e.map_source hxe) (by rw [e.left_inv hxe]; exact mem_chart_source _ _),
      e.left_inv hxe, hη₂_supp _ hgt₂ e₂ (chart_mem_atlas _ _) (mem_chart_source _ _)]
    ext _; rfl
  -- Step 4: `compactManifoldIntegral N B₁ η₁ = compactManifoldIntegral N B₂ η₂ = 1`
  -- by `det_restrictScalars_complex` (`det_ℝ(Df) = |det_ℂ(Df)|² ≥ 0`) + change of variables!
  have hη₁_int : compactManifoldIntegral N B₁ η₁ = 1 := by
    let x0₁ : B₁ := ⟨ULift.up 0, uliftBall_zero_mem hr₁⟩
    let e₁ := chartAt (Fin N → ℂ) x0₁
    let x0₂ : B₂ := ⟨ULift.up 0, uliftBall_zero_mem hr₂⟩
    let e₂ := chartAt (Fin N → ℂ) x0₂
    have hK₁_B₁_comp : IsCompact ((fun x : B₁ ↦ x.val.down) ⁻¹' K₁) :=
      isCompact_uliftOpen_preimage B₁ hK₁_comp hK₁_sub
    have hη₁_K₁ : ∀ x ∉ (fun x : B₁ ↦ x.val.down) ⁻¹' K₁,
        ∀ (e : OpenPartialHomeomorph B₁ (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) B₁),
          x ∈ e.source → η₁.val.inChart e he (e x) = 0 := by
      intro x hx e he hxe
      have hgt₂ : ρ₂ < ‖f x.val.down‖ := by
        by_contra hle; push Not at hle
        exact hx ⟨f x.val.down, by rwa [Metric.mem_closedBall, dist_zero_right],
          hgf x.val.down x.prop⟩
      let eB₂ := chartAt (Fin N → ℂ) (fSmooth.toFun x)
      rw [realCInfPullbackForm_inChart_of_mem fSmooth η₂.val he (chart_mem_atlas _ _)
        (e.map_source hxe) (by rw [e.left_inv hxe]; exact mem_chart_source _ _),
        e.left_inv hxe, hη₂_supp _ hgt₂ eB₂ (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
    rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset (chart_mem_atlas _ x0₁) η₁
      hK₁_B₁_comp (fun x _ ↦ uliftBall_chartAt_source x0₁ x)
      (fun e' he' w hwt hnotK ↦ by
        have hpt : w = e' (e'.symm w) := (e'.right_inv hwt).symm
        rw [hpt]; exact hη₁_K₁ _ hnotK e' he' (e'.map_target hwt))]
    have htgt₁ : e₁.target = Metric.ball (0 : Fin N → ℂ) r₁ := uliftBall_chartAt_target x0₁
    dsimp only [chartIntegral]
    rw [htgt₁]
    -- Pointwise: `(fSmooth^* η₂)(w)(stdRealBasis) = |det_ℝ(Df(w))| • f₂(f w)(stdRealBasis)`!
    have hpt : ∀ w ∈ Metric.ball (0 : Fin N → ℂ) r₁,
        η₁.val.inChart e₁ (chart_mem_atlas _ x0₁) w (stdRealBasis N) =
          |(fderiv ℝ f w).det| • f₂ (f w) (stdRealBasis N) := by
      intro w hw
      have hw₁ : w ∈ e₁.target := htgt₁.symm ▸ hw
      have hfw : fSmooth.toFun (e₁.symm w) ∈ e₂.source := uliftBall_chartAt_source x0₂ _
      rw [realCInfPullbackForm_inChart_of_mem fSmooth η₂.val (chart_mem_atlas _ x0₁)
        (chart_mem_atlas _ x0₂) hw₁ hfw]
      have hev_f : (e₂ ∘ fSmooth.toFun ∘ e₁.symm) =ᶠ[𝓝 w] f := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        have hz₁ : z ∈ e₁.target := htgt₁.symm ▸ hz
        have hval : (e₁.symm z).val.down = z := e₁.right_inv hz₁
        change f (e₁.symm z).val.down = f z; rw [hval]
      have hpt_f : e₂ (fSmooth.toFun (e₁.symm w)) = f w := by
        have hval : (e₁.symm w).val.down = w := e₁.right_inv hw₁
        change f (e₁.symm w).val.down = f w; rw [hval]
      rw [hev_f.fderiv_eq, hpt_f]
      have hη₂_val : η₂.val.inChart e₂ (chart_mem_atlas _ x0₂) (f w) = f₂ (f w) :=
        compactCInfFormOfULiftOpen_inChart B₂ f₂ hf₂_cd hK₂_comp hK₂_B₂ hf₂_supp x0₂
          (uliftBall_chartAt_target x0₂ ▸ hf_maps hw)
      rw [hη₂_val]
      -- `f₂(f w) ∘ Df(w) = det_ℝ(Df(w)) • f₂(f w)` and `det_ℝ(Df(w)) ≥ 0` (holomorphic)!
      have hdet_eq : (f₂ (f w)).compContinuousLinearMap (fderiv ℝ f w) (stdRealBasis N) =
          ((fderiv ℝ f w).det) • f₂ (f w) (stdRealBasis N) := by
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have h := topAlt_compCLM_stdRealBasis (f₂ (f w)) (fderiv ℝ f w)
        simpa [ContinuousLinearMap.det, Complex.real_smul] using h
      have hdiffC : DifferentiableAt ℂ f w :=
        (hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ f w = (fderiv ℂ f w).restrictScalars ℝ :=
        (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
      have hdet_nn : 0 ≤ (fderiv ℝ f w).det := by
        rw [ContinuousLinearMap.det, hfd_eq]
        exact det_restrictScalars_complex_nonneg (fderiv ℂ f w).toLinearMap
      rw [hdet_eq, abs_of_nonneg hdet_nn]
    change ∫ w in Metric.ball (0 : Fin N → ℂ) r₁,
        (η₁.val.inChart e₁ (chart_mem_atlas _ x0₁) w) (stdRealBasis N) = 1
    rw [MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt]
    have hfd_w : ∀ w ∈ Metric.ball (0 : Fin N → ℂ) r₁,
        HasFDerivWithinAt f (fderiv ℝ f w) (Metric.ball 0 r₁) w := fun w hw ↦
      ((hf_cd.restrict_scalars ℝ).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt
        (by simp) |>.hasFDerivAt.hasFDerivWithinAt
    rw [← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet hfd_w hf_inj (g := fun y ↦ f₂ y (stdRealBasis N))]
    -- `f₂` vanishes outside `K₂ ⊆ ball 0 ρ₂ ⊆ f '' ball 0 r₁`, so `∫_{f '' ball 0 r₁} = ∫ = 1`:
    have hK₂_img : K₂ ⊆ f '' Metric.ball 0 r₁ := fun y hy ↦ hcb₂_sub (by
      have h1 : y ∈ Metric.ball (0 : Fin N → ℂ) ρ₂ := hK₂_sub hy
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [Metric.mem_closedBall, dist_zero_right]; exact h1.le)
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      have hnot : y ∉ K₂ := fun hmem ↦ hy (hK₂_img hmem)
      rw [hf₂_supp y hnot]; rfl)]
    rw [← compactManifoldIntegral_ofULiftOpen B₂ f₂ hf₂_cd hK₂_comp hK₂_B₂ hf₂_supp]
    exact hη₂_int
  exact ⟨ρ₁, ρ₂, hρ₁_pos, hρ₁_r₁, hρ₂_pos, hρ₂_r₂, hf_maps_rho, η₁, η₂, rfl, hη₁_int, hη₂_int,
    hη₁_supp, hη₂_supp⟩

/-- **Holomorphic Open-Embedding Invariance of `stdBallThomClass`**:
For ANY biholomorphism `f` from `B₁ = uliftBall (p'+1) r₁` onto an open neighborhood of `0` inside
`B₂ = uliftBall (p'+1) r₂` (with continuous inverse `g` on `f '' ball 0 r₁`) sending `0 ↦ 0`,
the continuous pullback of `stdBallThomClass p' hr₂` along `f` equals `stdBallThomClass p' hr₁`! -/
theorem stdBallThomClass_holomorphic_pullback (p' : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (f g : (Fin (p' + 1) → ℂ) → (Fin (p' + 1) → ℂ))
    (hf_cd : ContDiffOn ℂ ω f (Metric.ball (0 : Fin (p' + 1) → ℂ) r₁))
    (hf_maps : Set.MapsTo f (Metric.ball 0 r₁) (Metric.ball 0 r₂))
    (hf_zero : f 0 = 0)
    (hf_open : IsOpen (f '' Metric.ball 0 r₁))
    (hg_cont : ContinuousOn g (f '' Metric.ball 0 r₁))
    (hgf : ∀ w ∈ Metric.ball (0 : Fin (p' + 1) → ℂ) r₁, g (f w) = w) :
    let N := p' + 1
    let B₁ := uliftBall.{u} N r₁
    let B₂ := uliftBall.{u} N r₂
    let fMap : B₁ → B₂ := fun x ↦ ⟨ULift.up (f x.val.down), hf_maps x.prop⟩
    have hf_cont : Continuous fMap := Continuous.subtype_mk (continuous_uliftUp.comp
      (hf_cd.continuousOn.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
        fun x ↦ x.prop)) _
    have hf_nz : Set.MapsTo fMap (Set.ofPred fun x : B₁ ↦ x.val.down ≠ 0)
        (Set.ofPred fun y : B₂ ↦ y.val.down ≠ 0) :=
      fun x hx h0 ↦ hx (by
        have := congrArg g (h0.trans hf_zero.symm)
        rwa [hgf x.val.down x.prop, hgf 0 (Metric.mem_ball_self hr₁)] at this)
    ((SimplexFamilyMap.ofContinuous fMap hf_cont).pullbackRelativeHom ℚ hf_nz).cohom (2 * N)
        (stdBallThomClass.{u} p' hr₂) =
      stdBallThomClass.{u} p' hr₁ := by
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let _ := isManifold_real_infty (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
  dsimp only
  let fMap : uliftBall.{u} (p' + 1) r₁ → uliftBall.{u} (p' + 1) r₂ :=
    fun x ↦ ⟨ULift.up (f x.val.down), hf_maps x.prop⟩
  have hf_cont : Continuous fMap := Continuous.subtype_mk (continuous_uliftUp.comp
    (hf_cd.continuousOn.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
      fun x ↦ x.prop)) _
  have hf_nz : Set.MapsTo fMap
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ x.val.down ≠ 0)
      (Set.ofPred fun y : uliftBall.{u} (p' + 1) r₂ ↦ y.val.down ≠ 0) :=
    fun x hx h0 ↦ hx (by
      have := congrArg g (h0.trans hf_zero.symm)
      rwa [hgf x.val.down x.prop, hgf 0 (Metric.mem_ball_self hr₁)] at this)
  let fSmooth : RealSmoothMap (Fin (p' + 1) → ℂ) (Fin (p' + 1) → ℂ)
      (uliftBall.{u} (p' + 1) r₁) (uliftBall.{u} (p' + 1) r₂) :=
    RealSmoothMap.ofULiftOpen f (fun x ↦ hf_maps x.prop)
      ((hf_cd.restrict_scalars ℝ).of_le (by simp))
  have hex := exists_pulledBack_unitForm_uliftBall.{u} p' hr₁ hr₂ f g hf_cd
    hf_maps hf_zero hf_open hg_cont hgf
  dsimp only at hex
  obtain ⟨ρ₁, ρ₂, hρ₁_pos, hρ₁_r₁, hρ₂_pos, hρ₂_r₂, hf_maps_rho, η₁, η₂, hη₁_eq, hη₁_int,
    hη₂_int, hη₁_supp, hη₂_supp⟩ := hex
  have hsub₁ : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) ⊆
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ x.val.down ≠ 0) :=
    fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ₁_pos.le hx)
  have hsub₂ : (Set.ofPred fun y : uliftBall.{u} (p' + 1) r₂ ↦ ρ₂ < ‖y.val.down‖) ⊆
      (Set.ofPred fun y : uliftBall.{u} (p' + 1) r₂ ↦ y.val.down ≠ 0) :=
    fun _ hy ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ₂_pos.le hy)
  let τ₁ := stdBallThomClass.{u} p' hr₁
  let τ₂ := stdBallThomClass.{u} p' hr₂
  let lhsQ := ((SimplexFamilyMap.ofContinuous fMap hf_cont).pullbackRelativeHom ℚ hf_nz).cohom
    (2 * (p' + 1)) τ₂
  have hsm_eq :
      relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₁)
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) (2 * (p' + 1))
        ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeMono ℚ hsub₁ (2 * (p' + 1)) lhsQ) =
      relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₁)
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) (2 * (p' + 1))
        ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeMono ℚ hsub₁
          (2 * (p' + 1)) τ₁) := by
    have hdeRham₁ := stdBallThomClass_eq_deRham.{u} p' hρ₁_pos.le hρ₁_r₁ η₁ hη₁_supp
    have hdeRham₂ := stdBallThomClass_eq_deRham.{u} p' hρ₂_pos.le hρ₂_r₂ η₂ hη₂_supp
    dsimp only at hdeRham₁ hdeRham₂
    rw [hη₁_int, one_smul] at hdeRham₁
    rw [hη₂_int, one_smul] at hdeRham₂
    have hf_maps_rho_sm : Set.MapsTo (SimplexFamilyMap.ofRealSmooth fSmooth).toFun
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖)
        (Set.ofPred fun y : uliftBall.{u} (p' + 1) r₂ ↦ ρ₂ < ‖y.val.down‖) := hf_maps_rho
    have hpb_deRham := congrArg
      (((SimplexFamilyMap.ofRealSmooth fSmooth).pullbackRelativeHom ℂ hf_maps_rho_sm).cohom
        (2 * (p' + 1))) hdeRham₂
    have hpb_rhs : ((SimplexFamilyMap.ofRealSmooth fSmooth).pullbackRelativeHom ℂ
        hf_maps_rho_sm).cohom (2 * (p' + 1))
        (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₂)
          (Set.ofPred fun y : uliftBall.{u} (p' + 1) r₂ ↦ ρ₂ < ‖y.val.down‖) (2 * (p' + 1))
          ((contSimplexFamily (uliftBall.{u} (p' + 1) r₂)).relativeMono ℚ hsub₂
            (2 * (p' + 1)) τ₂)) =
        relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₁)
          (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) (2 * (p' + 1))
          ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeMono ℚ hsub₁
            (2 * (p' + 1)) lhsQ) := by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ τ₂
      dsimp only [lhsQ, τ₂] at *
      rw [← hz]
      refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦ ?_)))
      refine congrArg (fun a : ℚ ↦ (a : ℂ)) (congrArg z.val.val (Subtype.ext ?_))
      apply (TopCat.toSSetObjEquiv (TopCat.of (uliftBall.{u} (p' + 1) r₂))
        (op ⦋2 * (p' + 1)⦌)).injective
      ext1 t; rfl
    rw [← hpb_rhs, ← hpb_deRham, ← hdeRham₁]
    exact pullbackRelativeHom_cohom_mkClass_eq ℂ (SimplexFamilyMap.ofRealSmooth fSmooth)
      hf_maps_rho_sm (2 * (p' + 1)) (Subtype.ext (funext fun σ ↦ by
        change realCInfDeRhamCochainMap (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₂)
          (2 * (p' + 1)) η₂.val _ =
          realCInfDeRhamCochainMap (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₁)
            (2 * (p' + 1)) η₁.val σ
        rw [hη₁_eq]
        exact (realCInfSimplexIntegral_pullbackForm fSmooth σ η₂.val).symm))
  let e_Q0 := (uliftBallExcisionEquivRat.{u} p' le_rfl hr₁).symm.trans
    (projSpaceRelComplBallEquivRat.{u} p' le_rfl)
  let e_smρ := (uliftBallExcisionEquivSmooth.{u} p' hρ₁_pos.le hρ₁_r₁).symm.trans
    (projSpaceRelComplBallEquivSmooth.{u} p' hρ₁_pos.le)
  have heq01 : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ x.val.down ≠ 0) =
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ (0 : ℝ) < ‖x.val.down‖) := by
    ext x; simp only [Set.mem_ofPred_eq, norm_pos_iff]
  have hcompat : ∀ x : (contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).RelativeCohomology ℚ
      (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ x.val.down ≠ 0) (2 * (p' + 1)),
      e_smρ (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₁)
        (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) (2 * (p' + 1))
        ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeMono ℚ hsub₁
          (2 * (p' + 1)) x)) =
      singularToSmoothSingular (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
        (2 * (p' + 1)) (complexificationMap _ (e_Q0
        ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeCast ℚ heq01
          (2 * (p' + 1)) x))) := by
    intro x
    let x_cast := (contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeCast ℚ heq01
      (2 * (p' + 1)) x
    let w₀ := (uliftBallExcisionEquivRat.{u} p' le_rfl hr₁).symm x_cast
    have hw₀ : uliftBallExcisionEquivRat.{u} p' le_rfl hr₁ w₀ = x_cast :=
      (uliftBallExcisionEquivRat.{u} p' le_rfl hr₁).apply_symm_apply x_cast
    have hx_eq : x = (contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeCast ℚ heq01.symm
        (2 * (p' + 1)) (uliftBallExcisionEquivRat.{u} p' le_rfl hr₁ w₀) := by
      rw [hw₀]
      exact (relativeCast_symm_apply (contSimplexFamily (uliftBall.{u} (p' + 1) r₁)) ℚ
        heq01 (2 * (p' + 1)) x).symm
    have hK0_sub : projSpaceComplBall.{u} (p' + 1) ρ₁ ≤ projSpaceComplBall.{u} (p' + 1) 0 :=
      fun y hy ↦ by
        rw [projSpace_mem_complBall_iff le_rfl]
        rcases (projSpace_mem_complBall_iff hρ₁_pos.le y).mp hy with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_le_of_lt hρ₁_pos.le h)
    let w_ρ := (contSimplexFamily (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))).relativeMono ℚ
      hK0_sub (2 * (p' + 1)) w₀
    have hmono_x : (contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeMono ℚ hsub₁
        (2 * (p' + 1)) x =
        uliftBallExcisionEquivRat.{u} p' hρ₁_pos.le hρ₁_r₁ w_ρ := by
      have hsub0 : (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) ⊆
          (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ (0 : ℝ) < ‖x.val.down‖) :=
        fun _ hx ↦ lt_of_le_of_lt hρ₁_pos.le hx
      rw [← uliftBallExcisionEquivRat_mono p' hρ₁_pos.le hρ₁_r₁ hsub0 hK0_sub w₀, hx_eq]
      exact relativeMono_relativeCast_eq (contSimplexFamily (uliftBall.{u} (p' + 1) r₁)) ℚ
        heq01.symm hsub₁ hsub0 (2 * (p' + 1)) _
    have hpair_x : projSpaceRelComplBallEquivRat.{u} p' hρ₁_pos.le w_ρ =
        e_Q0 ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeCast ℚ heq01
          (2 * (p' + 1)) x) := by
      dsimp only [e_Q0, LinearEquiv.trans_apply]
      exact projSpaceRelComplBallEquivRat_mono p' hρ₁_pos.le hK0_sub w₀
    rw [hmono_x, ← hpair_x]
    have hnat1 : (uliftBallExcisionEquivSmooth.{u} p' hρ₁_pos.le hρ₁_r₁).symm
        (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r₁)
          (Set.ofPred fun x : uliftBall.{u} (p' + 1) r₁ ↦ ρ₁ < ‖x.val.down‖) (2 * (p' + 1))
          (uliftBallExcisionEquivRat.{u} p' hρ₁_pos.le hρ₁_r₁ w_ρ)) =
        relativeRatToSmoothSingular (Fin (p' + 1) → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
          (projSpaceComplBall.{u} (p' + 1) ρ₁ : Set _) (2 * (p' + 1)) w_ρ := by
      apply (uliftBallExcisionEquivSmooth.{u} p' hρ₁_pos.le hρ₁_r₁).injective
      rw [(uliftBallExcisionEquivSmooth.{u} p' hρ₁_pos.le hρ₁_r₁).apply_symm_apply]
      exact uliftBallExcisionEquiv_natural p' hρ₁_pos.le hρ₁_r₁ w_ρ
    have hnat2 : projSpaceRelComplBallEquivSmooth.{u} p' hρ₁_pos.le
        (relativeRatToSmoothSingular (Fin (p' + 1) → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
          (projSpaceComplBall.{u} (p' + 1) ρ₁ : Set _) (2 * (p' + 1)) w_ρ) =
        singularToSmoothSingular (p' + 1) (ComplexPoints (projSpaceToSpecC.{u} (p' + 1)))
          (2 * (p' + 1))
          (complexificationMap _ (projSpaceRelComplBallEquivRat.{u} p' hρ₁_pos.le w_ρ)) :=
      projSpaceRelComplBallEquiv_natural p' hρ₁_pos.le w_ρ
    dsimp only [e_smρ, LinearEquiv.trans_apply]
    rw [hnat1, hnat2]
  have h1 := congrArg e_smρ hsm_eq
  rw [hcompat lhsQ, hcompat τ₁] at h1
  have h2 := (projSpace_singularToSmoothSingular_bijective.{u} (p' + 1) (2 * (p' + 1))).1 h1
  have h3 := thomComplexificationMap_injective h2
  have h4 := e_Q0.injective h3
  exact ((contSimplexFamily (uliftBall.{u} (p' + 1) r₁)).relativeCast ℚ heq01
    (2 * (p' + 1))).injective h4

end StandardBallThomClass

-- === SECTION 3C: Open Cover Gluing, Local Thom Class & Irreducible Cycle Class ===

section LocalSubmanifoldThomAndGlobalCycleClass

private lemma opens_mem_finset_sup {α β : Type*} [TopologicalSpace β] (s : Finset α)
    (U : α → Opens β) (x : β) :
    x ∈ s.sup U ↔ ∃ i ∈ s, x ∈ U i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    simp only [Opens.mem_sup, Finset.mem_insert, exists_eq_or_imp, ih]

/-- Injectivity of `openPushforwardRelativeChains` for ANY open `U : Opens M` and `A : Set M`! -/
lemma SimplexFamily.openPushforwardRelativeChains_injective {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (U : Opens M) (A : Set M) (k : ℕ) :
    Function.Injective (F.openPushforwardRelativeChains K U A k) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [F.openPushforwardRelativeChains_mk, Submodule.Quotient.mk_eq_zero] at hc
  rw [Submodule.Quotient.mk_eq_zero]
  have hmemA : ∀ τ ∈ u.support,
      (F.restrictOpens U).simplexRange τ ⊆ Subtype.val ⁻¹' A := by
    intro τ hτ
    let σM : F.Simplex k := F.openPushSimplex U τ
    have hcoeff : ∀ (v : (F.restrictOpens U).Simplex k →₀ K),
        (F.openPushforwardChain K U k v) σM = v τ := fun v ↦ by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
      | single τ' a =>
        rw [F.openPushforwardChain_single, Finsupp.single_apply, Finsupp.single_apply]
        by_cases h : τ' = τ
        · subst h; simp [σM]
        · have hneM : F.openPushSimplex U τ' ≠ σM := fun heq ↦ h (by
            apply Subtype.ext
            apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
            ext t
            exact congrArg (fun s : F.Simplex k ↦
              (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) s.val) t) heq)
          simp [h, hneM]
    have hne : (F.openPushforwardChain K U k u) σM ≠ 0 := by
      rw [hcoeff]; exact Finsupp.mem_support_iff.mp hτ
    have hσM_A : F.simplexRange σM ⊆ A := by
      by_contra hnot
      let φ : F.RelativeCochains K A k :=
        ⟨fun σ ↦ if σ = σM then 1 else 0, fun σ hσ ↦ by
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          rintro rfl; exact hnot hσ⟩
      have h0 : F.relativeCochainsEquivDualChains K A k φ
          (Submodule.Quotient.mk (F.openPushforwardChain K U k u)) = 0 := by
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hc, map_zero]
      have hval : F.relativeCochainsEquivDualChains K A k φ
          (Submodule.Quotient.mk (F.openPushforwardChain K U k u)) =
          (F.openPushforwardChain K U k u) σM := by
        rw [F.relativeCochainsEquivDualChains_mk, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [Finset.sum_eq_single σM]
        · simp [φ]
        · intro σ _ hne'; simp [φ, hne']
        · intro hnotMem; exact (hnotMem (Finsupp.mem_support_iff.mpr hne)).elim
      exact hne (hval.symm.trans h0)
    rw [(F.restrictOpens U).mem_simplexRange_iff]
    intro t; exact hσM_A ⟨t, rfl⟩
  rw [← Finsupp.sum_single u, Finsupp.sum]
  refine Submodule.sum_mem _ fun τ hτ ↦ ?_
  have hsm : Finsupp.single τ (u τ) = (u τ) • Finsupp.single τ 1 := by simp
  rw [hsm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨τ, hmemA τ hτ⟩, rfl⟩)

/-- Cochain restriction `C^*(V, V∩A) → C^*(U, U∩A)` for `U ≤ V : Opens M`. -/
def SimplexFamily.restrictOpensLeRelativeHom {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V) (A : Set M) :
    SimpleCochainHom ((F.restrictOpens V).relativeCochainComplex K (Subtype.val ⁻¹' A))
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A)) where
  f _ :=
    { toFun := fun φ ↦
        ⟨fun τ ↦ φ.val (F.restrictOpensLeSimplex hUV τ), fun _ hτ ↦
          φ.prop _ (((F.restrictOpens V).mem_simplexRange_iff _).mpr fun z ↦ hτ ⟨z, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

lemma SimplexFamily.restrictOpensLeRelative_comp {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V W : Opens M}
    (hUV : U ≤ V) (hVW : V ≤ W) (A : Set M) (k : ℕ)
    (α : (F.restrictOpens W).RelativeCohomology K (Subtype.val ⁻¹' A) k) :
    (F.restrictOpensLeRelativeHom K hUV A).cohom k
        ((F.restrictOpensLeRelativeHom K hVW A).cohom k α) =
      (F.restrictOpensLeRelativeHom K (hUV.trans hVW) A).cohom k α := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
  refine congrArg z.val.val (Subtype.ext ?_)
  apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌)).injective
  ext t; rfl

lemma SimplexFamily.restrictOpensLeRelative_openPullback {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V)
    (A : Set M) (k : ℕ) (α : F.RelativeCohomology K A k) :
    (F.restrictOpensLeRelativeHom K hUV A).cohom k (F.openPullbackRelative K V A k α) =
      F.openPullbackRelative K U A k α := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
  refine congrArg z.val.val (Subtype.ext ?_)
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
  ext t; rfl

lemma SimplexFamily.restrictOpensLeRelative_refl {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (U : Opens M) (A : Set M) (k : ℕ)
    (α : (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' A) k) :
    (F.restrictOpensLeRelativeHom K (le_refl U) A).cohom k α = α := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
  refine congrArg z.val.val (Subtype.ext ?_)
  apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
  ext t; rfl

/-- Chain pushforward along `U ≤ V : Opens M`. -/
def SimplexFamily.restrictOpensLeChain {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    ((F.restrictOpens U).Simplex k →₀ K) →ₗ[K] ((F.restrictOpens V).Simplex k →₀ K) :=
  Finsupp.lsum K fun τ ↦
    LinearMap.toSpanSingleton K _ (Finsupp.single (F.restrictOpensLeSimplex hUV τ) 1)

lemma SimplexFamily.restrictOpensLeChain_single {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V) (k : ℕ)
    (τ : (F.restrictOpens U).Simplex k) (a : K) :
    F.restrictOpensLeChain K hUV k (Finsupp.single τ a) =
      Finsupp.single (F.restrictOpensLeSimplex hUV τ) a := by
  simp [restrictOpensLeChain]

lemma SimplexFamily.restrictOpensLeChain_boundary {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V) (k : ℕ)
    (c : (F.restrictOpens U).Simplex (k + 1) →₀ K) :
    F.restrictOpensLeChain K hUV k ((F.restrictOpens U).chainBoundary K k c) =
      (F.restrictOpens V).chainBoundary K k (F.restrictOpensLeChain K hUV (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single τ a =>
    rw [(F.restrictOpens U).chainBoundary_single, map_smul, map_sum,
      F.restrictOpensLeChain_single, (F.restrictOpens V).chainBoundary_single]
    refine congrArg (a • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, F.restrictOpensLeChain_single]
    rfl

/-- Relative chain pushforward along `U ≤ V : Opens M`. -/
def SimplexFamily.restrictOpensLeRelativeChains {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V)
    (A : Set M) (k : ℕ) :
    (F.restrictOpens U).RelativeChains K (Subtype.val ⁻¹' A) k →ₗ[K]
      (F.restrictOpens V).RelativeChains K (Subtype.val ⁻¹' A) k :=
  Submodule.mapQ _ _ (F.restrictOpensLeChain K hUV k) (by
    intro c hc
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ Submodule.smul_mem _ a hx) hc
    rcases hx with ⟨τ, rfl⟩
    rw [Submodule.mem_comap, F.restrictOpensLeChain_single]
    have hrange : (F.restrictOpens V).simplexRange (F.restrictOpensLeSimplex hUV τ.val) ⊆
        Subtype.val ⁻¹' A :=
      ((F.restrictOpens V).mem_simplexRange_iff _).mpr fun z ↦ τ.prop ⟨z, rfl⟩
    exact Submodule.subset_span ⟨⟨F.restrictOpensLeSimplex hUV τ.val, hrange⟩, rfl⟩)

lemma SimplexFamily.restrictOpensLeRelativeChains_boundary {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M}
    (hUV : U ≤ V) (A : Set M) (k : ℕ)
    (c : (F.restrictOpens U).RelativeChains K (Subtype.val ⁻¹' A) (k + 1)) :
    F.restrictOpensLeRelativeChains K hUV A k ((F.restrictOpens U).relativeBoundary K _ k c) =
      (F.restrictOpens V).relativeBoundary K _ k
        (F.restrictOpensLeRelativeChains K hUV A (k + 1) c) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [F.restrictOpensLeChain_boundary]

lemma SimplexFamily.openPushforwardRelativeChains_restrictOpensLe {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M}
    (hUV : U ≤ V) (A : Set M) (k : ℕ)
    (c : (F.restrictOpens U).RelativeChains K (Subtype.val ⁻¹' A) k) :
    F.openPushforwardRelativeChains K V A k (F.restrictOpensLeRelativeChains K hUV A k c) =
      F.openPushforwardRelativeChains K U A k c := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk (F.openPushforwardChain K V k (F.restrictOpensLeChain K hUV k u)) =
    Submodule.Quotient.mk (F.openPushforwardChain K U k u)
  refine congrArg Submodule.Quotient.mk ?_
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single τ a =>
    rw [F.restrictOpensLeChain_single, F.openPushforwardChain_single,
      F.openPushforwardChain_single]
    refine congrArg (fun s ↦ Finsupp.single s a) (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
    ext t; rfl

/-- Homology pushforward `H_k(U, U∩A) → H_k(V, V∩A)` along `U ≤ V : Opens M`. -/
def SimplexFamily.restrictOpensLeRelativeHomology {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ≤ V)
    (A : Set M) (k : ℕ) :
    (F.restrictOpens U).RelativeHomology K (Subtype.val ⁻¹' A) k →ₗ[K]
      (F.restrictOpens V).RelativeHomology K (Subtype.val ⁻¹' A) k :=
  let onCyc : (F.restrictOpens U).RelativeCycles K (Subtype.val ⁻¹' A) k →ₗ[K]
      (F.restrictOpens V).RelativeCycles K (Subtype.val ⁻¹' A) k :=
    { toFun := fun z ↦ ⟨F.restrictOpensLeRelativeChains K hUV A k z.val, by
        cases k with
        | zero => trivial
        | succ k' =>
          change (F.restrictOpens V).relativeBoundary K _ k'
              (F.restrictOpensLeRelativeChains K hUV A (k' + 1) z.val) = 0
          rw [← F.restrictOpensLeRelativeChains_boundary,
            show (F.restrictOpens U).relativeBoundary K _ k' z.val = 0 from z.prop, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.mapQ _ _ onCyc (by
    rintro z ⟨b, hb⟩
    refine ⟨F.restrictOpensLeRelativeChains K hUV A (k + 1) b, ?_⟩
    rw [← F.restrictOpensLeRelativeChains_boundary, hb]; rfl)

lemma SimplexFamily.openPushforwardRelativeHomology_restrictOpensLe {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M}
    (hUV : U ≤ V) (A : Set M) (k : ℕ)
    (c : (F.restrictOpens U).RelativeHomology K (Subtype.val ⁻¹' A) k) :
    F.openPushforwardRelativeHomology K V A k (F.restrictOpensLeRelativeHomology K hUV A k c) =
      F.openPushforwardRelativeHomology K U A k c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (F.openPushforwardRelativeChains_restrictOpensLe K hUV A k z.val))

lemma SimplexFamily.restrictOpensLeRelativeHomology_comp {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] {U V W : Opens M}
    (hUV : U ≤ V) (hVW : V ≤ W) (A : Set M) (k : ℕ)
    (c : (F.restrictOpens U).RelativeHomology K (Subtype.val ⁻¹' A) k) :
    F.restrictOpensLeRelativeHomology K hVW A k
        (F.restrictOpensLeRelativeHomology K hUV A k c) =
      F.restrictOpensLeRelativeHomology K (hUV.trans hVW) A k c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ z.val
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change F.restrictOpensLeRelativeChains K hVW A k
      (F.restrictOpensLeRelativeChains K hUV A k z.val) =
    F.restrictOpensLeRelativeChains K (hUV.trans hVW) A k z.val
  rw [← hu]
  clear hu
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  refine congrArg Submodule.Quotient.mk ?_
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single τ a =>
    rw [F.restrictOpensLeChain_single, F.restrictOpensLeChain_single,
      F.restrictOpensLeChain_single]
    refine congrArg (fun s ↦ Finsupp.single s a) (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌)).injective
    ext t; rfl

lemma SimplexFamily.relativeCohomologyEquivDual_restrictOpensLe {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M}
    (hUV : U ≤ V) (A : Set M) (k : ℕ)
    (α : (F.restrictOpens V).RelativeCohomology K (Subtype.val ⁻¹' A) k)
    (c : (F.restrictOpens U).RelativeHomology K (Subtype.val ⁻¹' A) k) :
    (F.restrictOpens U).relativeCohomologyEquivDual K (Subtype.val ⁻¹' A) k
        ((F.restrictOpensLeRelativeHom K hUV A).cohom k α) c =
      (F.restrictOpens V).relativeCohomologyEquivDual K (Subtype.val ⁻¹' A) k α
        (F.restrictOpensLeRelativeHomology K hUV A k c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ z.val
  let φ' : (F.restrictOpens V).RelativeCochains K (Subtype.val ⁻¹' A) k := φ.val
  let φU : (F.restrictOpens U).RelativeCochains K (Subtype.val ⁻¹' A) k :=
    (F.restrictOpensLeRelativeHom K hUV A).f k φ'
  have hL : (F.restrictOpens U).relativeCohomologyEquivDual K (Subtype.val ⁻¹' A) k
      ((F.restrictOpensLeRelativeHom K hUV A).cohom k (Submodule.Quotient.mk φ))
      (Submodule.Quotient.mk z) = Finsupp.linearCombination K φU.val w := by
    change (F.restrictOpens U).relativeCochainsEquivDualChains K _ k φU z.val = _
    rw [← hw, (F.restrictOpens U).relativeCochainsEquivDualChains_mk]
  have hR : (F.restrictOpens V).relativeCohomologyEquivDual K (Subtype.val ⁻¹' A) k
      (Submodule.Quotient.mk φ)
      (F.restrictOpensLeRelativeHomology K hUV A k (Submodule.Quotient.mk z)) =
      Finsupp.linearCombination K φ'.val (F.restrictOpensLeChain K hUV k w) := by
    change (F.restrictOpens V).relativeCochainsEquivDualChains K _ k φ'
        (F.restrictOpensLeRelativeChains K hUV A k z.val) = _
    rw [← hw]; rfl
  rw [hL, hR]
  clear hw hL hR
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single τ a =>
    rw [F.restrictOpensLeChain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]; rfl

/-- **Finite-Boundary Vanishing Criterion for Open Covers**:
if `c ∈ H_k(s.sup U, ...)` pushes forward to `0 ∈ H_k(M, A)`, then there is a finite superset
`t ⊇ s` such that `c` already vanishes in `H_k(t.sup U, ...)`! -/
theorem SimplexFamily.openPushforwardRelativeHomology_eq_zero_exists_sup {M : Type u}
    [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K] {ι : Type*}
    (U : ι → Opens M) (hU : ⨆ i, U i = ⊤) (A : Set M) (k : ℕ) (s : Finset ι)
    (c : (F.restrictOpens (s.sup U)).RelativeHomology K (Subtype.val ⁻¹' A) k)
    (hc : F.openPushforwardRelativeHomology K (s.sup U) A k c = 0) :
    ∃ (t : Finset ι) (hst : s ⊆ t),
      F.restrictOpensLeRelativeHomology K (Finset.sup_mono hst) A k c = 0 := by
  classical
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk _ = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero] at hc
  rcases hc with ⟨bM, hbM⟩
  have hbM' : F.relativeBoundary K A k bM =
      F.openPushforwardRelativeChains K (s.sup U) A k z.val := hbM
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ bM
  let C : Set M := ⋃ σ ∈ w.support, F.simplexRange σ
  have hC : IsCompact C := w.support.isCompact_biUnion fun σ _ ↦ F.isCompact_simplexRange σ
  obtain ⟨t₀, ht₀⟩ := hC.elim_finite_subcover (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen)
    (fun x _ ↦ by
      have hx : x ∈ (⨆ i, U i : Opens M) := by rw [hU]; trivial
      simpa [Opens.mem_iSup] using hx)
  let t : Finset ι := s ∪ t₀
  have hst : s ⊆ t := Finset.subset_union_left
  let W : Opens M := t.sup U
  have hsuppW : ∀ σ ∈ w.support, F.simplexRange σ ⊆ (W : Set M) := fun σ hσ x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht₀ (Set.mem_biUnion hσ hx))
    exact (Finset.le_sup (f := U) (Finset.mem_union_right s hi)) hxi
  let liftW : (F.restrictOpens W).Simplex (k + 1) →₀ K :=
    w.sum fun σ a ↦
      if h : F.simplexRange σ ⊆ (W : Set M) then
        Finsupp.single (F.subsetOpensSimplexEquiv W (k + 1) ⟨σ, h⟩) a
      else 0
  have hpush_w : F.openPushforwardChain K W (k + 1) liftW = w := by
    dsimp only [liftW]
    rw [Finsupp.sum, map_sum]
    have hterm : ∀ σ ∈ w.support,
        F.openPushforwardChain K W (k + 1)
          (if h : F.simplexRange σ ⊆ (W : Set M) then
            Finsupp.single (F.subsetOpensSimplexEquiv W (k + 1) ⟨σ, h⟩) (w σ)
          else 0) = Finsupp.single σ (w σ) := fun σ hσ ↦ by
      rw [dite_eq_left_of_eq_true (eq_true (hsuppW σ hσ)), F.openPushforwardChain_single]
      refine congrArg (fun s' ↦ Finsupp.single s' (w σ)) ?_
      exact Subtype.ext (pushforward_liftSimplexToOpens σ.val _)
    rw [Finset.sum_congr rfl hterm]
    exact Finsupp.sum_single w
  have hbd_eq : (F.restrictOpens W).relativeBoundary K _ k (Submodule.Quotient.mk liftW) =
      F.restrictOpensLeRelativeChains K (Finset.sup_mono hst) A k z.val := by
    apply F.openPushforwardRelativeChains_injective K W A k
    rw [F.openPushforwardRelativeChains_boundary, F.openPushforwardRelativeChains_mk, hpush_w,
      hw, hbM', F.openPushforwardRelativeChains_restrictOpensLe]
  refine ⟨t, hst, ?_⟩
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨Submodule.Quotient.mk liftW, hbd_eq⟩

/-- Two-subopen Mayer–Vietoris gluing inside an ambient space `M`. -/
private lemma SimplexFamily.relativeSubopenMV_gluing {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Opens M) (k : ℕ)
    (U₁ U₂ : Opens M)
    (hInter : ∀ m, k = m + 1 → Subsingleton
      ((F.restrictOpens (U₁ ⊓ U₂)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m))
    (α : (F.restrictOpens U₁).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)
    (β : (F.restrictOpens U₂).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)
    (hagree :
      (F.restrictOpensLeRelativeHom K (inf_le_left : U₁ ⊓ U₂ ≤ U₁) (A : Set M)).cohom k α =
      (F.restrictOpensLeRelativeHom K (inf_le_right : U₁ ⊓ U₂ ≤ U₂) (A : Set M)).cohom k β) :
    ∃! γ : (F.restrictOpens (U₁ ⊔ U₂)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k,
      (F.restrictOpensLeRelativeHom K (le_sup_left : U₁ ≤ U₁ ⊔ U₂) (A : Set M)).cohom k γ = α ∧
      (F.restrictOpensLeRelativeHom K (le_sup_right : U₂ ≤ U₁ ⊔ U₂) (A : Set M)).cohom k γ = β :=
  by
  let V := U₁ ⊔ U₂
  let FV := F.restrictOpens V
  let V₁ : Opens V := ⟨Subtype.val ⁻¹' (U₁ : Set M), U₁.isOpen.preimage continuous_subtypeVal⟩
  let V₂ : Opens V := ⟨Subtype.val ⁻¹' (U₂ : Set M), U₂.isOpen.preimage continuous_subtypeVal⟩
  let AV : Opens V := ⟨Subtype.val ⁻¹' (A : Set M), A.isOpen.preimage continuous_subtypeVal⟩
  have hVcov : V₁ ⊔ V₂ = ⊤ := by
    apply Opens.ext; ext ⟨x, hx⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    exact hx
  let e₁ := F.nestedRestrictOpensRelativeEquiv K (A : Set M) V U₁ le_sup_left V₁
    (fun _ ↦ Iff.rfl) k
  let e₂ := F.nestedRestrictOpensRelativeEquiv K (A : Set M) V U₂ le_sup_right V₂
    (fun _ ↦ Iff.rfl) k
  let e₁₂ := F.nestedRestrictOpensRelativeEquiv K (A : Set M) V (U₁ ⊓ U₂)
    (inf_le_left.trans le_sup_left) (V₁ ⊓ V₂) (fun _ ↦ Iff.rfl) k
  have hVInter : ∀ m, k = m + 1 → Subsingleton
      ((FV.restrictOpens (V₁ ⊓ V₂)).RelativeCohomology K (Subtype.val ⁻¹' (AV : Set V)) m) :=
    fun m hm ↦ by
      have := hInter m hm
      exact (F.nestedRestrictOpensRelativeEquiv K (A : Set M) V (U₁ ⊓ U₂)
        (inf_le_left.trans le_sup_left) (V₁ ⊓ V₂) (fun _ ↦ Iff.rfl) m).injective.subsingleton
  have hp_zero : ((FV.relativeOpenMVSES K V₁ V₂ (AV : Set V)).p.cohom k)
      ((SimpleCochainComplex.prodCohomEquiv _ _ k).symm (e₁.symm α, e₂.symm β)) = 0 := by
    apply e₁₂.injective
    rw [map_zero]
    obtain ⟨zα, rfl⟩ := Submodule.Quotient.mk_surjective _ α
    obtain ⟨zβ, rfl⟩ := Submodule.Quotient.mk_surjective _ β
    have hdiff : e₁₂ (((FV.relativeOpenMVSES K V₁ V₂ (AV : Set V)).p.cohom k)
        ((SimpleCochainComplex.prodCohomEquiv _ _ k).symm
          (e₁.symm (Submodule.Quotient.mk zα), e₂.symm (Submodule.Quotient.mk zβ)))) =
        (F.restrictOpensLeRelativeHom K (inf_le_left : U₁ ⊓ U₂ ≤ U₁) (A : Set M)).cohom k
          (Submodule.Quotient.mk zα) -
        (F.restrictOpensLeRelativeHom K (inf_le_right : U₁ ⊓ U₂ ≤ U₂) (A : Set M)).cohom k
          (Submodule.Quotient.mk zβ) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ - Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_sub]
      refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
      change (zα.val.val _ + 0) - (0 + zβ.val.val _) = zα.val.val _ - zβ.val.val _
      rw [add_zero, zero_add]
      refine congrArg₂ (· - ·) (congrArg zα.val.val (Subtype.ext ?_))
        (congrArg zβ.val.val (Subtype.ext ?_))
      · apply (TopCat.toSSetObjEquiv (TopCat.of U₁) (op ⦋k⦌)).injective; ext1 t; rfl
      · apply (TopCat.toSSetObjEquiv (TopCat.of U₂) (op ⦋k⦌)).injective; ext1 t; rfl
    rw [hdiff, hagree, sub_self]
  have hpull₁ : ∀ γ : FV.RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k,
      e₁ (FV.openPullbackRelative K V₁ (AV : Set V) k γ) =
        (F.restrictOpensLeRelativeHom K le_sup_left (A : Set M)).cohom k γ := fun γ ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
    refine congrArg z.val.val (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌)).injective; ext t; rfl
  have hpull₂ : ∀ γ : FV.RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k,
      e₂ (FV.openPullbackRelative K V₂ (AV : Set V) k γ) =
        (F.restrictOpensLeRelativeHom K le_sup_right (A : Set M)).cohom k γ := fun γ ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
    refine congrArg z.val.val (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌)).injective; ext t; rfl
  obtain ⟨γ, ⟨hγ₁, hγ₂⟩, hγ_uniq⟩ :=
    FV.relativeOpenMV_gluing K hVcov AV k hVInter (e₁.symm α) (e₂.symm β) hp_zero
  refine ⟨γ, ⟨?_, ?_⟩, fun γ' ⟨hγ'₁, hγ'₂⟩ ↦ hγ_uniq γ' ⟨?_, ?_⟩⟩
  · rw [← hpull₁ γ, hγ₁, e₁.apply_symm_apply]
  · rw [← hpull₂ γ, hγ₂, e₂.apply_symm_apply]
  · apply e₁.injective; rw [hpull₁ γ', hγ'₁, e₁.apply_symm_apply]
  · apply e₂.injective; rw [hpull₂ γ', hγ'₂, e₂.apply_symm_apply]

/-- **General Open-Cover Uniqueness on Subopens (`relativeCohomology_ext_of_le_sup`)**:
if `W ≤ ⨆ j, V j` and two classes in `H^k(W, W ∩ A; K)` agree on every `W ⊓ V j` (with degree
`k - 1` vanishing on triple/pairwise subopens), then they are equal! -/
theorem SimplexFamily.relativeCohomology_ext_of_le_sup {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Opens M) (k : ℕ)
    (hvan : ∀ (O : Opens M) (m : ℕ), k = m + 1 →
      Subsingleton ((F.restrictOpens O).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m))
    (W : Opens M) {J : Type*} (V : J → Opens M) (hW : W ≤ ⨆ j, V j)
    {α₁ α₂ : (F.restrictOpens W).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k}
    (hagree : ∀ j : J,
      (F.restrictOpensLeRelativeHom K (inf_le_left : W ⊓ V j ≤ W) (A : Set M)).cohom k α₁ =
        (F.restrictOpensLeRelativeHom K (inf_le_left : W ⊓ V j ≤ W) (A : Set M)).cohom k α₂) :
    α₁ = α₂ := by
  classical
  let V' : J → Opens M := fun j ↦ W ⊓ V j
  have hfin : ∀ (s : Finset J) (hsW : s.sup V' ≤ W),
      (F.restrictOpensLeRelativeHom K hsW (A : Set M)).cohom k α₁ =
        (F.restrictOpensLeRelativeHom K hsW (A : Set M)).cohom k α₂ := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro hsW
      have : IsEmpty ((∅ : Finset J).sup V' : Opens M) := ⟨fun p ↦ by
        rcases (opens_mem_finset_sup ∅ V' p.val).mp p.prop with ⟨_, hi, _⟩
        exact Finset.notMem_empty _ hi⟩
      have : Subsingleton ((F.restrictOpens ((∅ : Finset J).sup V')).RelativeCohomology K
          (Subtype.val ⁻¹' (A : Set M)) k) :=
        (F.restrictOpens _).relativeCohomology_subsingleton_isEmpty K _ k
      exact Subsingleton.elim _ _
    | insert a t ha ih =>
      intro hsW
      have htW : t.sup V' ≤ W := Finset.sup_le fun j _ ↦ inf_le_left
      have haW : V' a ≤ W := inf_le_left
      let O := V' a ⊔ t.sup V'
      have hOW : O ≤ W := sup_le haW htW
      have hEq_O : (F.restrictOpensLeRelativeHom K hOW (A : Set M)).cohom k α₁ =
          (F.restrictOpensLeRelativeHom K hOW (A : Set M)).cohom k α₂ := by
        obtain ⟨_, _, huniq⟩ := F.relativeSubopenMV_gluing K A k (V' a) (t.sup V')
          (fun m hm ↦ hvan _ m hm)
          ((F.restrictOpensLeRelativeHom K haW (A : Set M)).cohom k α₁)
          ((F.restrictOpensLeRelativeHom K htW (A : Set M)).cohom k α₁)
          (by rw [F.restrictOpensLeRelative_comp, F.restrictOpensLeRelative_comp])
        have h1 : (F.restrictOpensLeRelativeHom K hOW (A : Set M)).cohom k α₁ = _ :=
          huniq _ ⟨F.restrictOpensLeRelative_comp K le_sup_left hOW _ k α₁,
            F.restrictOpensLeRelative_comp K le_sup_right hOW _ k α₁⟩
        have h2 : (F.restrictOpensLeRelativeHom K hOW (A : Set M)).cohom k α₂ = _ :=
          huniq _ ⟨(F.restrictOpensLeRelative_comp K le_sup_left hOW _ k α₂).trans
              (hagree a).symm,
            (F.restrictOpensLeRelative_comp K le_sup_right hOW _ k α₂).trans (ih htW).symm⟩
        exact h1.trans h2.symm
      have hsup_eq : (insert a t).sup V' = O := Finset.sup_insert
      rw [← F.restrictOpensLeRelative_comp K hsup_eq.le hOW,
        ← F.restrictOpensLeRelative_comp K hsup_eq.le hOW, hEq_O]
  apply ((F.restrictOpens W).relativeCohomologyEquivDual K (Subtype.val ⁻¹' (A : Set M))
    k).injective
  apply LinearMap.ext; intro c
  let VW : J → Opens W := fun j ↦ ⟨Subtype.val ⁻¹' (V j : Set M),
    (V j).isOpen.preimage continuous_subtypeVal⟩
  have hVW_cov : ⨆ j, VW j = ⊤ := by
    apply Opens.ext; ext ⟨x, hx⟩
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hxU : x ∈ (⨆ j, V j : Opens M) := hW hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxU
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  obtain ⟨s, c_s, rfl⟩ :=
    (F.restrictOpens W).relativeHomology_exists_finite_subcover K VW hVW_cov _ k c
  rw [← (F.restrictOpens W).relativeCohomologyEquivDual_openPullback K (s.sup VW) _ k α₁ c_s,
    ← (F.restrictOpens W).relativeCohomologyEquivDual_openPullback K (s.sup VW) _ k α₂ c_s]
  have hsW : s.sup V' ≤ W := Finset.sup_le fun j _ ↦ inf_le_left
  let e_s := F.nestedRestrictOpensRelativeEquiv K (A : Set M) W (s.sup V') hsW (s.sup VW)
    (fun p ↦ by
      rw [opens_mem_finset_sup, opens_mem_finset_sup]
      exact ⟨fun ⟨j, hj, hpj⟩ ↦ ⟨j, hj, p.prop, hpj⟩, fun ⟨j, hj, _, hpj⟩ ↦ ⟨j, hj, hpj⟩⟩) k
  suffices hpull_eq : (F.restrictOpens W).openPullbackRelative K (s.sup VW) _ k α₁ =
      (F.restrictOpens W).openPullbackRelative K (s.sup VW) _ k α₂ by
    rw [hpull_eq]
  apply e_s.injective
  have hpull_compat :
      ∀ α : (F.restrictOpens W).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k,
      e_s ((F.restrictOpens W).openPullbackRelative K (s.sup VW) _ k α) =
        (F.restrictOpensLeRelativeHom K hsW (A : Set M)).cohom k α := fun α ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun τ ↦ ?_)))
    refine congrArg z.val.val (Subtype.ext ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌)).injective; ext1 t; rfl
  rw [hpull_compat α₁, hpull_compat α₂]
  exact hfin s hsW

/-- **General Open-Cover Uniqueness (`relativeCohomology_ext_of_cover`)**:
two global classes in `H^k(M, A; K)` agreeing on every member `U i` of an open cover `⨆ i, U i = ⊤`
are equal whenever `H^{k-1}(W, W ∩ A; K) = 0` on all opens `W`! -/
theorem SimplexFamily.relativeCohomology_ext_of_cover {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Opens M) (k : ℕ)
    (hvan : ∀ (O : Opens M) (m : ℕ), k = m + 1 →
      Subsingleton ((F.restrictOpens O).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m))
    {ι : Type*} (U : ι → Opens M) (hU : ⨆ i, U i = ⊤)
    {τ₁ τ₂ : F.RelativeCohomology K (A : Set M) k}
    (hagree : ∀ i : ι,
      F.openPullbackRelative K (U i) (A : Set M) k τ₁ =
        F.openPullbackRelative K (U i) (A : Set M) k τ₂) :
    τ₁ = τ₂ := by
  have : Subsingleton (F.RelativeCohomology K ((⊤ : Opens M) : Set M) k) :=
    F.relativeCohomology_subsingleton_univ K k
  have : Subsingleton (F.RelativeCohomology K ((⊤ : Opens M) : Set M) (k + 1)) :=
    F.relativeCohomology_subsingleton_univ K (k + 1)
  have htop_bij := F.openPullbackRelative_bijective_of_subsingleton K (⊤ : Opens M)
    (A := (A : Set M)) (fun _ _ ↦ trivial) k
  apply htop_bij.1
  refine F.relativeCohomology_ext_of_le_sup K A k hvan ⊤ U (by rw [hU]) fun i ↦ ?_
  rw [F.restrictOpensLeRelative_openPullback, F.restrictOpensLeRelative_openPullback,
    ← F.restrictOpensLeRelative_openPullback K (inf_le_right : (⊤ : Opens M) ⊓ U i ≤ U i),
    ← F.restrictOpensLeRelative_openPullback K (inf_le_right : (⊤ : Opens M) ⊓ U i ≤ U i),
    hagree i]

/-- **General Open-Cover Gluing Theorem (`relativeCohomology_gluing_of_cover`)**:
For ANY open cover `⨆ i, U i = ⊤` of `M`, open subset `A : Opens M`, and degree `k` such that
`H^{k-1}(O, O ∩ A; K) = 0` on all opens `O : Opens M`, ANY family of local classes
`τ i ∈ H^k(U i, U i ∩ A; K)` agreeing on pairwise overlaps `U i ⊓ U j` glues to a **UNIQUE** global
class `τ_glob ∈ H^k(M, A; K)` restricting to `τ i` on every `U i`! -/
theorem SimplexFamily.relativeCohomology_gluing_of_cover {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (A : Opens M) (k : ℕ)
    (hvan : ∀ (O : Opens M) (m : ℕ), k = m + 1 →
      Subsingleton ((F.restrictOpens O).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) m))
    {ι : Type*} (U : ι → Opens M) (hU : ⨆ i, U i = ⊤)
    (τ : ∀ i : ι, (F.restrictOpens (U i)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k)
    (hoverlap : ∀ i j : ι,
      (F.restrictOpensLeRelativeHom K (inf_le_left : U i ⊓ U j ≤ U i) (A : Set M)).cohom k (τ i) =
        (F.restrictOpensLeRelativeHom K (inf_le_right : U i ⊓ U j ≤ U j) (A : Set M)).cohom k
          (τ j)) :
    ∃! τ_glob : F.RelativeCohomology K (A : Set M) k,
      ∀ i : ι, F.openPullbackRelative K (U i) (A : Set M) k τ_glob = τ i := by
  classical
  -- Step 1: Unique compatible gluing on EVERY finite union `s.sup U` (`s : Finset ι`)!
  have hfin_glue : ∀ s : Finset ι,
      ∃! τ_s : (F.restrictOpens (s.sup U)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k,
        ∀ (i : ι) (hi : i ∈ s),
          (F.restrictOpensLeRelativeHom K (Finset.le_sup hi) (A : Set M)).cohom k τ_s = τ i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : IsEmpty ((∅ : Finset ι).sup U : Opens M) := ⟨fun p ↦ by
        rcases (opens_mem_finset_sup ∅ U p.val).mp p.prop with ⟨_, hi, _⟩
        exact Finset.notMem_empty _ hi⟩
      have : Subsingleton ((F.restrictOpens ((∅ : Finset ι).sup U)).RelativeCohomology K
          (Subtype.val ⁻¹' (A : Set M)) k) :=
        (F.restrictOpens _).relativeCohomology_subsingleton_isEmpty K _ k
      exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, fun _ _ ↦ Subsingleton.elim _ _⟩
    | insert a t ha ih =>
      obtain ⟨τ_t, hτ_t, _⟩ := ih
      -- Check `τ a` and `τ_t` agree on `W := U a ⊓ t.sup U`:
      have hagree_at :
          (F.restrictOpensLeRelativeHom K (inf_le_left : U a ⊓ t.sup U ≤ U a)
            (A : Set M)).cohom k (τ a) =
          (F.restrictOpensLeRelativeHom K (inf_le_right : U a ⊓ t.sup U ≤ t.sup U)
            (A : Set M)).cohom k τ_t := by
        refine F.relativeCohomology_ext_of_le_sup K A k hvan (U a ⊓ t.sup U)
          (fun j : ↥t ↦ U j.val)
          (fun x hx ↦ by
            obtain ⟨i, hit, hxi⟩ := (opens_mem_finset_sup t U x).mp hx.2
            exact Opens.mem_iSup.mpr ⟨⟨i, hit⟩, hxi⟩)
          fun ⟨i, hit⟩ ↦ ?_
        rw [F.restrictOpensLeRelative_comp, F.restrictOpensLeRelative_comp]
        have hinf_eq : (U a ⊓ t.sup U) ⊓ U i = U a ⊓ U i := by
          apply le_antisymm
          · exact inf_le_inf (inf_le_left) le_rfl
          · exact le_inf (le_inf inf_le_left (inf_le_right.trans (Finset.le_sup hit))) inf_le_right
        have hL : (F.restrictOpensLeRelativeHom K
            ((inf_le_left : (U a ⊓ t.sup U) ⊓ U i ≤ U a ⊓ t.sup U).trans inf_le_left)
            (A : Set M)).cohom k (τ a) =
            (F.restrictOpensLeRelativeHom K
              (hinf_eq.le.trans (inf_le_left : U a ⊓ U i ≤ U a)) (A : Set M)).cohom k (τ a) :=
          rfl
        have hR : (F.restrictOpensLeRelativeHom K
            ((inf_le_left : (U a ⊓ t.sup U) ⊓ U i ≤ U a ⊓ t.sup U).trans inf_le_right)
            (A : Set M)).cohom k τ_t =
            (F.restrictOpensLeRelativeHom K
              (hinf_eq.le.trans (inf_le_right : U a ⊓ U i ≤ U i)) (A : Set M)).cohom k (τ i) := by
          rw [← hτ_t i hit, F.restrictOpensLeRelative_comp]
        rw [hL, hR, ← F.restrictOpensLeRelative_comp K hinf_eq.le inf_le_left,
          ← F.restrictOpensLeRelative_comp K hinf_eq.le inf_le_right, hoverlap a i]
      obtain ⟨γ, ⟨hγ_a, hγ_t⟩, _⟩ := F.relativeSubopenMV_gluing K A k (U a) (t.sup U)
        (fun m hm ↦ hvan _ m hm) (τ a) τ_t hagree_at
      have hsup_eq : (insert a t).sup U = U a ⊔ t.sup U := Finset.sup_insert
      let γ' : (F.restrictOpens ((insert a t).sup U)).RelativeCohomology K
          (Subtype.val ⁻¹' (A : Set M)) k :=
        (F.restrictOpensLeRelativeHom K hsup_eq.le (A : Set M)).cohom k γ
      have hγ'_mem : ∀ (i : ι) (hi : i ∈ insert a t),
          (F.restrictOpensLeRelativeHom K (Finset.le_sup hi) (A : Set M)).cohom k γ' = τ i := by
        intro i hi
        dsimp only [γ']
        rw [F.restrictOpensLeRelative_comp]
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hγ_a
        · have hle : ((Finset.le_sup hi).trans hsup_eq.le) =
              (Finset.le_sup hit).trans (le_sup_right : t.sup U ≤ U a ⊔ t.sup U) := rfl
          rw [hle, ← F.restrictOpensLeRelative_comp K (Finset.le_sup hit)
            (le_sup_right : t.sup U ≤ U a ⊔ t.sup U), hγ_t, hτ_t i hit]
      refine ⟨γ', hγ'_mem, fun δ hδ ↦ ?_⟩
      refine F.relativeCohomology_ext_of_le_sup K A k hvan ((insert a t).sup U)
        (fun j : ↥(insert a t : Finset ι) ↦ U j.val)
        (fun x hx ↦ by
          obtain ⟨i, hi, hxi⟩ := (opens_mem_finset_sup (insert a t) U x).mp hx
          exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩)
        fun ⟨i, hi⟩ ↦ ?_
      have hinf_i : (insert a t).sup U ⊓ U i = U i := inf_eq_right.mpr (Finset.le_sup hi)
      have h1 : (F.restrictOpensLeRelativeHom K
          (inf_le_left : (insert a t).sup U ⊓ U i ≤ (insert a t).sup U) (A : Set M)).cohom k δ =
          (F.restrictOpensLeRelativeHom K hinf_i.le (A : Set M)).cohom k (τ i) := by
        rw [← hδ i hi, F.restrictOpensLeRelative_comp]
      have h2 : (F.restrictOpensLeRelativeHom K
          (inf_le_left : (insert a t).sup U ⊓ U i ≤ (insert a t).sup U) (A : Set M)).cohom k γ' =
          (F.restrictOpensLeRelativeHom K hinf_i.le (A : Set M)).cohom k (τ i) := by
        have hcomp := (F.restrictOpensLeRelative_comp K hinf_i.le (Finset.le_sup hi)
          (A : Set M) k γ').symm
        rwa [hγ'_mem i hi] at hcomp
      exact h1.trans h2.symm
  let τ_fin : ∀ s : Finset ι,
      (F.restrictOpens (s.sup U)).RelativeCohomology K (Subtype.val ⁻¹' (A : Set M)) k :=
    fun s ↦ (hfin_glue s).choose
  have hτ_fin_mem : ∀ (s : Finset ι) (i : ι) (hi : i ∈ s),
      (F.restrictOpensLeRelativeHom K (Finset.le_sup hi) (A : Set M)).cohom k (τ_fin s) = τ i :=
    fun s ↦ (hfin_glue s).choose_spec.1
  have hτ_fin_mono : ∀ {s t : Finset ι} (hst : s ⊆ t),
      (F.restrictOpensLeRelativeHom K (Finset.sup_mono hst) (A : Set M)).cohom k (τ_fin t) =
        τ_fin s := fun {s t} hst ↦
    (hfin_glue s).choose_spec.2 _ fun i hi ↦ by
      rw [F.restrictOpensLeRelative_comp]
      exact hτ_fin_mem t i (hst hi)
  -- Step 2: Define the global linear functional on `H_k(M, A; K)` via finite-subcover lifting!
  let pickS (c : F.RelativeHomology K (A : Set M) k) : Finset ι :=
    (F.relativeHomology_exists_finite_subcover K U hU (A : Set M) k c).choose
  let pickC (c : F.RelativeHomology K (A : Set M) k) :
      (F.restrictOpens ((pickS c).sup U)).RelativeHomology K (Subtype.val ⁻¹' (A : Set M)) k :=
    (F.relativeHomology_exists_finite_subcover K U hU (A : Set M) k c).choose_spec.choose
  have hpick (c : F.RelativeHomology K (A : Set M) k) :
      F.openPushforwardRelativeHomology K ((pickS c).sup U) (A : Set M) k (pickC c) = c :=
    (F.relativeHomology_exists_finite_subcover K U hU (A : Set M) k c).choose_spec.choose_spec
  let evalFun (c : F.RelativeHomology K (A : Set M) k) : K :=
    (F.restrictOpens ((pickS c).sup U)).relativeCohomologyEquivDual K _ k
      (τ_fin (pickS c)) (pickC c)
  have heval_indep : ∀ (c : F.RelativeHomology K (A : Set M) k) (s : Finset ι)
      (c_s : (F.restrictOpens (s.sup U)).RelativeHomology K (Subtype.val ⁻¹' (A : Set M)) k),
      F.openPushforwardRelativeHomology K (s.sup U) (A : Set M) k c_s = c →
      evalFun c = (F.restrictOpens (s.sup U)).relativeCohomologyEquivDual K _ k (τ_fin s) c_s := by
    intro c s c_s hc_s
    let s₁ := pickS c
    let c₁ := pickC c
    let u₁₂ : Finset ι := s₁ ∪ s
    let d₁ := F.restrictOpensLeRelativeHomology K
      (Finset.sup_mono (Finset.subset_union_left : s₁ ⊆ u₁₂)) (A : Set M) k c₁
    let d₂ := F.restrictOpensLeRelativeHomology K
      (Finset.sup_mono (Finset.subset_union_right : s ⊆ u₁₂)) (A : Set M) k c_s
    have hpush_diff : F.openPushforwardRelativeHomology K (u₁₂.sup U) (A : Set M) k (d₁ - d₂) =
        0 := by
      rw [map_sub, F.openPushforwardRelativeHomology_restrictOpensLe,
        F.openPushforwardRelativeHomology_restrictOpensLe, hpick c, hc_s, sub_self]
    obtain ⟨t, hu_t, ht0⟩ := F.openPushforwardRelativeHomology_eq_zero_exists_sup K U hU (A : Set M)
      k u₁₂ (d₁ - d₂) hpush_diff
    rw [map_sub, sub_eq_zero] at ht0
    have hs₁_t : s₁ ⊆ t := Finset.subset_union_left.trans hu_t
    have hs_t : s ⊆ t := Finset.subset_union_right.trans hu_t
    have hd₁_eq : F.restrictOpensLeRelativeHomology K (Finset.sup_mono hs₁_t) (A : Set M) k c₁ =
        F.restrictOpensLeRelativeHomology K (Finset.sup_mono hs_t) (A : Set M) k c_s := by
      rw [← F.restrictOpensLeRelativeHomology_comp K (Finset.sup_mono Finset.subset_union_left)
          (Finset.sup_mono hu_t),
        ← F.restrictOpensLeRelativeHomology_comp K (Finset.sup_mono Finset.subset_union_right)
          (Finset.sup_mono hu_t)]
      exact ht0
    dsimp only [evalFun]
    rw [← hτ_fin_mono hs₁_t, ← hτ_fin_mono hs_t,
      F.relativeCohomologyEquivDual_restrictOpensLe, F.relativeCohomologyEquivDual_restrictOpensLe,
      hd₁_eq]
  let L_glob : F.RelativeHomology K (A : Set M) k →ₗ[K] K :=
    { toFun := evalFun
      map_add' := fun c₁ c₂ ↦ by
        let s := pickS c₁ ∪ pickS c₂
        let u₁ := F.restrictOpensLeRelativeHomology K
          (Finset.sup_mono (Finset.subset_union_left : pickS c₁ ⊆ s)) (A : Set M) k (pickC c₁)
        let u₂ := F.restrictOpensLeRelativeHomology K
          (Finset.sup_mono (Finset.subset_union_right : pickS c₂ ⊆ s)) (A : Set M) k (pickC c₂)
        have hp₁ : F.openPushforwardRelativeHomology K (s.sup U) (A : Set M) k u₁ = c₁ := by
          rw [F.openPushforwardRelativeHomology_restrictOpensLe, hpick c₁]
        have hp₂ : F.openPushforwardRelativeHomology K (s.sup U) (A : Set M) k u₂ = c₂ := by
          rw [F.openPushforwardRelativeHomology_restrictOpensLe, hpick c₂]
        have hp₁₂ : F.openPushforwardRelativeHomology K (s.sup U) (A : Set M) k (u₁ + u₂) =
            c₁ + c₂ := by rw [map_add, hp₁, hp₂]
        rw [heval_indep (c₁ + c₂) s (u₁ + u₂) hp₁₂, heval_indep c₁ s u₁ hp₁,
          heval_indep c₂ s u₂ hp₂, map_add]
      map_smul' := fun r c ↦ by
        have hp : F.openPushforwardRelativeHomology K ((pickS c).sup U) (A : Set M) k
            (r • pickC c) = r • c := by rw [map_smul, hpick c]
        rw [heval_indep (r • c) (pickS c) (r • pickC c) hp,
          heval_indep c (pickS c) (pickC c) (hpick c), map_smul, RingHom.id_apply] }
  let τ_glob := (F.relativeCohomologyEquivDual K (A : Set M) k).symm L_glob
  have hτ_glob_res : ∀ i : ι, F.openPullbackRelative K (U i) (A : Set M) k τ_glob = τ i := by
    intro i
    apply ((F.restrictOpens (U i)).relativeCohomologyEquivDual K _ k).injective
    apply LinearMap.ext; intro c_i
    rw [F.relativeCohomologyEquivDual_openPullback,
      (F.relativeCohomologyEquivDual K (A : Set M) k).apply_symm_apply]
    let s_i : Finset ι := {i}
    have hsup_i : s_i.sup U = U i := Finset.sup_singleton
    let c_si := F.restrictOpensLeRelativeHomology K hsup_i.ge (A : Set M) k c_i
    have hpush_si : F.openPushforwardRelativeHomology K (s_i.sup U) (A : Set M) k c_si =
        F.openPushforwardRelativeHomology K (U i) (A : Set M) k c_i :=
      F.openPushforwardRelativeHomology_restrictOpensLe K hsup_i.ge (A : Set M) k c_i
    change evalFun (F.openPushforwardRelativeHomology K (U i) (A : Set M) k c_i) = _
    rw [heval_indep _ s_i c_si hpush_si, ← F.relativeCohomologyEquivDual_restrictOpensLe]
    have hτ_eq : (F.restrictOpensLeRelativeHom K hsup_i.ge (A : Set M)).cohom k (τ_fin s_i) =
        τ i := by
      have hmem := hτ_fin_mem s_i i (Finset.mem_singleton_self i)
      exact hmem
    rw [hτ_eq]
  exact ⟨τ_glob, hτ_glob_res, fun τ' hτ' ↦
    F.relativeCohomology_ext_of_cover K A k hvan U hU fun i ↦ (hτ' i).trans (hτ_glob_res i).symm⟩

/-- **Polydisc Normal-Slice Relative Cohomology Isomorphism**:
for ANY polydisc `P = B(a₀, ε₁) × B(0, ε₂) ⊆ ℂ^r × ℂ^c` (`ε₁, ε₂ > 0`), the normal slice
inclusion `v ↦ (a₀, v) : (B(0, ε₂), B(0, ε₂) \ {0}) → (P, P \ {q.2 = 0})` induces a bijective
pullback in `ℚ`-relative cohomology in ALL degrees `k`! -/
private lemma polydiscSlice_pullbackRelative_bijective {r c : ℕ}
    (a₀ : Fin r → ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (_hε₂ : 0 < ε₂) (k : ℕ) :
    let E := (Fin r → ℂ) × (Fin c → ℂ)
    let P_open : Opens (ULift.{u} E) :=
      ⟨{q | q.down.1 ∈ Metric.ball a₀ ε₁ ∧ q.down.2 ∈ Metric.ball (0 : Fin c → ℂ) ε₂},
        ((Metric.isOpen_ball.preimage continuous_fst).inter
          (Metric.isOpen_ball.preimage continuous_snd)).preimage continuous_uliftDown⟩
    let B_open : Opens (ULift.{u} (Fin c → ℂ)) := uliftBall.{u} c ε₂
    let ι_s : B_open → P_open := fun v ↦
      ⟨ULift.up (a₀, v.val.down), ⟨Metric.mem_ball_self hε₁, v.prop⟩⟩
    have hι_c : Continuous ι_s := Continuous.subtype_mk (continuous_uliftUp.comp
      (continuous_const.prodMk (continuous_uliftDown.comp continuous_subtypeVal))) _
    have hι_A : Set.MapsTo ι_s (Set.ofPred fun v : B_open ↦ v.val.down ≠ 0)
        (Set.ofPred fun q : P_open ↦ q.val.down.2 ≠ 0) := fun _ hv ↦ hv
    Function.Bijective
      (((SimplexFamilyMap.ofContinuous ι_s hι_c).pullbackRelativeHom ℚ hι_A).cohom k) := by
  let _ := isManifold_real_infty c (ULift.{u} (Fin c → ℂ))
  have : IsManifold (𝓘(ℝ, (Fin r → ℂ) × (Fin c → ℂ))) ∞
      (ULift.{u} ((Fin r → ℂ) × (Fin c → ℂ))) := instIsManifoldULift _
  intro E P_open B_open ι_s hι_c hι_A
  let A_P : Set P_open := Set.ofPred fun q : P_open ↦ q.val.down.2 ≠ 0
  let A_B : Set B_open := Set.ofPred fun v : B_open ↦ v.val.down ≠ 0
  let fMap := SimplexFamilyMap.ofContinuous ι_s hι_c
  -- Build smooth homotopy equivalence `B_open ≃ P_open`:
  let eTot : RealSmoothHomotopyEquiv (Fin c → ℂ) E B_open P_open :=
    { toFun := RealSmoothMap.ofULiftOpen (fun v ↦ (a₀, v))
        (fun v ↦ ⟨Metric.mem_ball_self hε₁, v.prop⟩)
        (contDiff_const.prodMk contDiff_id).contDiffOn
      invFun := RealSmoothMap.ofULiftOpen Prod.snd (fun q ↦ q.prop.2) contDiff_snd.contDiffOn
      left_inv := RealSmoothHomotopy.ofULiftOpen (fun _ v ↦ v) (fun _ v ↦ v.prop)
        contDiff_snd.contDiffOn (fun _ ↦ rfl) (fun _ ↦ rfl)
      right_inv := RealSmoothHomotopy.ofULiftOpen
        (fun t q ↦ ((1 - Real.smoothTransition t) • a₀ + Real.smoothTransition t • q.1, q.2))
        (fun t q ↦ ⟨convex_ball a₀ ε₁ (Metric.mem_ball_self hε₁) q.prop.1
          (sub_nonneg.mpr (Real.smoothTransition.le_one t))
          (Real.smoothTransition.nonneg t) (by ring), q.prop.2⟩)
        ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
            contDiff_const).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
            (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun q ↦ Prod.ext (by
          change (1 - Real.smoothTransition 0) • a₀ + Real.smoothTransition 0 • q.val.down.1 = a₀
          rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]) rfl)
        (fun q ↦ Prod.ext (by
          change (1 - Real.smoothTransition 1) • a₀ + Real.smoothTransition 1 • q.val.down.1 =
            q.val.down.1
          rw [Real.smoothTransition.one, sub_self, zero_smul, zero_add, one_smul]) rfl) }
  -- Build smooth homotopy equivalence on the punctured opens `B_punc ≃ P_punc`:
  let P_punc : Opens (ULift.{u} E) :=
    ⟨{q | q.down.1 ∈ Metric.ball a₀ ε₁ ∧
          q.down.2 ∈ Metric.ball (0 : Fin c → ℂ) ε₂ ∧ q.down.2 ≠ 0},
      ((Metric.isOpen_ball.preimage continuous_fst).inter
        ((Metric.isOpen_ball.preimage continuous_snd).inter
          (isClosed_singleton.isOpen_compl.preimage continuous_snd))).preimage
        continuous_uliftDown⟩
  let B_punc : Opens (ULift.{u} (Fin c → ℂ)) :=
    ⟨{v | v.down ∈ Metric.ball (0 : Fin c → ℂ) ε₂ ∧ v.down ≠ 0},
      (Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl).preimage continuous_uliftDown⟩
  let ePunc : RealSmoothHomotopyEquiv (Fin c → ℂ) E B_punc P_punc :=
    { toFun := RealSmoothMap.ofULiftOpen (fun v ↦ (a₀, v))
        (fun v ↦ ⟨Metric.mem_ball_self hε₁, v.prop.1, v.prop.2⟩)
        (contDiff_const.prodMk contDiff_id).contDiffOn
      invFun := RealSmoothMap.ofULiftOpen Prod.snd (fun q ↦ ⟨q.prop.2.1, q.prop.2.2⟩)
        contDiff_snd.contDiffOn
      left_inv := RealSmoothHomotopy.ofULiftOpen (fun _ v ↦ v) (fun _ v ↦ v.prop)
        contDiff_snd.contDiffOn (fun _ ↦ rfl) (fun _ ↦ rfl)
      right_inv := RealSmoothHomotopy.ofULiftOpen
        (fun t q ↦ ((1 - Real.smoothTransition t) • a₀ + Real.smoothTransition t • q.1, q.2))
        (fun t q ↦ ⟨convex_ball a₀ ε₁ (Metric.mem_ball_self hε₁) q.prop.1
          (sub_nonneg.mpr (Real.smoothTransition.le_one t))
          (Real.smoothTransition.nonneg t) (by ring), q.prop.2.1, q.prop.2.2⟩)
        ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
            contDiff_const).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
            (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun q ↦ Prod.ext (by
          change (1 - Real.smoothTransition 0) • a₀ + Real.smoothTransition 0 • q.val.down.1 = a₀
          rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]) rfl)
        (fun q ↦ Prod.ext (by
          change (1 - Real.smoothTransition 1) • a₀ + Real.smoothTransition 1 • q.val.down.1 =
            q.val.down.1
          rw [Real.smoothTransition.one, sub_self, zero_smul, zero_add, one_smul]) rfl) }
  let mor : SimpleCochainSESMorphism ((contSimplexFamily P_open).relativePairSES ℚ A_P)
      ((contSimplexFamily B_open).relativePairSES ℚ A_B) :=
    { α := fMap.pullbackRelativeHom ℚ hι_A
      β := fMap.pullbackCochainHom ℚ
      γ := fMap.pullbackSubsetHom ℚ hι_A
      comm_i := fun _ _ ↦ rfl
      comm_p := fun _ _ ↦ rfl }
  refine mor.bijective_of_sides (fun m ↦ ?_) (fun m ↦ ?_) k
  · have hfac : mor.β.cohom m =
        ((contCohomEquivRationalSingular B_open m).symm.toLinearMap.comp
          (eTot.rationalSingularEquiv m).toLinearMap).comp
          (contCohomEquivRationalSingular P_open m).toLinearMap := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      apply (contCohomEquivRationalSingular B_open m).injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change singularCohomologyEquivRational (TopCat.of B_open) m
          ((singularCohomologyGroupEquivFamily B_open m).symm
            (mor.β.cohom m (Submodule.Quotient.mk z))) =
        singularCohomologyPullback
          (TopCat.ofHom ⟨eTot.toFun.toFun, eTot.toFun.continuous⟩) m
          (singularCohomologyEquivRational (TopCat.of P_open) m
            ((singularCohomologyGroupEquivFamily P_open m).symm (Submodule.Quotient.mk z)))
      rw [← singularCohomologyEquivRational_pullback]
      congr 1
    rw [hfac]
    exact ((contCohomEquivRationalSingular B_open m).symm.bijective.comp
      (eTot.rationalSingularEquiv m).bijective).comp
      (contCohomEquivRationalSingular P_open m).bijective
  · let A_P_open : Opens P_open :=
      ⟨A_P, isClosed_singleton.isOpen_compl.preimage
        (continuous_snd.comp (continuous_uliftDown.comp continuous_subtypeVal))⟩
    let A_B_open : Opens B_open :=
      ⟨A_B, isClosed_singleton.isOpen_compl.preimage
        (continuous_uliftDown.comp continuous_subtypeVal)⟩
    let hHomeoP : (A_P_open : Type u) ≃ₜ P_punc :=
      { toFun := fun q ↦ ⟨q.val.val, ⟨q.val.prop.1, q.val.prop.2, q.prop⟩⟩
        invFun := fun q ↦ ⟨⟨q.val, ⟨q.prop.1, q.prop.2.1⟩⟩, q.prop.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtypeVal.comp continuous_subtypeVal) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtypeVal _) _ }
    let hHomeoB : (A_B_open : Type u) ≃ₜ B_punc :=
      { toFun := fun v ↦ ⟨v.val.val, ⟨v.val.prop, v.prop⟩⟩
        invFun := fun v ↦ ⟨⟨v.val, v.prop.1⟩, v.prop.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtypeVal.comp continuous_subtypeVal) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtypeVal _) _ }
    let eSubP : ((contSimplexFamily P_open).subsetCochainComplex ℚ A_P).H m ≃ₗ[ℚ]
        RationalSingularCohomology (TopCat.of P_punc) m :=
      ((contSimplexFamily P_open).subsetOpensCohomEquiv ℚ A_P_open m).trans
        ((LinearEquiv.ofBijective
          (((SimplexFamilyMap.ofContinuous hHomeoP.symm
              hHomeoP.symm.continuous_toFun).pullbackCochainHom ℚ).cohom m)
          ⟨Function.LeftInverse.injective
            (g := ((SimplexFamilyMap.ofContinuous hHomeoP
              hHomeoP.continuous_toFun).pullbackCochainHom ℚ).cohom m)
            fun x ↦ by
              obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
              refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
              refine congrArg z.val (Subtype.ext ?_)
              apply (TopCat.toSSetObjEquiv (TopCat.of A_P_open) (op ⦋m⦌)).injective
              ext1 t; rfl,
           Function.RightInverse.surjective
            (g := ((SimplexFamilyMap.ofContinuous hHomeoP
              hHomeoP.continuous_toFun).pullbackCochainHom ℚ).cohom m)
            fun x ↦ by
              obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
              refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
              refine congrArg z.val (Subtype.ext ?_)
              apply (TopCat.toSSetObjEquiv (TopCat.of P_punc) (op ⦋m⦌)).injective
              ext1 t; rfl⟩).trans
          (contCohomEquivRationalSingular P_punc m))
    let eSubB : ((contSimplexFamily B_open).subsetCochainComplex ℚ A_B).H m ≃ₗ[ℚ]
        RationalSingularCohomology (TopCat.of B_punc) m :=
      ((contSimplexFamily B_open).subsetOpensCohomEquiv ℚ A_B_open m).trans
        ((LinearEquiv.ofBijective
          (((SimplexFamilyMap.ofContinuous hHomeoB.symm
              hHomeoB.symm.continuous_toFun).pullbackCochainHom ℚ).cohom m)
          ⟨Function.LeftInverse.injective
            (g := ((SimplexFamilyMap.ofContinuous hHomeoB
              hHomeoB.continuous_toFun).pullbackCochainHom ℚ).cohom m)
            fun x ↦ by
              obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
              refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
              refine congrArg z.val (Subtype.ext ?_)
              apply (TopCat.toSSetObjEquiv (TopCat.of A_B_open) (op ⦋m⦌)).injective
              ext1 t; rfl,
           Function.RightInverse.surjective
            (g := ((SimplexFamilyMap.ofContinuous hHomeoB
              hHomeoB.continuous_toFun).pullbackCochainHom ℚ).cohom m)
            fun x ↦ by
              obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
              refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
              refine congrArg z.val (Subtype.ext ?_)
              apply (TopCat.toSSetObjEquiv (TopCat.of B_punc) (op ⦋m⦌)).injective
              ext1 t; rfl⟩).trans
          (contCohomEquivRationalSingular B_punc m))
    have hfac : mor.γ.cohom m =
        (eSubB.symm.toLinearMap.comp (ePunc.rationalSingularEquiv m).toLinearMap).comp
          eSubP.toLinearMap := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      apply eSubB.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change singularCohomologyEquivRational (TopCat.of B_punc) m
          ((singularCohomologyGroupEquivFamily B_punc m).symm
            ((((SimplexFamilyMap.ofContinuous hHomeoB.symm
              hHomeoB.symm.continuous_toFun).pullbackCochainHom ℚ).cohom m)
              ((contSimplexFamily B_open).subsetOpensCohomEquiv ℚ A_B_open m
                (mor.γ.cohom m (Submodule.Quotient.mk z))))) =
        singularCohomologyPullback
          (TopCat.ofHom ⟨ePunc.toFun.toFun, ePunc.toFun.continuous⟩) m
          (singularCohomologyEquivRational (TopCat.of P_punc) m
            ((singularCohomologyGroupEquivFamily P_punc m).symm
              ((((SimplexFamilyMap.ofContinuous hHomeoP.symm
                hHomeoP.symm.continuous_toFun).pullbackCochainHom ℚ).cohom m)
                ((contSimplexFamily P_open).subsetOpensCohomEquiv ℚ A_P_open m
                  (Submodule.Quotient.mk z)))))
      rw [← singularCohomologyEquivRational_pullback]
      congr 1
    rw [hfac]
    exact (eSubB.symm.bijective.comp (ePunc.rationalSingularEquiv m).bijective).comp
      eSubP.bijective

/-- Smooth-locus ambient open `U₀ = X(ℂ) \ Z_sing(ℂ)` of an irreducible subvariety `closure {η}`. -/
def subvarietySmoothAmbientOpen {X : Scheme.{u}} {d : ℕ}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) : Opens (ComplexPoints toSpecC) :=
  ⟨(subvarietySingComplexPoints (toSpecC := toSpecC) η)ᶜ,
   (isClosed_subvarietySingComplexPoints (toSpecC := toSpecC) η).isOpen_compl⟩

/-- Open chart domain `U_Φ ⊆ U₀ = X(ℂ) \ Z_sing(ℂ)` of a `HolomorphicSubmanifoldChart`. -/
def chartOpenInSmoothLocus {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z) :
    Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η) :=
  ⟨Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source,
   Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal⟩

/-- **Local Submanifold `ℚ`-Thom Class (`p = p' + 1`)**:
pullback of `stdBallThomClass p' Φ.hr₂` along the normal coordinate projection
`y ↦ (Φ y).2 : U_Φ → B_ℂ(0, Φ.r₂)`! -/
def localSubmanifoldThomClass {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    ((contSimplexFamily U₀).restrictOpens (chartOpenInSmoothLocus Φ)).RelativeCohomology ℚ
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Z_ptsᶜ : Set U₀)) (2 * (p' + 1)) :=
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Z_pts := subvarietyComplexPoints toSpecC η
  let U_Φ := chartOpenInSmoothLocus Φ
  let B := uliftBall.{u} (p' + 1) Φ.r₂
  let π_Φ : U_Φ → B := fun y ↦
    ⟨ULift.up (Φ.toOpenPartialHomeomorph y.val.val).2, by
      have htgt := Φ.toOpenPartialHomeomorph.map_source y.prop
      rw [Φ.target_eq] at htgt
      exact htgt.2⟩
  have hπ_cont : Continuous π_Φ := Continuous.subtype_mk
    (continuous_uliftUp.comp (continuous_snd.comp
      (Φ.toOpenPartialHomeomorph.continuousOn.comp_continuous
        (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.prop))) _
  have hπ_A : Set.MapsTo π_Φ (Subtype.val ⁻¹' (Subtype.val ⁻¹' Z_ptsᶜ : Set U₀))
      (Set.ofPred fun w : B ↦ w.val.down ≠ 0) :=
    fun y hy h0 ↦ hy ((Φ.mem_subvariety_iff y.val.val y.prop).mpr h0)
  (SimplexFamily.contRestrictOpensRelativeEquiv ℚ U_Φ (Subtype.val ⁻¹' Z_ptsᶜ) (2 * (p' + 1))).symm
    (((SimplexFamilyMap.ofContinuous π_Φ hπ_cont).pullbackRelativeHom ℚ hπ_A).cohom (2 * (p' + 1))
      (stdBallThomClass.{u} p' Φ.hr₂))

/-- Helper: holomorphic transition regularity between two `HolomorphicSubmanifoldChart`s. -/
lemma submanifoldChart_transition_contDiffAt {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z₁ z₂ : ComplexPoints toSpecC}
    (Φ₁ : HolomorphicSubmanifoldChart d p toSpecC η z₁)
    (Φ₂ : HolomorphicSubmanifoldChart d p toSpecC η z₂)
    (q : (Fin (d - p) → ℂ) × (Fin p → ℂ))
    (hq₁ : q ∈ Φ₁.toOpenPartialHomeomorph.target)
    (hq₂ : Φ₁.toOpenPartialHomeomorph.symm q ∈ Φ₂.toOpenPartialHomeomorph.source) :
    ContDiffAt ℂ ω (Φ₂.toOpenPartialHomeomorph ∘ Φ₁.toOpenPartialHomeomorph.symm) q := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  have h₁ : ContMDiffAt (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) (𝓘(ℂ, Fin d → ℂ)) ω
      Φ₁.toOpenPartialHomeomorph.symm q :=
    Φ₁.contMDiffOn_invFun.contMDiffAt (Φ₁.toOpenPartialHomeomorph.open_target.mem_nhds hq₁)
  have h₂ : ContMDiffAt (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) ω
      Φ₂.toOpenPartialHomeomorph (Φ₁.toOpenPartialHomeomorph.symm q) :=
    Φ₂.contMDiffOn_toFun.contMDiffAt (Φ₂.toOpenPartialHomeomorph.open_source.mem_nhds hq₂)
  have hcomp := h₂.comp q h₁
  have h_iff := (contMDiffAt_iff.mp hcomp).2
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
    id_eq, contDiffWithinAt_univ] using h_iff

/-- **Pairwise Overlap Agreement of `localSubmanifoldThomClass`**:
For ANY two holomorphic submanifold charts `Φ₁, Φ₂` on `Z_reg(ℂ)`, their local `ℚ`-Thom classes
agree identically on the overlap `U_{Φ₁} ⊓ U_{Φ₂}`! -/
theorem localSubmanifoldThomClass_overlap_eq {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z₁ z₂ : ComplexPoints toSpecC}
    (Φ₁ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z₁)
    (Φ₂ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z₂) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    let U₁ := chartOpenInSmoothLocus Φ₁
    let U₂ := chartOpenInSmoothLocus Φ₂
    ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
        (Subtype.val ⁻¹' Z_ptsᶜ)).cohom (2 * (p' + 1)) (localSubmanifoldThomClass Φ₁) =
      ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
        (Subtype.val ⁻¹' Z_ptsᶜ)).cohom (2 * (p' + 1)) (localSubmanifoldThomClass Φ₂) := by
  classical
  intro U₀ Z_pts U₁ U₂
  let p := p' + 1
  let W : Opens U₀ := U₁ ⊓ U₂
  let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
      continuous_subtypeVal⟩
  let A_W : Opens W := ⟨Subtype.val ⁻¹' (A₀ : Set U₀), A₀.isOpen.preimage continuous_subtypeVal⟩
  let eW := SimplexFamily.contRestrictOpensRelativeEquiv ℚ W (A₀ : Set U₀) (2 * p)
  apply eW.injective
  let τ₁_W := eW (((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
    (inf_le_left : W ≤ U₁) (A₀ : Set U₀)).cohom (2 * p) (localSubmanifoldThomClass Φ₁))
  let τ₂_W := eW (((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
    (inf_le_right : W ≤ U₂) (A₀ : Set U₀)).cohom (2 * p) (localSubmanifoldThomClass Φ₂))
  change τ₁_W = τ₂_W
  -- Degree `2p - 1` vanishes on EVERY open `O : Opens W`!
  have hvan_W : ∀ (O : Opens W) (m : ℕ), 2 * p = m + 1 →
      Subsingleton (((contSimplexFamily W).restrictOpens O).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A_W : Set W)) m) := by
    intro O m hm
    have hm_lt : m < 2 * p := by omega
    let S_O : Set O := {y | y.val.val.val ∈ Z_pts}
    have hSO_cl : IsClosed S_O :=
      (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    have hcharts_O : ∀ y ∈ S_O,
        ∃ e : OpenPartialHomeomorph O ((Fin (d - p) → ℂ) × (Fin p → ℂ)),
          y ∈ e.source ∧ ∀ y' ∈ e.source, y' ∈ S_O ↔ (e y').2 = 0 := by
      intro y _
      let e_tot := (((O.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans
        (W.openPartialHomeomorphSubtypeCoe ⟨y.val⟩)).trans
        (U₀.openPartialHomeomorphSubtypeCoe ⟨y.val.val⟩)).trans Φ₁.toOpenPartialHomeomorph
      refine ⟨e_tot, ⟨⟨⟨trivial, trivial⟩, trivial⟩, y.val.prop.1⟩, fun y' hy' ↦ ?_⟩
      exact Φ₁.mem_subvariety_iff y'.val.val.val hy'.2
    have hcompl_eq : S_Oᶜ = Subtype.val ⁻¹' (A_W : Set W) := rfl
    have : Subsingleton ((contSimplexFamily O).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A_W : Set W)) m) := by
      rw [← hcompl_eq]
      exact submanifold_relativeCohomology_subsingleton (d := d) (q := p) S_O hSO_cl hcharts_O
        hm_lt
    exact (SimplexFamily.contRestrictOpensRelativeEquiv ℚ O (A_W : Set W)
      m).injective.subsingleton
  -- Local agreement around EVERY point `y₀ : W`!
  have hloc_agree : ∀ y₀ : W, ∃ V_y : Opens W, y₀ ∈ V_y ∧
      ((contSimplexFamily W).openPullbackRelative ℚ V_y (A_W : Set W) (2 * p) τ₁_W =
        (contSimplexFamily W).openPullbackRelative ℚ V_y (A_W : Set W) (2 * p) τ₂_W) := by
    intro y₀
    by_cases hyZ : y₀.val.val ∈ Z_pts
    · -- `y₀ ∈ W ∩ Z_pts`: build small polydisc `V_y` + normal slice biholomorphism!
      let e₁ := Φ₁.toOpenPartialHomeomorph
      let e₂ := Φ₂.toOpenPartialHomeomorph
      have hy₁ : y₀.val.val ∈ e₁.source := y₀.prop.1
      have hy₂ : y₀.val.val ∈ e₂.source := y₀.prop.2
      have he₁_2 : (e₁ y₀.val.val).2 = 0 := (Φ₁.mem_subvariety_iff _ hy₁).mp hyZ
      have he₂_2 : (e₂ y₀.val.val).2 = 0 := (Φ₂.mem_subvariety_iff _ hy₂).mp hyZ
      let a₀ : Fin (d - p) → ℂ := (e₁ y₀.val.val).1
      let b₀ : Fin (d - p) → ℂ := (e₂ y₀.val.val).1
      have he₁_y₀ : e₁ y₀.val.val = (a₀, 0) := Prod.ext rfl he₁_2
      have he₂_y₀ : e₂ y₀.val.val = (b₀, 0) := Prod.ext rfl he₂_2
      have ha₀_tgt : (a₀, (0 : Fin p → ℂ)) ∈ e₁.target := he₁_y₀ ▸ e₁.map_source hy₁
      have hb₀_tgt : (b₀, (0 : Fin p → ℂ)) ∈ e₂.target := he₂_y₀ ▸ e₂.map_source hy₂
      have hsym₁_y₀ : e₁.symm (a₀, 0) = y₀.val.val := by rw [← he₁_y₀, e₁.left_inv hy₁]
      have hsym₂_y₀ : e₂.symm (b₀, 0) = y₀.val.val := by rw [← he₂_y₀, e₂.left_inv hy₂]
      let Ψ := e₂ ∘ e₁.symm
      let Ψ_inv := e₁ ∘ e₂.symm
      have ha₀_pre : e₁.symm (a₀, 0) ∈ e₂.source := by rwa [hsym₁_y₀]
      have hb₀_pre : e₂.symm (b₀, 0) ∈ e₁.source := by rwa [hsym₂_y₀]
      have hΨ_cd : ContDiffAt ℂ ω Ψ (a₀, 0) :=
        submanifoldChart_transition_contDiffAt Φ₁ Φ₂ (a₀, 0) ha₀_tgt ha₀_pre
      have hΨ_inv_cd : ContDiffAt ℂ ω Ψ_inv (b₀, 0) :=
        submanifoldChart_transition_contDiffAt Φ₂ Φ₁ (b₀, 0) hb₀_tgt hb₀_pre
      have hΨ_base : Ψ (a₀, 0) = (b₀, 0) := by
        change e₂ (e₁.symm (a₀, 0)) = _; rw [hsym₁_y₀, he₂_y₀]
      have hΨ_inv_base : Ψ_inv (b₀, 0) = (a₀, 0) := by
        change e₁ (e₂.symm (b₀, 0)) = _; rw [hsym₂_y₀, he₁_y₀]
      let DΨ := fderiv ℂ Ψ (a₀, 0)
      let DΨ_inv := fderiv ℂ Ψ_inv (b₀, 0)
      have hD_comp : DΨ.comp DΨ_inv = ContinuousLinearMap.id ℂ _ := by
        have hev : (Ψ ∘ Ψ_inv) =ᶠ[𝓝 (b₀, 0)] id := by
          have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
            e₂.isOpen_inter_preimage_symm e₁.open_source
          filter_upwards [hopen.mem_nhds ⟨hb₀_tgt, hb₀_pre⟩] with q hq
          change e₂ (e₁.symm (e₁ (e₂.symm q))) = q
          rw [e₁.left_inv hq.2, e₂.right_inv hq.1]
        have hΨ_diff_b₀ : DifferentiableAt ℂ Ψ (Ψ_inv (b₀, 0)) := by
          rw [hΨ_inv_base]; exact hΨ_cd.differentiableAt (by simp)
        have hcomp_fd := fderiv_comp (b₀, 0) hΨ_diff_b₀ (hΨ_inv_cd.differentiableAt (by simp))
        rw [hΨ_inv_base] at hcomp_fd
        change (fderiv ℂ Ψ (a₀, 0)).comp (fderiv ℂ Ψ_inv (b₀, 0)) = _
        rw [← hcomp_fd, hev.fderiv_eq, fderiv_id]
      -- Tangential derivative of `(Ψ ·).2` vanishes (`Ψ(u, 0).2 = 0` near `a₀`)!
      have hDΨ_tang : ∀ du : Fin (d - p) → ℂ, (DΨ (du, 0)).2 = 0 := by
        intro du
        let ι_u : (Fin (d - p) → ℂ) →L[ℂ] ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
          ContinuousLinearMap.inl ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)
        have hev0 : (fun u : Fin (d - p) → ℂ ↦ (Ψ (u, 0)).2) =ᶠ[𝓝 a₀] fun _ ↦ 0 := by
          have hopen : IsOpen ((fun u : Fin (d - p) → ℂ ↦ (u, (0 : Fin p → ℂ))) ⁻¹'
              (e₁.target ∩ e₁.symm ⁻¹' e₂.source)) :=
            (e₁.isOpen_inter_preimage_symm e₂.open_source).preimage
              (continuous_id.prodMk continuous_const)
          filter_upwards [hopen.mem_nhds ⟨ha₀_tgt, ha₀_pre⟩] with u hu
          have hZ : e₁.symm (u, 0) ∈ Z_pts :=
            (Φ₁.mem_subvariety_iff _ (e₁.map_target hu.1)).mpr (by rw [e₁.right_inv hu.1])
          exact (Φ₂.mem_subvariety_iff _ hu.2).mp hZ
        have hhas : HasFDerivAt (fun u : Fin (d - p) → ℂ ↦ (Ψ (u, 0)).2)
            ((ContinuousLinearMap.snd ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)).comp
              (DΨ.comp ι_u)) a₀ :=
          (ContinuousLinearMap.snd ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)).hasFDerivAt.comp a₀
            ((hΨ_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ ι_u.hasFDerivAt)
        have h0_fd : fderiv ℂ (fun u : Fin (d - p) → ℂ ↦ (Ψ (u, 0)).2) a₀ = 0 := by
          rw [hev0.fderiv_eq]; exact fderiv_const_apply 0
        have := congrArg (fun L ↦ L du) (hhas.fderiv.symm.trans h0_fd)
        simpa [ι_u] using this
      -- Normal derivative `Lv : dv ↦ (DΨ (0, dv)).2` is surjective hence a `ℂ`-linear equivalence!
      let Lv : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) :=
        (ContinuousLinearMap.snd ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)).comp
          (DΨ.comp (ContinuousLinearMap.inr ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)))
      have hLv_surj : Function.Surjective Lv.toLinearMap := by
        intro v
        let q := DΨ_inv (0, v)
        refine ⟨q.2, ?_⟩
        have h1 : DΨ q = (0, v) := by
          have := congrArg (fun L ↦ L ((0 : Fin (d - p) → ℂ), v)) hD_comp
          simpa [q] using this
        have hdecomp : q = (q.1, 0) + (0, q.2) := Prod.ext (add_zero _).symm (zero_add _).symm
        have hDq : DΨ q = DΨ (q.1, 0) + DΨ (0, q.2) := by
          conv_lhs => rw [hdecomp]
          exact map_add DΨ (q.1, 0) (0, q.2)
        have hDq2 : (DΨ (0, q.2)).2 = (DΨ q).2 - (DΨ (q.1, 0)).2 := by
          have := congrArg Prod.snd hDq
          change (DΨ q).2 = (DΨ (q.1, 0)).2 + (DΨ (0, q.2)).2 at this
          rw [this, add_sub_cancel_left]
        calc Lv q.2 = (DΨ (0, q.2)).2 := rfl
          _ = (DΨ q).2 - (DΨ (q.1, 0)).2 := hDq2
          _ = v := by rw [h1, hDΨ_tang q.1, sub_zero]
      have hLv_inj : Function.Injective Lv.toLinearMap :=
        (LinearMap.injective_iff_surjective (f := Lv.toLinearMap)).mpr hLv_surj
      let eLv : (Fin p → ℂ) ≃L[ℂ] (Fin p → ℂ) :=
        (LinearEquiv.ofBijective Lv.toLinearMap ⟨hLv_inj, hLv_surj⟩).toContinuousLinearEquiv
      -- Normal slice map `f v := (Ψ (a₀, v)).2` at `v = 0`!
      let f : (Fin p → ℂ) → (Fin p → ℂ) := fun v ↦ (Ψ (a₀, v)).2
      have hf_zero : f 0 = 0 := by change (Ψ (a₀, 0)).2 = 0; rw [hΨ_base]
      have hf_cd_at : ContDiffAt ℂ ω f 0 :=
        contDiff_snd.contDiffAt.comp 0
          (hΨ_cd.comp 0 (contDiff_const.prodMk contDiff_id).contDiffAt)
      have hf_has : HasFDerivAt f (eLv : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ)) 0 := by
        let sndCLM := ContinuousLinearMap.snd ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)
        let inrCLM := ContinuousLinearMap.inr ℂ (Fin (d - p) → ℂ) (Fin p → ℂ)
        have hinr : HasFDerivAt (fun v : Fin p → ℂ ↦ (a₀, v)) inrCLM 0 := by
          have hsum := (hasFDerivAt_const (a₀, (0 : Fin p → ℂ)) (0 : Fin p → ℂ)).add
            (inrCLM.hasFDerivAt (x := 0))
          rw [zero_add] at hsum
          exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
            Prod.ext (add_zero a₀).symm (zero_add v).symm)
        have h1 : HasFDerivAt f Lv 0 :=
          sndCLM.hasFDerivAt.comp 0
            ((hΨ_cd.differentiableAt (by simp)).hasFDerivAt.comp 0 hinr)
        have hEq : Lv = (eLv : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ)) := by ext v; rfl
        rwa [hEq] at h1
      let ef := ContDiffAt.toOpenPartialHomeomorph f hf_cd_at hf_has (by simp)
      -- Choose small radii `ε₁, ε₂ > 0` for the overlap polydisc!
      obtain ⟨U_cd, hU_cd_mem, hΨ_cd_on⟩ := hΨ_cd.contDiffOn (le_refl ω) (by simp)
      have hΩ_nhds : (e₁.target ∩ e₁.symm ⁻¹' e₂.source) ∩ U_cd ∈ 𝓝 (a₀, (0 : Fin p → ℂ)) :=
        Filter.inter_mem
          ((e₁.isOpen_inter_preimage_symm e₂.open_source).mem_nhds ⟨ha₀_tgt, ha₀_pre⟩)
          hU_cd_mem
      rw [nhds_prod_eq] at hΩ_nhds
      rcases Filter.mem_prod_iff.mp hΩ_nhds with ⟨S₁, hS₁, S₂, hS₂, hprod_sub⟩
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hS₁
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem hS₂
          (ef.open_source.mem_nhds (ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _)))
      let ε₁ := δ₁ / 2
      let ε₂ := min (δ₂ / 2) (Φ₁.r₂ / 2)
      have hε₁ : 0 < ε₁ := half_pos hδ₁_pos
      have hε₂ : 0 < ε₂ := lt_min (half_pos hδ₂_pos) (half_pos Φ₁.hr₂)
      have hε₂_r₁ : ε₂ < Φ₁.r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Φ₁.hr₂)
      have hbox_sub : Metric.ball a₀ ε₁ ×ˢ Metric.ball (0 : Fin p → ℂ) ε₂ ⊆
          (e₁.target ∩ e₁.symm ⁻¹' e₂.source) ∩ U_cd := fun q hq ↦
        hprod_sub ⟨hδ₁_sub (Metric.ball_subset_ball (half_lt_self hδ₁_pos).le hq.1),
          (hδ₂_sub (Metric.ball_subset_ball
            (le_trans (min_le_left _ _) (half_lt_self hδ₂_pos).le) hq.2)).1⟩
      have hball_ef : Metric.ball (0 : Fin p → ℂ) ε₂ ⊆ ef.source := fun v hv ↦
        (hδ₂_sub (Metric.ball_subset_ball
          (le_trans (min_le_left _ _) (half_lt_self hδ₂_pos).le) hv)).2
      have hf_cd_ball : ContDiffOn ℂ ω f (Metric.ball 0 ε₂) :=
        contDiff_snd.comp_contDiffOn
          ((hΨ_cd_on.mono fun q hq ↦ (@hbox_sub q hq).2).comp
            (contDiff_const.prodMk contDiff_id).contDiffOn
            fun v hv ↦ (⟨Metric.mem_ball_self hε₁, hv⟩ :
              (a₀, v) ∈ Metric.ball a₀ ε₁ ×ˢ Metric.ball 0 ε₂))
      have hf_maps : Set.MapsTo f (Metric.ball 0 ε₂) (Metric.ball 0 Φ₂.r₂) := fun v hv ↦ by
        have hq := (@hbox_sub (a₀, v) ⟨Metric.mem_ball_self hε₁, hv⟩).1
        have htgt₂ := e₂.map_source hq.2
        rw [Φ₂.target_eq] at htgt₂
        exact htgt₂.2
      have hf_open : IsOpen (f '' Metric.ball 0 ε₂) :=
        ef.isOpen_image_of_subset_source Metric.isOpen_ball hball_ef
      have hg_cont : ContinuousOn ef.symm (f '' Metric.ball 0 ε₂) :=
        ef.continuousOn_symm.mono (ef.mapsTo.mono_left hball_ef).image_subset
      have hgf : ∀ v ∈ Metric.ball 0 ε₂, ef.symm (f v) = v :=
        fun v hv ↦ ef.left_inv (hball_ef hv)
      -- Define open polydisc neighborhood `V_y : Opens W` around `y₀`:
      let V_y : Opens W :=
        ⟨{y | (e₁ y.val.val).1 ∈ Metric.ball a₀ ε₁ ∧
              (e₁ y.val.val).2 ∈ Metric.ball (0 : Fin p → ℂ) ε₂},
          ((Metric.isOpen_ball.preimage (continuous_fst.comp
              (e₁.continuousOn.comp_continuous
                (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.prop.1))).inter
            (Metric.isOpen_ball.preimage (continuous_snd.comp
              (e₁.continuousOn.comp_continuous
                (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.prop.1))))⟩
      have hy₀_Vy : y₀ ∈ V_y := by
        change (e₁ y₀.val.val).1 ∈ Metric.ball a₀ ε₁ ∧ (e₁ y₀.val.val).2 ∈ Metric.ball 0 ε₂
        rw [he₁_y₀]; exact ⟨Metric.mem_ball_self hε₁, Metric.mem_ball_self hε₂⟩
      refine ⟨V_y, hy₀_Vy, ?_⟩
      -- Identify `V_y` homeomorphically with `P_open = ball a₀ ε₁ ×ˢ ball 0 ε₂`!
      let P_open : Opens (ULift.{u} ((Fin (d - p) → ℂ) × (Fin p → ℂ))) :=
        ⟨{q | q.down.1 ∈ Metric.ball a₀ ε₁ ∧ q.down.2 ∈ Metric.ball (0 : Fin p → ℂ) ε₂},
          ((Metric.isOpen_ball.preimage continuous_fst).inter
            (Metric.isOpen_ball.preimage continuous_snd)).preimage continuous_uliftDown⟩
      let hHomeoV : (V_y : Type u) ≃ₜ P_open :=
        { toFun := fun y ↦ ⟨ULift.up (e₁ y.val.val.val), y.prop⟩
          invFun := fun q ↦
            have hq := (hbox_sub q.prop).1
            have hx_src1 : e₁.symm q.val.down ∈ e₁.source := e₁.map_target hq.1
            have hx_U0 : e₁.symm q.val.down ∈ U₀ :=
              Set.disjoint_left.mp Φ₁.disjoint_sing hx_src1
            have heq_q : e₁ (e₁.symm q.val.down) = q.val.down := e₁.right_inv hq.1
            ⟨⟨⟨e₁.symm q.val.down, hx_U0⟩, ⟨hx_src1, hq.2⟩⟩,
              by change (e₁ (e₁.symm q.val.down)).1 ∈ _ ∧ (e₁ (e₁.symm q.val.down)).2 ∈ _
                 rw [heq_q]; exact q.prop⟩
          left_inv := fun y ↦ Subtype.ext (Subtype.ext (Subtype.ext (e₁.left_inv y.val.prop.1)))
          right_inv := fun q ↦ Subtype.ext (ULift.ext (e₁.right_inv (hbox_sub q.prop).1.1))
          continuous_toFun := Continuous.subtype_mk (continuous_uliftUp.comp
            (e₁.continuousOn.comp_continuous
              (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))
              fun y ↦ y.val.prop.1)) _
          continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
            (Continuous.subtype_mk
              (e₁.continuousOn_symm.comp_continuous
                (continuous_uliftDown.comp continuous_subtypeVal)
                fun q ↦ (hbox_sub q.prop).1.1) _) _) _ }
      let eResV := SimplexFamily.contRestrictOpensRelativeEquiv ℚ V_y (A_W : Set W) (2 * p)
      let eHomP := contRelativeCohomologyEquivOfHomeomorph ℚ hHomeoV.symm
        (A₁ := Set.ofPred fun q : P_open ↦ q.val.down.2 ≠ 0)
        (A₂ := Subtype.val ⁻¹' (A_W : Set W))
        (fun q ↦ by
          have hq := (hbox_sub q.prop).1
          change q.val.down.2 ≠ 0 ↔ e₁.symm q.val.down ∉ Z_pts
          rw [Φ₁.mem_subvariety_iff _ (e₁.map_target hq.1), e₁.right_inv hq.1])
        (2 * p)
      let B_ε := uliftBall.{u} p ε₂
      let ι_s : B_ε → P_open := fun v ↦
        ⟨ULift.up (a₀, v.val.down), ⟨Metric.mem_ball_self hε₁, v.prop⟩⟩
      have hι_c : Continuous ι_s := Continuous.subtype_mk (continuous_uliftUp.comp
        (continuous_const.prodMk (continuous_uliftDown.comp continuous_subtypeVal))) _
      have hι_A : Set.MapsTo ι_s (Set.ofPred fun v : B_ε ↦ v.val.down ≠ 0)
          (Set.ofPred fun q : P_open ↦ q.val.down.2 ≠ 0) := fun _ hv ↦ hv
      let slicePull := ((SimplexFamilyMap.ofContinuous ι_s hι_c).pullbackRelativeHom ℚ hι_A).cohom
        (2 * p)
      have hslice_bij := polydiscSlice_pullbackRelative_bijective.{u} (c := p) a₀ hε₁ hε₂ (2 * p)
      apply eResV.injective
      apply eHomP.injective
      apply hslice_bij.1
      -- Show BOTH sides pull back along `hHomeoV.symm ∘ ι_s` to `stdBallThomClass p' hε₂`!
      have hL_ball : slicePull (eHomP (eResV
          ((contSimplexFamily W).openPullbackRelative ℚ V_y (A_W : Set W) (2 * p) τ₁_W))) =
          stdBallThomClass.{u} p' hε₂ := by
        have hid := stdBallThomClass_holomorphic_pullback.{u} p' hε₂ Φ₁.hr₂ id id
          contDiffOn_id (fun _ hv ↦ Metric.ball_subset_ball hε₂_r₁.le hv) rfl
          (by simpa only [Set.image_id] using Metric.isOpen_ball) continuousOn_id (fun _ _ ↦ rfl)
        dsimp only at hid
        rw [← hid]
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (stdBallThomClass.{u} p' Φ₁.hr₂)
        dsimp only [τ₁_W, localSubmanifoldThomClass]
        rw [← hz]
        refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦ ?_)))
        refine congrArg z.val.val (Subtype.ext ?_)
        apply (TopCat.toSSetObjEquiv (TopCat.of (uliftBall.{u} p Φ₁.r₂)) (op ⦋2 * p⦌)).injective
        ext1 t
        let v_t := ((TopCat.toSSetObjEquiv (TopCat.of B_ε) (op ⦋2 * p⦌) σ.val) t).val.down
        have hvt : v_t ∈ Metric.ball (0 : Fin p → ℂ) ε₂ :=
          ((TopCat.toSSetObjEquiv (TopCat.of B_ε) (op ⦋2 * p⦌) σ.val) t).prop
        have hq := (@hbox_sub (a₀, v_t) ⟨Metric.mem_ball_self hε₁, hvt⟩).1
        apply Subtype.ext; apply ULift.ext
        change (e₁ (e₁.symm (a₀, v_t))).2 = v_t
        rw [e₁.right_inv hq.1]
      have hR_ball : slicePull (eHomP (eResV
          ((contSimplexFamily W).openPullbackRelative ℚ V_y (A_W : Set W) (2 * p) τ₂_W))) =
          stdBallThomClass.{u} p' hε₂ := by
        have hf_pb := stdBallThomClass_holomorphic_pullback.{u} p' hε₂ Φ₂.hr₂ f ef.symm
          hf_cd_ball hf_maps hf_zero hf_open hg_cont hgf
        dsimp only at hf_pb
        rw [← hf_pb]
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (stdBallThomClass.{u} p' Φ₂.hr₂)
        dsimp only [τ₂_W, localSubmanifoldThomClass]
        rw [← hz]
        refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun σ ↦ ?_)))
        refine congrArg z.val.val (Subtype.ext ?_)
        apply (TopCat.toSSetObjEquiv (TopCat.of (uliftBall.{u} p Φ₂.r₂)) (op ⦋2 * p⦌)).injective
        ext1 t
        apply Subtype.ext; apply ULift.ext; rfl
      rw [hL_ball, hR_ball]
    · -- `y₀ ∈ A_W`: on `A_W`, `Subtype.val ⁻¹' (A_W : Set W) = Set.univ`, so `H^{2p} = 0`!
      refine ⟨A_W, hyZ, ?_⟩
      have huniv : Subtype.val ⁻¹' (A_W : Set W) = (Set.univ : Set A_W) := by
        ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop
      have : Subsingleton (((contSimplexFamily W).restrictOpens A_W).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A_W : Set W)) (2 * p)) := by
        rw [huniv]
        exact ((contSimplexFamily W).restrictOpens A_W).relativeCohomology_subsingleton_univ
          ℚ (2 * p)
      exact Subsingleton.elim _ _
  exact (contSimplexFamily W).relativeCohomology_ext_of_cover ℚ A_W (2 * p) hvan_W
    (fun y₀ : W ↦ (hloc_agree y₀).choose)
    (by
      apply Opens.ext; ext y₀
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      exact Opens.mem_iSup.mpr ⟨y₀, (hloc_agree y₀).choose_spec.1⟩)
    (fun y₀ ↦ (hloc_agree y₀).choose_spec.2)

/-- **Global Smooth-Locus `ℚ`-Thom Class (`subvarietySmoothThomClass`)**:
glued across ALL smooth points of `Z_reg(ℂ)` inside `U₀ = X(ℂ) \ Z_sing(ℂ)` for EVERY `p : ℕ`! -/
def subvarietySmoothThomClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    (contSimplexFamily U₀).RelativeCohomology ℚ (Subtype.val ⁻¹' Z_ptsᶜ) (2 * p) :=
  match p, hη with
  | 0, hη => by
    classical
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
      (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
        continuous_subtypeVal⟩
    -- Codimension `0`: `S_reg = U₀ ∩ Z_pts` is clopen in `U₀`, glue `1` on `S_reg` and `0` on `A₀`!
    have hZ_open : IsOpen (Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts) := by
      rw [isOpen_iff_forall_mem_open]
      intro y hy
      have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
      obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := 0) η hη y.val hy_sm
      refine ⟨Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source, fun y' hy' ↦ ?_,
        Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal, Φ.mem_source⟩
      exact (Φ.mem_subvariety_iff y'.val hy').mpr (Subsingleton.elim _ _)
    let U_Z : Opens U₀ := ⟨Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts, hZ_open⟩
    have hcov0 : U_Z ⊔ A₀ = ⊤ := by
      apply Opens.ext; ext y
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      exact em (y.val ∈ Z_pts)
    have hEmpty : IsEmpty (U_Z ⊓ A₀ : Opens U₀) := ⟨fun p ↦ p.prop.2 p.prop.1⟩
    have : Subsingleton (((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) 0) :=
      ((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).relativeCohomology_subsingleton_isEmpty
        ℚ _ 0
    let one_Z : ((contSimplexFamily U₀).restrictOpens U_Z).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) 0 :=
      Submodule.Quotient.mk ⟨⟨fun _ ↦ 1, fun σ hσ ↦ by
        obtain ⟨q, hq⟩ := (((contSimplexFamily U₀).restrictOpens U_Z).simplexRange_nonempty σ)
        exact ((hσ hq) q.prop).elim⟩, by
        apply Subtype.ext; funext σ
        change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
        rw [Fin.sum_univ_two]; norm_num⟩
    exact ((contSimplexFamily U₀).relativeOpenMV_gluing ℚ hcov0 A₀ 0 (fun _ hm ↦ nomatch hm)
      one_Z 0 (Subsingleton.elim _ _)).choose
  | p' + 1, hη => by
    classical
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
      (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
        continuous_subtypeVal⟩
    have hvan : ∀ (O : Opens U₀) (m : ℕ), 2 * (p' + 1) = m + 1 →
        Subsingleton (((contSimplexFamily U₀).restrictOpens O).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A₀ : Set U₀)) m) := by
      intro O m hm
      have hm_lt : m < 2 * (p' + 1) := by omega
      let S_O : Set O := {y | y.val.val ∈ Z_pts}
      have hSO_cl : IsClosed S_O :=
        (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage
          (continuous_subtypeVal.comp continuous_subtypeVal)
      have hcharts_O : ∀ y ∈ S_O,
          ∃ e : OpenPartialHomeomorph O ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)),
            y ∈ e.source ∧ ∀ y' ∈ e.source, y' ∈ S_O ↔ (e y').2 = 0 := by
        intro y hy
        have hy_sm : y.val.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η :=
          ⟨hy, y.val.prop⟩
        obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p' + 1)
          η hη y.val.val hy_sm
        let e_tot := ((O.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans
          (U₀.openPartialHomeomorphSubtypeCoe ⟨y.val⟩)).trans Φ.toOpenPartialHomeomorph
        refine ⟨e_tot, ⟨⟨trivial, trivial⟩, Φ.mem_source⟩, fun y' hy' ↦ ?_⟩
        exact Φ.mem_subvariety_iff y'.val.val hy'.2
      have hcompl_eq : S_Oᶜ = Subtype.val ⁻¹' (A₀ : Set U₀) := rfl
      have : Subsingleton ((contSimplexFamily O).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A₀ : Set U₀)) m) := by
        rw [← hcompl_eq]
        exact submanifold_relativeCohomology_subsingleton (d := d) (q := p' + 1) S_O hSO_cl
          hcharts_O hm_lt
      exact (SimplexFamily.contRestrictOpensRelativeEquiv ℚ O (A₀ : Set U₀)
        m).injective.subsingleton
    let Z_reg_sub :=
      {z : ComplexPoints toSpecC // z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η}
    let pickChart (w : Z_reg_sub) : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η w.val :=
      Classical.choice (exists_holomorphicSubmanifoldChart_subvariety η hη w.val w.prop)
    let U_cov : Unit ⊕ Z_reg_sub → Opens U₀ := fun idx ↦
      match idx with
      | Sum.inl () => A₀
      | Sum.inr w => chartOpenInSmoothLocus (pickChart w)
    have hU_cov : ⨆ idx, U_cov idx = ⊤ := by
      apply Opens.ext; ext y
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      by_cases hy : y.val ∈ Z_pts
      · have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
        exact Opens.mem_iSup.mpr ⟨Sum.inr ⟨y.val, hy_sm⟩, (pickChart ⟨y.val, hy_sm⟩).mem_source⟩
      · exact Opens.mem_iSup.mpr ⟨Sum.inl (), hy⟩
    let τ_loc : ∀ idx, ((contSimplexFamily U₀).restrictOpens (U_cov idx)).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1)) := fun idx ↦
      match idx with
      | Sum.inl () => 0
      | Sum.inr w => localSubmanifoldThomClass (pickChart w)
    have hoverlap : ∀ i j,
        ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
            (inf_le_left : U_cov i ⊓ U_cov j ≤ U_cov i)
            (A₀ : Set U₀)).cohom (2 * (p' + 1)) (τ_loc i) =
          ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
            (inf_le_right : U_cov i ⊓ U_cov j ≤ U_cov j)
            (A₀ : Set U₀)).cohom (2 * (p' + 1)) (τ_loc j) := by
      intro i j
      rcases i with ⟨⟩ | w₁ <;> rcases j with ⟨⟩ | w₂
      · simp [τ_loc]
      · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
            (Set.univ : Set (U_cov (Sum.inl ()) ⊓ U_cov (Sum.inr w₂) : Opens U₀)) := by
          ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.1
        have : Subsingleton (((contSimplexFamily U₀).restrictOpens
            (U_cov (Sum.inl ()) ⊓ U_cov (Sum.inr w₂))).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
          rw [huniv]
          exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
            ℚ (2 * (p' + 1))
        exact Subsingleton.elim _ _
      · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
            (Set.univ : Set (U_cov (Sum.inr w₁) ⊓ U_cov (Sum.inl ()) : Opens U₀)) := by
          ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.2
        have : Subsingleton (((contSimplexFamily U₀).restrictOpens
            (U_cov (Sum.inr w₁) ⊓ U_cov (Sum.inl ()))).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
          rw [huniv]
          exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
            ℚ (2 * (p' + 1))
        exact Subsingleton.elim _ _
      · exact localSubmanifoldThomClass_overlap_eq (pickChart w₁) (pickChart w₂)
    exact ((contSimplexFamily U₀).relativeCohomology_gluing_of_cover ℚ A₀ (2 * (p' + 1))
      hvan U_cov hU_cov τ_loc hoverlap).choose

/-- **Local Chart Characterization of `subvarietySmoothThomClass` (`p = p' + 1`)**:
For **EVERY** holomorphic submanifold chart `Φ` on `Z_reg(ℂ)` (not just the chosen cover!),
restricting `subvarietySmoothThomClass η hη` to `chartOpenInSmoothLocus Φ` equals
`localSubmanifoldThomClass Φ`! -/
theorem subvarietySmoothThomClass_restrict_chart {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {z : ComplexPoints toSpecC} (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    (contSimplexFamily U₀).openPullbackRelative ℚ (chartOpenInSmoothLocus Φ)
        (Subtype.val ⁻¹' Z_ptsᶜ) (2 * (p' + 1))
        (subvarietySmoothThomClass (d := d) (p := p' + 1) η hη) =
      localSubmanifoldThomClass Φ := by
  classical
  intro U₀ Z_pts
  let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
      continuous_subtypeVal⟩
  have hvan : ∀ (O : Opens U₀) (m : ℕ), 2 * (p' + 1) = m + 1 →
      Subsingleton (((contSimplexFamily U₀).restrictOpens O).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) m) := by
    intro O m hm
    have hm_lt : m < 2 * (p' + 1) := by omega
    let S_O : Set O := {y | y.val.val ∈ Z_pts}
    have hSO_cl : IsClosed S_O :=
      (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage
        (continuous_subtypeVal.comp continuous_subtypeVal)
    have hcharts_O : ∀ y ∈ S_O,
        ∃ e : OpenPartialHomeomorph O ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)),
          y ∈ e.source ∧ ∀ y' ∈ e.source, y' ∈ S_O ↔ (e y').2 = 0 := by
      intro y hy
      have hy_sm : y.val.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η :=
        ⟨hy, y.val.prop⟩
      obtain ⟨Φ'⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p' + 1)
        η hη y.val.val hy_sm
      let e_tot := ((O.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans
        (U₀.openPartialHomeomorphSubtypeCoe ⟨y.val⟩)).trans Φ'.toOpenPartialHomeomorph
      refine ⟨e_tot, ⟨⟨trivial, trivial⟩, Φ'.mem_source⟩, fun y' hy' ↦ ?_⟩
      exact Φ'.mem_subvariety_iff y'.val.val hy'.2
    have hcompl_eq : S_Oᶜ = Subtype.val ⁻¹' (A₀ : Set U₀) := rfl
    have : Subsingleton ((contSimplexFamily O).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) m) := by
      rw [← hcompl_eq]
      exact submanifold_relativeCohomology_subsingleton (d := d) (q := p' + 1) S_O hSO_cl
        hcharts_O hm_lt
    exact (SimplexFamily.contRestrictOpensRelativeEquiv ℚ O (A₀ : Set U₀)
      m).injective.subsingleton
  let Z_reg_sub :=
    {w : ComplexPoints toSpecC // w ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η}
  let pickChart (w : Z_reg_sub) : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η w.val :=
    Classical.choice (exists_holomorphicSubmanifoldChart_subvariety η hη w.val w.prop)
  let U_cov : Unit ⊕ Z_reg_sub → Opens U₀ := fun idx ↦
    match idx with
    | Sum.inl () => A₀
    | Sum.inr w => chartOpenInSmoothLocus (pickChart w)
  have hU_cov : ⨆ idx, U_cov idx = ⊤ := by
    apply Opens.ext; ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    by_cases hy : y.val ∈ Z_pts
    · have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
      exact Opens.mem_iSup.mpr ⟨Sum.inr ⟨y.val, hy_sm⟩, (pickChart ⟨y.val, hy_sm⟩).mem_source⟩
    · exact Opens.mem_iSup.mpr ⟨Sum.inl (), hy⟩
  let τ_loc : ∀ idx, ((contSimplexFamily U₀).restrictOpens (U_cov idx)).RelativeCohomology ℚ
      (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1)) := fun idx ↦
    match idx with
    | Sum.inl () => 0
    | Sum.inr w => localSubmanifoldThomClass (pickChart w)
  have hoverlap : ∀ i j,
      ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
          (inf_le_left : U_cov i ⊓ U_cov j ≤ U_cov i)
          (A₀ : Set U₀)).cohom (2 * (p' + 1)) (τ_loc i) =
        ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
          (inf_le_right : U_cov i ⊓ U_cov j ≤ U_cov j)
          (A₀ : Set U₀)).cohom (2 * (p' + 1)) (τ_loc j) := by
    intro i j
    rcases i with ⟨⟩ | w₁ <;> rcases j with ⟨⟩ | w₂
    · simp [τ_loc]
    · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
          (Set.univ : Set (U_cov (Sum.inl ()) ⊓ U_cov (Sum.inr w₂) : Opens U₀)) := by
        ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.1
      have : Subsingleton (((contSimplexFamily U₀).restrictOpens
          (U_cov (Sum.inl ()) ⊓ U_cov (Sum.inr w₂))).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
        rw [huniv]
        exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
          ℚ (2 * (p' + 1))
      exact Subsingleton.elim _ _
    · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
          (Set.univ : Set (U_cov (Sum.inr w₁) ⊓ U_cov (Sum.inl ()) : Opens U₀)) := by
        ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.2
      have : Subsingleton (((contSimplexFamily U₀).restrictOpens
          (U_cov (Sum.inr w₁) ⊓ U_cov (Sum.inl ()))).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
        rw [huniv]
        exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
          ℚ (2 * (p' + 1))
      exact Subsingleton.elim _ _
    · exact localSubmanifoldThomClass_overlap_eq (pickChart w₁) (pickChart w₂)
  have hspec : ∀ idx,
      (contSimplexFamily U₀).openPullbackRelative ℚ (U_cov idx) (A₀ : Set U₀) (2 * (p' + 1))
        (subvarietySmoothThomClass (d := d) (p := p' + 1) η hη) = τ_loc idx := by
    dsimp only [subvarietySmoothThomClass]
    exact ((contSimplexFamily U₀).relativeCohomology_gluing_of_cover ℚ A₀ (2 * (p' + 1))
      hvan U_cov hU_cov τ_loc hoverlap).choose_spec.1
  change (contSimplexFamily U₀).openPullbackRelative ℚ (chartOpenInSmoothLocus Φ) (A₀ : Set U₀)
      (2 * (p' + 1)) (subvarietySmoothThomClass (d := d) (p := p' + 1) η hη) =
    localSubmanifoldThomClass Φ
  refine (contSimplexFamily U₀).relativeCohomology_ext_of_le_sup ℚ A₀ (2 * (p' + 1)) hvan
    (chartOpenInSmoothLocus Φ) U_cov (by rw [hU_cov]; exact le_top) fun idx ↦ ?_
  rw [(contSimplexFamily U₀).restrictOpensLeRelative_openPullback,
    ← (contSimplexFamily U₀).restrictOpensLeRelative_openPullback ℚ inf_le_right,
    hspec idx]
  rcases idx with ⟨⟩ | w
  · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
        (Set.univ : Set (chartOpenInSmoothLocus Φ ⊓ A₀ : Opens U₀)) := by
      ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.2
    have : Subsingleton (((contSimplexFamily U₀).restrictOpens
        (chartOpenInSmoothLocus Φ ⊓ A₀)).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
      rw [huniv]
      exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
        ℚ (2 * (p' + 1))
    exact Subsingleton.elim _ _
  · exact (localSubmanifoldThomClass_overlap_eq Φ (pickChart w)).symm

/-- **Global Relative `ℚ`-Thom Class (`subvarietyThomClass`)**:
canonical rational local cohomology class in `H^{2p}(X(ℂ), X(ℂ) \ Z(ℂ); ℚ)` obtained from
`subvarietySmoothThomClass` via singular-locus excision
`subvariety_excision_singularLocus_equiv`! -/
def subvarietyThomClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    (contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
      (subvarietyComplexPoints toSpecC η)ᶜ (2 * p) :=
  (subvariety_excision_singularLocus_equiv (d := d) (p := p) (toSpecC := toSpecC) η hη).symm
    (subvarietySmoothThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)

/-- **Canonical Rational Cycle Class (`irreducibleCycleClass`)**:
image of `subvarietyThomClass η hη` under `(X(ℂ), ∅) → (X(ℂ), X(ℂ) \ Z(ℂ))` in
`RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)`! -/
def irreducibleCycleClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) :=
  contCohomEquivRationalSingular (ComplexPoints toSpecC) (2 * p)
    (((contSimplexFamily (ComplexPoints toSpecC)).relativePairSES ℚ
      (subvarietyComplexPoints toSpecC η)ᶜ).i.cohom (2 * p)
      (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη))

end LocalSubmanifoldThomAndGlobalCycleClass

end HodgeConjecture.Cohomology
