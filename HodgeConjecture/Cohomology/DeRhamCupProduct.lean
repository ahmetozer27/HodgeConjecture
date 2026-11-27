/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CompactEllipticHodge
public import Mathlib.Tactic.LinearCombination

/-!
# Phase 23, Module 23B: Smooth Singular Cup Product, de Rham–Singular Ring Isomorphism
# (`wedge = cup`), Global `[ω_FS] = π · c₁(𝒪(1))`, & Canonical Lefschetz Hodge Preservation

This module establishes the full multiplicative compatibility between `C^∞` de Rham cohomology and
singular cohomology on all complex analytic manifolds, together with global Fubini–Study / Chern
proportionality and unconditional Lefschetz preservation of canonical Hodge classes on every smooth
projective variety `X / Spec ℂ`:

1. **Smooth Singular Alexander–Whitney Cup Product (`smoothSingularCupProduct`)**:
   - Defines `smoothSingularCochainCup`, proves the graded Leibniz rule
     `smoothSingularCoboundary_cup`, descends to `smoothSingularCupProduct`, and establishes exact
     pullback naturality and compatibility with `singularToSmoothSingular` and
     `rationalSingularCupProduct` (`singularToSmoothSingular_cup`,
     `singularToSmoothSingular_complexCup`).
2. **Bare-Pair Recursive Cartan Homotopy & de Rham–Singular Ring Isomorphism (`wedge = cup`)**:
   - Constructs the Euclidean wedge product `eucWedge`, straight-line Cartan homotopy `eucCartanH`,
     and bare-pair acyclic-models chain homotopy `(eucR, eucH)` by structural recursion on simplex
     dimension `m : ℕ`.
   - Proves **`cinfDeRhamToSmoothSingular_wedge_eq_cup`** on EVERY complex analytic manifold `M`
     and **`smoothProjective_deRhamIso_wedge_eq_cup`** on EVERY smooth projective variety.
3. **Global `[ω_FS] = π · c₁(𝒪(1))`, Metric Independence, & Lefschetz Hodge Preservation**:
   - Proves **`projSpace_deRham_fubiniStudy_eq_pi_mul_chern`** for all `N ≥ 1` and pulls it back
     to **`smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass`** for EVERY projective
     embedding `e : ProjectiveEmbedding toSpecC`.
   - Proves **`cinfClosedBidegree_mem_canonicalHodgePiece`** and Kähler-metric independence
     **`canonicalHodgePieceOfCInfHarmonics_eq_of_metrics`**.
   - Proves **`canonicalHodgePiece_cup_mem`** and
     **`smoothProjective_canonicalLefschetzStep_mem_hodgePiece`** /
     **`smoothProjective_canonicalLefschetzStep_mem_hodgeClasses`** for EVERY projective embedding.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum Simplicial TensorProduct
open MeasureTheory Set Filter Function HodgeConjecture.Cycles CategoryTheory Convexity Opposite
open AlgebraicGeometry TopologicalSpace

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: Pürüzsüz Tekil Alexander–Whitney Kupa Çarpımı ===

/-- **Alexander–Whitney Smooth Singular Cochain Cup Product**:
`(φ ⌣ ψ)(σ) = φ(σ|_{front p}) · ψ(σ|_{back q})`. -/
def smoothSingularCochainCup (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) :
    SmoothSingularCochain n M p →ₗ[ℂ]
      SmoothSingularCochain n M q →ₗ[ℂ] SmoothSingularCochain n M (p + q) where
  toFun φ :=
    { toFun := fun ψ σ ↦
        φ ((SmoothSingularSet n M).map (awFrontFace p q).op σ) *
        ψ ((SmoothSingularSet n M).map (awBackFace p q).op σ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        funext σ
        simp only [Pi.add_apply, mul_add]
      map_smul' := fun c ψ ↦ by
        funext σ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext; intro ψ; funext σ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul]
  map_smul' c φ := by
    apply LinearMap.ext; intro ψ; funext σ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- Functorial holomorphic pullback compatibility of `smoothSingularCochainCup`. -/
theorem smoothSingularCochainPullback_cup {n₁ n₂ p q : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂)
    (φ : SmoothSingularCochain n₂ M₂ p) (ψ : SmoothSingularCochain n₂ M₂ q) :
    smoothSingularCochainPullback f (p + q) (smoothSingularCochainCup n₂ M₂ p q φ ψ) =
      smoothSingularCochainCup n₁ M₁ p q
        (smoothSingularCochainPullback f p φ) (smoothSingularCochainPullback f q ψ) := by
  funext σ
  dsimp [smoothSingularCochainPullback, smoothSingularCochainCup]
  have hf1 :
      (smoothSingularSetMap f).app (op ⦋p⦌)
          ((SmoothSingularSet n₁ M₁).map (awFrontFace p q).op σ) =
        (SmoothSingularSet n₂ M₂).map (awFrontFace p q).op
          ((smoothSingularSetMap f).app (op ⦋p + q⦌) σ) :=
    ConcreteCategory.congr_hom
      ((smoothSingularSetMap f).naturality (awFrontFace p q).op).symm σ
  have hf2 :
      (smoothSingularSetMap f).app (op ⦋q⦌)
          ((SmoothSingularSet n₁ M₁).map (awBackFace p q).op σ) =
        (SmoothSingularSet n₂ M₂).map (awBackFace p q).op
          ((smoothSingularSetMap f).app (op ⦋p + q⦌) σ) :=
    ConcreteCategory.congr_hom
      ((smoothSingularSetMap f).naturality (awBackFace p q).op).symm σ
  rw [hf1, hf2]

/-- **Graded Leibniz Rule for Smooth Singular Cochains**:
`d(φ ⌣ ψ)(σ) = ((d φ) ⌣ ψ)(σ') + (-1)^p · (φ ⌣ (d ψ))(σ)`. -/
theorem smoothSingularCoboundary_cup (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) (φ : SmoothSingularCochain n M p) (ψ : SmoothSingularCochain n M q)
    (σ : (SmoothSingularSet n M) _⦋p + q + 1⦌) :
    smoothSingularCoboundary n M (p + q) (smoothSingularCochainCup n M p q φ ψ) σ =
      smoothSingularCochainCup n M (p + 1) q (smoothSingularCoboundary n M p φ) ψ
        ((SmoothSingularSet n M).map (castSuccAdd p q).op σ) +
      ((-1 : ℂ) ^ p) *
        smoothSingularCochainCup n M p (q + 1) φ (smoothSingularCoboundary n M q ψ) σ := by
  let S := SmoothSingularSet n M
  let σ' : S _⦋p + 1 + q⦌ := S.map (castSuccAdd p q).op σ
  have hL :
      smoothSingularCoboundary n M (p + q) (smoothSingularCochainCup n M p q φ ψ) σ =
        (∑ r : Fin (p + 1),
          ((-1 : ℂ) ^ r.val) *
            smoothSingularCochainCup n M p q φ ψ (S.δ ⟨r.val, by omega⟩ σ)) +
        (∑ s : Fin (q + 1),
          ((-1 : ℂ) ^ (p + 1 + s.val)) *
            smoothSingularCochainCup n M p q φ ψ (S.δ ⟨p + 1 + s.val, by omega⟩ σ)) := by
    change ∑ i : Fin (p + q + 2),
      ((-1 : ℂ) ^ i.val) * smoothSingularCochainCup n M p q φ ψ (S.δ i σ) = _
    let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin (p + q + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
  have h1 :
      smoothSingularCochainCup n M (p + 1) q (smoothSingularCoboundary n M p φ) ψ σ' =
        (∑ r : Fin (p + 1),
          ((-1 : ℂ) ^ r.val) *
            smoothSingularCochainCup n M p q φ ψ (S.δ ⟨r.val, by omega⟩ σ)) +
        ((-1 : ℂ) ^ (p + 1)) *
          (φ (S.map (awFrontFace p (q + 1)).op σ) *
            ψ (S.map (awBackFace (p + 1) q).op σ')) := by
    dsimp [smoothSingularCochainCup, smoothSingularCoboundary]
    rw [Finset.sum_mul, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hF :
          S.δ r.castSucc (S.map (awFrontFace (p + 1) q).op σ') =
            S.map (awFrontFace p q).op (S.δ ⟨r.val, by omega⟩ σ) := by
        change S.map (SimplexCategory.δ r.castSucc).op
            (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
          S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ)
        have hc1 :
            S.map (SimplexCategory.δ r.castSucc).op
              (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
            S.map (SimplexCategory.δ r.castSucc ≫
              awFrontFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hc2 :
            S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ) =
            S.map (awFrontFace p q ≫ SimplexCategory.δ ⟨r.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hc1, hc2, awFrontFace_comp_δ_le p q r]; rfl
      have hB :
          S.map (awBackFace (p + 1) q).op σ' =
            S.map (awBackFace p q).op (S.δ ⟨r.val, by omega⟩ σ) := by
        change S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ) =
          S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ)
        have hc1 :
            S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ) =
            S.map (awBackFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hc2 :
            S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ) =
            S.map (awBackFace p q ≫ SimplexCategory.δ ⟨r.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hc1, hc2, awBackFace_comp_δ_le p q r]; rfl
      rw [hF, hB]; simp only [Fin.val_castSucc]; ring
    · have hM :
          S.δ (Fin.last (p + 1)) (S.map (awFrontFace (p + 1) q).op σ') =
            S.map (awFrontFace p (q + 1)).op σ := by
        change S.map (SimplexCategory.δ (Fin.last (p + 1))).op
            (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
          S.map (awFrontFace p (q + 1)).op σ
        have hc :
            S.map (SimplexCategory.δ (Fin.last (p + 1))).op
              (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
            S.map (SimplexCategory.δ (Fin.last (p + 1)) ≫
              awFrontFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        dsimp only [castSuccAdd] at hc ⊢
        rw [hc, awMiddle_front p q]
      rw [hM, Fin.val_last]; ring
  have h2 :
      ((-1 : ℂ) ^ p) *
          smoothSingularCochainCup n M p (q + 1) φ (smoothSingularCoboundary n M q ψ) σ =
        ((-1 : ℂ) ^ p) *
          (φ (S.map (awFrontFace p (q + 1)).op σ) *
            ψ (S.map (awBackFace (p + 1) q).op σ')) +
        (∑ s : Fin (q + 1),
          ((-1 : ℂ) ^ (p + 1 + s.val)) *
            smoothSingularCochainCup n M p q φ ψ (S.δ ⟨p + 1 + s.val, by omega⟩ σ)) := by
    dsimp [smoothSingularCochainCup, smoothSingularCoboundary]
    rw [Finset.mul_sum, Finset.mul_sum, Fin.sum_univ_succ]
    congr 1
    · have hMB :
          S.δ (0 : Fin (q + 2)) (S.map (awBackFace p (q + 1)).op σ) =
            S.map (awBackFace (p + 1) q).op σ' := by
        change S.map (SimplexCategory.δ (0 : Fin (q + 2))).op
            (S.map (awBackFace p (q + 1)).op σ) =
          S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)
        have hc1 :
            S.map (SimplexCategory.δ (0 : Fin (q + 2))).op (S.map (awBackFace p (q + 1)).op σ) =
            S.map (SimplexCategory.δ (0 : Fin (q + 2)) ≫ awBackFace p (q + 1)).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hc2 :
            S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ) =
            S.map (awBackFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hc1, hc2, awMiddle_back p q]; rfl
      rw [hMB]; dsimp only [S]; simp only [Fin.val_zero, pow_zero, one_mul]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hF :
          S.map (awFrontFace p (q + 1)).op σ =
            S.map (awFrontFace p q).op (S.δ ⟨p + 1 + s.val, by omega⟩ σ) := by
        change S.map (awFrontFace p (q + 1)).op σ =
          S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ)
        have hc2 :
            S.map (awFrontFace p q).op
              (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ) =
            S.map (awFrontFace p q ≫ SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hc2, awFrontFace_comp_δ_gt p q s]
      have hB :
          S.δ s.succ (S.map (awBackFace p (q + 1)).op σ) =
            S.map (awBackFace p q).op (S.δ ⟨p + 1 + s.val, by omega⟩ σ) := by
        change S.map (SimplexCategory.δ s.succ).op (S.map (awBackFace p (q + 1)).op σ) =
          S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ)
        have hc1 :
            S.map (SimplexCategory.δ s.succ).op (S.map (awBackFace p (q + 1)).op σ) =
            S.map (SimplexCategory.δ s.succ ≫ awBackFace p (q + 1)).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hc2 :
            S.map (awBackFace p q).op
              (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ) =
            S.map (awBackFace p q ≫ SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hc1, hc2, awBackFace_comp_δ_gt p q s]
      rw [hF, hB, Fin.val_succ, pow_add, pow_add, pow_one]; ring
  rw [hL, h1, h2]
  have hcancel : ((-1 : ℂ) ^ (p + 1)) + ((-1 : ℂ) ^ p) = 0 := by rw [pow_succ]; ring
  linear_combination
    -(φ (S.map (awFrontFace p (q + 1)).op σ) * ψ (S.map (awBackFace (p + 1) q).op σ')) * hcancel

lemma smoothCocycle_cup_cocycle {n p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {φ : SmoothSingularCochain n M p} {ψ : SmoothSingularCochain n M q}
    (hφ : φ ∈ SmoothSingularCocycles n M p) (hψ : ψ ∈ SmoothSingularCocycles n M q) :
    smoothSingularCochainCup n M p q φ ψ ∈ SmoothSingularCocycles n M (p + q) := by
  rw [SmoothSingularCocycles, LinearMap.mem_ker] at hφ hψ ⊢
  funext σ
  rw [smoothSingularCoboundary_cup n M p q φ ψ σ, hφ, hψ]
  simp

lemma smoothCocycle_cup_coboundary {n p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {φ : SmoothSingularCochain n M p} (hφ : φ ∈ SmoothSingularCocycles n M p)
    (γ : SmoothSingularCochain n M q) :
    smoothSingularCoboundary n M (p + q) (((-1 : ℂ) ^ p) • smoothSingularCochainCup n M p q φ γ) =
      smoothSingularCochainCup n M p (q + 1) φ (smoothSingularCoboundary n M q γ) := by
  rw [SmoothSingularCocycles, LinearMap.mem_ker] at hφ
  funext σ
  rw [map_smul, Pi.smul_apply, smul_eq_mul, smoothSingularCoboundary_cup n M p q φ γ σ, hφ]
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_add]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma smoothCoboundary_left_vanishes {n p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (γ : SmoothSingularCochain n M p) {ψ : SmoothSingularCochain n M q}
    (hψ : ψ ∈ SmoothSingularCocycles n M q) :
    (⟨smoothSingularCochainCup n M (p + 1) q (smoothSingularCoboundary n M p γ) ψ,
      smoothCocycle_cup_cocycle (by
        rw [SmoothSingularCocycles, LinearMap.mem_ker]
        exact smoothSingularCoboundary_sq n M p γ) hψ⟩ :
        SmoothSingularCocycles n M (p + 1 + q)) ∈
      SmoothSingularCoboundaries n M (p + 1 + q) := by
  rw [SmoothSingularCocycles, LinearMap.mem_ker] at hψ
  let S := SmoothSingularSet n M
  let η : SmoothSingularCochain n M (p + q) := smoothSingularCochainCup n M p q γ ψ
  have hη : ∀ τ : S _⦋p + q + 1⦌,
      smoothSingularCoboundary n M (p + q) η τ =
        smoothSingularCochainCup n M (p + 1) q (smoothSingularCoboundary n M p γ) ψ
          (S.map (castSuccAdd p q).op τ) := fun τ ↦ by
    dsimp only [η, S]
    rw [smoothSingularCoboundary_cup n M p q γ ψ τ, hψ]
    simp
  cases q with
  | zero =>
    change smoothSingularCochainCup n M (p + 1) 0 (smoothSingularCoboundary n M p γ) ψ ∈
      LinearMap.range (smoothSingularCoboundary n M p)
    refine ⟨η, ?_⟩
    funext τ
    have h1 := hη τ
    have hid : S.map (castSuccAdd p 0).op τ = τ := by
      change S.map (𝟙 (op ⦋p + 1⦌)) τ = τ
      rw [CategoryTheory.Functor.map_id]; rfl
    rwa [hid] at h1
  | succ q' =>
    change smoothSingularCochainCup n M (p + 1) (q' + 1) (smoothSingularCoboundary n M p γ) ψ ∈
      LinearMap.range (smoothSingularCoboundary n M (p + 1 + q'))
    let eQ : ⦋p + (q' + 1)⦌ ⟶ ⦋p + 1 + q'⦌ := eqToHom (by congr 1; omega)
    let η' : SmoothSingularCochain n M (p + 1 + q') := fun τ ↦ η (S.map eQ.op τ)
    refine ⟨η', ?_⟩
    funext τ
    let eTop : ⦋p + 1 + q' + 1⦌ ⟶ ⦋p + (q' + 1) + 1⦌ := castSuccAdd p (q' + 1)
    let eTopInv : ⦋p + (q' + 1) + 1⦌ ⟶ ⦋p + 1 + q' + 1⦌ := eqToHom (by congr 1; omega)
    have hinv : eTop ≫ eTopInv = 𝟙 _ := by dsimp [eTop, eTopInv, castSuccAdd]; simp
    have h1 := hη (S.map eTopInv.op τ)
    have hRHS : S.map (castSuccAdd p (q' + 1)).op (S.map eTopInv.op τ) = τ := by
      have hc : S.map eTop.op (S.map eTopInv.op τ) = S.map (eTop ≫ eTopInv).op τ := by
        simp [CategoryTheory.Functor.map_comp]
      change S.map eTop.op (S.map eTopInv.op τ) = τ
      rw [hc, hinv, op_id, CategoryTheory.Functor.map_id]; rfl
    rw [hRHS] at h1
    rw [← h1]
    dsimp [smoothSingularCoboundary, η']
    rw [← Equiv.sum_comp (finCongr (show p + (q' + 1) + 2 = p + 1 + q' + 2 by omega))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 2
    have hδ' :
        eQ ≫ SimplexCategory.δ (Fin.cast (by omega) i) = SimplexCategory.δ i ≫ eTopInv := by
      ext ⟨k, hk⟩
      dsimp only [eQ, eTopInv]
      simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
      split_ifs <;> omega
    have hc1 : S.map eQ.op (S.δ (Fin.cast (by omega) i) τ) =
        S.map (eQ ≫ SimplexCategory.δ (Fin.cast (by omega) i)).op τ := by
      simp [SimplicialObject.δ, CategoryTheory.Functor.map_comp]
    have hc2 : S.δ i (S.map eTopInv.op τ) = S.map (SimplexCategory.δ i ≫ eTopInv).op τ := by
      simp [SimplicialObject.δ, CategoryTheory.Functor.map_comp]
    change S.map eQ.op (S.δ (Fin.cast (by omega) i) τ) = S.δ i (S.map eTopInv.op τ)
    rw [hc1, hc2, hδ']

/-- **Descended Alexander–Whitney Cup Product on `SmoothSingularCohomology`**:
`H^p_{sm}(M, ℂ) →ₗ[ℂ] H^q_{sm}(M, ℂ) →ₗ[ℂ] H^{p+q}_{sm}(M, ℂ)`. -/
def smoothSingularCupProduct (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) :
    SmoothSingularCohomology n M p →ₗ[ℂ]
      SmoothSingularCohomology n M q →ₗ[ℂ] SmoothSingularCohomology n M (p + q) :=
  let onCocycles : SmoothSingularCocycles n M p →ₗ[ℂ] SmoothSingularCocycles n M q →ₗ[ℂ]
      SmoothSingularCohomology n M (p + q) :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦
            Submodule.Quotient.mk ⟨smoothSingularCochainCup n M p q φ.val ψ.val,
              smoothCocycle_cup_cocycle φ.prop ψ.prop⟩
          map_add' := fun ψ₁ ψ₂ ↦ by
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
            exact map_add (smoothSingularCochainCup n M p q φ.val) ψ₁.val ψ₂.val
          map_smul' := fun c ψ ↦ by
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
            exact map_smul (smoothSingularCochainCup n M p q φ.val) c ψ.val }
      map_add' := fun φ₁ φ₂ ↦ by
        apply LinearMap.ext; intro ψ
        change (Submodule.Quotient.mk (p := SmoothSingularCoboundaries n M (p + q)) _) =
          Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_add (smoothSingularCochainCup n M p q) φ₁.val φ₂.val) ψ.val
      map_smul' := fun c φ ↦ by
        apply LinearMap.ext; intro ψ
        simp only [RingHom.id_apply]
        change (Submodule.Quotient.mk (p := SmoothSingularCoboundaries n M (p + q)) _) =
          c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_smul (smoothSingularCochainCup n M p q) c φ.val) ψ.val }
  let liftRight : SmoothSingularCocycles n M p →ₗ[ℂ]
      SmoothSingularCohomology n M q →ₗ[ℂ] SmoothSingularCohomology n M (p + q) :=
    { toFun := fun φ ↦
        Submodule.liftQ (SmoothSingularCoboundaries n M q) (onCocycles φ) (by
          intro ψ hψ; rw [LinearMap.mem_ker]
          cases q with
          | zero =>
            rw [SmoothSingularCoboundaries, Submodule.mem_bot] at hψ
            subst hψ; exact map_zero (onCocycles φ)
          | succ q' =>
            rcases hψ with ⟨γ, hγ⟩
            change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M (p + (q' + 1))) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨((-1 : ℂ) ^ p) • smoothSingularCochainCup n M p q' φ.val γ, ?_⟩
            change smoothSingularCoboundary n M (p + q')
                (((-1 : ℂ) ^ p) • smoothSingularCochainCup n M p q' φ.val γ) =
              smoothSingularCochainCup n M p (q' + 1) φ.val ψ.val
            rw [smoothCocycle_cup_coboundary φ.prop γ, hγ]; rfl)
      map_add' := fun φ₁ φ₂ ↦ by
        apply LinearMap.ext; intro y
        obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact LinearMap.congr_fun (map_add onCocycles φ₁ φ₂) ψ
      map_smul' := fun c φ ↦ by
        apply LinearMap.ext; intro y
        obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact LinearMap.congr_fun (map_smul onCocycles c φ) ψ }
  Submodule.liftQ (SmoothSingularCoboundaries n M p) liftRight (by
    intro φ hφ; rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro y
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change onCocycles φ ψ = 0
    cases p with
    | zero =>
      rw [SmoothSingularCoboundaries, Submodule.mem_bot] at hφ
      subst hφ; exact LinearMap.congr_fun (map_zero onCocycles) ψ
    | succ p' =>
      rcases hφ with ⟨γ, hγ⟩
      change smoothSingularCoboundary n M p' γ = φ.val at hγ
      change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M (p' + 1 + q)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hEq :
          (⟨smoothSingularCochainCup n M (p' + 1) q φ.val ψ.val,
            smoothCocycle_cup_cocycle φ.prop ψ.prop⟩ : SmoothSingularCocycles n M (p' + 1 + q)) =
          ⟨smoothSingularCochainCup n M (p' + 1) q (smoothSingularCoboundary n M p' γ) ψ.val,
            smoothCocycle_cup_cocycle (by
              rw [SmoothSingularCocycles, LinearMap.mem_ker]
              exact smoothSingularCoboundary_sq n M p' γ) ψ.prop⟩ := by
        apply Subtype.ext; dsimp only; rw [hγ]
      rw [hEq]
      exact smoothCoboundary_left_vanishes γ ψ.prop)

@[simp]
lemma smoothSingularCupProduct_mk (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) (φ : SmoothSingularCocycles n M p) (ψ : SmoothSingularCocycles n M q) :
    smoothSingularCupProduct n M p q (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨smoothSingularCochainCup n M p q φ.val ψ.val,
        smoothCocycle_cup_cocycle φ.prop ψ.prop⟩ :=
  rfl

/-- **Holomorphic Pullback Naturality of `smoothSingularCupProduct`**:
`f^*(x ⌣ y) = f^*(x) ⌣ f^*(y)` for every holomorphic map `f : M₁ → M₂`. -/
theorem smoothSingularCupProduct_pullback {n₁ n₂ p q : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂)
    (x : SmoothSingularCohomology n₂ M₂ p) (y : SmoothSingularCohomology n₂ M₂ q) :
    smoothSingularCohomologyPullback f (p + q) (smoothSingularCupProduct n₂ M₂ p q x y) =
      smoothSingularCupProduct n₁ M₁ p q
        (smoothSingularCohomologyPullback f p x) (smoothSingularCohomologyPullback f q y) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg (Submodule.Quotient.mk)
    (Subtype.ext (smoothSingularCochainPullback_cup f φ.val ψ.val))

lemma restrictCochainToSmooth_cup {n p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SingularCochain (TopCat.of M) p) (β : SingularCochain (TopCat.of M) q) :
    restrictCochainToSmooth n M (p + q) (singularCochainCup (TopCat.of M) p q α β) =
      smoothSingularCochainCup n M p q
        (restrictCochainToSmooth n M p α) (restrictCochainToSmooth n M q β) := by
  funext σ
  change (((α _ * β _ : ℚ) : ℂ)) = _
  rw [Rat.cast_mul]
  rfl

/-- **Complexified Alexander–Whitney Cup Product on `ℂ ⊗_ℚ H^*_{sing}(T, ℚ)`**:
the unique `ℂ`-bilinear extension of `rationalSingularCupProduct T p q`. -/
def complexSingularCupProduct (T : TopCat.{u}) (p q : ℕ) :
    Complexification (RationalSingularCohomology T p) →ₗ[ℂ]
      Complexification (RationalSingularCohomology T q) →ₗ[ℂ]
        Complexification (RationalSingularCohomology T (p + q)) :=
  let liftR : RationalSingularCohomology T p →ₗ[ℚ]
      Complexification (RationalSingularCohomology T q) →ₗ[ℂ]
        Complexification (RationalSingularCohomology T (p + q)) :=
    { toFun := fun α ↦
        TensorProduct.AlgebraTensorModule.lift
          { toFun := fun c₂ : ℂ ↦
              { toFun := fun β ↦ c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q α β
                map_add' := fun β₁ β₂ ↦ by rw [map_add, TensorProduct.tmul_add]
                map_smul' := fun r β ↦ by
                  rw [map_smul, RingHom.id_apply, TensorProduct.tmul_smul] }
            map_add' := fun c₂ c₂' ↦ LinearMap.ext fun β ↦ TensorProduct.add_tmul c₂ c₂' _
            map_smul' := fun a c₂ ↦ LinearMap.ext fun β ↦ rfl }
      map_add' := fun α₁ α₂ ↦ LinearMap.ext fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul c₂ β =>
          change c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q (α₁ + α₂) β =
            c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q α₁ β +
            c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q α₂ β
          rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
        | add y₁ y₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢
          rw [h₁, h₂]
      map_smul' := fun r α ↦ LinearMap.ext fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul c₂ β =>
          change c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q (r • α) β =
            r • (c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q α β)
          rw [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul]
        | add y₁ y₂ h₁ h₂ =>
          simp only [map_add, LinearMap.smul_apply, RingHom.id_apply] at h₁ h₂ ⊢
          rw [h₁, h₂] }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c₁ : ℂ ↦
        { toFun := fun α ↦ c₁ • liftR α
          map_add' := fun α₁ α₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun r α ↦ by
            rw [map_smul, RingHom.id_apply]
            apply LinearMap.ext; intro y
            simp only [LinearMap.smul_apply]
            rw [smul_comm] }
      map_add' := fun c₁ c₁' ↦ LinearMap.ext fun α ↦ add_smul c₁ c₁' (liftR α)
      map_smul' := fun a c₁ ↦ LinearMap.ext fun α ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_smul] }

@[simp]
lemma complexSingularCupProduct_tmul (T : TopCat.{u}) (p q : ℕ)
    (c₁ c₂ : ℂ) (α : RationalSingularCohomology T p) (β : RationalSingularCohomology T q) :
    complexSingularCupProduct T p q (c₁ ⊗ₜ[ℚ] α) (c₂ ⊗ₜ[ℚ] β) =
      (c₁ * c₂) ⊗ₜ[ℚ] rationalSingularCupProduct T p q α β := by
  dsimp only [complexSingularCupProduct]
  rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
  change (c₁ • TensorProduct.AlgebraTensorModule.lift _) (c₂ ⊗ₜ[ℚ] β) = _
  rw [LinearMap.smul_apply, TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
  change c₁ • (c₂ ⊗ₜ[ℚ] rationalSingularCupProduct T p q α β) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

lemma complexSingularCupProduct_complexificationMap (T : TopCat.{u}) (p q : ℕ)
    (α : RationalSingularCohomology T p) (β : RationalSingularCohomology T q) :
    complexSingularCupProduct T p q (complexificationMap _ α) (complexificationMap _ β) =
      complexificationMap _ (rationalSingularCupProduct T p q α β) := by
  change complexSingularCupProduct T p q ((1 : ℂ) ⊗ₜ[ℚ] α) ((1 : ℂ) ⊗ₜ[ℚ] β) =
    (1 : ℂ) ⊗ₜ[ℚ] rationalSingularCupProduct T p q α β
  rw [complexSingularCupProduct_tmul, mul_one]

/-- **Exact Cup-Product Compatibility of `singularToSmoothSingular`** (on rational classes):
`singularToSmoothSingular (1 ⊗ (α ⌣ β))` equals
`singularToSmoothSingular (1 ⊗ α) ⌣ singularToSmoothSingular (1 ⊗ β)`. -/
theorem singularToSmoothSingular_cup {n p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : RationalSingularCohomology (TopCat.of M) p)
    (β : RationalSingularCohomology (TopCat.of M) q) :
    singularToSmoothSingular n M (p + q)
        (complexificationMap _ (rationalSingularCupProduct (TopCat.of M) p q α β)) =
      smoothSingularCupProduct n M p q
        (singularToSmoothSingular n M p (complexificationMap _ α))
        (singularToSmoothSingular n M q (complexificationMap _ β)) := by
  obtain ⟨g₁, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M) p).surjective α
  obtain ⟨g₂, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M) q).surjective β
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) p) g₁
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) q) g₂
  have hcup :
      rationalSingularCupProduct (TopCat.of M) p q
          (singularCohomologyEquivRational (TopCat.of M) p (Submodule.Quotient.mk φ))
          (singularCohomologyEquivRational (TopCat.of M) q (Submodule.Quotient.mk ψ)) =
        singularCohomologyEquivRational (TopCat.of M) (p + q)
          (Submodule.Quotient.mk ⟨singularCochainCup (TopCat.of M) p q φ.val ψ.val,
            cocycle_cup_cocycle φ.prop ψ.prop⟩) := by
    dsimp only [rationalSingularCupProduct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [(singularCohomologyEquivRational (TopCat.of M) p).symm_apply_apply,
      (singularCohomologyEquivRational (TopCat.of M) q).symm_apply_apply,
      singularCohomologyGroupCup_mk]
  rw [hcup]
  change singularToSmoothSingular n M (p + q) ((1 : ℂ) ⊗ₜ[ℚ] _) =
    smoothSingularCupProduct n M p q
      (singularToSmoothSingular n M p ((1 : ℂ) ⊗ₜ[ℚ] _))
      (singularToSmoothSingular n M q ((1 : ℂ) ⊗ₜ[ℚ] _))
  rw [singularToSmoothSingular_mk, singularToSmoothSingular_mk, singularToSmoothSingular_mk,
    one_smul, one_smul, one_smul, smoothSingularCupProduct_mk]
  congr 1; apply Subtype.ext
  exact restrictCochainToSmooth_cup φ.val ψ.val

/-- **Cup-Product Compatibility of `singularToSmoothSingular`** (full `ℂ`-bilinear version). -/
theorem singularToSmoothSingular_complexCup {n p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (x : Complexification (RationalSingularCohomology (TopCat.of M) p))
    (y : Complexification (RationalSingularCohomology (TopCat.of M) q)) :
    singularToSmoothSingular n M (p + q) (complexSingularCupProduct (TopCat.of M) p q x y) =
      smoothSingularCupProduct n M p q
        (singularToSmoothSingular n M p x) (singularToSmoothSingular n M q y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul c₁ α =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]
    | tmul c₂ β =>
      rw [complexSingularCupProduct_tmul]
      have h1 : (c₁ * c₂) ⊗ₜ[ℚ] rationalSingularCupProduct (TopCat.of M) p q α β =
          (c₁ * c₂) • complexificationMap _ (rationalSingularCupProduct (TopCat.of M) p q α β) :=
        by change _ = (c₁ * c₂ * 1) ⊗ₜ[ℚ] _; rw [mul_one]
      have h2 : c₁ ⊗ₜ[ℚ] α = c₁ • complexificationMap _ α := by
        change _ = (c₁ * 1) ⊗ₜ[ℚ] _; rw [mul_one]
      have h3 : c₂ ⊗ₜ[ℚ] β = c₂ • complexificationMap _ β := by
        change _ = (c₂ * 1) ⊗ₜ[ℚ] _; rw [mul_one]
      rw [h1, h2, h3, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
        singularToSmoothSingular_cup, mul_smul]

-- === BÖLÜM 2: Yalın Çift Cartan Homotopisi ile de Rham–Tekil Halka İzomorfizması ===

section BarePairAcyclicModels

/-- Euclidean `k`-forms on `Fin m → ℝ` valued in `ℂ`. -/
private abbrev EucForm (m k : ℕ) :=
  (Fin m → ℝ) → ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ)

/-- Reindexing continuous alternating maps along a degree equality `a = b` on any real normed space
`E`. -/
private def eucAltDomCast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℕ}
    (h : a = b) : (E [⋀^Fin a]→L[ℝ] ℂ) ≃L[ℝ] (E [⋀^Fin b]→L[ℝ] ℂ) :=
  let hfwd : ∀ (θ : E [⋀^Fin a]→L[ℝ] ℂ) (v : Fin b → E),
      ‖(θ.toAlternatingMap.domDomCongr (finCongr h)) v‖ ≤ ‖θ‖ * ∏ j : Fin b, ‖v j‖ :=
    fun θ v ↦ by
      have hp : ∏ i : Fin a, ‖(v ∘ finCongr h) i‖ = ∏ j : Fin b, ‖v j‖ :=
        Fintype.prod_equiv (finCongr h) _ _ fun _ ↦ rfl
      exact (θ.le_opNorm (v ∘ finCongr h)).trans_eq (by rw [hp])
  let hbwd : ∀ (θ : E [⋀^Fin b]→L[ℝ] ℂ) (v : Fin a → E),
      ‖(θ.toAlternatingMap.domDomCongr (finCongr h).symm) v‖ ≤ ‖θ‖ * ∏ j : Fin a, ‖v j‖ :=
    fun θ v ↦ by
      have hp : ∏ i : Fin b, ‖(v ∘ (finCongr h).symm) i‖ = ∏ j : Fin a, ‖v j‖ :=
        Fintype.prod_equiv (finCongr h).symm _ _ fun _ ↦ rfl
      exact (θ.le_opNorm (v ∘ (finCongr h).symm)).trans_eq (by rw [hp])
  let fwd : (E [⋀^Fin a]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin b]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun θ ↦ (θ.toAlternatingMap.domDomCongr (finCongr h)).mkContinuous ‖θ‖ (hfwd θ)
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
      1 fun θ ↦ by
        rw [one_mul]
        exact AlternatingMap.mkContinuous_norm_le _ (norm_nonneg θ) (hfwd θ)
  let bwd : (E [⋀^Fin b]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin a]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun θ ↦
          (θ.toAlternatingMap.domDomCongr (finCongr h).symm).mkContinuous ‖θ‖ (hbwd θ)
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
      1 fun θ ↦ by
        rw [one_mul]
        exact AlternatingMap.mkContinuous_norm_le _ (norm_nonneg θ) (hbwd θ)
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    left_inv := fun θ ↦ by ext v; change θ ((v ∘ (finCongr h).symm) ∘ finCongr h) = θ v; congr 1
    right_inv := fun θ ↦ by ext v; change θ ((v ∘ finCongr h) ∘ (finCongr h).symm) = θ v; congr 1
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
private lemma eucAltDomCast_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℕ}
    (h : a = b) (θ : E [⋀^Fin a]→L[ℝ] ℂ) (v : Fin b → E) :
    eucAltDomCast h θ v = θ (v ∘ finCongr h) :=
  rfl

private lemma eucAltDomCast_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (h : a = b) (c : ℂ) (θ : E [⋀^Fin a]→L[ℝ] ℂ) :
    eucAltDomCast h (c • θ) = c • eucAltDomCast h θ := by
  ext v; rfl

private lemma eucAltDomCast_compCLM {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {a b : ℕ} (h : a = b)
    (θ : E₂ [⋀^Fin a]→L[ℝ] ℂ) (L : E₁ →L[ℝ] E₂) :
    (eucAltDomCast h θ).compContinuousLinearMap L =
      eucAltDomCast h (θ.compContinuousLinearMap L) := by
  ext v; rfl

/-- Pointwise algebraic wedge product on any real normed space `E`. -/
private def eucWedgeAlg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) : E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ :=
  ((LinearMap.mul' ℝ ℂ).compAlternatingMap
    (a.toAlternatingMap.domCoprod b.toAlternatingMap)).domDomCongr finSumFinEquiv

private lemma eucWedgeAlg_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) (v : Fin (p + q) → E) :
    ‖eucWedgeAlg a b v‖ ≤
      (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖a‖ * ‖b‖ *
        ∏ k : Fin (p + q), ‖v k‖ := by
  change ‖LinearMap.mul' ℝ ℂ
      ((a.toAlternatingMap.domCoprod b.toAlternatingMap) (v ∘ finSumFinEquiv))‖ ≤ _
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply, _root_.map_sum]
  calc
    ‖∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q),
        LinearMap.mul' ℝ ℂ (AlternatingMap.domCoprod.summand a.toAlternatingMap
          b.toAlternatingMap σ (v ∘ finSumFinEquiv))‖
      ≤ ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q),
          ‖LinearMap.mul' ℝ ℂ (AlternatingMap.domCoprod.summand a.toAlternatingMap
            b.toAlternatingMap σ (v ∘ finSumFinEquiv))‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q),
          ‖a‖ * ‖b‖ * ∏ k : Fin (p + q), ‖v k‖ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        induction σ using Quotient.inductionOn' with
        | _ τ =>
          rw [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
            MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
            AlternatingMap.coe_multilinearMap, AlternatingMap.coe_multilinearMap,
            Units.smul_def, map_zsmul, LinearMap.mul'_apply]
          have hsign :
              ‖(Equiv.Perm.sign τ : ℤ) •
                  (a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i)))) *
                    b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j)))))‖ =
                ‖a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i))))‖ *
                  ‖b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j))))‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          change ‖(Equiv.Perm.sign τ : ℤ) •
              (a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i)))) *
                b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j)))))‖ ≤ _
          rw [hsign]
          have ha := a.le_opNorm (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i))))
          have hb := b.le_opNorm (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j))))
          have hprod :
              (∏ i : Fin p, ‖v (finSumFinEquiv (τ (Sum.inl i)))‖) *
                (∏ j : Fin q, ‖v (finSumFinEquiv (τ (Sum.inr j)))‖) =
                ∏ k : Fin (p + q), ‖v k‖ := by
            rw [← Fintype.prod_sum_type (fun x : Fin p ⊕ Fin q ↦ ‖v (finSumFinEquiv (τ x))‖)]
            exact Fintype.prod_equiv (τ.trans finSumFinEquiv) _ _ fun _ ↦ rfl
          calc
            ‖a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i))))‖ *
                ‖b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j))))‖
              ≤ (‖a‖ * ∏ i : Fin p, ‖v (finSumFinEquiv (τ (Sum.inl i)))‖) *
                  (‖b‖ * ∏ j : Fin q, ‖v (finSumFinEquiv (τ (Sum.inr j)))‖) :=
                mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (norm_nonneg _)
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            _ = ‖a‖ * ‖b‖ * ((∏ i : Fin p, ‖v (finSumFinEquiv (τ (Sum.inl i)))‖) *
                  (∏ j : Fin q, ‖v (finSumFinEquiv (τ (Sum.inr j)))‖)) := by ring
            _ = ‖a‖ * ‖b‖ * ∏ k : Fin (p + q), ‖v k‖ := by rw [hprod]
    _ = (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖a‖ * ‖b‖ *
          ∏ k : Fin (p + q), ‖v k‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Continuous alternating wedge product on any real normed space `E`. -/
private def eucWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) : E [⋀^Fin (p + q)]→L[ℝ] ℂ :=
  (eucWedgeAlg a b).mkContinuous
    ((Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖a‖ * ‖b‖)
    (eucWedgeAlg_norm_le a b)

private lemma eucWedge_eq_altWedge {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    eucWedge a b = altWedge a b := by
  ext v; rfl

private lemma eucWedge_eq_perm_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) (v : Fin (p + q) → E) :
    ((p.factorial * q.factorial : ℕ) : ℂ) * eucWedge a b v =
      ∑ τ : Equiv.Perm (Fin (p + q)),
        (Equiv.Perm.sign τ : ℤ) •
          (a (fun i : Fin p ↦ v (τ (Fin.castAdd q i))) *
           b (fun j : Fin q ↦ v (τ (Fin.natAdd p j)))) := by
  have halt := MultilinearMap.domCoprod_alternatization_eq a.toAlternatingMap b.toAlternatingMap
  have h1 := congrArg (fun f ↦ LinearMap.mul' ℝ ℂ (f (v ∘ finSumFinEquiv))) halt
  simp only [_root_.smul_apply, Fintype.card_fin, map_nsmul,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, _root_.map_sum, map_zsmul_unit, LinearMap.mul'_apply] at h1
  have hlhs : ((p.factorial * q.factorial : ℕ) : ℂ) * eucWedge a b v =
      (p.factorial * q.factorial) •
        LinearMap.mul' ℝ ℂ
          ((a.toAlternatingMap.domCoprod b.toAlternatingMap) (v ∘ finSumFinEquiv)) := by
    rw [nsmul_eq_mul]; rfl
  rw [hlhs, ← h1]
  let ePerm : Equiv.Perm (Fin p ⊕ Fin q) ≃ Equiv.Perm (Fin (p + q)) :=
    Equiv.permCongr finSumFinEquiv
  refine (Fintype.sum_equiv ePerm _ _ fun σ ↦ ?_)
  have hsign : Equiv.Perm.sign (ePerm σ) = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr _ σ
  rw [hsign]
  congr 1
  have hL : (fun i : Fin p ↦ (v ∘ finSumFinEquiv) (σ (Sum.inl i))) =
      fun i : Fin p ↦ v (ePerm σ (Fin.castAdd q i)) := by
    funext i; simp [ePerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  have hR : (fun j : Fin q ↦ (v ∘ finSumFinEquiv) (σ (Sum.inr j))) =
      fun j : Fin q ↦ v (ePerm σ (Fin.natAdd p j)) := by
    funext j; simp [ePerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  exact congrArg₂ (· * ·) (congrArg a hL) (congrArg b hR)

private lemma fact_mul_fact_ne_zero_local (p q : ℕ) :
    ((p.factorial * q.factorial : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))

private lemma eucWedge_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a₁ a₂ : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    eucWedge (a₁ + a₂) b = eucWedge a₁ b + eucWedge a₂ b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero_local p q)
  rw [ContinuousAlternatingMap.add_apply, mul_add, eucWedge_eq_perm_sum, eucWedge_eq_perm_sum,
    eucWedge_eq_perm_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [ContinuousAlternatingMap.add_apply, add_mul, smul_add]

private lemma eucWedge_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (b₁ b₂ : E [⋀^Fin q]→L[ℝ] ℂ) :
    eucWedge a (b₁ + b₂) = eucWedge a b₁ + eucWedge a b₂ := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero_local p q)
  rw [ContinuousAlternatingMap.add_apply, mul_add, eucWedge_eq_perm_sum, eucWedge_eq_perm_sum,
    eucWedge_eq_perm_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [ContinuousAlternatingMap.add_apply, mul_add, smul_add]

private lemma eucWedge_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (c : ℂ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    eucWedge (c • a) b = c • eucWedge a b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero_local p q)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_left_comm, eucWedge_eq_perm_sum,
    eucWedge_eq_perm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  ring

private lemma eucWedge_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (c : ℂ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    eucWedge a (c • b) = c • eucWedge a b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero_local p q)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_left_comm, eucWedge_eq_perm_sum,
    eucWedge_eq_perm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  ring

private lemma eucWedge_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (b : E [⋀^Fin q]→L[ℝ] ℂ) : eucWedge (0 : E [⋀^Fin p]→L[ℝ] ℂ) b = 0 := by
  have h := eucWedge_smul_left (0 : ℂ) (0 : E [⋀^Fin p]→L[ℝ] ℂ) b
  simpa using h

private lemma eucWedge_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℂ) : eucWedge a (0 : E [⋀^Fin q]→L[ℝ] ℂ) = 0 := by
  have h := eucWedge_smul_right (0 : ℂ) a (0 : E [⋀^Fin q]→L[ℝ] ℂ)
  simpa using h

private lemma eucWedge_compCLM {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {p q : ℕ}
    (a : E₂ [⋀^Fin p]→L[ℝ] ℂ) (b : E₂ [⋀^Fin q]→L[ℝ] ℂ) (L : E₁ →L[ℝ] E₂) :
    (eucWedge a b).compContinuousLinearMap L =
      eucWedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero_local p q)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [eucWedge_eq_perm_sum, eucWedge_eq_perm_sum]
  rfl

private def eucWedgeCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : ℕ) :
    (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ eucWedge a b
          map_add' := fun b₁ b₂ ↦ eucWedge_add_right a b₁ b₂
          map_smul' := fun r b ↦ by
            change eucWedge a ((r : ℂ) • b) = (r : ℂ) • eucWedge a b
            exact eucWedge_smul_right (r : ℂ) a b }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ eucWedge_add_left a₁ a₂ b
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        change eucWedge ((r : ℂ) • a) b = (r : ℂ) • eucWedge a b
        exact eucWedge_smul_left (r : ℂ) a b }
    (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ)
    fun a b ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact AlternatingMap.mkContinuous_norm_le _
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg a)) (norm_nonneg b)) _

private lemma contDiffOn_eucWedge {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ} {s : Set E}
    {α : E → F [⋀^Fin p]→L[ℝ] ℂ} {β : E → F [⋀^Fin q]→L[ℝ] ℂ}
    (hα : ContDiffOn ℝ ∞ α s) (hβ : ContDiffOn ℝ ∞ β s) :
    ContDiffOn ℝ ∞ (fun x ↦ eucWedge (α x) (β x)) s :=
  ((eucWedgeCLM F p q).contDiff.comp_contDiffOn hα).clm_apply hβ

/-- Real-part projection `(Fin m → ℂ) →L[ℝ] (Fin m → ℝ)`. -/
private def reVecCLM (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)

/-- Real-to-complex embedding `(Fin m → ℝ) →L[ℝ] (Fin m → ℂ)`. -/
private def ofRealVecCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)

private lemma reVecCLM_comp_ofRealVecCLM (m : ℕ) :
    (reVecCLM m).comp (ofRealVecCLM m) = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  ext x j; simp [reVecCLM, ofRealVecCLM]

/-- **Graded Leibniz Rule on `Fin m → ℝ`** (`d(α ∧ β) = dα ∧ β + (-1)^p α ∧ dβ`), obtained in
15 lines by pulling back `extDeriv_altWedge` from `Fin m → ℂ` along `ofRealVecCLM`! -/
private theorem extDeriv_eucWedge {m p q : ℕ} {α : EucForm m p} {β : EucForm m q}
    {x : Fin m → ℝ} (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y ↦ eucWedge (α y) (β y)) x =
      eucAltDomCast (Nat.succ_add p q) (eucWedge (extDeriv α x) (β x)) +
        ((-1 : ℂ) ^ p) • eucWedge (α x) (extDeriv β x) := by
  let π := reVecCLM m
  let ι := ofRealVecCLM m
  have hπι : ∀ y, π (ι y) = y := fun y ↦ congrArg (fun L ↦ L y) (reVecCLM_comp_ofRealVecCLM m)
  let αC : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin p]→L[ℝ] ℂ :=
    fun z ↦ (α (π z)).compContinuousLinearMap π
  let βC : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin q]→L[ℝ] ℂ :=
    fun z ↦ (β (π z)).compContinuousLinearMap π
  have hαC : DifferentiableAt ℝ αC (ι x) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM π).differentiableAt.comp _
      (by simpa [hπι x] using hα.comp (ι x) π.differentiableAt)
  have hβC : DifferentiableAt ℝ βC (ι x) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM π).differentiableAt.comp _
      (by simpa [hπι x] using hβ.comp (ι x) π.differentiableAt)
  have hW : (fun z ↦ altWedge (αC z) (βC z)) =
      fun z ↦ (eucWedge (α (π z)) (β (π z))).compContinuousLinearMap (fderiv ℝ π z) := by
    funext z
    rw [π.fderiv, ← eucWedge_eq_altWedge, eucWedge_compCLM]
  have hW_diff : DifferentiableAt ℝ (fun y ↦ eucWedge (α y) (β y)) x :=
    ((eucWedgeCLM (Fin m → ℝ) p q).differentiableAt.comp x hα).clm_apply hβ
  have hW_diff' : DifferentiableAt ℝ (fun y ↦ eucWedge (α y) (β y)) (π (ι x)) := by
    rwa [hπι x]
  have hα' : DifferentiableAt ℝ α (π (ι x)) := by rwa [hπι x]
  have hβ' : DifferentiableAt ℝ β (π (ι x)) := by rwa [hπι x]
  have hpbW : extDeriv (fun z ↦ altWedge (αC z) (βC z)) (ι x) =
      (extDeriv (fun y ↦ eucWedge (α y) (β y)) x).compContinuousLinearMap π := by
    rw [hW]
    have h := extDeriv_pullback (f := π) hW_diff' (π.contDiff.contDiffAt (n := 2)) (by simp)
    simpa [hπι x, π.fderiv] using h
  have hpbα : extDeriv αC (ι x) = (extDeriv α x).compContinuousLinearMap π := by
    have h := extDeriv_pullback (f := π) hα' (π.contDiff.contDiffAt (n := 2)) (by simp)
    simpa [αC, hπι x, π.fderiv] using h
  have hpbβ : extDeriv βC (ι x) = (extDeriv β x).compContinuousLinearMap π := by
    have h := extDeriv_pullback (f := π) hβ' (π.contDiff.contDiffAt (n := 2)) (by simp)
    simpa [βC, hπι x, π.fderiv] using h
  have hmain := extDeriv_altWedge hαC hβC
  rw [hpbW, hpbα, hpbβ] at hmain
  ext v
  have hv := congrArg (fun ξ ↦ ξ (ι ∘ v)) hmain
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    altDomCast_apply, ← eucWedge_eq_altWedge, eucAltDomCast_apply] at hv ⊢
  have hcomp : π ∘ (ι ∘ v) = v := funext fun j ↦ hπι (v j)
  rw [hcomp] at hv
  rw [hv]
  have h1 : eucWedge ((extDeriv α x).compContinuousLinearMap π)
        ((β (π (ι x))).compContinuousLinearMap π) ((ι ∘ v) ∘ finCongr (Nat.succ_add p q)) =
      eucWedge (extDeriv α x) (β x) (v ∘ finCongr (Nat.succ_add p q)) := by
    rw [hπι x, ← eucWedge_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  have h2 : eucWedge ((α (π (ι x))).compContinuousLinearMap π)
        ((extDeriv β x).compContinuousLinearMap π) (ι ∘ v) =
      eucWedge (α x) (extDeriv β x) v := by
    rw [hπι x, ← eucWedge_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp]
  rw [h1, h2]

-- Affine simplicial pullback and convexity helpers:

/-- Pullback of a Euclidean form along a simplicial affine map `simplexAffineMap f`. -/
private def pullbackAff {j m d : ℕ} (f : ⦋j⦌ ⟶ ⦋m⦌) (α : EucForm m d) : EucForm j d :=
  fun x ↦ (α (simplexAffineMap f x)).compContinuousLinearMap (fderiv ℝ (simplexAffineMap f) x)

private lemma simplexAffineMap_comp {i j k : ℕ} (f : ⦋i⦌ ⟶ ⦋j⦌) (g : ⦋j⦌ ⟶ ⦋k⦌)
    (x : Fin i → ℝ) :
    simplexAffineMap (f ≫ g) x = simplexAffineMap g (simplexAffineMap f x) := by
  funext m
  have h1 := simplexEmbed_simplexAffineMap_coord (f ≫ g) x m.succ
  have h2 := simplexEmbed_simplexAffineMap_coord g (simplexAffineMap f x) m.succ
  simp only [simplexEmbed_succ] at h1 h2
  rw [h1, h2]
  simp_rw [simplexEmbed_simplexAffineMap_coord f x]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hr ↦ ⟨f.toOrderHom r, hr, rfl⟩, fun ⟨s, hs, hfr⟩ ↦ by rw [← hfr] at hs; exact hs⟩
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact hne (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2)

private lemma simplexAffineMap_id {k : ℕ} (x : Fin k → ℝ) :
    simplexAffineMap (𝟙 ⦋k⦌) x = x := by
  funext m
  dsimp [simplexAffineMap]
  rw [Finset.sum_eq_single m.succ]
  · rfl
  · intro r hr hne
    exfalso; exact hne (Finset.mem_filter.mp hr).2
  · intro hnot
    exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private lemma pullbackAff_comp {i j m d : ℕ} (f : ⦋i⦌ ⟶ ⦋j⦌) (g : ⦋j⦌ ⟶ ⦋m⦌)
    (α : EucForm m d) :
    pullbackAff f (pullbackAff g α) = pullbackAff (f ≫ g) α := by
  funext x
  dsimp only [pullbackAff]
  have hcomp : simplexAffineMap (f ≫ g) = simplexAffineMap g ∘ simplexAffineMap f :=
    funext (simplexAffineMap_comp f g)
  have hfd : fderiv ℝ (simplexAffineMap (f ≫ g)) x =
      (fderiv ℝ (simplexAffineMap g) (simplexAffineMap f x)).comp
        (fderiv ℝ (simplexAffineMap f) x) := by
    rw [hcomp]
    exact fderiv_comp x ((contDiff_simplexAffineMap g).differentiable (by simp) _)
      ((contDiff_simplexAffineMap f).differentiable (by simp) _)
  rw [hfd, hcomp, Function.comp_apply]
  ext v; rfl

private lemma pullbackAff_id {m d : ℕ} (α : EucForm m d) :
    pullbackAff (𝟙 ⦋m⦌) α = α := by
  funext x
  have hid : simplexAffineMap (𝟙 ⦋m⦌) = id := funext simplexAffineMap_id
  dsimp only [pullbackAff]
  rw [hid, fderiv_id]; ext v; rfl

private lemma contDiffOn_pullbackAff {j m d : ℕ} (f : ⦋j⦌ ⟶ ⦋m⦌) {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) {α : EucForm m d} (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (pullbackAff f α) (simplexAffineMap f ⁻¹' U) := by
  have hopen : IsOpen (simplexAffineMap f ⁻¹' U) :=
    hU.preimage (contDiff_simplexAffineMap f).continuous
  exact contDiffOn_compCLM_fderiv hopen (contDiff_simplexAffineMap f).contDiffOn
    (hα.comp (contDiff_simplexAffineMap f).contDiffOn (Set.mapsTo_preimage _ U))

private lemma extDeriv_pullbackAff {j m d : ℕ} (f : ⦋j⦌ ⟶ ⦋m⦌) {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) {α : EucForm m d} (hα : ContDiffOn ℝ ∞ α U)
    {x : Fin j → ℝ} (hx : simplexAffineMap f x ∈ U) :
    extDeriv (pullbackAff f α) x = pullbackAff f (extDeriv α) x :=
  extDeriv_pullback
    ((hα.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((contDiff_simplexAffineMap f).contDiffAt) (by simp)

private lemma simplexAffineMap_affine {j m : ℕ} (f : ⦋j⦌ ⟶ ⦋m⦌)
    {a b : ℝ} (hab : a + b = 1) (x y : Fin j → ℝ) :
    simplexAffineMap f (a • x + b • y) =
      a • simplexAffineMap f x + b • simplexAffineMap f y := by
  have hemb : ∀ r : Fin (j + 1),
      simplexEmbed j (a • x + b • y) r = a * simplexEmbed j x r + b * simplexEmbed j y r := by
    intro r
    refine Fin.cases ?_ (fun i ↦ rfl) r
    simp only [simplexEmbed_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -hab
  funext q
  simp only [simplexAffineMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hemb,
    Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma convex_preimage_simplexAffineMap {j m : ℕ} (f : ⦋j⦌ ⟶ ⦋m⦌)
    {V : Set (Fin m → ℝ)} (hV : Convex ℝ V) :
    Convex ℝ (simplexAffineMap f ⁻¹' V) := by
  intro x hx y hy a b ha hb hab
  change simplexAffineMap f (a • x + b • y) ∈ V
  rw [simplexAffineMap_affine f hab x y]
  exact hV hx hy ha hb hab

private lemma convex_stdEuclideanSimplex (m : ℕ) : Convex ℝ (stdEuclideanSimplex m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2, hy.2]

private lemma zero_mem_stdEuclideanSimplex (m : ℕ) : (0 : Fin m → ℝ) ∈ stdEuclideanSimplex m :=
  ⟨fun _ ↦ le_rfl, by simp⟩

private lemma smul_mem_stdEuclideanSimplex {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ stdEuclideanSimplex m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x ∈ stdEuclideanSimplex m := by
  have h := convex_stdEuclideanSimplex m (zero_mem_stdEuclideanSimplex m) hx
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_zero, zero_add] using h

private lemma smul_mem_of_convex_zero {m : ℕ} {U : Set (Fin m → ℝ)}
    (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U) {x : Fin m → ℝ} (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • x ∈ U := by
  have h := hconv h0 hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_zero, zero_add] using h

/-- Every open neighborhood `U` of the compact convex simplex `stdEuclideanSimplex m` contains a
convex open neighborhood `V` (`Δ^m ⊆ V ⊆ U`). -/
private lemma exists_convex_open_nhd_stdEuclideanSimplex {m : ℕ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex m ⊆ U) :
    ∃ V : Set (Fin m → ℝ), IsOpen V ∧ Convex ℝ V ∧ stdEuclideanSimplex m ⊆ V ∧ V ⊆ U := by
  have hrad : ∀ y ∈ stdEuclideanSimplex m, ∃ r > 0, Metric.ball y (2 * r) ⊆ U := fun y hy ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU y (hsub hy)
    refine ⟨ρ / 2, by positivity, ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
  choose r hr_pos hr_sub using hrad
  have hcov : stdEuclideanSimplex m ⊆
      ⋃ y : stdEuclideanSimplex m, Metric.ball y.val (r y.val y.prop) :=
    fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos y hy)⟩
  obtain ⟨F, hF⟩ := (isCompact_stdEuclideanSimplex m).elim_finite_subcover
    (fun y : stdEuclideanSimplex m ↦ Metric.ball y.val (r y.val y.prop))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hF (zero_mem_stdEuclideanSimplex m)
    simp [hemp] at h0
  set ε : ℝ := F.inf' hFne fun y ↦ r y.val y.prop
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro y _; exact hr_pos y.val y.prop
  refine ⟨⋃ y ∈ stdEuclideanSimplex m, Metric.ball y ε,
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_iUnion] at hx₁ hx₂ ⊢
    obtain ⟨y₁, hy₁, hd₁⟩ := hx₁
    obtain ⟨y₂, hy₂, hd₂⟩ := hx₂
    refine ⟨a • y₁ + b • y₂, convex_stdEuclideanSimplex m hy₁ hy₂ ha hb hab, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hd₁ hd₂ ⊢
    have hdiff : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
      simp only [smul_sub]; abel
    rw [hdiff]
    calc ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖
        ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
      _ = a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * ε + b * ε := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; linarith
            · exact add_lt_add (mul_lt_mul_of_pos_left hd₁ ha') (mul_lt_mul_of_pos_left hd₂ hb')
      _ = ε := by nlinarith
  · intro y hy
    exact Set.mem_biUnion hy (Metric.mem_ball_self hε_pos)
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hyF := hF hy
    simp only [Set.mem_iUnion] at hyF
    obtain ⟨z, hzF, hyz⟩ := hyF
    apply hr_sub z.val z.prop
    rw [Metric.mem_ball] at hxy hyz ⊢
    have hle : ε ≤ r z.val z.prop := Finset.inf'_le (f := fun w : stdEuclideanSimplex m ↦
      r w.val w.prop) hzF
    calc dist x z.val ≤ dist x y + dist y z.val := dist_triangle x y z.val
      _ < ε + r z.val z.prop := add_lt_add hxy hyz
      _ ≤ 2 * r z.val z.prop := by linarith

-- Straight-line Euclidean Cartan Homotopy `eucCartanH`:

/-- Constant `0`-form projection `ε₀(f)(x) = f(0)`. -/
private def eucEvalZero (m : ℕ) (f : EucForm m 0) : EucForm m 0 :=
  fun _ ↦ f 0

/-- Straight-line Euclidean Cartan homotopy operator
`(eucCartanH m k θ x) v = ∫ t in [0, 1], t^k • θ (t • x) (Fin.cons x v)`. -/
private def eucCartanH (m k : ℕ) (θ : EucForm m (k + 1)) : EucForm m k :=
  fun x ↦ ∫ t in Set.Icc (0 : ℝ) 1, (t ^ k) • (θ (t • x)).curryLeft x

private lemma eucCartanH_congr_on_simplex {m k : ℕ} {θ₁ θ₂ : EucForm m (k + 1)}
    (h : ∀ x ∈ stdEuclideanSimplex m, θ₁ x = θ₂ x) :
    ∀ x ∈ stdEuclideanSimplex m, eucCartanH m k θ₁ x = eucCartanH m k θ₂ x := by
  intro x hx
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [h (t • x) (smul_mem_stdEuclideanSimplex hx ht)]

private lemma eucCartanH_zero_form (m k : ℕ) :
    eucCartanH m k (0 : EucForm m (k + 1)) = 0 := by
  funext x
  dsimp only [eucCartanH, Pi.zero_apply]
  have h0 : (fun t : ℝ ↦ t ^ k • (0 : (Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ).curryLeft x) =
      fun _ ↦ 0 := funext fun t ↦ by ext v; simp
  rw [h0, integral_zero]

private lemma contDiffOn_eucCartanH {m k : ℕ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U)
    {θ : EucForm m (k + 1)} (hθ : ContDiffOn ℝ ∞ θ U) :
    ContDiffOn ℝ ∞ (eucCartanH m k θ) U := by
  let f : (Fin m → ℝ) → ℝ → ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ) :=
    fun x t ↦ (t ^ k) • (θ (t • x)).curryLeft x
  have hmaps : Set.MapsTo (fun p : (Fin m → ℝ) × ℝ ↦ p.2 • p.1) (U ×ˢ Set.Icc (0 : ℝ) 1) U :=
    fun p hp ↦ smul_mem_of_convex_zero hconv h0 hp.1 hp.2
  have hcd_θ : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ θ (p.2 • p.1))
      (U ×ˢ Set.Icc (0 : ℝ) 1) :=
    hθ.comp (contDiffOn_snd.smul contDiffOn_fst) hmaps
  have hcurry : ContDiff ℝ ∞
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin m → ℝ)
        (F := ℂ) (n := k)).toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  have hcd_c : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ (θ (p.2 • p.1)).curryLeft p.1)
      (U ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hcurry.comp_contDiffOn hcd_θ).clm_apply contDiffOn_fst
  have hcd_f : ContDiffOn ℝ ∞ f.uncurry (U ×ˢ Set.Icc (0 : ℝ) 1) :=
    (contDiffOn_snd.pow k).smul hcd_c
  exact ContDiffOn.parametric_integral hU isCompact_Icc Subset.rfl hcd_f (by simp)

private lemma eucCartanH_add_on {m k : ℕ} {U : Set (Fin m → ℝ)}
    (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U)
    {θ₁ θ₂ : EucForm m (k + 1)} (h₁ : ContDiffOn ℝ ∞ θ₁ U) (h₂ : ContDiffOn ℝ ∞ θ₂ U)
    {x : Fin m → ℝ} (hx : x ∈ U) :
    eucCartanH m k (θ₁ + θ₂) x = eucCartanH m k θ₁ x + eucCartanH m k θ₂ x := by
  have hint : ∀ (θ : EucForm m (k + 1)), ContDiffOn ℝ ∞ θ U →
      IntegrableOn (fun t : ℝ ↦ (t ^ k) • (θ (t • x)).curryLeft x) (Set.Icc (0 : ℝ) 1) volume := by
    intro θ hθ
    have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ k) • (θ (t • x)).curryLeft x)
        (Set.Icc (0 : ℝ) 1) := by
      have hθt : ContinuousOn (fun t : ℝ ↦ θ (t • x)) (Set.Icc (0 : ℝ) 1) :=
        hθ.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht
      have hcur : Continuous (fun ξ : (Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ ξ.curryLeft x) :=
        ((ContinuousLinearMap.apply ℝ ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ) x).comp
          (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℂ)
            (n := k)).toContinuousLinearMap).continuous
      exact (continuousOn_pow k).smul (hcur.comp_continuousOn hθt)
    exact hcont.integrableOn_compact isCompact_Icc
  have hfun : (fun t : ℝ ↦ (t ^ k) • ((θ₁ + θ₂) (t • x)).curryLeft x) =
      fun t : ℝ ↦ (t ^ k) • (θ₁ (t • x)).curryLeft x + (t ^ k) • (θ₂ (t • x)).curryLeft x := by
    funext t; ext v; simp [smul_add]
  dsimp only [eucCartanH]
  rw [hfun, MeasureTheory.integral_add (hint θ₁ h₁) (hint θ₂ h₂)]

private lemma eucCartanH_sub_on {m k : ℕ} {U : Set (Fin m → ℝ)}
    (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U)
    {θ₁ θ₂ : EucForm m (k + 1)} (h₁ : ContDiffOn ℝ ∞ θ₁ U) (h₂ : ContDiffOn ℝ ∞ θ₂ U)
    {x : Fin m → ℝ} (hx : x ∈ U) :
    eucCartanH m k (θ₁ - θ₂) x = eucCartanH m k θ₁ x - eucCartanH m k θ₂ x := by
  have hadd := eucCartanH_add_on hconv h0 (h₁.sub h₂) h₂ hx
  change eucCartanH m k ((θ₁ - θ₂) + θ₂) x = eucCartanH m k (θ₁ - θ₂) x + eucCartanH m k θ₂ x
    at hadd
  have hsub : (θ₁ - θ₂) + θ₂ = θ₁ := sub_add_cancel θ₁ θ₂
  rw [hsub] at hadd
  exact eq_sub_of_add_eq hadd.symm

/-- Degree-`0` Cartan homotopy identity: `K(df)(x) = f(x) - f(0)`. -/
private theorem eucCartanH_zero_extDeriv {m : ℕ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U)
    {f : EucForm m 0} (hf : ContDiffOn ℝ ∞ f U) {x : Fin m → ℝ} (hx : x ∈ U) :
    eucCartanH m 0 (extDeriv f) x = f x - eucEvalZero m f x := by
  ext v
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst hv
  let eval0 : ((Fin m → ℝ) [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ Fin.elim0
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦ (fderivWithin_of_isOpen hU hy).symm
  have hdf_cd : ContDiffOn ℝ ∞ (extDeriv f) U :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin m → ℝ) ℂ).contDiff.comp_contDiffOn
      hfd_cd).congr fun y _ ↦ rfl
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ 0) • (extDeriv f (t • x)).curryLeft x)
      (Set.Icc (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 0) • (extDeriv f (t • x)).curryLeft x)
        (Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ extDeriv f (t • x)) (Set.Icc (0 : ℝ) 1) :=
        hdf_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht
      have hcur : Continuous (fun ξ : (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℂ ↦ ξ.curryLeft x) :=
        ((ContinuousLinearMap.apply ℝ ((Fin m → ℝ) [⋀^Fin 0]→L[ℝ] ℂ) x).comp
          (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℂ)
            (n := 0)).toContinuousLinearMap).continuous
      exact (continuousOn_pow 0).smul (hcur.comp_continuousOn h1)
    exact hcont.integrableOn_compact isCompact_Icc
  change eval0 (∫ t in Set.Icc (0 : ℝ) 1, _) = f x Fin.elim0 - f 0 Fin.elim0
  rw [← eval0.integral_comp_comm hint]
  have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      eval0 ((t ^ 0) • (extDeriv f (t • x)).curryLeft x) = fderiv ℝ f (t • x) x Fin.elim0 := by
    intro t _
    rw [pow_zero, one_smul]
    change (extDeriv f (t • x)) (Fin.cons x Fin.elim0) = fderiv ℝ f (t • x) x Fin.elim0
    dsimp only [extDeriv]
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero]
    exact congrArg (fderiv ℝ f (t • x) x) (Subsingleton.elim _ _)
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (s • x) Fin.elim0) (fderiv ℝ f (t • x) x Fin.elim0) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hdiff : HasFDerivAt f (fderiv ℝ f (t • x)) (t • x) :=
      ((hf.contDiffAt (hU.mem_nhds (smul_mem_of_convex_zero hconv h0 hx ht))).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact eval0.hasFDerivAt.comp_hasDerivAt t (hdiff.comp_hasDerivAt t hline)
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (t • x) x Fin.elim0) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (t • x)) (Set.Icc (0 : ℝ) 1) :=
      hfd_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht
    exact (eval0.comp (ContinuousLinearMap.apply ℝ _ x)).continuous.comp_continuousOn h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    one_smul, zero_smul]

/-- Alternating-map sign lemma: moving `v i` to slot `0` multiplies by `(-1)^i`. -/
private lemma alt_cons_removeNth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ξ : E [⋀^Fin (k + 1)]→L[ℝ] ℂ) (v : Fin (k + 1) → E) (i : Fin (k + 1)) :
    ξ (Fin.cons (v i) (i.removeNth v)) = ((-1 : ℤ) ^ i.val) • ξ v := by
  have haux : ∀ (s : ℕ) (hs : s < k + 1),
      ξ (Fin.cons (v ⟨s, hs⟩) ((⟨s, hs⟩ : Fin (k + 1)).removeNth v)) =
        ((-1 : ℤ) ^ s) • ξ v := by
    intro s
    induction s with
    | zero =>
      intro hs
      have heq : Fin.cons (v ⟨0, hs⟩) ((⟨0, hs⟩ : Fin (k + 1)).removeNth v) = v := by
        funext r
        refine Fin.cases rfl (fun j ↦ ?_) r
        rfl
      rw [heq]; simp
    | succ s ih =>
      intro hs
      let j₁ : Fin (k + 1) := ⟨s, by omega⟩
      let j₂ : Fin (k + 1) := ⟨s + 1, hs⟩
      let w : Fin (k + 1) → E := Fin.cons (v j₁) (j₁.removeNth v)
      have hne : (0 : Fin (k + 1)) ≠ j₂ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j₂] at hv; omega
      have hswap : Fin.cons (v j₂) (j₂.removeNth v) = w ∘ Equiv.swap (0 : Fin (k + 1)) j₂ := by
        funext r
        change Fin.cons (α := fun _ ↦ E) (v j₂) (j₂.removeNth v) r =
          w (Equiv.swap (0 : Fin (k + 1)) j₂ r)
        by_cases h0 : r = 0
        · subst h0
          rw [Equiv.swap_apply_left, Fin.cons_zero]
          dsimp only [w]
          have hj2 : j₂ = (⟨s, by omega⟩ : Fin k).succ := Fin.ext rfl
          rw [hj2, Fin.cons_succ]
          simp [Fin.removeNth, Fin.succAbove, j₁]
        · obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr h0
          by_cases hr2 : r'.succ = j₂
          · rw [Fin.cons_succ, hr2, Equiv.swap_apply_right]
            have hr' : r' = ⟨s, by omega⟩ := Fin.ext (by
              have := congrArg Fin.val hr2; simp [j₂] at this; omega)
            dsimp [w, Fin.removeNth, j₂, j₁]
            rw [hr', Fin.cons_zero]
            congr 1; apply Fin.ext
            simp [Fin.succAbove, Fin.lt_def]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 hr2, Fin.cons_succ]
            dsimp [w, Fin.removeNth]
            rw [Fin.cons_succ]
            congr 1; apply Fin.ext
            have hne_val : r'.val + 1 ≠ s + 1 := fun h ↦ hr2 (Fin.ext h)
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, j₁, j₂]
            split_ifs <;> omega
      rw [hswap]
      have hms : ξ (w ∘ Equiv.swap (0 : Fin (k + 1)) j₂) = -ξ w :=
        ξ.toAlternatingMap.map_swap w hne
      rw [hms, ih (by omega), pow_succ]
      simp only [zsmul_eq_mul]; push_cast; ring
  exact haux i.val i.isLt

/-- Helper: `C^∞` smoothness of `extDeriv θ` on an open set `U`. -/
private lemma contDiffOn_extDeriv_euc {m k : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {θ : EucForm m k} (hθ : ContDiffOn ℝ ∞ θ U) :
    ContDiffOn ℝ ∞ (extDeriv θ) U :=
  ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin m → ℝ) ℂ).contDiff.comp_contDiffOn
    ((hθ.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
      (fderivWithin_of_isOpen hU hy).symm)).congr fun _ _ ↦ rfl

/-- Helper: `Finset` sum of `IntegrableOn` functions on `Icc 0 1` commutes with `∫`. -/
private lemma integrableOn_and_integral_finset_sum_Icc {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ s, IntegrableOn (F i) (Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, F i t) (Set.Icc (0 : ℝ) 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) 1, ∑ i ∈ s, F i t) =
        ∑ i ∈ s, ∫ t in Set.Icc (0 : ℝ) 1, F i t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : IntegrableOn (F a) (Set.Icc (0 : ℝ) 1) volume := hF a (Finset.mem_cons_self _ _)
    have ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_cons]
      exact ha_int.add hs_int
    · simp only [Finset.sum_cons]
      rw [MeasureTheory.integral_add ha_int hs_int, hs_eq]

/-- Helper: differentiate `eucCartanH m k θ` under the integral sign and evaluate `d(K θ)(x)(v)`. -/
private lemma eucCartanH_succ_extDeriv_eval {m k : ℕ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U)
    {θ : EucForm m (k + 1)} (hθ : ContDiffOn ℝ ∞ θ U) {x : Fin m → ℝ} (hx : x ∈ U)
    (v : Fin (k + 1) → Fin m → ℝ) :
    IntegrableOn
        (fun t : ℝ ↦ ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
          ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
            θ (t • x) (Fin.cons (v i) (i.removeNth v)))))
        (Set.Icc (0 : ℝ) 1) volume ∧
      extDeriv (eucCartanH m k θ) x v =
        ∫ t in Set.Icc (0 : ℝ) 1,
          ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
            ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
              θ (t • x) (Fin.cons (v i) (i.removeNth v)))) := by
  let G : (Fin m → ℝ) → ℝ → ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ) :=
    fun y t ↦ (t ^ k) • (θ (t • y)).curryLeft y
  have hmaps : Set.MapsTo (fun p : (Fin m → ℝ) × ℝ ↦ p.2 • p.1) (U ×ˢ Set.Icc (0 : ℝ) 1) U :=
    fun p hp ↦ smul_mem_of_convex_zero hconv h0 hp.1 hp.2
  have hcd_θp : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ θ (p.2 • p.1))
      (U ×ˢ Set.Icc (0 : ℝ) 1) :=
    hθ.comp (contDiffOn_snd.smul contDiffOn_fst) hmaps
  let cLI := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℂ)
    (n := k)).toContinuousLinearMap
  have hG_cd : ContDiffOn ℝ 1 G.uncurry (U ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((contDiffOn_snd.pow k).smul
      ((cLI.contDiff.comp_contDiffOn hcd_θp).clm_apply contDiffOn_fst)).of_le (by simp)
  have hK_fd : HasFDerivAt (eucCartanH m k θ)
      (∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) x) x :=
    hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hx) isCompact_Icc (by simp) Subset.rfl hG_cd
  have hθ_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ θ) U :=
    (hθ.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦ (fderivWithin_of_isOpen hU hy).symm
  have hfd_G : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun y ↦ G y t)
        ((t ^ k) • ((cLI.comp (t • fderiv ℝ θ (t • x))).flip x + cLI (θ (t • x)))) x := by
    intro t ht
    have hdiff_θ : HasFDerivAt θ (fderiv ℝ θ (t • x)) (t • x) :=
      ((hθ.contDiffAt (hU.mem_nhds (smul_mem_of_convex_zero hconv h0 hx ht))).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasFDerivAt (fun y : Fin m → ℝ ↦ t • y)
        (t • ContinuousLinearMap.id ℝ (Fin m → ℝ)) x :=
      (hasFDerivAt_id x).const_smul t
    have hcomp1 : HasFDerivAt (fun y ↦ cLI (θ (t • y)))
        (cLI.comp ((fderiv ℝ θ (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin m → ℝ)))) x :=
      cLI.hasFDerivAt.comp x (hdiff_θ.comp x hline)
    have hsm := (hcomp1.clm_apply (hasFDerivAt_id x)).const_smul (t ^ k)
    change HasFDerivAt (fun y ↦ G y t)
      ((t ^ k) • ((cLI (θ (t • x))).comp (ContinuousLinearMap.id ℝ (Fin m → ℝ)) +
        (cLI.comp ((fderiv ℝ θ (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin m → ℝ)))).flip x))
      x at hsm
    have hL : (t ^ k) • ((cLI (θ (t • x))).comp (ContinuousLinearMap.id ℝ (Fin m → ℝ)) +
        (cLI.comp ((fderiv ℝ θ (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin m → ℝ)))).flip x) =
        (t ^ k) • ((cLI.comp (t • fderiv ℝ θ (t • x))).flip x + cLI (θ (t • x))) := by
      ext u w; simp [add_comm]
    rwa [hL] at hsm
  have hfd_G_int : IntegrableOn (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) x)
      (Set.Icc (0 : ℝ) 1) volume := by
    have hEq : Set.EqOn (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) x)
        (fun t : ℝ ↦ (t ^ k) • ((cLI.comp (t • fderiv ℝ θ (t • x))).flip x + cLI (θ (t • x))))
        (Set.Icc (0 : ℝ) 1) := fun t ht ↦ (hfd_G t ht).fderiv
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (t ^ k) • ((cLI.comp (t • fderiv ℝ θ (t • x))).flip x + cLI (θ (t • x))))
        (Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ θ (t • x)) (Set.Icc (0 : ℝ) 1) :=
        hθ_fd_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht
      have h2 : ContinuousOn (fun t : ℝ ↦ θ (t • x)) (Set.Icc (0 : ℝ) 1) :=
        hθ.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht
      let flipAt : ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ]
          ((Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ)) :=
        LinearMap.mkContinuous
          { toFun := fun L ↦ L.flip x
            map_add' := fun _ _ ↦ by ext u w; rfl
            map_smul' := fun _ _ ↦ by ext u w; rfl }
          ‖x‖ fun L ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
            calc ‖L.flip x u‖ = ‖L u x‖ := rfl
              _ ≤ ‖L u‖ * ‖x‖ := (L u).le_opNorm x
              _ ≤ (‖L‖ * ‖u‖) * ‖x‖ := by gcongr; exact L.le_opNorm u
              _ = (‖x‖ * ‖L‖) * ‖u‖ := by ring
      have hcompL : Continuous
          (fun A : (Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) ↦ cLI.comp A) :=
        (ContinuousLinearMap.compL ℝ (Fin m → ℝ) _ _ cLI).continuous
      exact (continuousOn_pow k).smul
        ((flipAt.continuous.comp_continuousOn
          (hcompL.comp_continuousOn (continuousOn_id.smul h1))).add
          (cLI.continuous.comp_continuousOn h2))
    exact (hcont.integrableOn_compact isCompact_Icc).congr_fun hEq.symm measurableSet_Icc
  have hpt_eval : ∀ (i : Fin (k + 1)) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (((-1 : ℤ) ^ i.val : ℂ)) •
        ((ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ (i.removeNth v)).comp
          (ContinuousLinearMap.apply ℝ _ (v i)) (fderiv ℝ (fun y ↦ G y t) x)) =
      ((-1 : ℤ) ^ i.val) •
        ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
          θ (t • x) (Fin.cons (v i) (i.removeNth v)))) := by
    intro i t ht
    rw [(hfd_G t ht).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
      ContinuousLinearMap.apply_apply, smul_apply, add_apply,
      ContinuousLinearMap.flip_apply, map_smul, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_pow]
    rfl
  have hterm_int : ∀ i : Fin (k + 1),
      IntegrableOn (fun t : ℝ ↦ ((-1 : ℤ) ^ i.val) •
        ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
          θ (t • x) (Fin.cons (v i) (i.removeNth v)))))
        (Set.Icc (0 : ℝ) 1) volume := fun i ↦ by
    let ev_i : ((Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
      (ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ (i.removeNth v)).comp
        (ContinuousLinearMap.apply ℝ _ (v i))
    have hi_int : IntegrableOn
        (fun t ↦ (((-1 : ℤ) ^ i.val : ℂ)) • ev_i (fderiv ℝ (fun y ↦ G y t) x))
        (Set.Icc (0 : ℝ) 1) volume :=
      (ev_i.integrable_comp hfd_G_int).smul (((-1 : ℤ) ^ i.val : ℂ))
    exact IntegrableOn.congr_fun hi_int (fun t ht ↦ hpt_eval i t ht) measurableSet_Icc
  have hsum_res := integrableOn_and_integral_finset_sum_Icc Finset.univ _ fun i _ ↦ hterm_int i
  refine ⟨hsum_res.1, ?_⟩
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hK_fd.fderiv, hsum_res.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let ev_i : ((Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
    (ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ (i.removeNth v)).comp
      (ContinuousLinearMap.apply ℝ _ (v i))
  change ((-1 : ℤ) ^ i.val) • ev_i (∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) x) = _
  rw [← ev_i.integral_comp_comm hfd_G_int]
  have hsc : ((-1 : ℤ) ^ i.val) •
      ∫ t in Set.Icc (0 : ℝ) 1, ev_i (fderiv ℝ (fun y ↦ G y t) x) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (((-1 : ℤ) ^ i.val : ℂ)) • ev_i (fderiv ℝ (fun y ↦ G y t) x) := by
    rw [MeasureTheory.integral_smul]; simp [zsmul_eq_mul]
  rw [hsc]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ hpt_eval i t ht

/-- **Positive-Degree Cartan Magic Formula on Convex Open Sets**:
`d(K θ)(x) + K(d θ)(x) = θ(x)` for every `C^∞` `(k + 1)`-form `θ` on a convex open `U ∋ 0`! -/
private theorem eucCartanH_succ_magic {m k : ℕ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : Fin m → ℝ) ∈ U)
    {θ : EucForm m (k + 1)} (hθ : ContDiffOn ℝ ∞ θ U) {x : Fin m → ℝ} (hx : x ∈ U) :
    extDeriv (eucCartanH m k θ) x + eucCartanH m (k + 1) (extDeriv θ) x = θ x := by
  have hθ_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ θ) U :=
    (hθ.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦ (fderivWithin_of_isOpen hU hy).symm
  have hdθ_cd : ContDiffOn ℝ ∞ (extDeriv θ) U := contDiffOn_extDeriv_euc hU hθ
  have h2_int : IntegrableOn
      (fun t : ℝ ↦ (t ^ (k + 1)) • (extDeriv θ (t • x)).curryLeft x)
      (Set.Icc (0 : ℝ) 1) volume := by
    have h1 : ContinuousOn (fun t : ℝ ↦ extDeriv θ (t • x)) (Set.Icc (0 : ℝ) 1) :=
      hdθ_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht
    have hcur : Continuous (fun ξ : (Fin m → ℝ) [⋀^Fin (k + 2)]→L[ℝ] ℂ ↦ ξ.curryLeft x) :=
      ((ContinuousLinearMap.apply ℝ ((Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) x).comp
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℂ)
          (n := k + 1)).toContinuousLinearMap).continuous
    exact ((continuousOn_pow (k + 1)).smul (hcur.comp_continuousOn h1)).integrableOn_compact
      isCompact_Icc
  ext v
  rw [ContinuousAlternatingMap.add_apply]
  obtain ⟨h1_int_sum, h1_eval⟩ := eucCartanH_succ_extDeriv_eval hU hconv h0 hθ hx v
  have h2_eval : eucCartanH m (k + 1) (extDeriv θ) x v =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (t ^ (k + 1)) • (extDeriv θ (t • x) (Fin.cons x v)) := by
    let ev_v : ((Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ v
    change ev_v (∫ t in Set.Icc (0 : ℝ) 1, _) = _
    rw [← ev_v.integral_comp_comm h2_int]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    dsimp only [ev_v]
    rw [ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    rfl
  have h2_int_eval : IntegrableOn
      (fun t : ℝ ↦ (t ^ (k + 1)) • extDeriv θ (t • x) (Fin.cons x v))
      (Set.Icc (0 : ℝ) 1) volume := by
    let ev_v : ((Fin m → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ v
    refine IntegrableOn.congr_fun (ev_v.integrable_comp h2_int) (fun t _ ↦ ?_) measurableSet_Icc
    dsimp only [ev_v, Function.comp_apply]
    rw [ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    rfl
  rw [h1_eval, h2_eval, ← MeasureTheory.integral_add h1_int_sum h2_int_eval]
  -- Pointwise cancellation of the `i`-sum leaves `d/dt [t^{k+1} • θ(t • x) v]`:
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
          ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
            θ (t • x) (Fin.cons (v i) (i.removeNth v))))) +
        (t ^ (k + 1)) • extDeriv θ (t • x) (Fin.cons x v) =
      (((k + 1 : ℕ) : ℝ) * t ^ k) • θ (t • x) v +
        (t ^ (k + 1)) • (fderiv ℝ θ (t • x) x v) := by
    intro t _
    have hexp_d : extDeriv θ (t • x) (Fin.cons x v) =
        fderiv ℝ θ (t • x) x v +
          ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i.val + 1)) •
            fderiv ℝ θ (t • x) (v i) (Fin.cons x (i.removeNth v)) := by
      rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
      congr 1
      · have hr0 : (0 : Fin (k + 2)).removeNth (Fin.cons (α := fun _ ↦ Fin m → ℝ) x v) = v := by
          funext r; rfl
        simp [hr0]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.cons_succ, fin_removeNth_succ_cons, Fin.val_succ]
    rw [hexp_d, smul_add, Finset.smul_sum]
    have hsplit :
        (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
          ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
            θ (t • x) (Fin.cons (v i) (i.removeNth v))))) =
        (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
          ((t ^ (k + 1)) • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)))) +
        (((k + 1 : ℕ) : ℝ) * t ^ k) • θ (t • x) v := by
      have hterm : ∀ i : Fin (k + 1),
          ((-1 : ℤ) ^ i.val) •
            ((t ^ k) • (t • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)) +
              θ (t • x) (Fin.cons (v i) (i.removeNth v)))) =
          ((-1 : ℤ) ^ i.val) •
            ((t ^ (k + 1)) • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v))) +
          (t ^ k) • θ (t • x) v := fun i ↦ by
        rw [alt_cons_removeNth (θ (t • x)) v i]
        simp only [Complex.real_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          pow_succ, Complex.ofReal_mul, Complex.ofReal_pow]
        have hsq : ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ i.val) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (t ^ k : ℂ) * θ (t • x) v * hsq
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Complex.real_smul]
      push_cast; ring
    rw [hsplit]
    have hcancel :
        (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
            ((t ^ (k + 1)) • (fderiv ℝ θ (t • x) (v i)) (Fin.cons x (i.removeNth v)))) +
          (∑ i : Fin (k + 1), (t ^ (k + 1)) •
            (((-1 : ℤ) ^ (i.val + 1)) •
              fderiv ℝ θ (t • x) (v i) (Fin.cons x (i.removeNth v)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Complex.real_smul, zsmul_eq_mul, pow_succ, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      ring
    linear_combination hcancel
  rw [setIntegral_congr_fun measurableSet_Icc hpt, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  -- Finish by 1D Fundamental Theorem of Calculus:
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s ^ (k + 1)) • θ (s • x) v)
        ((((k + 1 : ℕ) : ℝ) * t ^ k) • θ (t • x) v +
          (t ^ (k + 1)) • (fderiv ℝ θ (t • x) x v)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hdiff_θ : HasFDerivAt θ (fderiv ℝ θ (t • x)) (t • x) :=
      ((hθ.contDiffAt (hU.mem_nhds (smul_mem_of_convex_zero hconv h0 hx ht))).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hθ_d : HasDerivAt (fun s : ℝ ↦ θ (s • x) v) (fderiv ℝ θ (t • x) x v) t :=
      (ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ v).hasFDerivAt.comp_hasDerivAt t
        (hdiff_θ.comp_hasDerivAt t hline)
    rw [add_comm ((((k + 1 : ℕ) : ℝ) * t ^ k) • θ (t • x) v)]
    exact hpow.smul hθ_d
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (((k + 1 : ℕ) : ℝ) * t ^ k) • θ (t • x) v +
        (t ^ (k + 1)) • (fderiv ℝ θ (t • x) x v))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ ↦ θ (t • x) v) (Set.Icc (0 : ℝ) 1) :=
      (ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ v).continuous.comp_continuousOn
        (hθ.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ θ (t • x) x v) (Set.Icc (0 : ℝ) 1) :=
      ((ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℂ v).comp
        (ContinuousLinearMap.apply ℝ _ x)).continuous.comp_continuousOn
        (hθ_fd_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ smul_mem_of_convex_zero hconv h0 hx ht)
    exact ((continuousOn_const.mul (continuousOn_pow k)).smul h1).add
      ((continuousOn_pow (k + 1)).smul h2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

-- Recursive Bare-Pair Acyclic-Models Homotopy `(eucF, eucG, eucR, eucH)`:

/-- Front/back Alexander–Whitney morphisms composed with `eqToHom (p + q = m)`. -/
private def awFrontTo {m p q : ℕ} (h : p + q = m) : ⦋p⦌ ⟶ ⦋m⦌ :=
  awFrontFace p q ≫ eqToHom (by rw [h])

private def awBackTo {m p q : ℕ} (h : p + q = m) : ⦋q⦌ ⟶ ⦋m⦌ :=
  awBackFace p q ≫ eqToHom (by rw [h])

private lemma awFrontTo_comp_δ_le {m a b : ℕ} (h : a + b = m) (r : Fin (a + 1)) :
    awFrontTo h ≫ SimplexCategory.δ ⟨r.val, by omega⟩ =
      SimplexCategory.δ r.castSucc ≫ awFrontTo (show (a + 1) + b = m + 1 by omega) := by
  ext ⟨k, hk⟩
  simp [awFrontTo, SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp

private lemma awBackTo_comp_δ_le {m a b : ℕ} (h : a + b = m) (r : Fin (a + 1)) :
    awBackTo h ≫ SimplexCategory.δ ⟨r.val, by omega⟩ =
      awBackTo (show (a + 1) + b = m + 1 by omega) := by
  ext ⟨j, hj⟩
  simp [awBackTo, SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp <;> omega

private lemma awFrontTo_comp_δ_gt {m a b : ℕ} (h : a + b = m) (s : Fin (b + 1)) :
    awFrontTo h ≫ SimplexCategory.δ ⟨a + 1 + s.val, by omega⟩ =
      awFrontTo (show a + (b + 1) = m + 1 by omega) := by
  ext ⟨k, hk⟩
  change k < a + 1 at hk
  simp [awFrontTo, SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp
  omega

private lemma awBackTo_comp_δ_gt {m a b : ℕ} (h : a + b = m) (s : Fin (b + 1)) :
    awBackTo h ≫ SimplexCategory.δ ⟨a + 1 + s.val, by omega⟩ =
      SimplexCategory.δ s.succ ≫ awBackTo (show a + (b + 1) = m + 1 by omega) := by
  ext ⟨j, hj⟩
  simp [awBackTo, SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp <;> omega

private lemma awMiddleTo_front {m a b : ℕ} (h : a + b = m) :
    SimplexCategory.δ (Fin.last (a + 1)) ≫ awFrontTo (show (a + 1) + b = m + 1 by omega) =
      awFrontTo (show a + (b + 1) = m + 1 by omega) := by
  ext ⟨k, hk⟩
  simp [awFrontTo, SimplexCategory.δ, Fin.succAbove_last]

private lemma awMiddleTo_back {m a b : ℕ} (h : a + b = m) :
    SimplexCategory.δ (0 : Fin (b + 2)) ≫ awBackTo (show a + (b + 1) = m + 1 by omega) =
      awBackTo (show (a + 1) + b = m + 1 by omega) := by
  ext ⟨j, hj⟩
  simp [awBackTo, SimplexCategory.δ, Fin.succAbove_zero]
  omega

/-- Euclidean wedge integral `F(m, p, q)(α, β) = ∫_{Δ^m} (α ∧ β)`. -/
private def eucF (m p q : ℕ) (h : p + q = m) (α : EucForm m p) (β : EucForm m q) : ℂ :=
  euclideanSimplexIntegral m (fun x ↦ eucAltDomCast h (eucWedge (α x) (β x)))

/-- Euclidean Alexander–Whitney product `G(m, p, q)(α, β) = (∫_{front_p} α) · (∫_{back_q} β)`. -/
private def eucG (m p q : ℕ) (h : p + q = m) (α : EucForm m p) (β : EucForm m q) : ℂ :=
  euclideanSimplexIntegral p (pullbackAff (awFrontTo h) α) *
    euclideanSimplexIntegral q (pullbackAff (awBackTo h) β)

/-- **Bare-Pair Recursive Acyclic-Models Defect `eucR` and Homotopy `eucH`** defined by pure
structural recursion on the simplex dimension `m : ℕ`! -/
private def eucRH (m : ℕ) :
    (∀ (p q : ℕ), p + q = m → EucForm m p → EucForm m q → ℂ) ×
    (∀ (p q : ℕ), p + q = m + 1 → EucForm m p → EucForm m q → ℂ) :=
  match m with
  | 0 =>
    let R0 : ∀ (p q : ℕ), p + q = 0 → EucForm 0 p → EucForm 0 q → ℂ :=
      fun p q h α β ↦ eucF 0 p q h α β - eucG 0 p q h α β
    let H0 : ∀ (p q : ℕ), p + q = 1 → EucForm 0 p → EucForm 0 q → ℂ :=
      fun p q ↦
        match p, q with
        | p' + 1, q => fun h α β ↦ R0 p' q (by omega) (eucCartanH 0 p' α) β
        | 0, q' + 1 => fun h α β ↦ R0 0 q' (by omega) (eucEvalZero 0 α) (eucCartanH 0 q' β)
        | 0, 0 => fun h _ _ ↦ absurd h (by omega)
    (R0, H0)
  | m + 1 =>
    let prevH := (eucRH m).2
    let Rm1 : ∀ (p q : ℕ), p + q = m + 1 → EucForm (m + 1) p → EucForm (m + 1) q → ℂ :=
      fun p q h α β ↦
        eucF (m + 1) p q h α β - eucG (m + 1) p q h α β -
          ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
            prevH p q h (pullbackAff (SimplexCategory.δ i) α)
              (pullbackAff (SimplexCategory.δ i) β)
    let Hm1 : ∀ (p q : ℕ), p + q = m + 2 → EucForm (m + 1) p → EucForm (m + 1) q → ℂ :=
      fun p q ↦
        match p, q with
        | p' + 1, q => fun h α β ↦ Rm1 p' q (by omega) (eucCartanH (m + 1) p' α) β
        | 0, q' + 1 => fun h α β ↦
            Rm1 0 q' (by omega) (eucEvalZero (m + 1) α) (eucCartanH (m + 1) q' β)
        | 0, 0 => fun h _ _ ↦ absurd h (by omega)
    (Rm1, Hm1)

private def eucR (m p q : ℕ) (h : p + q = m) (α : EucForm m p) (β : EucForm m q) : ℂ :=
  (eucRH m).1 p q h α β

private def eucH (m p q : ℕ) (h : p + q = m + 1) (α : EucForm m p) (β : EucForm m q) : ℂ :=
  (eucRH m).2 p q h α β

private lemma eucR_zero_def {p q : ℕ} (h : p + q = 0) (α : EucForm 0 p) (β : EucForm 0 q) :
    eucR 0 p q h α β = eucF 0 p q h α β - eucG 0 p q h α β := rfl

private lemma eucR_succ_def {m p q : ℕ} (h : p + q = m + 1)
    (α : EucForm (m + 1) p) (β : EucForm (m + 1) q) :
    eucR (m + 1) p q h α β =
      eucF (m + 1) p q h α β - eucG (m + 1) p q h α β -
        ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          eucH m p q h (pullbackAff (SimplexCategory.δ i) α)
            (pullbackAff (SimplexCategory.δ i) β) := rfl

private lemma eucH_succ_left_def {m p' q : ℕ} (h : (p' + 1) + q = m + 1)
    (α : EucForm m (p' + 1)) (β : EucForm m q) :
    eucH m (p' + 1) q h α β = eucR m p' q (by omega) (eucCartanH m p' α) β := by
  cases m <;> rfl

private lemma eucH_zero_succ_def {m q' : ℕ} (h : 0 + (q' + 1) = m + 1)
    (α : EucForm m 0) (β : EucForm m (q' + 1)) :
    eucH m 0 (q' + 1) h α β =
      eucR m 0 q' (by omega) (eucEvalZero m α) (eucCartanH m q' β) := by
  cases m <;> rfl

private lemma eucF_zero_eq_eucG_zero {p q : ℕ} (h : p + q = 0)
    (α : EucForm 0 p) (β : EucForm 0 q) :
    eucF 0 p q h α β = eucG 0 p q h α β := by
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst hp; subst hq
  dsimp only [eucF, eucG, euclideanSimplexIntegral, pullbackAff, eucAltDomCast_apply]
  have h0_1 : simplexAffineMap (awFrontTo h) (0 : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
  have h0_2 : simplexAffineMap (awBackTo h) (0 : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
  rw [h0_1, h0_2]
  have hw : eucWedge (α 0) (β 0) Fin.elim0 = α 0 Fin.elim0 * β 0 Fin.elim0 := by
    have hp := eucWedge_eq_perm_sum (α 0) (β 0) Fin.elim0
    simp only [Nat.factorial_zero, mul_one, Nat.cast_one, one_mul] at hp
    rw [hp]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext τ; simp [Subsingleton.elim τ 1]
    rw [huniv, Finset.sum_singleton, map_one, Units.val_one, one_zsmul]
    congr 1
  have hcast : (Fin.elim0 ∘ finCongr h) = (Fin.elim0 : Fin 0 → Fin 0 → ℝ) := Subsingleton.elim _ _
  rw [hcast, hw]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1 <;> exact congrArg _ (Subsingleton.elim _ _)

private lemma eucR_zero_eq_zero {p q : ℕ} (h : p + q = 0) (α : EucForm 0 p) (β : EucForm 0 q) :
    eucR 0 p q h α β = 0 := by
  rw [eucR_zero_def, eucF_zero_eq_eucG_zero, sub_self]

-- Congruence on `stdEuclideanSimplex` (zero smoothness needed!):

private lemma euclideanSimplexIntegral_congr {k : ℕ} {α₁ α₂ : EucForm k k}
    (h : ∀ x ∈ stdEuclideanSimplex k, α₁ x = α₂ x) :
    euclideanSimplexIntegral k α₁ = euclideanSimplexIntegral k α₂ := by
  cases k with
  | zero =>
    dsimp only [euclideanSimplexIntegral]
    rw [h 0 (zero_mem_stdEuclideanSimplex 0)]
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    exact setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun x hx ↦
      congrArg (fun ξ : (Fin (m + 1) → ℝ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦
        ξ (fun j ↦ Pi.single j (1 : ℝ))) (h x hx)

private lemma eucF_congr {m p q : ℕ} (h : p + q = m) {α₁ α₂ : EucForm m p} {β₁ β₂ : EucForm m q}
    (hα : ∀ x ∈ stdEuclideanSimplex m, α₁ x = α₂ x)
    (hβ : ∀ x ∈ stdEuclideanSimplex m, β₁ x = β₂ x) :
    eucF m p q h α₁ β₁ = eucF m p q h α₂ β₂ :=
  euclideanSimplexIntegral_congr fun x hx ↦ by rw [hα x hx, hβ x hx]

private lemma eucG_congr {m p q : ℕ} (h : p + q = m) {α₁ α₂ : EucForm m p} {β₁ β₂ : EucForm m q}
    (hα : ∀ x ∈ stdEuclideanSimplex m, α₁ x = α₂ x)
    (hβ : ∀ x ∈ stdEuclideanSimplex m, β₁ x = β₂ x) :
    eucG m p q h α₁ β₁ = eucG m p q h α₂ β₂ := by
  dsimp only [eucG]
  congr 1
  · exact euclideanSimplexIntegral_congr fun x hx ↦ by
      dsimp only [pullbackAff]
      rw [hα _ (simplexAffineMap_mapsTo (awFrontTo h) hx)]
  · exact euclideanSimplexIntegral_congr fun x hx ↦ by
      dsimp only [pullbackAff]
      rw [hβ _ (simplexAffineMap_mapsTo (awBackTo h) hx)]

private theorem eucRH_congr (m : ℕ) :
    (∀ (p q : ℕ) (h : p + q = m) (α₁ α₂ : EucForm m p) (β₁ β₂ : EucForm m q),
      (∀ x ∈ stdEuclideanSimplex m, α₁ x = α₂ x) →
      (∀ x ∈ stdEuclideanSimplex m, β₁ x = β₂ x) →
      eucR m p q h α₁ β₁ = eucR m p q h α₂ β₂) ∧
    (∀ (p q : ℕ) (h : p + q = m + 1) (α₁ α₂ : EucForm m p) (β₁ β₂ : EucForm m q),
      (∀ x ∈ stdEuclideanSimplex m, α₁ x = α₂ x) →
      (∀ x ∈ stdEuclideanSimplex m, β₁ x = β₂ x) →
      eucH m p q h α₁ β₁ = eucH m p q h α₂ β₂) := by
  induction m with
  | zero =>
    refine ⟨fun p q h α₁ α₂ β₁ β₂ _ _ ↦ by rw [eucR_zero_eq_zero, eucR_zero_eq_zero],
      fun p q h α₁ α₂ β₁ β₂ _ _ ↦ ?_⟩
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' => rw [eucH_zero_succ_def, eucH_zero_succ_def, eucR_zero_eq_zero, eucR_zero_eq_zero]
    | succ p' =>
      rw [eucH_succ_left_def, eucH_succ_left_def, eucR_zero_eq_zero, eucR_zero_eq_zero]
  | succ m ih =>
    have hR : ∀ (p q : ℕ) (h : p + q = m + 1) (α₁ α₂ : EucForm (m + 1) p)
        (β₁ β₂ : EucForm (m + 1) q),
        (∀ x ∈ stdEuclideanSimplex (m + 1), α₁ x = α₂ x) →
        (∀ x ∈ stdEuclideanSimplex (m + 1), β₁ x = β₂ x) →
        eucR (m + 1) p q h α₁ β₁ = eucR (m + 1) p q h α₂ β₂ := fun p q h α₁ α₂ β₁ β₂ hα hβ ↦ by
      rw [eucR_succ_def, eucR_succ_def, eucF_congr h hα hβ, eucG_congr h hα hβ]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (ih.2 p q h _ _ _ _
        (fun x hx ↦ by dsimp [pullbackAff]; rw [hα _ (simplexAffineMap_mapsTo _ hx)])
        (fun x hx ↦ by dsimp [pullbackAff]; rw [hβ _ (simplexAffineMap_mapsTo _ hx)]))
    refine ⟨hR, fun p q h α₁ α₂ β₁ β₂ hα hβ ↦ ?_⟩
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        rw [eucH_zero_succ_def, eucH_zero_succ_def]
        exact hR 0 q' (by omega) _ _ _ _
          (fun _ _ ↦ hα 0 (zero_mem_stdEuclideanSimplex (m + 1)))
          (eucCartanH_congr_on_simplex hβ)
    | succ p' =>
      rw [eucH_succ_left_def, eucH_succ_left_def]
      exact hR p' q (by omega) _ _ _ _ (eucCartanH_congr_on_simplex hα) hβ

private lemma eucR_zero_left {m p q : ℕ} (h : p + q = m) (β : EucForm m q) :
    eucR m p q h 0 β = 0 := by
  induction m generalizing p q with
  | zero => exact eucR_zero_eq_zero h 0 β
  | succ m ih =>
    rw [eucR_succ_def]
    have hF0 : eucF (m + 1) p q h 0 β = 0 := by
      dsimp only [eucF, euclideanSimplexIntegral]
      have h0 : ∀ x, eucAltDomCast h (eucWedge (0 : (Fin (m + 1) → ℝ) [⋀^Fin p]→L[ℝ] ℂ) (β x))
          (fun j ↦ Pi.single j (1 : ℝ)) = 0 := fun x ↦ by
        rw [eucWedge_zero_left, map_zero]; rfl
      simp [h0]
    have hG0 : eucG (m + 1) p q h 0 β = 0 := by
      dsimp only [eucG]
      have h1 :
          euclideanSimplexIntegral p (pullbackAff (awFrontTo h) (0 : EucForm (m + 1) p)) = 0 := by
        cases p with
        | zero => rfl
        | succ p' =>
          dsimp [euclideanSimplexIntegral, pullbackAff]
          simp
      rw [h1, zero_mul]
    have hH0 : ∀ i : Fin (m + 2),
        eucH m p q h (pullbackAff (SimplexCategory.δ i) 0)
          (pullbackAff (SimplexCategory.δ i) β) = 0 := fun i ↦ by
      have hp0 : pullbackAff (SimplexCategory.δ i) (0 : EucForm (m + 1) p) = 0 := by
        funext x; ext v; rfl
      rw [hp0]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [eucH_zero_succ_def]
          have he0 : eucEvalZero m (0 : EucForm m 0) = 0 := rfl
          rw [he0]
          exact ih (by omega) _
      | succ p' =>
        rw [eucH_succ_left_def, eucCartanH_zero_form]
        exact ih (by omega) _
    rw [hF0, hG0, sub_zero]
    simp [hH0]

private lemma eucH_zero_left {m p q : ℕ} (h : p + q = m + 1) (β : EucForm m q) :
    eucH m p q h 0 β = 0 := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [eucH_zero_succ_def]
      exact eucR_zero_left (by omega) _
  | succ p' =>
    rw [eucH_succ_left_def, eucCartanH_zero_form]
    exact eucR_zero_left (by omega) β

private lemma eucR_zero_right {m p q : ℕ} (h : p + q = m) (α : EucForm m p) :
    eucR m p q h α 0 = 0 := by
  induction m generalizing p q with
  | zero => exact eucR_zero_eq_zero h α 0
  | succ m ih =>
    rw [eucR_succ_def]
    have hF0 : eucF (m + 1) p q h α 0 = 0 := by
      dsimp only [eucF, euclideanSimplexIntegral]
      have h0 : ∀ x, eucAltDomCast h (eucWedge (α x) (0 : (Fin (m + 1) → ℝ) [⋀^Fin q]→L[ℝ] ℂ))
          (fun j ↦ Pi.single j (1 : ℝ)) = 0 := fun x ↦ by
        rw [eucWedge_zero_right, map_zero]; rfl
      simp [h0]
    have hG0 : eucG (m + 1) p q h α 0 = 0 := by
      dsimp only [eucG]
      have h1 :
          euclideanSimplexIntegral q (pullbackAff (awBackTo h) (0 : EucForm (m + 1) q)) = 0 := by
        cases q with
        | zero => rfl
        | succ q' =>
          dsimp [euclideanSimplexIntegral, pullbackAff]
          simp
      rw [h1, mul_zero]
    have hH0 : ∀ i : Fin (m + 2),
        eucH m p q h (pullbackAff (SimplexCategory.δ i) α)
          (pullbackAff (SimplexCategory.δ i) 0) = 0 := fun i ↦ by
      have hp0 : pullbackAff (SimplexCategory.δ i) (0 : EucForm (m + 1) q) = 0 := by
        funext x; ext v; rfl
      rw [hp0]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [eucH_zero_succ_def, eucCartanH_zero_form]
          exact ih (by omega) _
      | succ p' =>
        rw [eucH_succ_left_def]
        exact ih (by omega) _
    rw [hF0, hG0, sub_zero]
    simp [hH0]

private lemma eucH_zero_right {m p q : ℕ} (h : p + q = m + 1) (α : EucForm m p) :
    eucH m p q h α 0 = 0 := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [eucH_zero_succ_def, eucCartanH_zero_form]
      exact eucR_zero_right (by omega) _
  | succ p' =>
    rw [eucH_succ_left_def]
    exact eucR_zero_right (by omega) _

-- Additivity on `ContDiffOn ℝ ∞` forms over convex open `U ⊇ stdEuclideanSimplex m`:

private lemma euclideanSimplexIntegral_add {k : ℕ} {U : Set (Fin k → ℝ)}
    (hsub : stdEuclideanSimplex k ⊆ U) {α₁ α₂ : EucForm k k}
    (h₁ : ContDiffOn ℝ ∞ α₁ U) (h₂ : ContDiffOn ℝ ∞ α₂ U) :
    euclideanSimplexIntegral k (α₁ + α₂) =
      euclideanSimplexIntegral k α₁ + euclideanSimplexIntegral k α₂ := by
  cases k with
  | zero => rfl
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    have hint : ∀ (α : EucForm (m + 1) (m + 1)), ContDiffOn ℝ ∞ α U →
        IntegrableOn (fun x ↦ α x (fun j ↦ Pi.single j (1 : ℝ)))
          (stdEuclideanSimplex (m + 1)) volume := fun α hα ↦
      (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
        (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn hα).continuousOn.mono
        hsub).integrableOn_compact (isCompact_stdEuclideanSimplex (m + 1))
    exact MeasureTheory.integral_add (hint α₁ h₁) (hint α₂ h₂)

private lemma eucF_add_left {m p q : ℕ} (h : p + q = m) {U : Set (Fin m → ℝ)}
    (hsub : stdEuclideanSimplex m ⊆ U) {α₁ α₂ : EucForm m p} {β : EucForm m q}
    (h₁ : ContDiffOn ℝ ∞ α₁ U) (h₂ : ContDiffOn ℝ ∞ α₂ U) (hβ : ContDiffOn ℝ ∞ β U) :
    eucF m p q h (α₁ + α₂) β = eucF m p q h α₁ β + eucF m p q h α₂ β := by
  have hfun : (fun x ↦ eucAltDomCast h (eucWedge ((α₁ + α₂) x) (β x))) =
      (fun x ↦ eucAltDomCast h (eucWedge (α₁ x) (β x))) +
      (fun x ↦ eucAltDomCast h (eucWedge (α₂ x) (β x))) := by
    funext x; simp only [Pi.add_apply, eucWedge_add_left, map_add]
  dsimp only [eucF]
  rw [hfun]
  exact euclideanSimplexIntegral_add hsub
    (((eucAltDomCast h).contDiff.comp_contDiffOn (contDiffOn_eucWedge h₁ hβ)).congr fun _ _ ↦ rfl)
    (((eucAltDomCast h).contDiff.comp_contDiffOn (contDiffOn_eucWedge h₂ hβ)).congr fun _ _ ↦ rfl)

private lemma eucF_add_right {m p q : ℕ} (h : p + q = m) {U : Set (Fin m → ℝ)}
    (hsub : stdEuclideanSimplex m ⊆ U) {α : EucForm m p} {β₁ β₂ : EucForm m q}
    (hα : ContDiffOn ℝ ∞ α U) (h₁ : ContDiffOn ℝ ∞ β₁ U) (h₂ : ContDiffOn ℝ ∞ β₂ U) :
    eucF m p q h α (β₁ + β₂) = eucF m p q h α β₁ + eucF m p q h α β₂ := by
  have hfun : (fun x ↦ eucAltDomCast h (eucWedge (α x) ((β₁ + β₂) x))) =
      (fun x ↦ eucAltDomCast h (eucWedge (α x) (β₁ x))) +
      (fun x ↦ eucAltDomCast h (eucWedge (α x) (β₂ x))) := by
    funext x; simp only [Pi.add_apply, eucWedge_add_right, map_add]
  dsimp only [eucF]
  rw [hfun]
  exact euclideanSimplexIntegral_add hsub
    (((eucAltDomCast h).contDiff.comp_contDiffOn (contDiffOn_eucWedge hα h₁)).congr fun _ _ ↦ rfl)
    (((eucAltDomCast h).contDiff.comp_contDiffOn (contDiffOn_eucWedge hα h₂)).congr fun _ _ ↦ rfl)

private lemma eucG_add_left {m p q : ℕ} (h : p + q = m) {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex m ⊆ U) {α₁ α₂ : EucForm m p} {β : EucForm m q}
    (h₁ : ContDiffOn ℝ ∞ α₁ U) (h₂ : ContDiffOn ℝ ∞ α₂ U) :
    eucG m p q h (α₁ + α₂) β = eucG m p q h α₁ β + eucG m p q h α₂ β := by
  dsimp only [eucG]
  have hpb : pullbackAff (awFrontTo h) (α₁ + α₂) =
      pullbackAff (awFrontTo h) α₁ + pullbackAff (awFrontTo h) α₂ := by
    funext x; ext v; rfl
  have hsub' : stdEuclideanSimplex p ⊆ simplexAffineMap (awFrontTo h) ⁻¹' U :=
    fun x hx ↦ hsub (simplexAffineMap_mapsTo (awFrontTo h) hx)
  rw [hpb, euclideanSimplexIntegral_add hsub'
    (contDiffOn_pullbackAff (awFrontTo h) hU h₁)
    (contDiffOn_pullbackAff (awFrontTo h) hU h₂), add_mul]

private lemma eucG_add_right {m p q : ℕ} (h : p + q = m) {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex m ⊆ U) {α : EucForm m p} {β₁ β₂ : EucForm m q}
    (h₁ : ContDiffOn ℝ ∞ β₁ U) (h₂ : ContDiffOn ℝ ∞ β₂ U) :
    eucG m p q h α (β₁ + β₂) = eucG m p q h α β₁ + eucG m p q h α β₂ := by
  dsimp only [eucG]
  have hpb : pullbackAff (awBackTo h) (β₁ + β₂) =
      pullbackAff (awBackTo h) β₁ + pullbackAff (awBackTo h) β₂ := by
    funext x; ext v; rfl
  have hsub' : stdEuclideanSimplex q ⊆ simplexAffineMap (awBackTo h) ⁻¹' U :=
    fun x hx ↦ hsub (simplexAffineMap_mapsTo (awBackTo h) hx)
  rw [hpb, euclideanSimplexIntegral_add hsub'
    (contDiffOn_pullbackAff (awBackTo h) hU h₁)
    (contDiffOn_pullbackAff (awBackTo h) hU h₂), mul_add]

private theorem eucRH_add (m : ℕ) :
    (∀ (p q : ℕ) (h : p + q = m) (U : Set (Fin m → ℝ)),
      IsOpen U → Convex ℝ U → stdEuclideanSimplex m ⊆ U →
      (∀ (α₁ α₂ : EucForm m p) (β : EucForm m q),
        ContDiffOn ℝ ∞ α₁ U → ContDiffOn ℝ ∞ α₂ U → ContDiffOn ℝ ∞ β U →
        eucR m p q h (α₁ + α₂) β = eucR m p q h α₁ β + eucR m p q h α₂ β) ∧
      (∀ (α : EucForm m p) (β₁ β₂ : EucForm m q),
        ContDiffOn ℝ ∞ α U → ContDiffOn ℝ ∞ β₁ U → ContDiffOn ℝ ∞ β₂ U →
        eucR m p q h α (β₁ + β₂) = eucR m p q h α β₁ + eucR m p q h α β₂)) ∧
    (∀ (p q : ℕ) (h : p + q = m + 1) (U : Set (Fin m → ℝ)),
      IsOpen U → Convex ℝ U → stdEuclideanSimplex m ⊆ U →
      (∀ (α₁ α₂ : EucForm m p) (β : EucForm m q),
        ContDiffOn ℝ ∞ α₁ U → ContDiffOn ℝ ∞ α₂ U → ContDiffOn ℝ ∞ β U →
        eucH m p q h (α₁ + α₂) β = eucH m p q h α₁ β + eucH m p q h α₂ β) ∧
      (∀ (α : EucForm m p) (β₁ β₂ : EucForm m q),
        ContDiffOn ℝ ∞ α U → ContDiffOn ℝ ∞ β₁ U → ContDiffOn ℝ ∞ β₂ U →
        eucH m p q h α (β₁ + β₂) = eucH m p q h α β₁ + eucH m p q h α β₂)) := by
  induction m with
  | zero =>
    refine ⟨fun p q h _ _ _ _ ↦
      ⟨fun _ _ _ _ _ _ ↦ by simp [eucR_zero_eq_zero],
       fun _ _ _ _ _ _ ↦ by simp [eucR_zero_eq_zero]⟩,
      fun p q h _ _ _ _ ↦ ⟨fun α₁ α₂ β _ _ _ ↦ ?_, fun α β₁ β₂ _ _ _ ↦ ?_⟩⟩
    · cases p with
      | zero => cases q with
        | zero => omega
        | succ q' => simp [eucH_zero_succ_def, eucR_zero_eq_zero]
      | succ p' => simp [eucH_succ_left_def, eucR_zero_eq_zero]
    · cases p with
      | zero => cases q with
        | zero => omega
        | succ q' => simp [eucH_zero_succ_def, eucR_zero_eq_zero]
      | succ p' => simp [eucH_succ_left_def, eucR_zero_eq_zero]
  | succ m ih =>
    have hR : ∀ (p q : ℕ) (h : p + q = m + 1) (U : Set (Fin (m + 1) → ℝ)),
        IsOpen U → Convex ℝ U → stdEuclideanSimplex (m + 1) ⊆ U →
        (∀ (α₁ α₂ : EucForm (m + 1) p) (β : EucForm (m + 1) q),
          ContDiffOn ℝ ∞ α₁ U → ContDiffOn ℝ ∞ α₂ U → ContDiffOn ℝ ∞ β U →
          eucR (m + 1) p q h (α₁ + α₂) β = eucR (m + 1) p q h α₁ β + eucR (m + 1) p q h α₂ β) ∧
        (∀ (α : EucForm (m + 1) p) (β₁ β₂ : EucForm (m + 1) q),
          ContDiffOn ℝ ∞ α U → ContDiffOn ℝ ∞ β₁ U → ContDiffOn ℝ ∞ β₂ U →
          eucR (m + 1) p q h α (β₁ + β₂) = eucR (m + 1) p q h α β₁ + eucR (m + 1) p q h α β₂) := by
      intro p q h U hU hconv hsub
      constructor
      · intro α₁ α₂ β h₁ h₂ hβ
        rw [eucR_succ_def, eucR_succ_def, eucR_succ_def,
          eucF_add_left h hsub h₁ h₂ hβ, eucG_add_left h hU hsub h₁ h₂]
        have hsum :
            ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m p q h (pullbackAff (SimplexCategory.δ i) (α₁ + α₂))
                (pullbackAff (SimplexCategory.δ i) β) =
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m p q h (pullbackAff (SimplexCategory.δ i) α₁)
                (pullbackAff (SimplexCategory.δ i) β)) +
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m p q h (pullbackAff (SimplexCategory.δ i) α₂)
                (pullbackAff (SimplexCategory.δ i) β)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpb : pullbackAff (SimplexCategory.δ i) (α₁ + α₂) =
              pullbackAff (SimplexCategory.δ i) α₁ + pullbackAff (SimplexCategory.δ i) α₂ := by
            funext x; ext v; rfl
          rw [hpb, (ih.2 p q h (simplexAffineMap (SimplexCategory.δ i) ⁻¹' U)
            (hU.preimage (contDiff_simplexAffineMap _).continuous)
            (convex_preimage_simplexAffineMap _ hconv)
            (fun x hx ↦ hsub (simplexAffineMap_mapsTo _ hx))).1 _ _ _
            (contDiffOn_pullbackAff _ hU h₁) (contDiffOn_pullbackAff _ hU h₂)
            (contDiffOn_pullbackAff _ hU hβ), mul_add]
        rw [hsum]; ring
      · intro α β₁ β₂ hα h₁ h₂
        rw [eucR_succ_def, eucR_succ_def, eucR_succ_def,
          eucF_add_right h hsub hα h₁ h₂, eucG_add_right h hU hsub h₁ h₂]
        have hsum :
            ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m p q h (pullbackAff (SimplexCategory.δ i) α)
                (pullbackAff (SimplexCategory.δ i) (β₁ + β₂)) =
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m p q h (pullbackAff (SimplexCategory.δ i) α)
                (pullbackAff (SimplexCategory.δ i) β₁)) +
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m p q h (pullbackAff (SimplexCategory.δ i) α)
                (pullbackAff (SimplexCategory.δ i) β₂)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpb : pullbackAff (SimplexCategory.δ i) (β₁ + β₂) =
              pullbackAff (SimplexCategory.δ i) β₁ + pullbackAff (SimplexCategory.δ i) β₂ := by
            funext x; ext v; rfl
          rw [hpb, (ih.2 p q h (simplexAffineMap (SimplexCategory.δ i) ⁻¹' U)
            (hU.preimage (contDiff_simplexAffineMap _).continuous)
            (convex_preimage_simplexAffineMap _ hconv)
            (fun x hx ↦ hsub (simplexAffineMap_mapsTo _ hx))).2 _ _ _
            (contDiffOn_pullbackAff _ hU hα) (contDiffOn_pullbackAff _ hU h₁)
            (contDiffOn_pullbackAff _ hU h₂), mul_add]
        rw [hsum]; ring
    refine ⟨hR, fun p q h U hU hconv hsub ↦ ⟨fun α₁ α₂ β h₁ h₂ hβ ↦ ?_, fun α β₁ β₂ hα h₁ h₂ ↦ ?_⟩⟩
    · have h0U : (0 : Fin (m + 1) → ℝ) ∈ U := hsub (zero_mem_stdEuclideanSimplex (m + 1))
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [eucH_zero_succ_def, eucH_zero_succ_def, eucH_zero_succ_def]
          have he : eucEvalZero (m + 1) (α₁ + α₂) =
              eucEvalZero (m + 1) α₁ + eucEvalZero (m + 1) α₂ := rfl
          rw [he]
          exact (hR 0 q' (by omega) U hU hconv hsub).1 _ _ _ contDiffOn_const contDiffOn_const
            (contDiffOn_eucCartanH hU hconv h0U hβ)
      | succ p' =>
        rw [eucH_succ_left_def, eucH_succ_left_def, eucH_succ_left_def]
        rw [(eucRH_congr (m + 1)).1 p' q (by omega)
          (eucCartanH (m + 1) p' (α₁ + α₂))
          (eucCartanH (m + 1) p' α₁ + eucCartanH (m + 1) p' α₂) β β
          (fun x hx ↦ eucCartanH_add_on hconv h0U h₁ h₂ (hsub hx)) (fun _ _ ↦ rfl)]
        exact (hR p' q (by omega) U hU hconv hsub).1 _ _ _
          (contDiffOn_eucCartanH hU hconv h0U h₁) (contDiffOn_eucCartanH hU hconv h0U h₂) hβ
    · have h0U : (0 : Fin (m + 1) → ℝ) ∈ U := hsub (zero_mem_stdEuclideanSimplex (m + 1))
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [eucH_zero_succ_def, eucH_zero_succ_def, eucH_zero_succ_def]
          rw [(eucRH_congr (m + 1)).1 0 q' (by omega)
            (eucEvalZero (m + 1) α) (eucEvalZero (m + 1) α)
            (eucCartanH (m + 1) q' (β₁ + β₂))
            (eucCartanH (m + 1) q' β₁ + eucCartanH (m + 1) q' β₂)
            (fun _ _ ↦ rfl) (fun x hx ↦ eucCartanH_add_on hconv h0U h₁ h₂ (hsub hx))]
          exact (hR 0 q' (by omega) U hU hconv hsub).2 _ _ _ contDiffOn_const
            (contDiffOn_eucCartanH hU hconv h0U h₁) (contDiffOn_eucCartanH hU hconv h0U h₂)
      | succ p' =>
        rw [eucH_succ_left_def, eucH_succ_left_def, eucH_succ_left_def]
        exact (hR p' q (by omega) U hU hconv hsub).2 _ _ _
          (contDiffOn_eucCartanH hU hconv h0U hα) h₁ h₂

private lemma eucR_sub_left {m p q : ℕ} (h : p + q = m) {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hsub : stdEuclideanSimplex m ⊆ U)
    {α₁ α₂ : EucForm m p} {β : EucForm m q}
    (h₁ : ContDiffOn ℝ ∞ α₁ U) (h₂ : ContDiffOn ℝ ∞ α₂ U) (hβ : ContDiffOn ℝ ∞ β U) :
    eucR m p q h (α₁ - α₂) β = eucR m p q h α₁ β - eucR m p q h α₂ β := by
  have hadd := (eucRH_add m).1 p q h U hU hconv hsub |>.1 (α₁ - α₂) α₂ β (h₁.sub h₂) h₂ hβ
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

private lemma eucR_sub_right {m p q : ℕ} (h : p + q = m) {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hsub : stdEuclideanSimplex m ⊆ U)
    {α : EucForm m p} {β₁ β₂ : EucForm m q}
    (hα : ContDiffOn ℝ ∞ α U) (h₁ : ContDiffOn ℝ ∞ β₁ U) (h₂ : ContDiffOn ℝ ∞ β₂ U) :
    eucR m p q h α (β₁ - β₂) = eucR m p q h α β₁ - eucR m p q h α β₂ := by
  have hadd := (eucRH_add m).1 p q h U hU hconv hsub |>.2 α (β₁ - β₂) β₂ hα (h₁.sub h₂) h₂
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

-- Stokes / Cocycle identities for `eucF`, `eucG`, and double boundary cancellation `d² = 0`:

private lemma eucF_stokes_leibniz {m a b : ℕ} (h : a + b = m) {U : Set (Fin (m + 1) → ℝ)}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex (m + 1) ⊆ U)
    {γ : EucForm (m + 1) a} {η : EucForm (m + 1) b}
    (hγ : ContDiffOn ℝ ∞ γ U) (hη : ContDiffOn ℝ ∞ η U) :
    eucF (m + 1) (a + 1) b (by omega) (extDeriv γ) η +
        ((-1 : ℂ) ^ a) * eucF (m + 1) a (b + 1) (by omega) γ (extDeriv η) =
      ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
        eucF m a b h (pullbackAff (SimplexCategory.δ i) γ)
          (pullbackAff (SimplexCategory.δ i) η) := by
  let ηW : EucForm (m + 1) m := fun x ↦ eucAltDomCast h (eucWedge (γ x) (η x))
  have hηW_cd : ContDiffOn ℝ ∞ ηW U :=
    ((eucAltDomCast h).contDiff.comp_contDiffOn (contDiffOn_eucWedge hγ hη)).congr fun _ _ ↦ rfl
  have hst := euclidean_simplex_stokes hU hsub hηW_cd
  have hLHS_st :
      ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
        eucF m a b h (pullbackAff (SimplexCategory.δ i) γ)
          (pullbackAff (SimplexCategory.δ i) η) =
      euclideanSimplexIntegral (m + 1) (extDeriv ηW) := by
    rw [← hst]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    refine euclideanSimplexIntegral_congr fun x _ ↦ ?_
    dsimp only [ηW, pullbackAff, faceEmbed]
    rw [eucAltDomCast_compCLM, eucWedge_compCLM]
  rw [hLHS_st]
  have hdηW_pt : ∀ x ∈ U,
      extDeriv ηW x =
        eucAltDomCast (show (a + 1) + b = m + 1 by omega) (eucWedge (extDeriv γ x) (η x)) +
        ((-1 : ℂ) ^ a) •
          eucAltDomCast (show a + (b + 1) = m + 1 by omega) (eucWedge (γ x) (extDeriv η x)) := by
    intro x hx
    have hd1 : DifferentiableAt ℝ γ x := (hγ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ η x := (hη.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hW_diff : DifferentiableAt ℝ (fun y ↦ eucWedge (γ y) (η y)) x :=
      ((eucWedgeCLM (Fin (m + 1) → ℝ) a b).differentiableAt.comp x hd1).clm_apply hd2
    have hcast_ext : extDeriv ηW x =
        eucAltDomCast (congrArg (· + 1) h) (extDeriv (fun y ↦ eucWedge (γ y) (η y)) x) := by
      ext v
      rw [extDeriv, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        eucAltDomCast_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      have hfd : fderiv ℝ ηW x = (eucAltDomCast h).toContinuousLinearMap.comp
          (fderiv ℝ (fun y ↦ eucWedge (γ y) (η y)) x) :=
        ((eucAltDomCast h).toContinuousLinearMap.hasFDerivAt.comp x hW_diff.hasFDerivAt).fderiv
      rw [hfd]
      refine (Fintype.sum_equiv (finCongr (congrArg (· + 1) h)) _ _ fun i ↦ ?_).symm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        eucAltDomCast_apply, finCongr_apply, Fin.val_cast]
      congr 2; funext j
      simp only [Fin.removeNth, Function.comp_apply, finCongr_apply]
      congr 1
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_cast, Fin.val_castSucc]
      split_ifs <;> (apply Fin.ext; simp)
    rw [hcast_ext, extDeriv_eucWedge hd1 hd2, map_add, eucAltDomCast_smul_complex]
    congr 1
  have hγ_d_cd : ContDiffOn ℝ ∞ (extDeriv γ) U :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (m + 1) → ℝ)
      ℂ).contDiff.comp_contDiffOn
      ((hγ.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm)).congr fun _ _ ↦ rfl
  have hη_d_cd : ContDiffOn ℝ ∞ (extDeriv η) U :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (m + 1) → ℝ)
      ℂ).contDiff.comp_contDiffOn
      ((hη.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm)).congr fun _ _ ↦ rfl
  let A : EucForm (m + 1) (m + 1) := fun x ↦
    eucAltDomCast (show (a + 1) + b = m + 1 by omega) (eucWedge (extDeriv γ x) (η x))
  let B : EucForm (m + 1) (m + 1) := fun x ↦
    eucAltDomCast (show a + (b + 1) = m + 1 by omega) (eucWedge (γ x) (extDeriv η x))
  have hA_cd : ContDiffOn ℝ ∞ A U :=
    ((eucAltDomCast (show (a + 1) + b = m + 1 by omega)).contDiff.comp_contDiffOn
      (contDiffOn_eucWedge hγ_d_cd hη)).congr fun _ _ ↦ rfl
  have hB_cd : ContDiffOn ℝ ∞ B U :=
    ((eucAltDomCast (show a + (b + 1) = m + 1 by omega)).contDiff.comp_contDiffOn
      (contDiffOn_eucWedge hγ hη_d_cd)).congr fun _ _ ↦ rfl
  have hB_smul_cd : ContDiffOn ℝ ∞ (((-1 : ℂ) ^ a) • B) U := by
    have hclm : ContDiff ℝ ∞
        (((-1 : ℂ) ^ a) • ContinuousLinearMap.id ℝ
          ((Fin (m + 1) → ℝ) [⋀^Fin (m + 1)]→L[ℝ] ℂ)) := ContinuousLinearMap.contDiff _
    exact (hclm.comp_contDiffOn hB_cd).congr fun _ _ ↦ rfl
  rw [euclideanSimplexIntegral_congr fun x hx ↦ hdηW_pt x (hsub hx)]
  have hsum_fun : (fun x ↦ A x + ((-1 : ℂ) ^ a) • B x) = A + ((-1 : ℂ) ^ a) • B := rfl
  rw [hsum_fun, euclideanSimplexIntegral_add hsub hA_cd hB_smul_cd]
  dsimp only [eucF, A, B]
  congr 1
  dsimp only [euclideanSimplexIntegral]
  rw [← smul_eq_mul, ← MeasureTheory.integral_smul]
  rfl

private lemma eucG_stokes_leibniz {m a b : ℕ} (h : a + b = m) {U : Set (Fin (m + 1) → ℝ)}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex (m + 1) ⊆ U)
    {γ : EucForm (m + 1) a} {η : EucForm (m + 1) b}
    (hγ : ContDiffOn ℝ ∞ γ U) (hη : ContDiffOn ℝ ∞ η U) :
    eucG (m + 1) (a + 1) b (by omega) (extDeriv γ) η +
        ((-1 : ℂ) ^ a) * eucG (m + 1) a (b + 1) (by omega) γ (extDeriv η) =
      ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
        eucG m a b h (pullbackAff (SimplexCategory.δ i) γ)
          (pullbackAff (SimplexCategory.δ i) η) := by
  have hst_γ :
      euclideanSimplexIntegral (a + 1)
          (pullbackAff (awFrontTo (show (a + 1) + b = m + 1 by omega)) (extDeriv γ)) =
        ∑ r : Fin (a + 2), ((-1 : ℂ) ^ r.val) *
          euclideanSimplexIntegral a
            (pullbackAff (SimplexCategory.δ r ≫
              awFrontTo (show (a + 1) + b = m + 1 by omega)) γ) := by
    have hcd := contDiffOn_pullbackAff (awFrontTo (show (a + 1) + b = m + 1 by omega)) hU hγ
    have hst := euclidean_simplex_stokes
      (hU.preimage (contDiff_simplexAffineMap _).continuous)
      (fun x hx ↦ hsub (simplexAffineMap_mapsTo _ hx)) hcd
    have h1 : euclideanSimplexIntegral (a + 1)
          (pullbackAff (awFrontTo (show (a + 1) + b = m + 1 by omega)) (extDeriv γ)) =
        euclideanSimplexIntegral (a + 1)
          (extDeriv (pullbackAff (awFrontTo (show (a + 1) + b = m + 1 by omega)) γ)) :=
      euclideanSimplexIntegral_congr fun x hx ↦
        (extDeriv_pullbackAff _ hU hγ (hsub (simplexAffineMap_mapsTo _ hx))).symm
    rw [h1, ← hst]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    rw [← pullbackAff_comp]
    rfl
  have hst_η :
      euclideanSimplexIntegral (b + 1)
          (pullbackAff (awBackTo (show a + (b + 1) = m + 1 by omega)) (extDeriv η)) =
        ∑ s : Fin (b + 2), ((-1 : ℂ) ^ s.val) *
          euclideanSimplexIntegral b
            (pullbackAff (SimplexCategory.δ s ≫
              awBackTo (show a + (b + 1) = m + 1 by omega)) η) := by
    have hcd := contDiffOn_pullbackAff (awBackTo (show a + (b + 1) = m + 1 by omega)) hU hη
    have hst := euclidean_simplex_stokes
      (hU.preimage (contDiff_simplexAffineMap _).continuous)
      (fun x hx ↦ hsub (simplexAffineMap_mapsTo _ hx)) hcd
    have h1 : euclideanSimplexIntegral (b + 1)
          (pullbackAff (awBackTo (show a + (b + 1) = m + 1 by omega)) (extDeriv η)) =
        euclideanSimplexIntegral (b + 1)
          (extDeriv (pullbackAff (awBackTo (show a + (b + 1) = m + 1 by omega)) η)) :=
      euclideanSimplexIntegral_congr fun x hx ↦
        (extDeriv_pullbackAff _ hU hη (hsub (simplexAffineMap_mapsTo _ hx))).symm
    rw [h1, ← hst]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
    rw [← pullbackAff_comp]
    rfl
  -- Split the RHS sum over `Fin (m + 2)` into `Fin (a + 1) ⊕ Fin (b + 1)`:
  have hRHS_split :
      ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          eucG m a b h (pullbackAff (SimplexCategory.δ i) γ)
            (pullbackAff (SimplexCategory.δ i) η) =
        (∑ r : Fin (a + 1), ((-1 : ℂ) ^ r.val) *
          eucG m a b h (pullbackAff (SimplexCategory.δ ⟨r.val, by omega⟩) γ)
            (pullbackAff (SimplexCategory.δ ⟨r.val, by omega⟩) η)) +
        (∑ s : Fin (b + 1), ((-1 : ℂ) ^ (a + 1 + s.val)) *
          eucG m a b h (pullbackAff (SimplexCategory.δ ⟨a + 1 + s.val, by omega⟩) γ)
            (pullbackAff (SimplexCategory.δ ⟨a + 1 + s.val, by omega⟩) η)) := by
    let e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
  -- Expand LHS using `hst_γ`, `hst_η`, and the 6 `awFrontTo`/`awBackTo` identities:
  rw [hRHS_split]
  dsimp only [eucG]
  rw [hst_γ, hst_η, Finset.sum_mul, Fin.sum_univ_castSucc, Finset.mul_sum, Finset.mul_sum]
  conv_lhs => arg 2; rw [Fin.sum_univ_succ]
  have h1_sum :
      (∑ r : Fin (a + 1),
        ((-1 : ℂ) ^ r.castSucc.val) *
          euclideanSimplexIntegral a
            (pullbackAff (SimplexCategory.δ r.castSucc ≫
              awFrontTo (show (a + 1) + b = m + 1 by omega)) γ) *
          euclideanSimplexIntegral b
            (pullbackAff (awBackTo (show (a + 1) + b = m + 1 by omega)) η)) =
      ∑ r : Fin (a + 1), ((-1 : ℂ) ^ r.val) *
        (euclideanSimplexIntegral a
          (pullbackAff (awFrontTo h) (pullbackAff (SimplexCategory.δ ⟨r.val, by omega⟩) γ)) *
         euclideanSimplexIntegral b
          (pullbackAff (awBackTo h) (pullbackAff (SimplexCategory.δ ⟨r.val, by omega⟩) η))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pullbackAff_comp, pullbackAff_comp, awFrontTo_comp_δ_le h r, awBackTo_comp_δ_le h r,
      Fin.val_castSucc]
    ring
  have h2_sum :
      (∑ s : Fin (b + 1),
        ((-1 : ℂ) ^ a) *
          (euclideanSimplexIntegral a
            (pullbackAff (awFrontTo (show a + (b + 1) = m + 1 by omega)) γ) *
           (((-1 : ℂ) ^ s.succ.val) *
            euclideanSimplexIntegral b
              (pullbackAff (SimplexCategory.δ s.succ ≫
                awBackTo (show a + (b + 1) = m + 1 by omega)) η)))) =
      ∑ s : Fin (b + 1), ((-1 : ℂ) ^ (a + 1 + s.val)) *
        (euclideanSimplexIntegral a
          (pullbackAff (awFrontTo h)
            (pullbackAff (SimplexCategory.δ ⟨a + 1 + s.val, by omega⟩) γ)) *
         euclideanSimplexIntegral b
          (pullbackAff (awBackTo h)
            (pullbackAff (SimplexCategory.δ ⟨a + 1 + s.val, by omega⟩) η))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pullbackAff_comp, pullbackAff_comp, awFrontTo_comp_δ_gt h s, awBackTo_comp_δ_gt h s,
      Fin.val_succ, pow_add, pow_add, pow_one]
    ring
  rw [h1_sum, h2_sum, awMiddleTo_front h, awMiddleTo_back h, Fin.val_last, Fin.val_zero,
    pow_zero, one_mul]
  have hcancel : ((-1 : ℂ) ^ (a + 1)) + ((-1 : ℂ) ^ a) = 0 := by rw [pow_succ]; ring
  linear_combination
    (euclideanSimplexIntegral a (pullbackAff (awFrontTo (show a + (b + 1) = m + 1 by omega)) γ) *
     euclideanSimplexIntegral b (pullbackAff (awBackTo (show (a + 1) + b = m + 1 by omega)) η)) *
      hcancel

private lemma euc_simplicial_d_sq_zero {m a b : ℕ} (h : a + b = m + 1)
    (γ : EucForm (m + 2) a) (η : EucForm (m + 2) b) :
    ∑ i : Fin (m + 3), ((-1 : ℂ) ^ i.val) *
        (∑ j : Fin (m + 2), ((-1 : ℂ) ^ j.val) *
          eucH m a b h
            (pullbackAff (SimplexCategory.δ j) (pullbackAff (SimplexCategory.δ i) γ))
            (pullbackAff (SimplexCategory.δ j) (pullbackAff (SimplexCategory.δ i) η))) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let S₁ : Finset (Fin (m + 3) × Fin (m + 2)) := Finset.univ.filter (fun p ↦ p.2.val < p.1.val)
  let S₂ : Finset (Fin (m + 3) × Fin (m + 2)) := Finset.univ.filter (fun p ↦ p.1.val ≤ p.2.val)
  have hpart : (Finset.univ : Finset (Fin (m + 3) × Fin (m + 2))) = S₁ ∪ S₂ := by
    ext p; simp [S₁, S₂]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hneg :
      ∑ p ∈ S₁, ((-1 : ℂ) ^ p.1.val) * (((-1 : ℂ) ^ p.2.val) *
          eucH m a b h
            (pullbackAff (SimplexCategory.δ p.2) (pullbackAff (SimplexCategory.δ p.1) γ))
            (pullbackAff (SimplexCategory.δ p.2) (pullbackAff (SimplexCategory.δ p.1) η))) =
      -∑ q ∈ S₂, ((-1 : ℂ) ^ q.1.val) * (((-1 : ℂ) ^ q.2.val) *
          eucH m a b h
            (pullbackAff (SimplexCategory.δ q.2) (pullbackAff (SimplexCategory.δ q.1) γ))
            (pullbackAff (SimplexCategory.δ q.2) (pullbackAff (SimplexCategory.δ q.1) η))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p : Fin (m + 3) × Fin (m + 2)) (hp : p ∈ S₁) ↦
        (p.2.castSucc, ⟨p.1.val - 1, by
          have := (Finset.mem_filter.mp hp).2; have := p.1.isLt; omega⟩))
      (fun p hp ↦ by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hp ⊢
        omega)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        simp only [Prod.mk.injEq] at hEq
        have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2
        have hv1 : p₁.1.val - 1 = p₂.1.val - 1 := congrArg Fin.val hEq.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.castSucc_injective _ hEq.1))
      (fun q hq ↦ by
        have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
        refine ⟨(q.2.succ, ⟨q.1.val, lt_of_le_of_lt hle q.2.isLt⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
        · ext <;> simp)
      (fun p hp ↦ ?_)
    have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
    let j' : Fin (m + 2) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
    have hp1 : p.1 = j'.succ := Fin.ext (by dsimp [j']; omega)
    have hle : p.2 ≤ j' := by change p.2.val ≤ p.1.val - 1; omega
    have hδ : SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 =
        SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc := by
      rw [hp1]; exact SimplexCategory.δ_comp_δ hle
    simp only [pullbackAff_comp, hδ]
    have hval : p.1.val = j'.val + 1 := by simp [hp1]
    change ((-1 : ℂ) ^ p.1.val) * (((-1 : ℂ) ^ p.2.val) *
        eucH m a b h
          (pullbackAff (SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc) γ)
          (pullbackAff (SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc) η)) =
      -(((-1 : ℂ) ^ p.2.castSucc.val) * (((-1 : ℂ) ^ j'.val) *
        eucH m a b h
          (pullbackAff (SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc) γ)
          (pullbackAff (SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc) η)))
    rw [hval, Fin.val_castSucc, pow_succ]
    ring
  rw [hneg, neg_add_cancel]

/-- **MASTER EUCLIDEAN ACYCLIC-MODELS HOMOTOPY IDENTITY**:
For EVERY simplex dimension `m : ℕ`, EVERY `p q : ℕ` with `p + q = m`, EVERY convex open
neighborhood `U ⊇ stdEuclideanSimplex m`, and ALL `C^∞` forms `α, β` on `U`:
`eucR m p q h α β = eucH m (p + 1) q _ (dα) β + (-1)^p · eucH m p (q + 1) _ α (dβ)`! -/
private theorem eucR_eq_homotopy (m : ℕ) :
    ∀ (p q : ℕ) (h : p + q = m) (U : Set (Fin m → ℝ)),
      IsOpen U → Convex ℝ U → stdEuclideanSimplex m ⊆ U →
      ∀ (α : EucForm m p) (β : EucForm m q),
        ContDiffOn ℝ ∞ α U → ContDiffOn ℝ ∞ β U →
        eucR m p q h α β =
          eucH m (p + 1) q (by omega) (extDeriv α) β +
            ((-1 : ℂ) ^ p) * eucH m p (q + 1) (by omega) α (extDeriv β) := by
  induction m with
  | zero =>
    intro p q h _ _ _ _ α β _ _
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [eucR_zero_eq_zero, eucH_succ_left_def, eucH_zero_succ_def,
      eucR_zero_eq_zero, eucR_zero_eq_zero]
    simp
  | succ m ih =>
    -- First establish the `R`-cocycle identity at dimension `m + 1`:
    have hcocycle : ∀ (a b : ℕ) (hab : a + b = m) (U : Set (Fin (m + 1) → ℝ)),
        IsOpen U → Convex ℝ U → stdEuclideanSimplex (m + 1) ⊆ U →
        ∀ (γ : EucForm (m + 1) a) (η : EucForm (m + 1) b),
          ContDiffOn ℝ ∞ γ U → ContDiffOn ℝ ∞ η U →
          eucR (m + 1) (a + 1) b (by omega) (extDeriv γ) η +
            ((-1 : ℂ) ^ a) * eucR (m + 1) a (b + 1) (by omega) γ (extDeriv η) = 0 := by
      intro a b hab U hU hconv hsub γ η hγ hη
      rw [eucR_succ_def, eucR_succ_def]
      have hF := eucF_stokes_leibniz hab hU hsub hγ hη
      have hG := eucG_stokes_leibniz hab hU hsub hγ hη
      have hH_comb :
          (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucH m (a + 1) b (by omega)
                (pullbackAff (SimplexCategory.δ i) (extDeriv γ))
                (pullbackAff (SimplexCategory.δ i) η)) +
            ((-1 : ℂ) ^ a) *
              (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
                eucH m a (b + 1) (by omega)
                  (pullbackAff (SimplexCategory.δ i) γ)
                  (pullbackAff (SimplexCategory.δ i) (extDeriv η))) =
          ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
            eucR m a b hab (pullbackAff (SimplexCategory.δ i) γ)
              (pullbackAff (SimplexCategory.δ i) η) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hUi_open : IsOpen (simplexAffineMap (SimplexCategory.δ i) ⁻¹' U) :=
          hU.preimage (contDiff_simplexAffineMap _).continuous
        have hUi_conv : Convex ℝ (simplexAffineMap (SimplexCategory.δ i) ⁻¹' U) :=
          convex_preimage_simplexAffineMap _ hconv
        have hUi_sub : stdEuclideanSimplex m ⊆ simplexAffineMap (SimplexCategory.δ i) ⁻¹' U :=
          fun x hx ↦ hsub (simplexAffineMap_mapsTo _ hx)
        have hIH := ih a b hab _ hUi_open hUi_conv hUi_sub
          (pullbackAff (SimplexCategory.δ i) γ) (pullbackAff (SimplexCategory.δ i) η)
          (contDiffOn_pullbackAff _ hU hγ) (contDiffOn_pullbackAff _ hU hη)
        have h1 : eucH m (a + 1) b (by omega)
              (pullbackAff (SimplexCategory.δ i) (extDeriv γ))
              (pullbackAff (SimplexCategory.δ i) η) =
            eucH m (a + 1) b (by omega)
              (extDeriv (pullbackAff (SimplexCategory.δ i) γ))
              (pullbackAff (SimplexCategory.δ i) η) :=
          (eucRH_congr m).2 (a + 1) b (by omega) _ _ _ _
            (fun x hx ↦ (extDeriv_pullbackAff _ hU hγ (hUi_sub hx)).symm) (fun _ _ ↦ rfl)
        have h2 : eucH m a (b + 1) (by omega)
              (pullbackAff (SimplexCategory.δ i) γ)
              (pullbackAff (SimplexCategory.δ i) (extDeriv η)) =
            eucH m a (b + 1) (by omega)
              (pullbackAff (SimplexCategory.δ i) γ)
              (extDeriv (pullbackAff (SimplexCategory.δ i) η)) :=
          (eucRH_congr m).2 a (b + 1) (by omega) _ _ _ _
            (fun _ _ ↦ rfl) (fun x hx ↦ (extDeriv_pullbackAff _ hU hη (hUi_sub hx)).symm)
        rw [h1, h2, hIH]; ring
      have hcomb :
          (eucF (m + 1) (a + 1) b (by omega) (extDeriv γ) η -
            eucG (m + 1) (a + 1) b (by omega) (extDeriv γ) η -
              ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
                eucH m (a + 1) b (by omega)
                  (pullbackAff (SimplexCategory.δ i) (extDeriv γ))
                  (pullbackAff (SimplexCategory.δ i) η)) +
          ((-1 : ℂ) ^ a) *
            (eucF (m + 1) a (b + 1) (by omega) γ (extDeriv η) -
              eucG (m + 1) a (b + 1) (by omega) γ (extDeriv η) -
                ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
                  eucH m a (b + 1) (by omega)
                    (pullbackAff (SimplexCategory.δ i) γ)
                    (pullbackAff (SimplexCategory.δ i) (extDeriv η))) =
          ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
            (eucF m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η) -
              eucG m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η) -
              eucR m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η)) := by
        have hRHS_eq :
            ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              (eucF m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                  (pullbackAff (SimplexCategory.δ i) η) -
                eucG m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                  (pullbackAff (SimplexCategory.δ i) η) -
                eucR m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                  (pullbackAff (SimplexCategory.δ i) η)) =
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucF m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η)) -
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucG m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η)) -
            (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
              eucR m a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hRHS_eq, ← hF, ← hG, ← hH_comb]
        ring
      rw [hcomb]
      cases m with
      | zero =>
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [eucR_zero_def]; ring
      | succ m' =>
        have hsimp : ∀ i : Fin (m' + 3),
            eucF (m' + 1) a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η) -
              eucG (m' + 1) a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η) -
              eucR (m' + 1) a b hab (pullbackAff (SimplexCategory.δ i) γ)
                (pullbackAff (SimplexCategory.δ i) η) =
            ∑ j : Fin (m' + 2), ((-1 : ℂ) ^ j.val) *
              eucH m' a b hab
                (pullbackAff (SimplexCategory.δ j) (pullbackAff (SimplexCategory.δ i) γ))
                (pullbackAff (SimplexCategory.δ j) (pullbackAff (SimplexCategory.δ i) η)) :=
          fun i ↦ by rw [eucR_succ_def]; ring
        simp_rw [hsimp]
        exact euc_simplicial_d_sq_zero hab γ η
    -- Now prove the homotopy identity at `m + 1` by splitting `p = 0` vs `p = p' + 1`:
    intro p q h U hU hconv hsub α β hα hβ
    have h0U : (0 : Fin (m + 1) → ℝ) ∈ U := hsub (zero_mem_stdEuclideanSimplex (m + 1))
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        rw [eucH_succ_left_def, eucH_zero_succ_def]
        have hKα : ∀ x ∈ stdEuclideanSimplex (m + 1),
            eucCartanH (m + 1) 0 (extDeriv α) x = (α - eucEvalZero (m + 1) α) x := fun x hx ↦
          eucCartanH_zero_extDeriv hU hconv h0U hα (hsub hx)
        have hKβ : ∀ x ∈ stdEuclideanSimplex (m + 1),
            eucCartanH (m + 1) (q' + 1) (extDeriv β) x =
              (β - extDeriv (eucCartanH (m + 1) q' β)) x := fun x hx ↦ by
          have hm := eucCartanH_succ_magic hU hconv h0U hβ (hsub hx)
          exact eq_sub_of_add_eq' hm
        have hKβ_cd : ContDiffOn ℝ ∞ (eucCartanH (m + 1) q' β) U :=
          contDiffOn_eucCartanH hU hconv h0U hβ
        have hdKβ_cd : ContDiffOn ℝ ∞ (extDeriv (eucCartanH (m + 1) q' β)) U :=
          ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (m + 1) → ℝ)
            ℂ).contDiff.comp_contDiffOn
            ((hKβ_cd.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
              (fderivWithin_of_isOpen hU hy).symm)).congr fun _ _ ↦ rfl
        have hα0_cd : ContDiffOn ℝ ∞ (eucEvalZero (m + 1) α) U := contDiffOn_const
        rw [(eucRH_congr (m + 1)).1 0 (q' + 1) h _ _ _ _ hKα (fun _ _ ↦ rfl),
          (eucRH_congr (m + 1)).1 0 (q' + 1) h _ _ _ _ (fun _ _ ↦ rfl) hKβ,
          eucR_sub_left h hU hconv hsub hα hα0_cd hβ,
          eucR_sub_right h hU hconv hsub hα0_cd hβ hdKβ_cd]
        have hcoc := hcocycle 0 q' (by omega) U hU hconv hsub
          (eucEvalZero (m + 1) α) (eucCartanH (m + 1) q' β) hα0_cd hKβ_cd
        have hd0 : extDeriv (eucEvalZero (m + 1) α) = 0 := by
          funext x
          have hconst : eucEvalZero (m + 1) α = fun _ ↦ α 0 := rfl
          rw [hconst]
          dsimp [extDeriv]
          rw [fderiv_const_apply]
          ext v; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
        rw [hd0, eucR_zero_left, zero_add, pow_zero, one_mul] at hcoc
        rw [hcoc]; simp
    | succ p' =>
      rw [eucH_succ_left_def, eucH_succ_left_def]
      have hKα_cd : ContDiffOn ℝ ∞ (eucCartanH (m + 1) p' α) U :=
        contDiffOn_eucCartanH hU hconv h0U hα
      have hdKα_cd : ContDiffOn ℝ ∞ (extDeriv (eucCartanH (m + 1) p' α)) U :=
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (m + 1) → ℝ)
          ℂ).contDiff.comp_contDiffOn
          ((hKα_cd.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
            (fderivWithin_of_isOpen hU hy).symm)).congr fun _ _ ↦ rfl
      have hKα : ∀ x ∈ stdEuclideanSimplex (m + 1),
          eucCartanH (m + 1) (p' + 1) (extDeriv α) x =
            (α - extDeriv (eucCartanH (m + 1) p' α)) x := fun x hx ↦ by
        have hm := eucCartanH_succ_magic hU hconv h0U hα (hsub hx)
        exact eq_sub_of_add_eq' hm
      rw [(eucRH_congr (m + 1)).1 (p' + 1) q h _ _ _ _ hKα (fun _ _ ↦ rfl),
        eucR_sub_left h hU hconv hsub hα hdKα_cd hβ]
      have hcoc := hcocycle p' q (by omega) U hU hconv hsub
        (eucCartanH (m + 1) p' α) β hKα_cd hβ
      rw [pow_succ]
      linear_combination hcoc

-- Extension-independence of `realPullbackAlongSmoothMap` on ALL of `stdEuclideanSimplex k`:

private lemma dense_stdEuclideanSimplexInterior {k : ℕ} (hk : 1 ≤ k) :
    stdEuclideanSimplex k ⊆ closure (stdEuclideanSimplexInterior k) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : Fin k → ℝ := fun _ ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hc_int : c ∈ stdEuclideanSimplexInterior k := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    linarith
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖c - x‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : Fin k → ℝ := (1 - δ) • x + δ • c
  have hy_int : y ∈ stdEuclideanSimplexInterior k := by
    refine ⟨fun j ↦ add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx.1 j))
        (mul_pos hδ_pos (hc_int.1 j)), ?_⟩
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : (1 - δ) * ∑ j : Fin k, x j ≤ 1 - δ := by nlinarith [hx.2]
    have h2 : δ * ∑ j : Fin k, c j < δ := by nlinarith [hc_int.2]
    linarith
  refine ⟨y, hy_int, ?_⟩
  rw [dist_eq_norm]
  have hdiff : x - y = (-δ) • (c - x) := by
    simp only [y, sub_smul, one_smul, smul_sub, neg_smul]; abel
  rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hδ_pos.le]
  have hle : δ ≤ ε / (2 * (‖c - x‖ + 1)) := min_le_right _ _
  have hmul : δ * (‖c - x‖ + 1) ≤ ε / 2 := by
    have hpos : (0 : ℝ) < ‖c - x‖ + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hle hpos.le
    have h2 : ε / (2 * (‖c - x‖ + 1)) * (‖c - x‖ + 1) = ε / 2 := by
      field_simp [hpos.ne']
    linarith
  nlinarith

private lemma realPullbackAlongSmoothMap_eq_on_simplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌)
    {U₁ U₂ : Set (Fin k → ℝ)} {g₁ g₂ : (Fin k → ℝ) → M}
    (hU₁ : IsOpen U₁) (hsub₁ : stdEuclideanSimplex k ⊆ U₁) (hg₁_cont : ContinuousOn g₁ U₁)
    (hagree₁ : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g₁ x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩))
    (hg₁_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g₁) (U₁ ∩ g₁ ⁻¹' e.source))
    (hU₂ : IsOpen U₂) (hsub₂ : stdEuclideanSimplex k ⊆ U₂) (hg₂_cont : ContinuousOn g₂ U₂)
    (hagree₂ : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g₂ x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩))
    (hg₂_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g₂) (U₂ ∩ g₂ ⁻¹' e.source))
    (α : RealCInfForm E M d) :
    ∀ x ∈ stdEuclideanSimplex k,
      realPullbackAlongSmoothMap E M k d U₁ g₁ α x =
        realPullbackAlongSmoothMap E M k d U₂ g₂ α x := by
  cases k with
  | zero =>
    intro x hx
    have hgx : g₁ x = g₂ x := (hagree₁ x hx).trans (hagree₂ x hx).symm
    let e := chartAt E (g₁ x)
    have he : e ∈ atlas E M := chart_mem_atlas _ _
    have hxe1 : g₁ x ∈ e.source := mem_chart_source _ _
    have hxe2 : g₂ x ∈ e.source := hgx ▸ hxe1
    rw [realPullbackAlongSmoothMap_chart_indep hU₁ hg₁_cont hg₁_cd α he (hsub₁ hx) hxe1,
      realPullbackAlongSmoothMap_chart_indep hU₂ hg₂_cont hg₂_cd α he (hsub₂ hx) hxe2, hgx]
    ext v
    cases d with
    | zero =>
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact congrArg _ (Subsingleton.elim _ _)
    | succ d' =>
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hv0 : v 0 = 0 := Subsingleton.elim _ _
      rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (d' + 1))
          (by change fderiv ℝ (e ∘ g₁) x (v 0) = 0; rw [hv0, map_zero]),
        ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (d' + 1))
          (by change fderiv ℝ (e ∘ g₂) x (v 0) = 0; rw [hv0, map_zero])]
  | succ k' =>
    have hcont1 : ContinuousOn (realPullbackAlongSmoothMap E M (k' + 1) d U₁ g₁ α)
        (stdEuclideanSimplex (k' + 1)) :=
      (contDiffOn_realPullbackAlongSmoothMap hU₁ hg₁_cont hg₁_cd α).continuousOn.mono hsub₁
    have hcont2 : ContinuousOn (realPullbackAlongSmoothMap E M (k' + 1) d U₂ g₂ α)
        (stdEuclideanSimplex (k' + 1)) :=
      (contDiffOn_realPullbackAlongSmoothMap hU₂ hg₂_cont hg₂_cd α).continuousOn.mono hsub₂
    have hint_eq : ∀ y ∈ stdEuclideanSimplexInterior (k' + 1),
        realPullbackAlongSmoothMap E M (k' + 1) d U₁ g₁ α y =
          realPullbackAlongSmoothMap E M (k' + 1) d U₂ g₂ α y := by
      intro y hy
      have hyΔ : y ∈ stdEuclideanSimplex (k' + 1) := stdEuclideanSimplexInterior_subset _ hy
      have hgy : g₁ y = g₂ y := (hagree₁ y hyΔ).trans (hagree₂ y hyΔ).symm
      let e := chartAt E (g₁ y)
      have he : e ∈ atlas E M := chart_mem_atlas _ _
      have hye1 : g₁ y ∈ e.source := mem_chart_source _ _
      have hye2 : g₂ y ∈ e.source := hgy ▸ hye1
      rw [realPullbackAlongSmoothMap_chart_indep hU₁ hg₁_cont hg₁_cd α he (hsub₁ hyΔ) hye1,
        realPullbackAlongSmoothMap_chart_indep hU₂ hg₂_cont hg₂_cd α he (hsub₂ hyΔ) hye2, hgy]
      have hev : (e ∘ g₁) =ᶠ[𝓝 y] (e ∘ g₂) := by
        filter_upwards [(isOpen_stdEuclideanSimplexInterior (k' + 1)).mem_nhds hy] with z hz
        have hzΔ := stdEuclideanSimplexInterior_subset _ hz
        exact congrArg e ((hagree₁ z hzΔ).trans (hagree₂ z hzΔ).symm)
      rw [hev.fderiv_eq]
    intro x hx
    have hcl : x ∈ closure (stdEuclideanSimplexInterior (k' + 1)) :=
      dense_stdEuclideanSimplexInterior (Nat.succ_pos k') hx
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨u, hu_int, hu_lim⟩ := hcl
    have h1 := (hcont1 x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Filter.Eventually.of_forall fun i ↦ stdEuclideanSimplexInterior_subset _ (hu_int i)))
    have h2 := (hcont2 x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Filter.Eventually.of_forall fun i ↦ stdEuclideanSimplexInterior_subset _ (hu_int i)))
    have hfun_eq : realPullbackAlongSmoothMap E M (k' + 1) d U₁ g₁ α ∘ u =
        realPullbackAlongSmoothMap E M (k' + 1) d U₂ g₂ α ∘ u :=
      funext fun i ↦ hint_eq (u i) (hu_int i)
    rw [hfun_eq] at h1
    exact tendsto_nhds_unique h1 h2

end BarePairAcyclicModels

/-- **MAIN RING ISOMORPHISM THEOREM (`cinfDeRhamToSmoothSingular_wedge_eq_cup`)**:
For **EVERY** complex analytic manifold `M`, **EVERY** `p q : ℕ`, and **ALL** `C^∞` de Rham
cohomology classes `x ∈ H^p_{dR,C^∞}(M, ℂ)`, `y ∈ H^q_{dR,C^∞}(M, ℂ)`:
`cinfDeRhamToSmoothSingular (x ∧ y)` equals
`cinfDeRhamToSmoothSingular x ⌣ cinfDeRhamToSmoothSingular y`! -/
theorem cinfDeRhamToSmoothSingular_wedge_eq_cup
    {n p q : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (x : CInfDeRhamCohomology n M p) (y : CInfDeRhamCohomology n M q) :
    cinfDeRhamToSmoothSingular n M (p + q) (cinfDeRhamWedge n M p q x y) =
      smoothSingularCupProduct n M p q
        (cinfDeRhamToSmoothSingular n M p x) (cinfDeRhamToSmoothSingular n M q y) := by
  let := isManifold_real_infty n M
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hα' : cinfExtDeriv n M p α = 0 := hα
  have hβ' : cinfExtDeriv n M q β = 0 := hβ
  let αR : RealCInfForm (Fin n → ℂ) M p := cinfFormEquivReal n M p α
  let βR : RealCInfForm (Fin n → ℂ) M q := cinfFormEquivReal n M q β
  let αβR : RealCInfForm (Fin n → ℂ) M (p + q) :=
    cinfFormEquivReal n M (p + q) (cinfWedge n M p q α β)
  have hdαR : realCInfExtDeriv (Fin n → ℂ) M p αR = 0 := by
    dsimp only [αR]
    rw [← cinfFormEquivReal_extDeriv, hα', map_zero]
  have hdβR : realCInfExtDeriv (Fin n → ℂ) M q βR = 0 := by
    dsimp only [βR]
    rw [← cinfFormEquivReal_extDeriv, hβ', map_zero]
  -- Helper: pullback of `α ∧ β` equals `eucWedge` of pullbacks on `U`:
  have hpb_wedge : ∀ {k : ℕ} {U : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → M}
      (hU : IsOpen U) (hg_cont : ContinuousOn g U)
      (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
      (z : Fin k → ℝ) (hz : z ∈ U),
      realPullbackAlongSmoothMap (Fin n → ℂ) M k (p + q) U g αβR z =
        eucWedge (realPullbackAlongSmoothMap (Fin n → ℂ) M k p U g αR z)
          (realPullbackAlongSmoothMap (Fin n → ℂ) M k q U g βR z) := by
    intro k U g hU hg_cont hg_cd z hz
    let e := chartAt (Fin n → ℂ) (g z)
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hze : g z ∈ e.source := mem_chart_source _ _
    rw [realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd αβR he hz hze,
      realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd αR he hz hze,
      realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd βR he hz hze,
      ← eucWedge_compCLM]
    exact congrArg (fun ξ ↦ ξ.compContinuousLinearMap (fderiv ℝ (e ∘ g) z))
      (eucWedge_eq_altWedge (α.inChart e he (e (g z))) (β.inChart e he (e (g z)))).symm
  -- Helper: evaluate LHS & RHS cocycles on any `(p + q)`-simplex `σ` via `eucF` and `eucG`:
  have heval_FG : ∀ (σ : (SmoothSingularSet n M) _⦋p + q⦌)
      {V : Set (Fin (p + q) → ℝ)} {g : (Fin (p + q) → ℝ) → M}
      (hV : IsOpen V) (hsub : stdEuclideanSimplex (p + q) ⊆ V) (hg_cont : ContinuousOn g V)
      (hagree : ∀ (z : Fin (p + q) → ℝ) (hz : z ∈ stdEuclideanSimplex (p + q)),
        g z = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋p + q⦌) σ.val)
          (simplexEmbedToStd (p + q) ⟨z, hz⟩))
      (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (V ∩ g ⁻¹' e.source)),
      realCInfSimplexIntegral (Fin n → ℂ) M (p + q) σ αβR =
        eucF (p + q) p q rfl
          (realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) p V g αR)
          (realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) q V g βR) ∧
      realCInfSimplexIntegral (Fin n → ℂ) M p
          ((SmoothSingularSet n M).map (awFrontFace p q).op σ) αR *
        realCInfSimplexIntegral (Fin n → ℂ) M q
          ((SmoothSingularSet n M).map (awBackFace p q).op σ) βR =
        eucG (p + q) p q rfl
          (realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) p V g αR)
          (realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) q V g βR) := by
    intro σ V g hV hsub hg_cont hagree hg_cd
    constructor
    · rw [realCInfSimplexIntegral_eq_of_ext σ hV hsub hg_cont hagree hg_cd αβR]
      refine euclideanSimplexIntegral_congr fun z hz ↦ ?_
      rw [hpb_wedge hV hg_cont hg_cd z (hsub hz)]
      ext v; rfl
    · have hface : ∀ {j : ℕ} (f : ⦋j⦌ ⟶ ⦋p + q⦌) (γR : RealCInfForm (Fin n → ℂ) M j),
          realCInfSimplexIntegral (Fin n → ℂ) M j ((SmoothSingularSet n M).map f.op σ) γR =
            euclideanSimplexIntegral j
              (pullbackAff f (realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) j V g γR)) := by
        intro j f γR
        let Vf := simplexAffineMap f ⁻¹' V
        have hVf_open : IsOpen Vf := hV.preimage (contDiff_simplexAffineMap f).continuous
        have hVf_sub : stdEuclideanSimplex j ⊆ Vf := fun z hz ↦ hsub (simplexAffineMap_mapsTo f hz)
        have hgf_cont : ContinuousOn (g ∘ simplexAffineMap f) Vf :=
          hg_cont.comp (contDiff_simplexAffineMap f).continuous.continuousOn
            (Set.mapsTo_preimage _ V)
        have hgf_agree : ∀ (z : Fin j → ℝ) (hz : z ∈ stdEuclideanSimplex j),
            (g ∘ simplexAffineMap f) z =
              (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋j⦌)
                (((SmoothSingularSet n M).map f.op σ).val)) (simplexEmbedToStd j ⟨z, hz⟩) := by
          intro z hz
          change g (simplexAffineMap f z) =
            (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋p + q⦌) σ.val)
              (StdSimplex.map f.toOrderHom (simplexEmbedToStd j ⟨z, hz⟩))
          rw [← simplexEmbed_simplexAffineMap f z hz]
          exact hagree (simplexAffineMap f z) (simplexAffineMap_mapsTo f hz)
        have hgf_cd : ∀ e ∈ atlas (Fin n → ℂ) M,
            ContDiffOn ℝ ∞ (e ∘ (g ∘ simplexAffineMap f))
              (Vf ∩ (g ∘ simplexAffineMap f) ⁻¹' e.source) :=
          fun e he ↦ (hg_cd e he).comp (contDiff_simplexAffineMap f).contDiffOn
            fun z hz ↦ ⟨hz.1, hz.2⟩
        rw [realCInfSimplexIntegral_eq_of_ext _ hVf_open hVf_sub hgf_cont hgf_agree hgf_cd γR]
        refine euclideanSimplexIntegral_congr fun z hz ↦ ?_
        exact realPullbackAlongSmoothMap_comp hV hg_cont hg_cd hVf_open
          (contDiff_simplexAffineMap f).contDiffOn (Set.mapsTo_preimage _ V) γR (hVf_sub hz)
      have hfront : awFrontTo (rfl : p + q = p + q) = awFrontFace p q := by
        dsimp [awFrontTo]; simp
      have hback : awBackTo (rfl : p + q = p + q) = awBackFace p q := by
        dsimp [awBackTo]; simp
      dsimp only [eucG]
      rw [hfront, hback, hface (awFrontFace p q) αR, hface (awBackFace p q) βR]
  -- Split `p + q = 0` vs `p + q = m + 1`:
  have hw : cinfDeRhamWedge n M p q (Submodule.Quotient.mk ⟨α, hα⟩)
      (Submodule.Quotient.mk ⟨β, hβ⟩) =
      cinfDeRhamClass (cinfWedge n M p q α β) (cinfWedge_closed hα' hβ') := rfl
  rw [hw]
  change (Submodule.Quotient.mk
      ⟨realCInfDeRhamCochainMap (Fin n → ℂ) M (p + q) αβR, _⟩ :
        SmoothSingularCohomology n M (p + q)) =
    Submodule.Quotient.mk
      ⟨smoothSingularCochainCup n M p q
        (realCInfDeRhamCochainMap (Fin n → ℂ) M p αR)
        (realCInfDeRhamCochainMap (Fin n → ℂ) M q βR), _⟩
  rw [Submodule.Quotient.eq]
  rcases Nat.eq_zero_or_pos (p + q) with hsum | hpos
  · -- Degree `0`: exact cochain equality (`F = G`)!
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    change _ ∈ (⊥ : Submodule ℂ (SmoothSingularCocycles n M 0))
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext σ
    obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σ
    have ⟨hL, hR⟩ := heval_FG σ hU hsub hg_cont hagree hg_cd
    change realCInfSimplexIntegral (Fin n → ℂ) M 0 σ αβR -
        realCInfSimplexIntegral (Fin n → ℂ) M 0
          ((SmoothSingularSet n M).map (awFrontFace 0 0).op σ) αR *
        realCInfSimplexIntegral (Fin n → ℂ) M 0
          ((SmoothSingularSet n M).map (awBackFace 0 0).op σ) βR = 0
    rw [hL, hR, eucF_zero_eq_eucG_zero, sub_self]
  · -- Positive degree `p + q = m + 1`: exhibit explicit bounding `m`-cochain `ψ` via `eucH`!
    obtain ⟨m, hsum⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    let ψ : SmoothSingularCochain n M m := fun τ ↦
      let Uτ := Classical.choose (Subtype.property τ)
      let gτ := Classical.choose (Classical.choose_spec (Subtype.property τ))
      eucH m p q hsum
        (realPullbackAlongSmoothMap (Fin n → ℂ) M m p Uτ gτ αR)
        (realPullbackAlongSmoothMap (Fin n → ℂ) M m q Uτ gτ βR)
    have hψ_ext : ∀ (τ : (SmoothSingularSet n M) _⦋m⦌)
        {U : Set (Fin m → ℝ)} {g : (Fin m → ℝ) → M}
        (hU : IsOpen U) (hsub : stdEuclideanSimplex m ⊆ U) (hg_cont : ContinuousOn g U)
        (hagree : ∀ (z : Fin m → ℝ) (hz : z ∈ stdEuclideanSimplex m),
          g z = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) τ.val)
            (simplexEmbedToStd m ⟨z, hz⟩))
        (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source)),
        ψ τ = eucH m p q hsum
          (realPullbackAlongSmoothMap (Fin n → ℂ) M m p U g αR)
          (realPullbackAlongSmoothMap (Fin n → ℂ) M m q U g βR) := by
      intro τ U g hU hsub hg_cont hagree hg_cd
      have hspec := Classical.choose_spec (Classical.choose_spec (Subtype.property τ))
      exact (eucRH_congr m).2 p q hsum _ _ _ _
        (realPullbackAlongSmoothMap_eq_on_simplex τ.val hspec.1 hspec.2.1 hspec.2.2.1
          hspec.2.2.2.1 hspec.2.2.2.2 hU hsub hg_cont hagree hg_cd αR)
        (realPullbackAlongSmoothMap_eq_on_simplex τ.val hspec.1 hspec.2.1 hspec.2.2.1
          hspec.2.2.2.1 hspec.2.2.2.2 hU hsub hg_cont hagree hg_cd βR)
    -- Cast `SmoothSingularCoboundaries n M (p + q)` along `hsum : p + q = m + 1`:
    have hmem_cob : ∀ {N k : ℕ} (hk : N = k + 1) (φ : SmoothSingularCocycles n M N)
        (ψk : SmoothSingularCochain n M k)
        (_ : ∀ σ : (SmoothSingularSet n M) _⦋N⦌,
          φ.val σ = smoothSingularCoboundary n M k ψk
            ((SmoothSingularSet n M).map (eqToHom (by rw [hk])).op σ)),
        φ ∈ SmoothSingularCoboundaries n M N := by
      intro N k hk φ ψk hbd
      subst hk
      refine ⟨ψk, ?_⟩
      funext σ
      have h1 := hbd σ
      have hid : (SmoothSingularSet n M).map (eqToHom rfl).op σ = σ := by
        change (SmoothSingularSet n M).map (𝟙 (op ⦋k + 1⦌)) σ = σ
        rw [CategoryTheory.Functor.map_id]; rfl
      rw [hid] at h1
      exact h1.symm
    refine hmem_cob hsum _ ψ fun σ ↦ ?_
    let eCast : ⦋m + 1⦌ ⟶ ⦋p + q⦌ := eqToHom (by rw [hsum])
    let σm : (SmoothSingularSet n M) _⦋m + 1⦌ := (SmoothSingularSet n M).map eCast.op σ
    obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σm
    obtain ⟨V, hV_open, hV_conv, hV_sub, hV_le⟩ :=
      exists_convex_open_nhd_stdEuclideanSimplex hU hsub
    have hgV_cont : ContinuousOn g V := hg_cont.mono hV_le
    have hgV_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (V ∩ g ⁻¹' e.source) :=
      fun e he ↦ (hg_cd e he).mono fun z hz ↦ ⟨hV_le hz.1, hz.2⟩
    let αE : EucForm (m + 1) p := realPullbackAlongSmoothMap (Fin n → ℂ) M (m + 1) p V g αR
    let βE : EucForm (m + 1) q := realPullbackAlongSmoothMap (Fin n → ℂ) M (m + 1) q V g βR
    have hαE_cd : ContDiffOn ℝ ∞ αE V :=
      contDiffOn_realPullbackAlongSmoothMap hV_open hgV_cont hgV_cd αR
    have hβE_cd : ContDiffOn ℝ ∞ βE V :=
      contDiffOn_realPullbackAlongSmoothMap hV_open hgV_cont hgV_cd βR
    -- Step 1: Identify `dψ(σm)` with the `dH` sum in `eucR (m + 1) p q hsum αE βE`:
    have hdψ : smoothSingularCoboundary n M m ψ σm =
        ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          eucH m p q hsum (pullbackAff (SimplexCategory.δ i) αE)
            (pullbackAff (SimplexCategory.δ i) βE) := by
      change ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) * ψ ((SmoothSingularSet n M).δ i σm) = _
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      let Vi := simplexAffineMap (SimplexCategory.δ i) ⁻¹' V
      have hVi_open : IsOpen Vi := hV_open.preimage (contDiff_simplexAffineMap _).continuous
      have hVi_sub : stdEuclideanSimplex m ⊆ Vi :=
        fun z hz ↦ hV_sub (simplexAffineMap_mapsTo _ hz)
      have hgi_cont : ContinuousOn (g ∘ simplexAffineMap (SimplexCategory.δ i)) Vi :=
        hgV_cont.comp (contDiff_simplexAffineMap _).continuous.continuousOn
          (Set.mapsTo_preimage _ V)
      have hgi_agree : ∀ (z : Fin m → ℝ) (hz : z ∈ stdEuclideanSimplex m),
          (g ∘ simplexAffineMap (SimplexCategory.δ i)) z =
            (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌)
              (((SmoothSingularSet n M).δ i σm).val)) (simplexEmbedToStd m ⟨z, hz⟩) := by
        intro z hz
        change g (simplexAffineMap (SimplexCategory.δ i) z) =
          (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m + 1⦌) σm.val)
            (StdSimplex.map (SimplexCategory.δ i).toOrderHom (simplexEmbedToStd m ⟨z, hz⟩))
        rw [← simplexEmbed_simplexAffineMap (SimplexCategory.δ i) z hz]
        exact hagree _ (simplexAffineMap_mapsTo _ hz)
      have hgi_cd : ∀ e ∈ atlas (Fin n → ℂ) M,
          ContDiffOn ℝ ∞ (e ∘ (g ∘ simplexAffineMap (SimplexCategory.δ i)))
            (Vi ∩ (g ∘ simplexAffineMap (SimplexCategory.δ i)) ⁻¹' e.source) :=
        fun e he ↦ (hgV_cd e he).comp (contDiff_simplexAffineMap _).contDiffOn
          fun z hz ↦ ⟨hz.1, hz.2⟩
      rw [hψ_ext ((SmoothSingularSet n M).δ i σm) hVi_open hVi_sub hgi_cont hgi_agree hgi_cd]
      exact (eucRH_congr m).2 p q hsum _ _ _ _
        (fun z hz ↦ realPullbackAlongSmoothMap_comp hV_open hgV_cont hgV_cd hVi_open
          (contDiff_simplexAffineMap _).contDiffOn (Set.mapsTo_preimage _ V) αR (hVi_sub hz))
        (fun z hz ↦ realPullbackAlongSmoothMap_comp hV_open hgV_cont hgV_cd hVi_open
          (contDiff_simplexAffineMap _).contDiffOn (Set.mapsTo_preimage _ V) βR (hVi_sub hz))
    -- Step 2: Apply `eucR_eq_homotopy` on `(V, αE, βE)` where `d αE = 0` and `d βE = 0`!
    have hR0 : eucR (m + 1) p q hsum αE βE = 0 := by
      rw [eucR_eq_homotopy (m + 1) p q hsum V hV_open hV_conv hV_sub αE βE hαE_cd hβE_cd]
      have hdα0 : ∀ z ∈ stdEuclideanSimplex (m + 1), extDeriv αE z = 0 := fun z hz ↦ by
        rw [extDeriv_realPullbackAlongSmoothMap hV_open hgV_cont hgV_cd αR (hV_sub hz), hdαR]
        dsimp [realPullbackAlongSmoothMap]; split_ifs <;> (ext v; rfl)
      have hdβ0 : ∀ z ∈ stdEuclideanSimplex (m + 1), extDeriv βE z = 0 := fun z hz ↦ by
        rw [extDeriv_realPullbackAlongSmoothMap hV_open hgV_cont hgV_cd βR (hV_sub hz), hdβR]
        dsimp [realPullbackAlongSmoothMap]; split_ifs <;> (ext v; rfl)
      rw [(eucRH_congr (m + 1)).2 (p + 1) q (by omega) _ 0 _ _ hdα0 (fun _ _ ↦ rfl),
        (eucRH_congr (m + 1)).2 p (q + 1) (by omega) _ _ _ 0 (fun _ _ ↦ rfl) hdβ0,
        eucH_zero_left, eucH_zero_right, mul_zero, add_zero]
    -- Step 3: Compare `eucF`/`eucG` on `σ` (dim `p + q`) with `eucF`/`eucG` on `σm` (dim `m + 1`)!
    have hFG_eq :
        realCInfSimplexIntegral (Fin n → ℂ) M (p + q) σ αβR -
          realCInfSimplexIntegral (Fin n → ℂ) M p
            ((SmoothSingularSet n M).map (awFrontFace p q).op σ) αR *
          realCInfSimplexIntegral (Fin n → ℂ) M q
            ((SmoothSingularSet n M).map (awBackFace p q).op σ) βR =
        eucF (m + 1) p q hsum αE βE - eucG (m + 1) p q hsum αE βE := by
      -- Reindex `σ` by `eCastInv : ⦋p + q⦌ ⟶ ⦋m + 1⦌`:
      let eInv : ⦋p + q⦌ ⟶ ⦋m + 1⦌ := eqToHom (by rw [hsum])
      have hσ_back : (SmoothSingularSet n M).map eInv.op σm = σ := by
        dsimp only [σm]
        have hc : (SmoothSingularSet n M).map eInv.op ((SmoothSingularSet n M).map eCast.op σ) =
            (SmoothSingularSet n M).map (eInv ≫ eCast).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hc]
        have hid : eInv ≫ eCast = 𝟙 ⦋p + q⦌ := by dsimp [eInv, eCast]; simp
        rw [hid, op_id, CategoryTheory.Functor.map_id]; rfl
      let Vp := simplexAffineMap eInv ⁻¹' V
      have hVp_open : IsOpen Vp := hV_open.preimage (contDiff_simplexAffineMap eInv).continuous
      have hVp_sub : stdEuclideanSimplex (p + q) ⊆ Vp :=
        fun z hz ↦ hV_sub (simplexAffineMap_mapsTo eInv hz)
      have hgp_cont : ContinuousOn (g ∘ simplexAffineMap eInv) Vp :=
        hgV_cont.comp (contDiff_simplexAffineMap eInv).continuous.continuousOn
          (Set.mapsTo_preimage _ V)
      have hgp_agree : ∀ (z : Fin (p + q) → ℝ) (hz : z ∈ stdEuclideanSimplex (p + q)),
          (g ∘ simplexAffineMap eInv) z =
            (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋p + q⦌) σ.val)
              (simplexEmbedToStd (p + q) ⟨z, hz⟩) := by
        intro z hz
        rw [← hσ_back]
        change g (simplexAffineMap eInv z) =
          (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m + 1⦌) σm.val)
            (StdSimplex.map eInv.toOrderHom (simplexEmbedToStd (p + q) ⟨z, hz⟩))
        rw [← simplexEmbed_simplexAffineMap eInv z hz]
        exact hagree _ (simplexAffineMap_mapsTo eInv hz)
      have hgp_cd : ∀ e ∈ atlas (Fin n → ℂ) M,
          ContDiffOn ℝ ∞ (e ∘ (g ∘ simplexAffineMap eInv))
            (Vp ∩ (g ∘ simplexAffineMap eInv) ⁻¹' e.source) :=
        fun e he ↦ (hgV_cd e he).comp (contDiff_simplexAffineMap eInv).contDiffOn
          fun z hz ↦ ⟨hz.1, hz.2⟩
      have ⟨hL, hR⟩ := heval_FG σ hVp_open hVp_sub hgp_cont hgp_agree hgp_cd
      rw [hL, hR]
      have hpbα : ∀ z ∈ stdEuclideanSimplex (p + q),
          realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) p Vp (g ∘ simplexAffineMap eInv) αR z =
            pullbackAff eInv αE z := fun z hz ↦
        realPullbackAlongSmoothMap_comp hV_open hgV_cont hgV_cd hVp_open
          (contDiff_simplexAffineMap eInv).contDiffOn (Set.mapsTo_preimage _ V) αR (hVp_sub hz)
      have hpbβ : ∀ z ∈ stdEuclideanSimplex (p + q),
          realPullbackAlongSmoothMap (Fin n → ℂ) M (p + q) q Vp (g ∘ simplexAffineMap eInv) βR z =
            pullbackAff eInv βE z := fun z hz ↦
        realPullbackAlongSmoothMap_comp hV_open hgV_cont hgV_cd hVp_open
          (contDiff_simplexAffineMap eInv).contDiffOn (Set.mapsTo_preimage _ V) βR (hVp_sub hz)
      rw [eucF_congr rfl hpbα hpbβ, eucG_congr rfl hpbα hpbβ]
      congr 1
      · -- `eucF (p + q) p q rfl (pullbackAff eInv αE) (pullbackAff eInv βE) = eucF (m + 1) ...`:
        have hEq : ∀ (k : ℕ) (hk : p + q = k) (η₁ : EucForm k p) (η₂ : EucForm k q),
            eucF (p + q) p q rfl (pullbackAff (eqToHom (by rw [hk])) η₁)
                (pullbackAff (eqToHom (by rw [hk])) η₂) =
              eucF k p q hk η₁ η₂ := by
          intro k hk η₁ η₂
          subst hk
          have hid1 : pullbackAff (eqToHom rfl : ⦋p + q⦌ ⟶ ⦋p + q⦌) η₁ = η₁ := pullbackAff_id η₁
          have hid2 : pullbackAff (eqToHom rfl : ⦋p + q⦌ ⟶ ⦋p + q⦌) η₂ = η₂ := pullbackAff_id η₂
          rw [hid1, hid2]
        exact hEq (m + 1) hsum αE βE
      · -- `eucG (p + q) p q rfl (pullbackAff eInv αE) (pullbackAff eInv βE) = eucG (m + 1) ...`:
        dsimp only [eucG]
        rw [pullbackAff_comp, pullbackAff_comp]
        have hf : awFrontTo (rfl : p + q = p + q) ≫ eInv = awFrontTo hsum := by
          dsimp [awFrontTo, eInv]; simp
        have hb : awBackTo (rfl : p + q = p + q) ≫ eInv = awBackTo hsum := by
          dsimp [awBackTo, eInv]; simp
        rw [hf, hb]
    change realCInfSimplexIntegral (Fin n → ℂ) M (p + q) σ αβR -
        realCInfSimplexIntegral (Fin n → ℂ) M p
          ((SmoothSingularSet n M).map (awFrontFace p q).op σ) αR *
        realCInfSimplexIntegral (Fin n → ℂ) M q
          ((SmoothSingularSet n M).map (awBackFace p q).op σ) βR =
      smoothSingularCoboundary n M m ψ σm
    rw [hFG_eq, hdψ]
    rw [eucR_succ_def] at hR0
    exact sub_eq_zero.mp hR0

/-- **Real-Analytic de Rham Ring Homomorphism Corollary**:
`deRhamToSmoothSingular ([α] ∧ [β]) = deRhamToSmoothSingular [α] ⌣ deRhamToSmoothSingular [β]`. -/
theorem deRhamToSmoothSingular_wedge_eq_cup
    {n p q : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M p) (hα : globalExtDeriv n M p α = 0)
    (β : SmoothDifferentialForm n M q) (hβ : globalExtDeriv n M q β = 0) :
    deRhamToSmoothSingular n M (p + q)
        (deRhamClass (globalWedge n M p q α β) (by
          simp only [globalExtDeriv_wedge, hα, hβ, map_zero, LinearMap.zero_apply, smul_zero,
            add_zero])) =
      smoothSingularCupProduct n M p q
        (deRhamToSmoothSingular n M p (deRhamClass α hα))
        (deRhamToSmoothSingular n M q (deRhamClass β hβ)) := by
  have h1 := LinearMap.congr_fun (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham n M p)
    (deRhamClass α hα)
  have h2 := LinearMap.congr_fun (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham n M q)
    (deRhamClass β hβ)
  have h3 := LinearMap.congr_fun (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham n M (p + q))
    (deRhamClass (globalWedge n M p q α β) (by
      simp only [globalExtDeriv_wedge, hα, hβ, map_zero, LinearMap.zero_apply, smul_zero,
        add_zero]))
  simp only [LinearMap.comp_apply] at h1 h2 h3
  rw [← h1, ← h2, ← h3, ← cinfDeRhamToSmoothSingular_wedge_eq_cup]
  congr 1

/-- **DE RHAM–SINGULAR RING ISOMORPHISM ON EVERY SMOOTH PROJECTIVE VARIETY**:
Under `smoothProjective_deRhamIso`, the `C^∞` de Rham wedge product `cinfDeRhamWedge` corresponds
**identically** to the complexified Alexander–Whitney cup product `complexSingularCupProduct`! -/
theorem smoothProjective_deRhamIso_wedge_eq_cup
    {X : Scheme.{u}} {d p q : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∀ (x : CInfDeRhamCohomology d (ComplexPoints toSpecC) p)
      (y : CInfDeRhamCohomology d (ComplexPoints toSpecC) q),
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (p + q)
          (cinfDeRhamWedge d (ComplexPoints toSpecC) p q x y) =
        complexSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) p q
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p x)
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q y) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  intro x y
  apply (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
    (p + q)).1
  rw [singularToSmoothSingular_complexCup]
  have hiso : ∀ (k : ℕ) (z : CInfDeRhamCohomology d (ComplexPoints toSpecC) k),
      singularToSmoothSingular d (ComplexPoints toSpecC) k
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k z) =
        cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) k z := fun k z ↦ by
    let := isManifold_real_infty d (ComplexPoints toSpecC)
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover, LinearEquiv.trans_apply]
    let hgood :=
      (exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecC) k)
      (singularToSmoothSingular_bijective_of_goodCover k hgood)).apply_symm_apply _
  rw [hiso (p + q), hiso p, hiso q]
  exact cinfDeRhamToSmoothSingular_wedge_eq_cup x y

-- === BÖLÜM 3: Küresel [ω_FS] = π · c₁(𝒪(1)), Metrik Bağımsızlığı & Lefschetz ===

/-- **GLOBAL FUBINI–STUDY / CHERN PROPORTIONALITY ON `ℙ^N_ℂ(ℂ)` FOR EVERY `N ≥ 1`**:
`[ω_FS] = π · (1 ⊗ c₁(𝒪_{ℙ^N}(1)))` in `H²_{sm}(ℙ^N_ℂ(ℂ), ℂ)`! -/
theorem projSpace_deRham_fubiniStudy_eq_pi_mul_chern {N : ℕ} (hN : 1 ≤ N) :
    cinfDeRhamToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
        (deRhamToCInfDeRham N _ 2
          (deRhamClass (fubiniStudyGlobalForm.{u} N)
            (globalExtDeriv_fubiniStudyGlobalForm.{u} N))) =
      (Real.pi : ℂ) • singularToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
        (complexificationMap _ (projHyperplaneClass.{u} N)) := by
  let M := ComplexPoints (projSpaceToSpecC.{u} N)
  have hcomp := LinearMap.congr_fun (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham N M 2)
    (deRhamClass (fubiniStudyGlobalForm.{u} N) (globalExtDeriv_fubiniStudyGlobalForm.{u} N))
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]
  let a : SmoothSingularCohomology N M 2 :=
    deRhamToSmoothSingular N M 2
      (deRhamClass (fubiniStudyGlobalForm.{u} N) (globalExtDeriv_fubiniStudyGlobalForm.{u} N))
  let b : SmoothSingularCohomology N M 2 :=
    singularToSmoothSingular N M 2 (complexificationMap _ (projHyperplaneClass.{u} N))
  have hfin : Module.finrank ℂ (SmoothSingularCohomology N M 2) = 1 := by
    rw [projSpace_smoothSingularCohomology_finrank.{u} N 2]
    have hev : Even 2 ∧ 2 ≤ 2 * N := ⟨even_two, by omega⟩
    simp [hev]
  have : Module.Finite ℂ (SmoothSingularCohomology N M 2) :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ (SmoothSingularCohomology N M 2))
  have hb_ne : b ≠ 0 := singularToSmoothSingular_hyperplaneClass_ne_zero.{u} hN
  have hspan_top : Submodule.span ℂ ({b} : Set (SmoothSingularCohomology N M 2)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hb_ne).trans hfin.symm)
  have ha_mem : a ∈ Submodule.span ℂ ({b} : Set (SmoothSingularCohomology N M 2)) := by
    rw [hspan_top]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha_mem
  let ev := smoothTwoCycleEval (smoothCP1Simplex.{u} N hN) (constInfSimplex.{u} N hN)
    (smoothCP1Simplex_δ_eq_constInf.{u} hN)
  have hperiod : ev a = (Real.pi : ℂ) * ev b :=
    deRhamToSmoothSingular_fubiniStudy_period_eq_pi_mul_chern.{u} hN
  have heva : ev a = (Real.pi : ℂ) := by
    dsimp only [ev, a]
    rw [smoothTwoCycleEval_deRham, simplexIntegral_smoothCP1Simplex_fubiniStudy_eq_pi.{u} hN,
      simplexIntegral_constInfSimplex_fubiniStudy.{u} hN, sub_zero]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hevb_ne : ev b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hperiod
    exact hpi_ne (heva.symm.trans hperiod)
  have hev_c : ev a = c * ev b := by
    rw [← hc, map_smul, smul_eq_mul]
  have hc_eq : c = (Real.pi : ℂ) := mul_right_cancel₀ hevb_ne (hev_c.symm.trans hperiod)
  change a = (Real.pi : ℂ) • b
  rw [← hc, hc_eq]

/-- **GLOBAL INDUCED KÄHLER / HYPERPLANE PROPORTIONALITY ON EVERY SMOOTH PROJECTIVE VARIETY**:
For EVERY smooth projective `X / Spec ℂ` and EVERY projective embedding
`e : ProjectiveEmbedding toSpecC` (including `e.ambientDim = 0`):
`[ω_e] = π · (1 ⊗ e^*(c₁(𝒪(1))))` in `H²_{sm}(X(ℂ), ℂ)`! -/
theorem smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) 2
        (deRhamToCInfDeRham d (ComplexPoints toSpecC) 2
          (deRhamClass (e.holomorphicImmersion (d := d)).inducedKahlerForm
            (e.holomorphicImmersion (d := d)).inducedKahlerForm_closed)) =
      (Real.pi : ℂ) • singularToSmoothSingular d (ComplexPoints toSpecC) 2
        (complexificationMap _ e.hyperplaneClass) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let ι := e.holomorphicImmersion (d := d)
  let f := ι.toHolomorphicMap
  have hcomp := LinearMap.congr_fun
    (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham d (ComplexPoints toSpecC) 2)
    (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]
  have hLHS :
      deRhamToSmoothSingular d (ComplexPoints toSpecC) 2
          (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed) =
        smoothSingularCohomologyPullback f 2
          (deRhamToSmoothSingular e.ambientDim (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) 2
            (deRhamClass (fubiniStudyGlobalForm.{u} e.ambientDim)
              (globalExtDeriv_fubiniStudyGlobalForm.{u} e.ambientDim))) := by
    have hpb := deRhamToSmoothSingular_pullback f
      (deRhamClass (fubiniStudyGlobalForm.{u} e.ambientDim)
        (globalExtDeriv_fubiniStudyGlobalForm.{u} e.ambientDim))
    exact hpb
  have htop_eq : TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩ = e.analyticTopMap := rfl
  have hRHS :
      singularToSmoothSingular d (ComplexPoints toSpecC) 2
          (complexificationMap _ e.hyperplaneClass) =
        smoothSingularCohomologyPullback f 2
          (singularToSmoothSingular e.ambientDim
            (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) 2
            (complexificationMap _ (projHyperplaneClass.{u} e.ambientDim))) := by
    have hpb := singularToSmoothSingular_pullback f
      (complexificationMap _ (projHyperplaneClass.{u} e.ambientDim))
    rw [htop_eq] at hpb
    simpa [ProjectiveEmbedding.hyperplaneClass, complexificationMap] using hpb
  rw [hLHS, hRHS, ← map_smul]
  congr 1
  rcases Nat.eq_zero_or_pos e.ambientDim with hN0 | hNpos
  · -- Case `N = 0`: every `C^∞` 2-form on `Fin 0 → ℂ` vanishes, so `H²_{sm}(ℙ⁰_ℂ(ℂ), ℂ)` is zero!
    have : Subsingleton
        (CInfDeRhamCohomology e.ambientDim
          (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) 2) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      congr 1; apply Subtype.ext
      apply CInfDifferentialForm.ext; intro c hc w; ext v
      have hv0 : v 0 = 0 := by ext i; exact Fin.elim0 (hN0 ▸ i)
      rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) hv0,
        ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) hv0]
    have := (projSpace_cinfDeRhamToSmoothSingular_bijective.{u} e.ambientDim 2).2.subsingleton
    exact Subsingleton.elim _ _
  · -- Case `N ≥ 1`: apply `projSpace_deRham_fubiniStudy_eq_pi_mul_chern`!
    have hcompN := LinearMap.congr_fun
      (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham e.ambientDim
        (ComplexPoints (projSpaceToSpecC.{u} e.ambientDim)) 2)
      (deRhamClass (fubiniStudyGlobalForm.{u} e.ambientDim)
        (globalExtDeriv_fubiniStudyGlobalForm.{u} e.ambientDim))
    simp only [LinearMap.comp_apply] at hcompN
    rw [← hcompN]
    exact projSpace_deRham_fubiniStudy_eq_pi_mul_chern.{u} hNpos

/-- **Closed Pure-Bidegree Forms Lie in the Canonical Hodge Piece**
(`cinfClosedBidegree_mem_canonicalHodgePiece`):
On ANY compact Hausdorff Kähler manifold `(M, g)`, EVERY closed `C^∞` `(p, k - p)`-form `α` maps
into `canonicalHodgePieceOfCInfHarmonics g k ... (p : ℤ)`!
Proof: Hodge–Laplacian decompose `α = h + Δ_d η`, project by `π_{p, k-p}` (which commutes with
`Δ_d` on Kähler manifolds!), and observe the coexact piece vanishes since `α` and `π_{p, k-p} h`
are closed! -/
theorem cinfClosedBidegree_mem_canonicalHodgePiece {n k p : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    {α : CInfDifferentialForm n M k} (hα : cinfExtDeriv n M k α = 0)
    (hαp : α ∈ CInfBidegreeForms n M k p) :
    (LinearEquiv.ofBijective (singularToSmoothSingular n M k) hSing).symm
        (cinfDeRhamToSmoothSingular n M k (cinfDeRhamClass α hα)) ∈
      canonicalHodgePieceOfCInfHarmonics g k
        (cinfHarmonicToCInfDeRham_surjective g k) hDR hSing (p : ℤ) := by
  obtain ⟨h, η, hdec⟩ := cinfHodge_laplacian_decomposition g k α
  have hproj_eq : α = cinfBidegreeProj n M k p h.val +
      cinfLaplacianDeRham g k (cinfBidegreeProj n M k p η) := by
    have h1 := congrArg (cinfBidegreeProj n M k p) hdec
    rw [(mem_cinfBidegreeForms_iff_proj_eq).mp hαp, map_add,
      cinfLaplacianDeRham_comm_bidegreeProj] at h1
    exact h1
  let h' : CInfHarmonicForms g k :=
    ⟨cinfBidegreeProj n M k p h.val, cinfBidegreeProj_mem_cinfHarmonicForms g h.prop⟩
  have hh'_bi : h' ∈ CInfHarmonicBidegree g k p := ⟨h.val, rfl⟩
  let η' : CInfDifferentialForm n M k := cinfBidegreeProj n M k p η
  have hcls : cinfHarmonicToCInfDeRham g k h' = cinfDeRhamClass α hα := by
    cases k with
    | zero =>
      have hd0 : cinfExtDeriv n M 0 (cinfDStar g 0 (cinfExtDeriv n M 0 η')) = 0 := by
        have h1 := congrArg (cinfExtDeriv n M 0) hproj_eq
        rw [hα, map_add, cinfHarmonicDeRham_closed g h'.prop] at h1
        rw [zero_add (cinfExtDeriv n M 0 (cinfLaplacianDeRham g 0 (cinfBidegreeProj n M 0 p η)))]
          at h1
        exact h1.symm
      have hcoex0 : cinfDStar g 0 (cinfExtDeriv n M 0 η') = 0 := by
        apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
        rw [cinfFormL2Inner_dStar_left, hd0, cinfFormL2Inner_zero_right]
      have hEq : α = h'.val := by
        change α = h'.val + cinfDStar g 0 (cinfExtDeriv n M 0 η') at hproj_eq
        rw [hcoex0, add_zero] at hproj_eq
        exact hproj_eq
      change (Submodule.Quotient.mk ⟨h'.val, cinfHarmonicDeRham_closed g h'.prop⟩ :
        CInfDeRhamCohomology n M 0) = Submodule.Quotient.mk ⟨α, hα⟩
      congr 1; exact Subtype.ext hEq.symm
    | succ k' =>
      have hd_coex :
          cinfExtDeriv n M (k' + 1)
            (cinfDStar g (k' + 1) (cinfExtDeriv n M (k' + 1) η')) = 0 := by
        have h1 := congrArg (cinfExtDeriv n M (k' + 1)) hproj_eq
        change cinfExtDeriv n M (k' + 1) α =
          cinfExtDeriv n M (k' + 1) (h'.val +
            (cinfExtDeriv n M k' (cinfDStar g k' η') +
              cinfDStar g (k' + 1) (cinfExtDeriv n M (k' + 1) η'))) at h1
        rw [hα, map_add, map_add, cinfHarmonicDeRham_closed g h'.prop, cinfExtDeriv_sq,
          zero_add, zero_add] at h1
        exact h1.symm
      have hcoex0 : cinfDStar g (k' + 1) (cinfExtDeriv n M (k' + 1) η') = 0 := by
        apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
        rw [cinfFormL2Inner_dStar_left, hd_coex, cinfFormL2Inner_zero_right]
      change (Submodule.Quotient.mk ⟨h'.val, cinfHarmonicDeRham_closed g h'.prop⟩ :
        CInfDeRhamCohomology n M (k' + 1)) = Submodule.Quotient.mk ⟨α, hα⟩
      rw [Submodule.Quotient.eq]
      refine ⟨-cinfDStar g k' η', ?_⟩
      change cinfExtDeriv n M k' (-cinfDStar g k' η') = h'.val - α
      have hproj' : α = h'.val + cinfExtDeriv n M k' (cinfDStar g k' η') := by
        change α = h'.val + (cinfExtDeriv n M k' (cinfDStar g k' η') +
          cinfDStar g (k' + 1) (cinfExtDeriv n M (k' + 1) η')) at hproj_eq
        rw [hcoex0, add_zero] at hproj_eq
        exact hproj_eq
      rw [map_neg, hproj']; abel
  have hEq_im :
      (LinearEquiv.ofBijective (singularToSmoothSingular n M k) hSing).symm
          (cinfDeRhamToSmoothSingular n M k (cinfDeRhamClass α hα)) =
        cinfHarmonicToComplexSingularEquiv g k
          (cinfHarmonicToCInfDeRham_surjective g k) hDR hSing h' := by
    rw [← hcls]; rfl
  rw [hEq_im]
  exact cinfHarmonicBidegree_mem_canonicalHodgePiece g
    (cinfHarmonicToCInfDeRham_surjective g k) hDR hSing hh'_bi

/-- **COMPLETE KÄHLER-METRIC INDEPENDENCE OF THE CANONICAL HODGE DECOMPOSITION**:
For ANY two Kähler metrics `g₁, g₂` on the same compact Hausdorff complex manifold `M`, the
canonical Hodge pieces `H^{r, k - r}` in `ℂ ⊗_ℚ H^k_{sing}(M, ℚ)` are **IDENTICAL**! -/
theorem canonicalHodgePieceOfCInfHarmonics_eq_of_metrics {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g₁ g₂ : KahlerManifoldMetric n M)
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k)) (r : ℤ) :
    canonicalHodgePieceOfCInfHarmonics g₁ k
        (cinfHarmonicToCInfDeRham_surjective g₁ k) hDR hSing r =
      canonicalHodgePieceOfCInfHarmonics g₂ k
        (cinfHarmonicToCInfDeRham_surjective g₂ k) hDR hSing r := by
  have hle : ∀ (ga gb : KahlerManifoldMetric n M),
      canonicalHodgePieceOfCInfHarmonics ga k
          (cinfHarmonicToCInfDeRham_surjective ga k) hDR hSing r ≤
        canonicalHodgePieceOfCInfHarmonics gb k
          (cinfHarmonicToCInfDeRham_surjective gb k) hDR hSing r := by
    intro ga gb x hx
    by_cases hr : 0 ≤ r
    · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
      simp only [hr, ↓reduceIte, Submodule.mem_map] at hx
      obtain ⟨α, hα, rfl⟩ := hx
      have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr
      rw [← hcast]
      exact cinfClosedBidegree_mem_canonicalHodgePiece gb hDR hSing
        (cinfHarmonicDeRham_closed ga α.prop) hα
    · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx ⊢
      simp only [hr, ↓reduceIte] at hx ⊢
      exact hx
  exact le_antisymm (hle g₁ g₂) (hle g₂ g₁)

/-- **MULTIPLICATIVE HODGE COMPATIBILITY (`H^{p₁, k₁ - p₁} ⌣ H^{p₂, k₂ - p₂} ⊆ H^{p₁+p₂, …}`)**:
On ANY compact Hausdorff Kähler manifold `(M, g)` with de Rham / singular comparison bijections,
the complexified Alexander–Whitney cup product preserves the canonical Hodge bigrading! -/
theorem canonicalHodgePiece_cup_mem {n k₁ k₂ p₁ p₂ : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (hp₁ : p₁ ≤ k₁) (hp₂ : p₂ ≤ k₂)
    (hDR₁ : Function.Bijective (cinfDeRhamToSmoothSingular n M k₁))
    (hSing₁ : Function.Bijective (singularToSmoothSingular n M k₁))
    (hDR₂ : Function.Bijective (cinfDeRhamToSmoothSingular n M k₂))
    (hSing₂ : Function.Bijective (singularToSmoothSingular n M k₂))
    (hDR₁₂ : Function.Bijective (cinfDeRhamToSmoothSingular n M (k₁ + k₂)))
    (hSing₁₂ : Function.Bijective (singularToSmoothSingular n M (k₁ + k₂)))
    {x : Complexification (RationalSingularCohomology (TopCat.of M) k₁)}
    {y : Complexification (RationalSingularCohomology (TopCat.of M) k₂)}
    (hx : x ∈ canonicalHodgePieceOfCInfHarmonics g k₁
      (cinfHarmonicToCInfDeRham_surjective g k₁) hDR₁ hSing₁ (p₁ : ℤ))
    (hy : y ∈ canonicalHodgePieceOfCInfHarmonics g k₂
      (cinfHarmonicToCInfDeRham_surjective g k₂) hDR₂ hSing₂ (p₂ : ℤ)) :
    complexSingularCupProduct (TopCat.of M) k₁ k₂ x y ∈
      canonicalHodgePieceOfCInfHarmonics g (k₁ + k₂)
        (cinfHarmonicToCInfDeRham_surjective g (k₁ + k₂)) hDR₁₂ hSing₁₂ ((p₁ + p₂ : ℕ) : ℤ) := by
  dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx hy
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Submodule.mem_map] at hx hy
  obtain ⟨α, hα, rfl⟩ := hx
  obtain ⟨β, hβ, rfl⟩ := hy
  let ζ := cinfWedge n M k₁ k₂ α.val β.val
  have hζ_closed : cinfExtDeriv n M (k₁ + k₂) ζ = 0 :=
    cinfWedge_closed (cinfHarmonicDeRham_closed g α.prop) (cinfHarmonicDeRham_closed g β.prop)
  have hζ_bi : ζ ∈ CInfBidegreeForms n M (k₁ + k₂) (p₁ + p₂) :=
    cinfWedge_mem_bidegreeForms hp₁ hp₂ hα hβ
  have hEq :
      complexSingularCupProduct (TopCat.of M) k₁ k₂
          (cinfHarmonicToComplexSingularEquiv g k₁
            (cinfHarmonicToCInfDeRham_surjective g k₁) hDR₁ hSing₁ α)
          (cinfHarmonicToComplexSingularEquiv g k₂
            (cinfHarmonicToCInfDeRham_surjective g k₂) hDR₂ hSing₂ β) =
        (LinearEquiv.ofBijective (singularToSmoothSingular n M (k₁ + k₂)) hSing₁₂).symm
          (cinfDeRhamToSmoothSingular n M (k₁ + k₂) (cinfDeRhamClass ζ hζ_closed)) := by
    apply hSing₁₂.1
    have hsymm : singularToSmoothSingular n M (k₁ + k₂)
        ((LinearEquiv.ofBijective (singularToSmoothSingular n M (k₁ + k₂)) hSing₁₂).symm
          (cinfDeRhamToSmoothSingular n M (k₁ + k₂) (cinfDeRhamClass ζ hζ_closed))) =
        cinfDeRhamToSmoothSingular n M (k₁ + k₂) (cinfDeRhamClass ζ hζ_closed) :=
      (LinearEquiv.ofBijective (singularToSmoothSingular n M (k₁ + k₂)) hSing₁₂).apply_symm_apply _
    rw [hsymm, singularToSmoothSingular_complexCup]
    have h1 : singularToSmoothSingular n M k₁
        (cinfHarmonicToComplexSingularEquiv g k₁
          (cinfHarmonicToCInfDeRham_surjective g k₁) hDR₁ hSing₁ α) =
        cinfDeRhamToSmoothSingular n M k₁
          (cinfDeRhamClass α.val (cinfHarmonicDeRham_closed g α.prop)) :=
      (LinearEquiv.ofBijective (singularToSmoothSingular n M k₁) hSing₁).apply_symm_apply _
    have h2 : singularToSmoothSingular n M k₂
        (cinfHarmonicToComplexSingularEquiv g k₂
          (cinfHarmonicToCInfDeRham_surjective g k₂) hDR₂ hSing₂ β) =
        cinfDeRhamToSmoothSingular n M k₂
          (cinfDeRhamClass β.val (cinfHarmonicDeRham_closed g β.prop)) :=
      (LinearEquiv.ofBijective (singularToSmoothSingular n M k₂) hSing₂).apply_symm_apply _
    rw [h1, h2, ← cinfDeRhamToSmoothSingular_wedge_eq_cup]
    rfl
  dsimp only [LinearEquiv.coe_coe]
  rw [hEq]
  exact cinfClosedBidegree_mem_canonicalHodgePiece g hDR₁₂ hSing₁₂ hζ_closed hζ_bi

/-- **HYPERPLANE CLASS IS A CANONICAL `(1, 1)` HODGE CLASS** for EVERY projective embedding
`e : ProjectiveEmbedding toSpecC` of EVERY smooth projective variety `X / Spec ℂ`! -/
theorem smoothProjective_hyperplaneClass_mem_hodgePiece
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    complexificationMap _ e.hyperplaneClass ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) 2).hodgePiece
        (1 : ℤ) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let ι := e.holomorphicImmersion (d := d)
  let ge := ι.inducedKahlerMetric
  let ωe : CInfDifferentialForm d (ComplexPoints toSpecC) 2 :=
    ((Real.pi : ℂ)⁻¹) • SmoothDifferentialForm.toCInf 2 ge.kahlerForm
  have hωe_closed : cinfExtDeriv d (ComplexPoints toSpecC) 2 ωe = 0 := by
    dsimp only [ωe]
    rw [map_smul, ← toCInf_globalExtDeriv, ge.closed, map_zero, smul_zero]
  have hωe_bi : ωe ∈ CInfBidegreeForms d (ComplexPoints toSpecC) 2 1 := by
    refine Submodule.smul_mem _ _ ?_
    rw [mem_cinfBidegreeForms_iff_z_smul (by omega : 1 ≤ 2)]
    intro c hc w z v
    exact altTwoForm_oneOne_z_smul (ge.kahlerForm.inChart c hc w) (ge.oneOne c hc w) z v
  have hSing2 :=
    smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2
  have hDR2 :=
    smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2
  have hEq :
      complexificationMap _ e.hyperplaneClass =
        (LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecC) 2) hSing2).symm
          (cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) 2
            (cinfDeRhamClass ωe hωe_closed)) := by
    apply hSing2.1
    have hsymm : singularToSmoothSingular d (ComplexPoints toSpecC) 2
        ((LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecC) 2)
          hSing2).symm
            (cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) 2
              (cinfDeRhamClass ωe hωe_closed))) =
        cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) 2
          (cinfDeRhamClass ωe hωe_closed) :=
      (LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecC) 2)
        hSing2).apply_symm_apply _
    rw [hsymm]
    have hsm : cinfDeRhamClass ωe hωe_closed =
        ((Real.pi : ℂ)⁻¹) • deRhamToCInfDeRham d (ComplexPoints toSpecC) 2
          (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed) := by
      change (Submodule.Quotient.mk _ : CInfDeRhamCohomology d (ComplexPoints toSpecC) 2) =
        ((Real.pi : ℂ)⁻¹) • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      rfl
    rw [hsm, map_smul, smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := d) e,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_smul]
  rw [hEq]
  exact cinfClosedBidegree_mem_canonicalHodgePiece
    (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) hDR2 hSing2 hωe_closed hωe_bi

/-- **UNCONDITIONAL CANONICAL LEFSCHETZ HODGE-CLASS PRESERVATION (`hodgePiece` form)**:
For **EVERY** smooth projective variety `X / Spec ℂ`, **EVERY** projective embedding
`e : ProjectiveEmbedding toSpecC`, **EVERY** `p : ℕ`, and **EVERY** rational cohomology class
`α ∈ H^{2p}_{sing}(X(ℂ), ℚ)` with `1 ⊗ α ∈ H^{p, p}`:
`1 ⊗ (e.canonicalLefschetzStep p α) ∈ H^{p + 1, p + 1}`! -/
theorem smoothProjective_canonicalLefschetzStep_mem_hodgePiece
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (p : ℕ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : complexificationMap _ α ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
        (2 * p)).hodgePiece (p : ℤ)) :
    complexificationMap _ (e.canonicalLefschetzStep p α) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
        (2 * (p + 1))).hodgePiece ((p + 1 : ℕ) : ℤ) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  have hcup := canonicalHodgePiece_cup_mem
    (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
    (by omega : p ≤ 2 * p) (by omega : 1 ≤ 2)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2)
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
      (2 * p + 2))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
      (2 * p + 2))
    hα (smoothProjective_hyperplaneClass_mem_hodgePiece (d := d) e)
  rw [complexSingularCupProduct_complexificationMap] at hcup
  exact hcup

/-- **Iterated Canonical Lefschetz Hodge Preservation (`L_e^k`)**:
applies `smoothProjective_canonicalLefschetzStep_mem_hodgePiece` inductively `k` times! -/
theorem smoothProjective_canonicalLefschetzPow_mem_hodgePiece
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (p k : ℕ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : complexificationMap _ α ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
        (2 * p)).hodgePiece (p : ℤ)) :
    complexificationMap _ (e.canonicalLefschetzPow p k α) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
        (2 * (p + k))).hodgePiece ((p + k : ℕ) : ℤ) := by
  induction k with
  | zero => exact hα
  | succ k ih =>
    exact smoothProjective_canonicalLefschetzStep_mem_hodgePiece (d := d) e (p + k) ih

/-- Even-weight wrapper `PureHodgeStructure (2 * (p : ℤ))` of
`smoothProjective_canonicalPureHodgeStructure (2 * p)` so that `PureHodgeStructure.hodgeClasses`
applies directly without an integer-weight cast! -/
def smoothProjective_canonicalPureHodgeStructureEven
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    PureHodgeStructure (2 * (p : ℤ)) :=
  let H := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * p)
  { carrier := H.carrier
    addCommGroup := H.addCommGroup
    moduleQ := H.moduleQ
    finiteDimensional := H.finiteDimensional
    hodgePiece := H.hodgePiece
    isInternal := H.isInternal
    hodgeSymmetry := fun r x hx ↦ by
      have hs := H.hodgeSymmetry r x hx
      have hEq : ((2 * p : ℕ) : ℤ) - r = 2 * (p : ℤ) - r := by push_cast; ring
      rwa [hEq] at hs }

/-- **UNCONDITIONAL CANONICAL LEFSCHETZ HODGE-CLASS PRESERVATION (`hodgeClasses` form)**:
for EVERY smooth projective `X / Spec ℂ`, EVERY projective embedding `e`, and EVERY `p : ℕ`,
`e.canonicalLefschetzStep p` maps `Hdg^p(X)` into `Hdg^{p + 1}(X)`! -/
theorem smoothProjective_canonicalLefschetzStep_mem_hodgeClasses
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (p : ℕ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p).hodgeClasses) :
    e.canonicalLefschetzStep p α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
        (p + 1)).hodgeClasses :=
  smoothProjective_canonicalLefschetzStep_mem_hodgePiece (d := d) e p hα

/-- **Cup Product of Canonical Hodge Classes is a Canonical Hodge Class**:
if `α ∈ Hdg^{p₁}(X)` and `β ∈ Hdg^{p₂}(X)`, then `α ⌣ β ∈ Hdg^{p₁ + p₂}(X)`! -/
theorem smoothProjective_hodgeClasses_cup_mem
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {p₁ p₂ : ℕ}
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p₁)}
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p₂)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p₁).hodgeClasses)
    (hβ : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p₂).hodgeClasses) :
    cohomCast (by omega : 2 * p₁ + 2 * p₂ = 2 * (p₁ + p₂))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p₁) (2 * p₂) α β) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
        (p₁ + p₂)).hodgeClasses := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  have hcup := canonicalHodgePiece_cup_mem
    (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
    (by omega : p₁ ≤ 2 * p₁) (by omega : p₂ ≤ 2 * p₂)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p₁))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p₁))
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p₂))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p₂))
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
      (2 * p₁ + 2 * p₂))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
      (2 * p₁ + 2 * p₂))
    hα hβ
  change complexSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p₁) (2 * p₂)
      (complexificationMap _ α) (complexificationMap _ β) ∈ _ at hcup
  rw [complexSingularCupProduct_complexificationMap] at hcup
  have hcast_mem : ∀ {N₁ N₂ : ℕ} (hN : N₁ = N₂)
      (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) N₁),
      complexificationMap _ γ ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) N₁).hodgePiece
          ((p₁ + p₂ : ℕ) : ℤ) →
      complexificationMap _ (cohomCast hN γ) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) N₂).hodgePiece
          ((p₁ + p₂ : ℕ) : ℤ) := by
    rintro N₁ _ rfl γ hγ
    exact hγ
  exact hcast_mem (by omega : 2 * p₁ + 2 * p₂ = 2 * (p₁ + p₂)) _ hcup

end HodgeConjecture.Cohomology

-- === BÖLÜM 4: SmoothProjectiveHodgePackage Nokta-Notasyonu Sarmalayıcıları ===

namespace HodgeConjecture.Cycles.SmoothProjectiveHodgePackage

open HodgeConjecture.Cohomology

/-- Metric-independence identification: `X.canonicalPureHodgeStructure k` has the EXACT same
Hodge-piece membership as `smoothProjective_canonicalPureHodgeStructure k`! -/
theorem mem_canonicalPureHodgeStructure_hodgePiece_iff
    (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) (r : ℤ)
    (x : Complexification (RationalSingularCohomology X.analyticSpace k)) :
    x ∈ (X.canonicalPureHodgeStructure k).hodgePiece r ↔
      x ∈ (smoothProjective_canonicalPureHodgeStructure (d := X.dim) (toSpecC := X.toSpecC)
        k).hodgePiece r := by
  let := smoothProjectiveChartedSpace X.dim X.toSpecC
  let := smoothProjectiveIsManifold X.dim X.toSpecC
  have hDR := smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := X.dim)
    (toSpecC := X.toSpecC) k
  have hSing := smoothProjective_singularToSmoothSingular_bijective (d := X.dim)
    (toSpecC := X.toSpecC) k
  have heq := canonicalHodgePieceOfCInfHarmonics_eq_of_metrics
    (X.kahlerMetric : KahlerManifoldMetric X.dim (ComplexPoints X.toSpecC))
    (smoothProjective_kahlerMetric (d := X.dim) (toSpecC := X.toSpecC)) hDR hSing r
  constructor <;> intro hx
  · change x ∈ canonicalHodgePieceOfCInfHarmonics
        (X.kahlerMetric : KahlerManifoldMetric X.dim (ComplexPoints X.toSpecC)) k _ hDR hSing r
      at hx
    rw [heq] at hx
    exact hx
  · change x ∈ canonicalHodgePieceOfCInfHarmonics
        (smoothProjective_kahlerMetric (d := X.dim) (toSpecC := X.toSpecC)) k _ hDR hSing r
      at hx
    rw [← heq] at hx
    exact hx

/-- **Canonical Lefschetz Step Preserves Canonical Hodge Classes** on EVERY
`SmoothProjectiveHodgePackage` (`∀ p : ℕ`)! -/
theorem canonicalLefschetzStep_mem_canonicalHodgePiece
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ)
    {α : RationalSingularCohomology X.analyticSpace (2 * p)}
    (hα : complexificationMap _ α ∈ (X.canonicalPureHodgeStructure (2 * p)).hodgePiece (p : ℤ)) :
    complexificationMap _ (X.projEmbedding.canonicalLefschetzStep p α) ∈
      (X.canonicalPureHodgeStructure (2 * (p + 1))).hodgePiece ((p + 1 : ℕ) : ℤ) := by
  rw [X.mem_canonicalPureHodgeStructure_hodgePiece_iff (2 * p) (p : ℤ)] at hα
  rw [X.mem_canonicalPureHodgeStructure_hodgePiece_iff (2 * (p + 1)) ((p + 1 : ℕ) : ℤ)]
  exact smoothProjective_canonicalLefschetzStep_mem_hodgePiece (d := X.dim) X.projEmbedding p hα

/-- **Iterated Canonical Lefschetz Operator Preserves Canonical Hodge Classes** on EVERY
`SmoothProjectiveHodgePackage` (`∀ p k : ℕ`)! -/
theorem canonicalLefschetzPow_mem_canonicalHodgePiece
    (X : SmoothProjectiveHodgePackage.{u}) (p k : ℕ)
    {α : RationalSingularCohomology X.analyticSpace (2 * p)}
    (hα : complexificationMap _ α ∈ (X.canonicalPureHodgeStructure (2 * p)).hodgePiece (p : ℤ)) :
    complexificationMap _ (X.projEmbedding.canonicalLefschetzPow p k α) ∈
      (X.canonicalPureHodgeStructure (2 * (p + k))).hodgePiece ((p + k : ℕ) : ℤ) := by
  rw [X.mem_canonicalPureHodgeStructure_hodgePiece_iff (2 * p) (p : ℤ)] at hα
  rw [X.mem_canonicalPureHodgeStructure_hodgePiece_iff (2 * (p + k)) ((p + k : ℕ) : ℤ)]
  exact smoothProjective_canonicalLefschetzPow_mem_hodgePiece (d := X.dim) X.projEmbedding p k hα

end HodgeConjecture.Cycles.SmoothProjectiveHodgePackage
