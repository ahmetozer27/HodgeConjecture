/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ManifoldDifferentialForms
public import HodgeConjecture.Cohomology.DolbeaultKahlerPackage
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Algebra.DirectSum.Module

/-!
# Sub-phase 3C-1: Global Wedge Product, Graded Leibniz Rule, `(p, q)`-Bidegree Splitting,
# Global Dolbeault `∂, ∂̄` Complex & Holomorphic Pullback

This module implements the first half of **Sub-phase 3C** of the Zero-Interface-Trap Roadmap
(Item 3 — Canonical Hodge Decomposition):

1. **Pointwise & Global Wedge Product (`altWedge`, `globalWedge`)**:
   - Constructed directly from Mathlib's `AlternatingMap.domCoprod`, proved continuous, `C^ω`,
     pullback-functorial (`altWedge_compContinuousLinearMap`), graded skew-commutative
     (`globalWedge_comm`), and associative (`globalWedge_assoc`).
2. **Exact Graded Leibniz Rule (`extDeriv_altWedge`, `globalExtDeriv_wedge`)**:
   - Proved for ALL degrees `p, q : ℕ` via the full-permutation expansion `altWedge_eq_perm_sum`
     and `Equiv.Perm.decomposeFin'`, yielding `d(α ∧ β) = dα ∧ β + (-1)^p • (α ∧ dβ)` on every
     complex manifold `M`, together with real-function product rule `extDeriv_smul_real_fun`
     and closed Fubini–Study powers `fubiniStudyPower N m` (`d(ω_FS^m) = 0`).
3. **Arbitrary `(p, q)`-Bidegree Decomposition (`Ω^k(M) = ⨁_{p+q=k} Ω^{p,q}(M)`)**:
   - Constructs holomorphic-invariant idempotent bidegree projections `globalBidegreeProj N M k p`,
     proves mutual orthogonality, resolution of the identity, `ℂ^×`-weight characterization
     `mem_bidegreeForms_iff_z_smul`, **`isInternal_bidegreeForms`**, wedge/conjugation
     compatibility, and top-degree vanishing `bidegreeForms_eq_bot_of_gt` (`p > N` or `k - p > N`).
4. **Global Dolbeault Operators `∂`, `∂̄` in All Degrees & `DolbeaultComplexPackage`**:
   - Proves `d(Ω^{p,q}) ⊆ Ω^{p+1,q} ⊕ Ω^{p,q+1}`, `d = ∂ + ∂̄`, `∂² = 0`, `∂̄² = 0`, and
     `∂ ∂̄ + ∂̄ ∂ = 0` in **every degree `k : ℕ`**, and instantiates Phase 11's
     **`DolbeaultComplexPackage`** on `⨁_k SmoothDifferentialForm N M k` for ANY complex manifold!
5. **Holomorphic Pullback (`pullbackForm`) & Induced Projective Submanifold Kähler Form**:
   - Pulls back differential forms along any `ContMDiff ω` holomorphic map `f : M₁ → M₂` (commuting
     with `d`, `∧`, `π_{p,q}`), and equips any holomorphic immersion `ι : M ↪ ℙ^N_ℂ(ℂ)` with the
     closed strictly positive `(1, 1)` Kähler form `ι^* ω_FS` and volume form `(ι^* ω_FS)^n / n!`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles AlgebraicGeometry Topology Set Filter Function
open scoped Manifold ContDiff DirectSum

universe u

-- === SECTION 1: Pointwise Exterior Product (altWedge), Pullback, Commutativity, and Associativity ===

/-- Reindexing continuous alternating maps along an equality of degrees `m = n` via `finCongr h`. -/
def altDomCast {N m n : ℕ} (h : m = n) :
    ((Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) ≃L[ℝ] ((Fin N → ℂ) [⋀^Fin n]→L[ℝ] ℂ) :=
  let hfwd : ∀ (a : (Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (v : Fin n → Fin N → ℂ),
      ‖(a.toAlternatingMap.domDomCongr (finCongr h)) v‖ ≤ ‖a‖ * ∏ j : Fin n, ‖v j‖ :=
    fun a v ↦ by
      have hprod : ∏ i : Fin m, ‖(v ∘ finCongr h) i‖ = ∏ j : Fin n, ‖v j‖ :=
        Fintype.prod_equiv (finCongr h) _ _ fun _ ↦ rfl
      exact (a.le_opNorm (v ∘ finCongr h)).trans_eq (by rw [hprod])
  let hbwd : ∀ (b : (Fin N → ℂ) [⋀^Fin n]→L[ℝ] ℂ) (v : Fin m → Fin N → ℂ),
      ‖(b.toAlternatingMap.domDomCongr (finCongr h).symm) v‖ ≤ ‖b‖ * ∏ j : Fin m, ‖v j‖ :=
    fun b v ↦ by
      have hprod : ∏ i : Fin n, ‖(v ∘ (finCongr h).symm) i‖ = ∏ j : Fin m, ‖v j‖ :=
        Fintype.prod_equiv (finCongr h).symm _ _ fun _ ↦ rfl
      exact (b.le_opNorm (v ∘ (finCongr h).symm)).trans_eq (by rw [hprod])
  let fwd : ((Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin N → ℂ) [⋀^Fin n]→L[ℝ] ℂ) :=
    { toFun := fun a ↦ (a.toAlternatingMap.domDomCongr (finCongr h)).mkContinuous ‖a‖ (hfwd a)
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  let bwd : ((Fin N → ℂ) [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) :=
    { toFun := fun b ↦
        (b.toAlternatingMap.domDomCongr (finCongr h).symm).mkContinuous ‖b‖ (hbwd b)
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  let fwdC : ((Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin n]→L[ℝ] ℂ) :=
    fwd.mkContinuous 1 fun a ↦ by
      rw [one_mul]
      exact AlternatingMap.mkContinuous_norm_le _ (norm_nonneg a) (hfwd a)
  let bwdC : ((Fin N → ℂ) [⋀^Fin n]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) :=
    bwd.mkContinuous 1 fun b ↦ by
      rw [one_mul]
      exact AlternatingMap.mkContinuous_norm_le _ (norm_nonneg b) (hbwd b)
  { toFun := fwdC
    invFun := bwdC
    map_add' := fwdC.map_add
    map_smul' := fwdC.map_smul
    left_inv := fun a ↦ by
      ext v
      change a ((v ∘ (finCongr h).symm) ∘ finCongr h) = a v
      congr 1
    right_inv := fun b ↦ by
      ext v
      change b ((v ∘ finCongr h) ∘ (finCongr h).symm) = b v
      congr 1
    continuous_toFun := fwdC.continuous
    continuous_invFun := bwdC.continuous }

@[simp]
lemma altDomCast_apply {N m n : ℕ} (h : m = n)
    (a : (Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (v : Fin n → Fin N → ℂ) :
    altDomCast h a v = a (v ∘ finCongr h) :=
  rfl

@[simp]
lemma altDomCast_rfl {N m : ℕ} (a : (Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) :
    altDomCast (rfl : m = m) a = a := by
  ext v
  rfl

lemma altDomCast_smul_complex {N m n : ℕ} (h : m = n) (c : ℂ)
    (a : (Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) :
    altDomCast h (c • a) = c • altDomCast h a := by
  ext v
  rfl

lemma altDomCast_compCLM {N m n : ℕ} (h : m = n)
    (a : (Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) :
    (altDomCast h a).compContinuousLinearMap L =
      altDomCast h (a.compContinuousLinearMap L) := by
  ext v
  rfl

/-- Algebraic wedge product on alternating forms via Mathlib's `AlternatingMap.domCoprod`
composed with `LinearMap.mul' ℝ ℂ` and `finSumFinEquiv`. -/
def altWedgeAlg {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    (Fin N → ℂ) [⋀^Fin (p + q)]→ₗ[ℝ] ℂ :=
  ((LinearMap.mul' ℝ ℂ).compAlternatingMap
    (a.toAlternatingMap.domCoprod b.toAlternatingMap)).domDomCongr finSumFinEquiv

lemma altWedgeAlg_apply {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p + q) → Fin N → ℂ) :
    altWedgeAlg a b v =
      LinearMap.mul' ℝ ℂ
        ((a.toAlternatingMap.domCoprod b.toAlternatingMap) (v ∘ finSumFinEquiv)) :=
  rfl

lemma altWedgeAlg_norm_le {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p + q) → Fin N → ℂ) :
    ‖altWedgeAlg a b v‖ ≤
      (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖a‖ * ‖b‖ *
        ∏ k : Fin (p + q), ‖v k‖ := by
  rw [altWedgeAlg_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply, _root_.map_sum]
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
          have hnorm_sign :
              ‖(Equiv.Perm.sign τ : ℤ) •
                  (a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i)))) *
                    b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j)))))‖ =
                ‖a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i))))‖ *
                  ‖b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j))))‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          change ‖(Equiv.Perm.sign τ : ℤ) •
              (a (fun i ↦ v (finSumFinEquiv (τ (Sum.inl i)))) *
                b (fun j ↦ v (finSumFinEquiv (τ (Sum.inr j)))))‖ ≤ _
          rw [hnorm_sign]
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
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Pointwise Continuous Alternating Wedge Product `a ∧ b`**:
maps a `p`-form and a `q`-form on `Fin N → ℂ` to a `(p + q)`-form. -/
def altWedge {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    (Fin N → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ :=
  (altWedgeAlg a b).mkContinuous
    ((Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖a‖ * ‖b‖)
    (altWedgeAlg_norm_le a b)

lemma altWedge_apply {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p + q) → Fin N → ℂ) :
    altWedge a b v = altWedgeAlg a b v :=
  rfl

/-- **Full-Permutation Expansion of the Pointwise Wedge Product**:
`(p! * q!) * (a ∧ b)(v)` equals the signed sum over all `τ : Perm (Fin (p + q))`. -/
theorem altWedge_eq_perm_sum {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p + q) → Fin N → ℂ) :
    ((p.factorial * q.factorial : ℕ) : ℂ) * altWedge a b v =
      ∑ τ : Equiv.Perm (Fin (p + q)),
        (Equiv.Perm.sign τ : ℤ) •
          (a (fun i : Fin p ↦ v (τ (Fin.castAdd q i))) *
           b (fun j : Fin q ↦ v (τ (Fin.natAdd p j)))) := by
  have halt := MultilinearMap.domCoprod_alternatization_eq a.toAlternatingMap b.toAlternatingMap
  have h1 := congrArg (fun f ↦ LinearMap.mul' ℝ ℂ (f (v ∘ finSumFinEquiv))) halt
  simp only [_root_.smul_apply, Fintype.card_fin, map_nsmul,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, _root_.map_sum, map_zsmul_unit, LinearMap.mul'_apply] at h1
  have hlhs :
      ((p.factorial * q.factorial : ℕ) : ℂ) * altWedge a b v =
        (p.factorial * q.factorial) •
          LinearMap.mul' ℝ ℂ
            ((a.toAlternatingMap.domCoprod b.toAlternatingMap) (v ∘ finSumFinEquiv)) := by
    rw [nsmul_eq_mul, altWedge_apply, altWedgeAlg_apply]
  rw [hlhs, ← h1]
  refine Fintype.sum_equiv (Equiv.permCongr finSumFinEquiv) _ _ fun σ ↦ ?_
  have hsign : Equiv.Perm.sign (Equiv.permCongr finSumFinEquiv σ) = Equiv.Perm.sign σ :=
    Equiv.Perm.sign_permCongr finSumFinEquiv σ
  rw [hsign]
  congr 1
  congr 1
  · change a _ = a _
    congr 1
    funext i
    simp [Equiv.permCongr_apply]
  · change b _ = b _
    congr 1
    funext j
    simp [Equiv.permCongr_apply]

private lemma fact_mul_fact_ne_zero (p q : ℕ) :
    ((p.factorial * q.factorial : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q)

lemma altWedge_add_left {N p q : ℕ}
    (a₁ a₂ : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge (a₁ + a₂) b = altWedge a₁ b + altWedge a₂ b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  rw [ContinuousAlternatingMap.add_apply, mul_add, altWedge_eq_perm_sum, altWedge_eq_perm_sum,
    altWedge_eq_perm_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ContinuousAlternatingMap.add_apply, add_mul, smul_add]

lemma altWedge_add_right {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b₁ b₂ : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge a (b₁ + b₂) = altWedge a b₁ + altWedge a b₂ := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  rw [ContinuousAlternatingMap.add_apply, mul_add, altWedge_eq_perm_sum, altWedge_eq_perm_sum,
    altWedge_eq_perm_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ContinuousAlternatingMap.add_apply, mul_add, smul_add]

lemma altWedge_smul_left {N p q : ℕ} (c : ℂ)
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge (c • a) b = c • altWedge a b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
    altWedge_eq_perm_sum, altWedge_eq_perm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  ring

lemma altWedge_smul_right {N p q : ℕ} (c : ℂ)
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge a (c • b) = c • altWedge a b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
    altWedge_eq_perm_sum, altWedge_eq_perm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  ring

@[simp]
lemma altWedge_zero_left_form {N p q : ℕ} (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge (0 : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) b = 0 := by
  simpa using altWedge_smul_left (0 : ℂ) (0 : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) b

@[simp]
lemma altWedge_zero_right_form {N p q : ℕ} (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) :
    altWedge a (0 : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) = 0 := by
  simpa using altWedge_smul_right (0 : ℂ) a (0 : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ)

lemma altWedge_zero_deg_left {N q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge a b = a Fin.elim0 • altDomCast (Nat.zero_add q).symm b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero 0 q)
  rw [altWedge_eq_perm_sum, ContinuousAlternatingMap.smul_apply, smul_eq_mul, altDomCast_apply]
  have hterm : ∀ τ : Equiv.Perm (Fin (0 + q)),
      (Equiv.Perm.sign τ : ℤ) •
        (a (fun i : Fin 0 ↦ v (τ (Fin.castAdd q i))) *
         b (fun j : Fin q ↦ v (τ (Fin.natAdd 0 j)))) =
      a Fin.elim0 * b (v ∘ finCongr (Nat.zero_add q).symm) := by
    intro τ
    have ha : (fun i : Fin 0 ↦ v (τ (Fin.castAdd q i))) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [ha]
    let τ' : Equiv.Perm (Fin q) := Equiv.permCongr (finCongr (Nat.zero_add q)) τ
    have hbv : (fun j : Fin q ↦ v (τ (Fin.natAdd 0 j))) =
        (v ∘ finCongr (Nat.zero_add q).symm) ∘ τ' := by
      funext j
      simp [τ', Equiv.permCongr_apply]
    have hperm : b ((v ∘ finCongr (Nat.zero_add q).symm) ∘ τ') =
        (Equiv.Perm.sign τ' : ℤ) • b (v ∘ finCongr (Nat.zero_add q).symm) :=
      b.toAlternatingMap.map_perm (v ∘ finCongr (Nat.zero_add q).symm) τ'
    rw [hbv, hperm]
    have hs : Equiv.Perm.sign τ' = Equiv.Perm.sign τ :=
      Equiv.Perm.sign_permCongr (finCongr (Nat.zero_add q)) τ
    rw [hs]
    have hsq : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simp only [zsmul_eq_mul]
    calc
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (a Fin.elim0 * (((Equiv.Perm.sign τ : ℤ) : ℂ) * b (v ∘ finCongr (Nat.zero_add q).symm)))
        = ((((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ)) *
            (a Fin.elim0 * b (v ∘ finCongr (Nat.zero_add q).symm)) := by
            push_cast; ring
      _ = a Fin.elim0 * b (v ∘ finCongr (Nat.zero_add q).symm) := by rw [hsq]; simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.zero_add, nsmul_eq_mul, Nat.factorial_zero, one_mul]

lemma altWedge_norm_le {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    ‖altWedge a b‖ ≤
      (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖a‖ * ‖b‖ :=
  AlternatingMap.mkContinuous_norm_le (altWedgeAlg a b)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg a)) (norm_nonneg b))
    (altWedgeAlg_norm_le a b)

/-- Continuous bilinear map bundling `altWedge` over `ℝ` (giving `ContDiff ℝ ω` for free!). -/
def altWedgeCLM (N p q : ℕ) :
    ((Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ]
      ((Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ altWedge a b
          map_add' := altWedge_add_right a
          map_smul' := fun r b ↦ by
            simpa [Complex.real_smul] using altWedge_smul_right (r : ℂ) a b }
      map_add' := fun a₁ a₂ ↦ by ext b v; exact congrArg (fun f ↦ f v) (altWedge_add_left a₁ a₂ b)
      map_smul' := fun r a ↦ by
        ext b v
        simpa [Complex.real_smul] using congrArg (fun f ↦ f v) (altWedge_smul_left (r : ℂ) a b) }
    (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ)
    altWedge_norm_le

@[simp]
lemma altWedgeCLM_apply {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedgeCLM N p q a b = altWedge a b :=
  rfl

lemma contDiffOn_altWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N p q : ℕ} {s : Set E}
    {α : E → (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ} {β : E → (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ}
    (hα : ContDiffOn ℝ ω α s) (hβ : ContDiffOn ℝ ω β s) :
    ContDiffOn ℝ ω (fun x ↦ altWedge (α x) (β x)) s :=
  ((altWedgeCLM N p q).contDiff.comp_contDiffOn hα).clm_apply hβ

/-- **Pullback Functoriality of Pointwise Wedge Product**:
`f^*(a ∧ b) = f^*(a) ∧ f^*(b)` for ANY continuous `ℝ`-linear map `L`. -/
theorem altWedge_compContinuousLinearMap {N₁ N₂ p q : ℕ}
    (a : (Fin N₂ → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N₂ → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
    (L : (Fin N₁ → ℂ) →L[ℝ] (Fin N₂ → ℂ)) :
    (altWedge a b).compContinuousLinearMap L =
      altWedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [altWedge_eq_perm_sum, altWedge_eq_perm_sum]
  rfl

/-- Helper: block-swap permutation on `Fin (p + q)` swapping the first `p` and last `q` indices. -/
def blockSwapPerm (p q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  (finSumFinEquiv (m := p) (n := q)).symm.trans
    ((Equiv.sumComm (Fin p) (Fin q)).trans
      ((finSumFinEquiv (m := q) (n := p)).trans (finCongr (Nat.add_comm q p))))

lemma blockSwapPerm_castAdd (p q : ℕ) (i : Fin p) :
    blockSwapPerm p q (Fin.castAdd q i) = finCongr (Nat.add_comm q p) (Fin.natAdd q i) := by
  simp [blockSwapPerm]

lemma blockSwapPerm_natAdd (p q : ℕ) (j : Fin q) :
    blockSwapPerm p q (Fin.natAdd p j) = finCongr (Nat.add_comm q p) (Fin.castAdd p j) := by
  simp [blockSwapPerm]

lemma sign_blockSwapPerm (p q : ℕ) :
    Equiv.Perm.sign (blockSwapPerm p q) = (-1 : ℤˣ) ^ (p * q) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hval : ∀ x : Fin (p + q),
      (blockSwapPerm p q x).val = if x.val < p then q + x.val else x.val - p := by
    intro x
    rcases finSumFinEquiv.surjective x with ⟨i | j, rfl⟩
    · rw [finSumFinEquiv_apply_left, blockSwapPerm_castAdd]
      simp [i.isLt, Nat.add_comm]
    · rw [finSumFinEquiv_apply_right, blockSwapPerm_natAdd]
      simp [show ¬ (p + j.val < p) by omega]
  have hprod :
      ∏ i : Fin (p + q), ∏ j ∈ Finset.Ioi i,
          (if blockSwapPerm p q i < blockSwapPerm p q j then (1 : ℤˣ) else -1) =
        ∏ i : Fin (p + q), ∏ j ∈ Finset.Ioi i,
          (if i.val < p ∧ p ≤ j.val then (-1 : ℤˣ) else 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    change (if (blockSwapPerm p q i).val < (blockSwapPerm p q j).val then (1 : ℤˣ) else -1) = _
    rw [hval i, hval j]
    by_cases hi : i.val < p <;> by_cases hj' : j.val < p
    · have h1 : q + i.val < q + j.val := by omega
      simp [hi, hj', h1, show ¬ (p ≤ j.val) by omega]
    · have h1 : ¬ (q + i.val < j.val - p) := by omega
      have h2 : p ≤ j.val := by omega
      simp [hi, hj', h1, h2]
    · omega
    · have h1 : i.val - p < j.val - p := by omega
      simp [hi, hj', h1]
  rw [hprod]
  have hsplit :
      ∏ i : Fin (p + q), ∏ j ∈ Finset.Ioi i, (if i.val < p ∧ p ≤ j.val then (-1 : ℤˣ) else 1) =
        ∏ i : Fin p, ∏ _j : Fin q, (-1 : ℤˣ) := by
    rw [← Fintype.prod_equiv (finSumFinEquiv (m := p) (n := q)) _ _ (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    have hright :
        ∏ j : Fin q, ∏ k ∈ Finset.Ioi (finSumFinEquiv (m := p) (n := q) (Sum.inr j)),
            (if (finSumFinEquiv (m := p) (n := q) (Sum.inr j)).val < p ∧ p ≤ k.val then (-1 : ℤˣ)
              else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k _ ↦ ?_
      rw [finSumFinEquiv_apply_right]
      simp [show ¬ (p + j.val < p) by omega]
    rw [hright, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [finSumFinEquiv_apply_left]
    have hIoi_eq :
        ∏ k ∈ Finset.Ioi (Fin.castAdd q i),
            (if (Fin.castAdd q i).val < p ∧ p ≤ k.val then (-1 : ℤˣ) else 1) =
          ∏ _k ∈ Finset.univ.filter (fun k : Fin (p + q) ↦ p ≤ k.val), (-1 : ℤˣ) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and,
        Fin.val_castAdd, i.isLt, Fin.lt_def]
      constructor
      · exact fun h ↦ h.2
      · intro h; exact ⟨by omega, h⟩
    rw [hIoi_eq, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hcard :
        (Finset.univ.filter (fun k : Fin (p + q) ↦ p ≤ k.val)) =
          Finset.univ.map ⟨Fin.natAdd p, Fin.natAdd_injective q p⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hk
        refine ⟨⟨k.val - p, by omega⟩, ?_⟩
        ext
        simp [Nat.add_sub_of_le hk]
      · rintro ⟨j, rfl⟩
        simp
    rw [hcard, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hsplit]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm q p]

/-- **Graded Skew-Commutativity of the Pointwise Wedge Product**:
`b ∧ a = (-1)^{p * q} • (a ∧ b)`. -/
theorem altWedge_comm {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altDomCast (Nat.add_comm q p) (altWedge b a) = ((-1 : ℂ) ^ (p * q)) • altWedge a b := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  have hcast : ((p.factorial * q.factorial : ℕ) : ℂ) = ((q.factorial * p.factorial : ℕ) : ℂ) := by
    rw [Nat.mul_comm]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm _ ((-1 : ℂ) ^ (p * q)), mul_assoc, altWedge_eq_perm_sum, Finset.mul_sum,
    altDomCast_apply, hcast, altWedge_eq_perm_sum]
  let eSwap : Equiv.Perm (Fin (q + p)) ≃ Equiv.Perm (Fin (p + q)) :=
    (Equiv.permCongr (finCongr (Nat.add_comm q p))).trans
      (Equiv.mulRight (blockSwapPerm p q))
  refine Fintype.sum_equiv eSwap _ _ fun σ ↦ ?_
  have hsign : Equiv.Perm.sign (eSwap σ) = Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (p * q) := by
    dsimp [eSwap]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, sign_blockSwapPerm]
  have hval_a :
      (fun i : Fin p ↦ v ((eSwap σ) (Fin.castAdd q i))) =
        fun i : Fin p ↦ v (finCongr (Nat.add_comm q p) (σ (Fin.natAdd q i))) := by
    ext i
    simp [eSwap, blockSwapPerm_castAdd, Equiv.permCongr_apply]
  have hval_b :
      (fun j : Fin q ↦ v ((eSwap σ) (Fin.natAdd p j))) =
        fun j : Fin q ↦ v (finCongr (Nat.add_comm q p) (σ (Fin.castAdd p j))) := by
    ext j
    simp [eSwap, blockSwapPerm_natAdd, Equiv.permCongr_apply]
  rw [hsign, hval_a, hval_b]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zsmul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, comp_apply]
  have hsq : ((-1 : ℂ) ^ (p * q)) * ((-1 : ℂ) ^ (p * q)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (↑(Equiv.Perm.sign σ : ℤ) : ℂ) * (b _ * a _)
      = (((-1 : ℂ) ^ (p * q)) * ((-1 : ℂ) ^ (p * q))) *
          ((↑(Equiv.Perm.sign σ : ℤ) : ℂ) * (a _ * b _)) := by rw [hsq, one_mul]; ring
    _ = (-1 : ℂ) ^ (p * q) *
          ((↑(Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (p * q) * (a _ * b _)) := by ring

/-- Embed `σ : Perm (Fin p)` into `Perm (Fin (p + q))` acting on the first `p` indices. -/
def embedLeftPerm {p : ℕ} (σ : Equiv.Perm (Fin p)) (q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  Equiv.permCongr (finSumFinEquiv (m := p) (n := q))
    (Equiv.Perm.sumCongrHom (Fin p) (Fin q) (σ, 1))

/-- Embed `σ : Perm (Fin q)` into `Perm (Fin (p + q))` acting on the last `q` indices. -/
def embedRightPerm (p : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (p + q)) :=
  Equiv.permCongr (finSumFinEquiv (m := p) (n := q))
    (Equiv.Perm.sumCongrHom (Fin p) (Fin q) (1, σ))

lemma embedLeftPerm_castAdd {p : ℕ} (σ : Equiv.Perm (Fin p)) (q : ℕ) (i : Fin p) :
    embedLeftPerm σ q (Fin.castAdd q i) = Fin.castAdd q (σ i) := by
  simp [embedLeftPerm, Equiv.permCongr_apply]

lemma embedLeftPerm_natAdd {p : ℕ} (σ : Equiv.Perm (Fin p)) (q : ℕ) (j : Fin q) :
    embedLeftPerm σ q (Fin.natAdd p j) = Fin.natAdd p j := by
  simp [embedLeftPerm, Equiv.permCongr_apply]

lemma sign_embedLeftPerm {p : ℕ} (σ : Equiv.Perm (Fin p)) (q : ℕ) :
    Equiv.Perm.sign (embedLeftPerm σ q) = Equiv.Perm.sign σ := by
  simp [embedLeftPerm]

lemma embedRightPerm_castAdd (p : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q)) (i : Fin p) :
    embedRightPerm p σ (Fin.castAdd q i) = Fin.castAdd q i := by
  simp [embedRightPerm, Equiv.permCongr_apply]

lemma embedRightPerm_natAdd (p : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q)) (j : Fin q) :
    embedRightPerm p σ (Fin.natAdd p j) = Fin.natAdd p (σ j) := by
  simp [embedRightPerm, Equiv.permCongr_apply]

lemma sign_embedRightPerm (p : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (embedRightPerm p σ) = Equiv.Perm.sign σ := by
  simp [embedRightPerm]

/-- **Associativity of the Pointwise Wedge Product**: `(a ∧ b) ∧ c = a ∧ (b ∧ c)`. -/
theorem altWedge_assoc {N p q r : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
    (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
    (c : (Fin N → ℂ) [⋀^Fin r]→L[ℝ] ℂ) :
    altDomCast (Nat.add_assoc p q r) (altWedge (altWedge a b) c) =
      altWedge a (altWedge b c) := by
  ext v
  have hden : ((p.factorial * q.factorial * r.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero
      (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))
      (Nat.factorial_ne_zero r)
  have hpq_ne : (((p + q).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (p + q)
  have hqr_ne : (((q + r).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (q + r)
  let tripleSum : ℂ :=
    ∑ τ : Equiv.Perm (Fin (p + (q + r))),
      (Equiv.Perm.sign τ : ℤ) •
        (a (fun i : Fin p ↦ v (τ (Fin.castAdd (q + r) i))) *
         b (fun j : Fin q ↦ v (τ (Fin.natAdd p (Fin.castAdd r j)))) *
         c (fun k : Fin r ↦ v (τ (Fin.natAdd p (Fin.natAdd q k)))))
  have hLHS :
      ((p.factorial * q.factorial * r.factorial : ℕ) : ℂ) *
        altDomCast (Nat.add_assoc p q r) (altWedge (altWedge a b) c) v = tripleSum := by
    apply mul_left_cancel₀ hpq_ne
    have hcoeff :
        (((p + q).factorial : ℕ) : ℂ) * ((p.factorial * q.factorial * r.factorial : ℕ) : ℂ) =
          ((p.factorial * q.factorial : ℕ) : ℂ) * (((p + q).factorial * r.factorial : ℕ) : ℂ) := by
      push_cast; ring
    rw [← mul_assoc, hcoeff, mul_assoc, altDomCast_apply, altWedge_eq_perm_sum, Finset.mul_sum]
    have hstep :
        ∀ τ : Equiv.Perm (Fin ((p + q) + r)),
          ((p.factorial * q.factorial : ℕ) : ℂ) *
            ((Equiv.Perm.sign τ : ℤ) •
              (altWedge a b (fun i ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.castAdd r i)))) *
               c (fun k ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.natAdd (p + q) k)))))) =
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign (τ * embedLeftPerm σ r) : ℤ) •
              (a (fun i : Fin p ↦ v (finCongr (Nat.add_assoc p q r)
                  ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.castAdd q i))))) *
               b (fun j : Fin q ↦ v (finCongr (Nat.add_assoc p q r)
                  ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.natAdd p j))))) *
               c (fun k : Fin r ↦ v (finCongr (Nat.add_assoc p q r)
                  ((τ * embedLeftPerm σ r) (Fin.natAdd (p + q) k))))) := by
      intro τ
      have hmul :
          ((p.factorial * q.factorial : ℕ) : ℂ) *
            ((Equiv.Perm.sign τ : ℤ) •
              (altWedge a b (fun i ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.castAdd r i)))) *
               c (fun k ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.natAdd (p + q) k)))))) =
          (Equiv.Perm.sign τ : ℤ) •
            ((((p.factorial * q.factorial : ℕ) : ℂ) *
              altWedge a b (fun i ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.castAdd r i))))) *
             c (fun k ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.natAdd (p + q) k))))) := by
        simp only [zsmul_eq_mul]; ring
      rw [hmul, altWedge_eq_perm_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Equiv.Perm.sign_mul, sign_embedLeftPerm]
      have ha_eq : (fun i : Fin p ↦ v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.castAdd q i))))) =
          fun i : Fin p ↦ v (finCongr (Nat.add_assoc p q r)
            (τ (Fin.castAdd r (σ (Fin.castAdd q i))))) := by
        funext i; simp [embedLeftPerm_castAdd]
      have hb_eq : (fun j : Fin q ↦ v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.natAdd p j))))) =
          fun j : Fin q ↦ v (finCongr (Nat.add_assoc p q r)
            (τ (Fin.castAdd r (σ (Fin.natAdd p j))))) := by
        funext j; simp [embedLeftPerm_castAdd]
      have hc_eq : (fun k : Fin r ↦ v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r) (Fin.natAdd (p + q) k)))) =
          fun k : Fin r ↦ v (finCongr (Nat.add_assoc p q r) (τ (Fin.natAdd (p + q) k))) := by
        funext k; simp [embedLeftPerm_natAdd]
      rw [ha_eq, hb_eq, hc_eq]
      simp only [Units.val_mul, zsmul_eq_mul, Int.cast_mul]
      ring
    simp only [Function.comp_apply]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hconst : ∀ σ : Equiv.Perm (Fin (p + q)),
        ∑ τ : Equiv.Perm (Fin ((p + q) + r)),
          (Equiv.Perm.sign (τ * embedLeftPerm σ r) : ℤ) •
            (a (fun i : Fin p ↦ v (finCongr (Nat.add_assoc p q r)
                ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.castAdd q i))))) *
             b (fun j : Fin q ↦ v (finCongr (Nat.add_assoc p q r)
                ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.natAdd p j))))) *
             c (fun k : Fin r ↦ v (finCongr (Nat.add_assoc p q r)
                ((τ * embedLeftPerm σ r) (Fin.natAdd (p + q) k))))) = tripleSum := by
      intro σ
      let eCongr : Equiv.Perm (Fin ((p + q) + r)) ≃ Equiv.Perm (Fin (p + (q + r))) :=
        (Equiv.mulRight (embedLeftPerm σ r)).trans
          (Equiv.permCongr (finCongr (Nat.add_assoc p q r)))
      refine Fintype.sum_equiv eCongr _ _ fun τ ↦ ?_
      have hs : Equiv.Perm.sign (eCongr τ) = Equiv.Perm.sign (τ * embedLeftPerm σ r) :=
        Equiv.Perm.sign_permCongr (finCongr (Nat.add_assoc p q r)) (τ * embedLeftPerm σ r)
      rw [hs]
      congr 1
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg a ?_) (congrArg b ?_)) (congrArg c ?_)
      · funext i
        have hidx : (finCongr (Nat.add_assoc p q r)).symm (Fin.castAdd (q + r) i) =
            Fin.castAdd r (Fin.castAdd q i) := by ext; simp
        change v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.castAdd q i)))) =
          v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r)
              ((finCongr (Nat.add_assoc p q r)).symm (Fin.castAdd (q + r) i))))
        rw [hidx]
      · funext j
        have hidx : (finCongr (Nat.add_assoc p q r)).symm (Fin.natAdd p (Fin.castAdd r j)) =
            Fin.castAdd r (Fin.natAdd p j) := by ext; simp
        change v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r) (Fin.castAdd r (Fin.natAdd p j)))) =
          v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r)
              ((finCongr (Nat.add_assoc p q r)).symm (Fin.natAdd p (Fin.castAdd r j)))))
        rw [hidx]
      · funext k
        have hidx : (finCongr (Nat.add_assoc p q r)).symm (Fin.natAdd p (Fin.natAdd q k)) =
            Fin.natAdd (p + q) k := by ext; simp [Nat.add_assoc]
        change v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r) (Fin.natAdd (p + q) k))) =
          v (finCongr (Nat.add_assoc p q r)
            ((τ * embedLeftPerm σ r)
              ((finCongr (Nat.add_assoc p q r)).symm (Fin.natAdd p (Fin.natAdd q k)))))
        rw [hidx]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hRHS :
      ((p.factorial * q.factorial * r.factorial : ℕ) : ℂ) *
        altWedge a (altWedge b c) v = tripleSum := by
    apply mul_left_cancel₀ hqr_ne
    have hcoeff :
        (((q + r).factorial : ℕ) : ℂ) * ((p.factorial * q.factorial * r.factorial : ℕ) : ℂ) =
          ((q.factorial * r.factorial : ℕ) : ℂ) * ((p.factorial * (q + r).factorial : ℕ) : ℂ) := by
      push_cast; ring
    rw [← mul_assoc, hcoeff, mul_assoc, altWedge_eq_perm_sum, Finset.mul_sum]
    have hstep :
        ∀ τ : Equiv.Perm (Fin (p + (q + r))),
          ((q.factorial * r.factorial : ℕ) : ℂ) *
            ((Equiv.Perm.sign τ : ℤ) •
              (a (fun i ↦ v (τ (Fin.castAdd (q + r) i))) *
               altWedge b c (fun j ↦ v (τ (Fin.natAdd p j))))) =
          ∑ σ : Equiv.Perm (Fin (q + r)),
            (Equiv.Perm.sign (τ * embedRightPerm p σ) : ℤ) •
              (a (fun i : Fin p ↦ v ((τ * embedRightPerm p σ) (Fin.castAdd (q + r) i))) *
               b (fun j : Fin q ↦ v ((τ * embedRightPerm p σ) (Fin.natAdd p (Fin.castAdd r j)))) *
               c (fun k : Fin r ↦
                  v ((τ * embedRightPerm p σ) (Fin.natAdd p (Fin.natAdd q k))))) := by
      intro τ
      have hmul :
          ((q.factorial * r.factorial : ℕ) : ℂ) *
            ((Equiv.Perm.sign τ : ℤ) •
              (a (fun i ↦ v (τ (Fin.castAdd (q + r) i))) *
               altWedge b c (fun j ↦ v (τ (Fin.natAdd p j))))) =
          (Equiv.Perm.sign τ : ℤ) •
            (a (fun i ↦ v (τ (Fin.castAdd (q + r) i))) *
             (((q.factorial * r.factorial : ℕ) : ℂ) *
              altWedge b c (fun j ↦ v (τ (Fin.natAdd p j))))) := by
        simp only [zsmul_eq_mul]; ring
      rw [hmul, altWedge_eq_perm_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Equiv.Perm.sign_mul, sign_embedRightPerm]
      have ha_eq : (fun i : Fin p ↦ v ((τ * embedRightPerm p σ) (Fin.castAdd (q + r) i))) =
          fun i : Fin p ↦ v (τ (Fin.castAdd (q + r) i)) := by
        funext i; simp [embedRightPerm_castAdd]
      have hb_eq : (fun j : Fin q ↦ v ((τ * embedRightPerm p σ)
            (Fin.natAdd p (Fin.castAdd r j)))) =
          fun j : Fin q ↦ v (τ (Fin.natAdd p (σ (Fin.castAdd r j)))) := by
        funext j; simp [embedRightPerm_natAdd]
      have hc_eq : (fun k : Fin r ↦ v ((τ * embedRightPerm p σ)
            (Fin.natAdd p (Fin.natAdd q k)))) =
          fun k : Fin r ↦ v (τ (Fin.natAdd p (σ (Fin.natAdd q k)))) := by
        funext k; simp [embedRightPerm_natAdd]
      rw [ha_eq, hb_eq, hc_eq]
      simp only [Units.val_mul, zsmul_eq_mul, Int.cast_mul]
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hconst : ∀ σ : Equiv.Perm (Fin (q + r)),
        ∑ τ : Equiv.Perm (Fin (p + (q + r))),
          (Equiv.Perm.sign (τ * embedRightPerm p σ) : ℤ) •
            (a (fun i : Fin p ↦ v ((τ * embedRightPerm p σ) (Fin.castAdd (q + r) i))) *
             b (fun j : Fin q ↦ v ((τ * embedRightPerm p σ) (Fin.natAdd p (Fin.castAdd r j)))) *
             c (fun k : Fin r ↦ v ((τ * embedRightPerm p σ) (Fin.natAdd p (Fin.natAdd q k))))) =
          tripleSum := by
      intro σ
      exact Fintype.sum_equiv (Equiv.mulRight (embedRightPerm p σ)) _ _ fun _ ↦ rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_left_cancel₀ hden (hLHS.trans hRHS.symm)

-- === SECTION 2: Euclidean Graded Leibniz Rule d(α ∧ β) = dα ∧ β + (-1)^p (α ∧ dβ) ===

/-- Uniform bijection `Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1))` mapping `(i, σ)` to the
permutation sending `0 ↦ i` and `k.succ ↦ i.succAbove (σ k)`, with exact sign `(-1)^i * sign σ`. -/
def insertAtZeroPerm {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases i (Fin.succAbove i ∘ σ)) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun j k h ↦ ?_, rfl⟩
    induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k' =>
        exfalso
        exact (Fin.succAbove_ne i (σ k')) h.symm
    | succ j' =>
      induction k using Fin.cases with
      | zero =>
        exfalso
        exact (Fin.succAbove_ne i (σ j')) h
      | succ k' =>
        exact congrArg Fin.succ (σ.injective (Fin.succAbove_right_injective h)))

@[simp]
lemma insertAtZeroPerm_zero {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    insertAtZeroPerm i σ 0 = i :=
  rfl

@[simp]
lemma insertAtZeroPerm_succ {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    insertAtZeroPerm i σ k.succ = i.succAbove (σ k) :=
  rfl

lemma sign_insertAtZeroPerm {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (insertAtZeroPerm i σ) = (-1 : ℤˣ) ^ i.val * Equiv.Perm.sign σ := by
  cases m with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    have hσ : σ = 1 := Subsingleton.elim σ 1
    have h1 : insertAtZeroPerm i σ = 1 := by
      ext x
      have hx : x = 0 := Fin.eq_zero x
      subst hx
      simp [hi]
    rw [h1, hi, hσ]
    simp
  | succ n =>
    have hEq : insertAtZeroPerm i σ = Equiv.Perm.decomposeFin'Symm i σ := by
      ext x
      induction x using Fin.cases <;> rfl
    rw [hEq, Equiv.Perm.sign_decomposeFin'Symm]

def insertAtZeroEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun x : Fin (m + 1) × Equiv.Perm (Fin m) ↦ insertAtZeroPerm x.1 x.2) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨i, σ⟩ ⟨i', σ'⟩ h ↦ ?_, ?_⟩
    · have hi : i = i' := by simpa using congrArg (fun f ↦ f 0) h
      subst hi
      have hσ : σ = σ' := by
        ext k
        have hk : i.succAbove (σ k) = i.succAbove (σ' k) := congrArg (fun f ↦ f k.succ) h
        exact congrArg Fin.val (Fin.succAbove_right_injective hk)
      subst hσ
      rfl
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ])

/-- **Graded Leibniz Rule on Euclidean Space (`d(α ∧ β) = dα ∧ β + (-1)^p α ∧ dβ`)**:
holds for ALL degrees `p, q : ℕ` and arbitrary differentiable forms `α, β` on `Fin N → ℂ`! -/
theorem extDeriv_altWedge {N p q : ℕ}
    {α : (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ}
    {β : (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ}
    {x : Fin N → ℂ} (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y ↦ altWedge (α y) (β y)) x =
      altDomCast (Nat.succ_add p q) (altWedge (extDeriv α x) (β x)) +
        ((-1 : ℂ) ^ p) • altWedge (α x) (extDeriv β x) := by
  ext v
  have hdiffW : DifferentiableAt ℝ (fun y ↦ altWedge (α y) (β y)) x :=
    ((altWedgeCLM N p q).differentiableAt.comp x hα).clm_apply hβ
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  -- Define the two canonical permutation-sum terms `T1` (derivatives on `α`) and `T2` (on `β`):
  let T1 : ℂ :=
    ∑ τ : Equiv.Perm (Fin (p + q + 1)),
      (Equiv.Perm.sign τ : ℤ) •
        (fderiv ℝ (fun y ↦ α y (fun i : Fin p ↦ v (τ (Fin.castAdd q i).succ))) x (v (τ 0)) *
         β x (fun j : Fin q ↦ v (τ (Fin.natAdd p j).succ)))
  let T2 : ℂ :=
    ∑ τ : Equiv.Perm (Fin (p + q + 1)),
      (Equiv.Perm.sign τ : ℤ) •
        (α x (fun i : Fin p ↦ v (τ (Fin.castAdd q i).succ)) *
         fderiv ℝ (fun y ↦ β y (fun j : Fin q ↦ v (τ (Fin.natAdd p j).succ))) x (v (τ 0)))
  -- Step 1: `(p! * q!) * d(α ∧ β)(x)(v) = T1 + T2`.
  have hLHS :
      ((p.factorial * q.factorial : ℕ) : ℂ) * extDeriv (fun y ↦ altWedge (α y) (β y)) x v =
        T1 + T2 := by
    rw [extDeriv_apply hdiffW, Finset.mul_sum]
    have hterm : ∀ i : Fin (p + q + 1),
        ((p.factorial * q.factorial : ℕ) : ℂ) *
          ((-1 : ℤ) ^ i.val •
            fderiv ℝ (fun y ↦ altWedge (α y) (β y) (i.removeNth v)) x (v i)) =
        ∑ σ : Equiv.Perm (Fin (p + q)),
          ((Equiv.Perm.sign (insertAtZeroPerm i σ) : ℤ) •
            (fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦
                v ((insertAtZeroPerm i σ) (Fin.castAdd q r).succ))) x
                  (v ((insertAtZeroPerm i σ) 0)) *
             β x (fun s : Fin q ↦ v ((insertAtZeroPerm i σ) (Fin.natAdd p s).succ))) +
           (Equiv.Perm.sign (insertAtZeroPerm i σ) : ℤ) •
            (α x (fun r : Fin p ↦ v ((insertAtZeroPerm i σ) (Fin.castAdd q r).succ)) *
             fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦
                v ((insertAtZeroPerm i σ) (Fin.natAdd p s).succ))) x
                  (v ((insertAtZeroPerm i σ) 0)))) := by
      intro i
      have hdiff_i : DifferentiableAt ℝ (fun y ↦ altWedge (α y) (β y) (i.removeNth v)) x :=
        (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ (i.removeNth v)).differentiableAt.comp x
          hdiffW
      have hscale :
          ((p.factorial * q.factorial : ℕ) : ℂ) *
            fderiv ℝ (fun y ↦ altWedge (α y) (β y) (i.removeNth v)) x (v i) =
          fderiv ℝ (fun y ↦ ((p.factorial * q.factorial : ℕ) : ℂ) *
            altWedge (α y) (β y) (i.removeNth v)) x (v i) := by
        have h1 := (hdiff_i.hasFDerivAt.const_mul ((p.factorial * q.factorial : ℕ) : ℂ)).fderiv
        rw [h1]
        rfl
      have hfun_eq :
          (fun y ↦ ((p.factorial * q.factorial : ℕ) : ℂ) *
            altWedge (α y) (β y) (i.removeNth v)) =
          fun y ↦ ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℤ) •
              (α y (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) *
               β y (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))) := by
        ext y
        exact altWedge_eq_perm_sum (α y) (β y) (i.removeNth v)
      have hprod_deriv : ∀ σ : Equiv.Perm (Fin (p + q)),
          HasFDerivAt
            (fun y ↦ (Equiv.Perm.sign σ : ℤ) •
              (α y (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) *
               β y (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))))
            ((Equiv.Perm.sign σ : ℤ) •
              (β x (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s))) •
                fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r)))) x +
               α x (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) •
                fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))) x))
            x := by
        intro σ
        have hda : DifferentiableAt ℝ
            (fun y ↦ α y (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r)))) x := by
          simpa [Function.comp_def] using
            (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ
              (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r)))).differentiableAt.comp x hα
        have hdb : DifferentiableAt ℝ
            (fun y ↦ β y (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))) x := by
          simpa [Function.comp_def] using
            (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ
              (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))).differentiableAt.comp x hβ
        have hm := hda.hasFDerivAt.mul hdb.hasFDerivAt
        have hcomm :
            α x (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) •
              fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))) x +
            β x (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s))) •
              fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r)))) x =
            β x (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s))) •
              fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r)))) x +
            α x (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) •
              fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s)))) x :=
          add_comm _ _
        rw [hcomm] at hm
        exact hm.const_smul (Equiv.Perm.sign σ : ℤ)
      have hsum_fderiv :
          fderiv ℝ (fun y ↦ ((p.factorial * q.factorial : ℕ) : ℂ) *
            altWedge (α y) (β y) (i.removeNth v)) x (v i) =
          ∑ σ : Equiv.Perm (Fin (p + q)),
            (Equiv.Perm.sign σ : ℤ) •
              (fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦
                  i.removeNth v (σ (Fin.castAdd q r)))) x (v i) *
                β x (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s))) +
               α x (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) *
                fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦
                  i.removeNth v (σ (Fin.natAdd p s)))) x (v i)) := by
        rw [hfun_eq, (HasFDerivAt.fun_sum fun σ _ ↦ hprod_deriv σ).fderiv,
          _root_.sum_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
        ring
      have hl1 :
          ((p.factorial * q.factorial : ℕ) : ℂ) *
            ((-1 : ℤ) ^ i.val •
              fderiv ℝ (fun y ↦ altWedge (α y) (β y) (i.removeNth v)) x (v i)) =
          (-1 : ℤ) ^ i.val •
            (((p.factorial * q.factorial : ℕ) : ℂ) *
              fderiv ℝ (fun y ↦ altWedge (α y) (β y) (i.removeNth v)) x (v i)) := by
        simp only [zsmul_eq_mul]; ring
      rw [hl1, hscale, hsum_fderiv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hrem_a : (fun r : Fin p ↦ i.removeNth v (σ (Fin.castAdd q r))) =
          fun r : Fin p ↦ v ((insertAtZeroPerm i σ) (Fin.castAdd q r).succ) := by
        ext r; rfl
      have hrem_b : (fun s : Fin q ↦ i.removeNth v (σ (Fin.natAdd p s))) =
          fun s : Fin q ↦ v ((insertAtZeroPerm i σ) (Fin.natAdd p s).succ) := by
        ext s; rfl
      rw [hrem_a, hrem_b, sign_insertAtZeroPerm, insertAtZeroPerm_zero]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    congr 1
    · exact Fintype.sum_equiv (insertAtZeroEquiv (p + q)) _ _ fun _ ↦ rfl
    · exact Fintype.sum_equiv (insertAtZeroEquiv (p + q)) _ _ fun _ ↦ rfl
  -- Step 2: `(p! * q!) * (dα ∧ β)(v) = T1`.
  have hT1 :
      ((p.factorial * q.factorial : ℕ) : ℂ) *
        altDomCast (Nat.succ_add p q) (altWedge (extDeriv α x) (β x)) v = T1 := by
    have hp1_ne : ((p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    apply mul_left_cancel₀ hp1_ne
    have hcoeff :
        ((p + 1 : ℕ) : ℂ) * ((p.factorial * q.factorial : ℕ) : ℂ) =
          (((p + 1).factorial * q.factorial : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [← mul_assoc, hcoeff, altDomCast_apply, altWedge_eq_perm_sum]
    have hexpand :
        ∀ τ : Equiv.Perm (Fin ((p + 1) + q)),
          (Equiv.Perm.sign τ : ℤ) •
            (extDeriv α x (fun r : Fin (p + 1) ↦
                v (finCongr (Nat.succ_add p q) (τ (Fin.castAdd q r)))) *
             β x (fun s : Fin q ↦
                v (finCongr (Nat.succ_add p q) (τ (Fin.natAdd (p + 1) s))))) =
          ∑ j : Fin (p + 1),
            (Equiv.Perm.sign (τ * embedLeftPerm j.cycleRange.symm q) : ℤ) •
              (fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦
                  v (finCongr (Nat.succ_add p q)
                    ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q r.succ))))) x
                    (v (finCongr (Nat.succ_add p q)
                      ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q 0)))) *
               β x (fun s : Fin q ↦
                  v (finCongr (Nat.succ_add p q)
                    ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.natAdd (p + 1) s))))) := by
      intro τ
      rw [extDeriv_apply hα, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsign_j :
          Equiv.Perm.sign (τ * embedLeftPerm j.cycleRange.symm q) =
            Equiv.Perm.sign τ * (-1 : ℤˣ) ^ j.val := by
        have hinv : j.cycleRange.symm = j.cycleRange⁻¹ := rfl
        rw [Equiv.Perm.sign_mul, sign_embedLeftPerm, hinv, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
      have h0 : (τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q 0) =
          τ (Fin.castAdd q j) := by
        simp [embedLeftPerm_castAdd, Fin.cycleRange_symm_zero]
      have hrem : (fun r : Fin p ↦ v (finCongr (Nat.succ_add p q)
            ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q r.succ)))) =
          j.removeNth (fun r : Fin (p + 1) ↦
            v (finCongr (Nat.succ_add p q) (τ (Fin.castAdd q r)))) := by
        funext r
        have hcr : j.cycleRange.symm r.succ = j.succAbove r := by
          apply j.cycleRange.injective
          simp [Fin.cycleRange_succAbove]
        simp [embedLeftPerm_castAdd, hcr, Fin.removeNth]
      have hbeta : (fun s : Fin q ↦ v (finCongr (Nat.succ_add p q)
            ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.natAdd (p + 1) s)))) =
          fun s : Fin q ↦ v (finCongr (Nat.succ_add p q) (τ (Fin.natAdd (p + 1) s))) := by
        funext s
        simp [embedLeftPerm_natAdd]
      rw [hsign_j, h0, hrem, hbeta]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    simp only [Function.comp_apply]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hconst : ∀ j : Fin (p + 1),
        ∑ τ : Equiv.Perm (Fin ((p + 1) + q)),
          (Equiv.Perm.sign (τ * embedLeftPerm j.cycleRange.symm q) : ℤ) •
            (fderiv ℝ (fun y ↦ α y (fun r : Fin p ↦
                v (finCongr (Nat.succ_add p q)
                  ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q r.succ))))) x
                  (v (finCongr (Nat.succ_add p q)
                    ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q 0)))) *
             β x (fun s : Fin q ↦
                v (finCongr (Nat.succ_add p q)
                  ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.natAdd (p + 1) s))))) = T1 := by
      intro j
      let eCongr : Equiv.Perm (Fin ((p + 1) + q)) ≃ Equiv.Perm (Fin (p + q + 1)) :=
        (Equiv.mulRight (embedLeftPerm j.cycleRange.symm q)).trans
          (Equiv.permCongr (finCongr (Nat.succ_add p q)))
      refine Fintype.sum_equiv eCongr _ _ fun τ ↦ ?_
      have hs : Equiv.Perm.sign (eCongr τ) =
          Equiv.Perm.sign (τ * embedLeftPerm j.cycleRange.symm q) :=
        Equiv.Perm.sign_permCongr _ _
      rw [hs]
      congr 1
      have h0 : eCongr τ 0 = finCongr (Nat.succ_add p q)
          ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q 0)) := by
        have hidx : (finCongr (Nat.succ_add p q)).symm (0 : Fin (p + q + 1)) =
            Fin.castAdd q 0 := by ext; simp
        change finCongr (Nat.succ_add p q)
          ((τ * embedLeftPerm j.cycleRange.symm q)
            ((finCongr (Nat.succ_add p q)).symm 0)) = _
        rw [hidx]
      have ha : ∀ r : Fin p, eCongr τ (Fin.castAdd q r).succ = finCongr (Nat.succ_add p q)
          ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.castAdd q r.succ)) := by
        intro r
        have hidx : (finCongr (Nat.succ_add p q)).symm (Fin.castAdd q r).succ =
            Fin.castAdd q r.succ := by ext; simp
        change finCongr (Nat.succ_add p q)
          ((τ * embedLeftPerm j.cycleRange.symm q)
            ((finCongr (Nat.succ_add p q)).symm (Fin.castAdd q r).succ)) = _
        rw [hidx]
      have hb : ∀ s : Fin q, eCongr τ (Fin.natAdd p s).succ = finCongr (Nat.succ_add p q)
          ((τ * embedLeftPerm j.cycleRange.symm q) (Fin.natAdd (p + 1) s)) := by
        intro s
        have hidx : (finCongr (Nat.succ_add p q)).symm (Fin.natAdd p s).succ =
            Fin.natAdd (p + 1) s := by ext; simp; omega
        change finCongr (Nat.succ_add p q)
          ((τ * embedLeftPerm j.cycleRange.symm q)
            ((finCongr (Nat.succ_add p q)).symm (Fin.natAdd p s).succ)) = _
        rw [hidx]
      simp_rw [h0, ha, hb]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 3: `(p! * q!) * ((-1)^p • (α ∧ dβ))(v) = T2`.
  have hT2 :
      ((p.factorial * q.factorial : ℕ) : ℂ) *
        (((-1 : ℂ) ^ p) • altWedge (α x) (extDeriv β x)) v = T2 := by
    have hq1_ne : ((q + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    apply mul_left_cancel₀ hq1_ne
    have hcoeff :
        ((q + 1 : ℕ) : ℂ) * (((p.factorial * q.factorial : ℕ) : ℂ) *
          (((-1 : ℂ) ^ p) • altWedge (α x) (extDeriv β x)) v) =
        (-1 : ℂ) ^ p * (((p.factorial * (q + 1).factorial : ℕ) : ℂ) *
          altWedge (α x) (extDeriv β x) v) := by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.factorial_succ]
      push_cast; ring
    rw [hcoeff, altWedge_eq_perm_sum, Finset.mul_sum]
    have hexpand :
        ∀ τ : Equiv.Perm (Fin (p + (q + 1))),
          (-1 : ℂ) ^ p * ((Equiv.Perm.sign τ : ℤ) •
            (α x (fun r : Fin p ↦ v (τ (Fin.castAdd (q + 1) r))) *
             extDeriv β x (fun s : Fin (q + 1) ↦ v (τ (Fin.natAdd p s))))) =
          ∑ j : Fin (q + 1),
            (Equiv.Perm.sign (τ * (Fin.natAdd p j).cycleRange.symm) : ℤ) •
              (α x (fun r : Fin p ↦ v ((τ * (Fin.natAdd p j).cycleRange.symm)
                  (Fin.castAdd q r).succ)) *
               fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦
                  v ((τ * (Fin.natAdd p j).cycleRange.symm) (Fin.natAdd p s).succ))) x
                    (v ((τ * (Fin.natAdd p j).cycleRange.symm) 0))) := by
      intro τ
      rw [extDeriv_apply hβ, Finset.mul_sum, Finset.smul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set k : Fin (p + (q + 1)) := Fin.natAdd p j
      have hk_val : k.val = p + j.val := rfl
      have hsign_k :
          Equiv.Perm.sign (τ * k.cycleRange.symm) =
            Equiv.Perm.sign τ * (-1 : ℤˣ) ^ (p + j.val) := by
        have hinv : k.cycleRange.symm = k.cycleRange⁻¹ := rfl
        rw [Equiv.Perm.sign_mul, hinv, Equiv.Perm.sign_inv, Fin.sign_cycleRange, hk_val]
      have h0 : (τ * k.cycleRange.symm) 0 = τ (Fin.natAdd p j) := by
        simp [Fin.cycleRange_symm_zero, k]
      have ha : ∀ r : Fin p, (τ * k.cycleRange.symm) (Fin.castAdd q r).succ =
          τ (Fin.castAdd (q + 1) r) := by
        intro r
        have hcr : k.cycleRange.symm (Fin.castAdd q r).succ = Fin.castAdd (q + 1) r := by
          apply k.cycleRange.injective
          rw [Equiv.apply_symm_apply]
          have hlt : Fin.castAdd (q + 1) r < k := by
            simp only [Fin.lt_def, Fin.val_castAdd, hk_val]
            omega
          rw [Fin.cycleRange_of_lt hlt]
          ext
          rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt k.le_last)]
          simp
        simp [hcr]
      have hb : (fun s : Fin q ↦ v ((τ * k.cycleRange.symm) (Fin.natAdd p s).succ)) =
          j.removeNth (fun s : Fin (q + 1) ↦ v (τ (Fin.natAdd p s))) := by
        funext s
        have hcr : k.cycleRange.symm (Fin.natAdd p s).succ = Fin.natAdd p (j.succAbove s) := by
          apply k.cycleRange.injective
          rw [Equiv.apply_symm_apply]
          rcases lt_or_ge s.castSucc j with hlt | hge
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
            have hlt' : Fin.natAdd p s.castSucc < k := by
              simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castSucc, hk_val]
              have : s.val < j.val := hlt
              omega
            rw [Fin.cycleRange_of_lt hlt']
            ext
            rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt' k.le_last)]
            simp [Nat.add_assoc]
          · rw [Fin.succAbove_of_le_castSucc _ _ hge]
            have hgt' : k < Fin.natAdd p s.succ := by
              simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_succ, hk_val]
              have : j.val ≤ s.val := hge
              omega
            rw [Fin.cycleRange_of_gt hgt']
            ext
            simp [Nat.add_assoc]
        simp [hcr, Fin.removeNth]
      rw [hsign_k, h0, hb]
      simp_rw [ha]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hconst : ∀ j : Fin (q + 1),
        ∑ τ : Equiv.Perm (Fin (p + (q + 1))),
          (Equiv.Perm.sign (τ * (Fin.natAdd p j).cycleRange.symm) : ℤ) •
            (α x (fun r : Fin p ↦
                v ((τ * (Fin.natAdd p j).cycleRange.symm) (Fin.castAdd q r).succ)) *
             fderiv ℝ (fun y ↦ β y (fun s : Fin q ↦
                v ((τ * (Fin.natAdd p j).cycleRange.symm) (Fin.natAdd p s).succ))) x
                  (v ((τ * (Fin.natAdd p j).cycleRange.symm) 0))) = T2 := by
      intro j
      exact Fintype.sum_equiv (Equiv.mulRight (Fin.natAdd p j).cycleRange.symm) _ _ fun _ ↦ rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hLHS, ContinuousAlternatingMap.add_apply, mul_add, hT1, hT2]

/-- **Product Rule for Multiplying a Differential `k`-Form by a Real Smooth Function**:
`d(f • η) = (df) ∧ η + f • dη` (key local ingredient for Stokes' theorem). -/
theorem extDeriv_smul_real_fun {N k : ℕ}
    {f : (Fin N → ℂ) → ℝ} {η : (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    {x : Fin N → ℂ} (hf : DifferentiableAt ℝ f x) (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ (f y : ℂ) • η y) x =
      altDomCast (by omega : (0 + 1) + k = k + 1)
        (altWedge (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0)
          (f y : ℂ)) x) (η x)) +
      (f x : ℂ) • extDeriv η x := by
  let α : (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
    fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (f y : ℂ)
  have hα : DifferentiableAt ℝ α x := by
    have hfC : DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hf
    simpa [α, Function.comp_def] using
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Fin N → ℂ) ℂ
        (Fin 0)).toContinuousLinearMap.differentiableAt.comp x hfC
  have hL := extDeriv_altWedge hα hη
  have hEq : (fun y ↦ altWedge (α y) (η y)) =
      fun y ↦ altDomCast (Nat.zero_add k).symm ((f y : ℂ) • η y) := by
    funext y
    rw [altWedge_zero_deg_left (α y) (η y), altDomCast_smul_complex]
    rfl
  rw [hEq] at hL
  have hcast_ext : extDeriv (fun y ↦ altDomCast (Nat.zero_add k).symm ((f y : ℂ) • η y)) x =
      altDomCast (by omega : k + 1 = 0 + k + 1) (extDeriv (fun y ↦ (f y : ℂ) • η y) x) := by
    ext v
    have hd1 : DifferentiableAt ℝ (fun y ↦ (f y : ℂ) • η y) x :=
      (Complex.ofRealCLM.differentiableAt.comp x hf).smul hη
    have hd2 : DifferentiableAt ℝ (fun y ↦ altDomCast (Nat.zero_add k).symm ((f y : ℂ) • η y)) x :=
      (altDomCast (Nat.zero_add k).symm).differentiableAt.comp x hd1
    rw [extDeriv_apply hd2, altDomCast_apply, extDeriv_apply hd1]
    refine Fintype.sum_equiv (finCongr (by omega : 0 + k + 1 = k + 1)) _ _ fun i ↦ ?_
    have hval : (finCongr (by omega : 0 + k + 1 = k + 1) i).val = i.val := rfl
    have hvi : (v ∘ finCongr (by omega : k + 1 = 0 + k + 1))
        (finCongr (by omega : 0 + k + 1 = k + 1) i) = v i := by
      simp [Function.comp_apply]
    have hrem : (fun y ↦ altDomCast (Nat.zero_add k).symm ((f y : ℂ) • η y) (i.removeNth v)) =
        fun y ↦ ((f y : ℂ) • η y)
          ((finCongr (by omega : 0 + k + 1 = k + 1) i).removeNth
            (v ∘ finCongr (by omega : k + 1 = 0 + k + 1))) := by
      funext y
      rw [altDomCast_apply]
      congr 1
      funext j
      simp only [Function.comp_apply, Fin.removeNth]
      congr 1
      ext
      rcases lt_or_ge j.val i.val with hlt | hge
      · have h1 : (finCongr (Nat.zero_add k).symm j).castSucc < i := hlt
        have h2 : j.castSucc < finCongr (by omega : 0 + k + 1 = k + 1) i := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
        simp
      · have h1 : i ≤ (finCongr (Nat.zero_add k).symm j).castSucc := hge
        have h2 : finCongr (by omega : 0 + k + 1 = k + 1) i ≤ j.castSucc := hge
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
        simp
    rw [hval, hvi, hrem]
  ext v
  have h1 := congrArg (fun g ↦ g (v ∘ finCongr (by omega : 0 + k + 1 = k + 1))) hL
  rw [hcast_ext, altDomCast_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, pow_zero, one_smul,
    altWedge_zero_deg_left (α x) (extDeriv η x)] at h1
  have hv_id : (v ∘ finCongr (by omega : 0 + k + 1 = k + 1)) ∘
      finCongr (by omega : k + 1 = 0 + k + 1) = v := by funext j; simp
  rw [hv_id] at h1
  rw [h1, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, altDomCast_apply, altDomCast_apply, altDomCast_apply]
  congr 1

-- === SECTION 3: Global Exterior Product (globalWedge), Conjugation (conjForm) & Global Leibniz Rule ===

namespace SmoothDifferentialForm

variable {N : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]

/-- Degree-cast `ℂ`-linear equivalence `Ω^m(M) ≃ₗ[ℂ] Ω^n(M)` along `m = n`. -/
def castDeg {m n : ℕ} (h : m = n) :
    SmoothDifferentialForm N M m ≃ₗ[ℂ] SmoothDifferentialForm N M n where
  toFun α :=
    { inChart := fun e he w ↦ altDomCast h (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, _root_.map_zero]
      contDiffOn := fun e he ↦ (altDomCast h).contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [altDomCast_compCLM, α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  invFun β :=
    { inChart := fun e he w ↦ altDomCast h.symm (β.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [β.zero_outside e he w hw, _root_.map_zero]
      contDiffOn := fun e he ↦ (altDomCast h.symm).contDiff.comp_contDiffOn (β.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [altDomCast_compCLM, β.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  left_inv α := by
    ext e he w v
    change α.inChart e he w ((v ∘ finCongr h.symm) ∘ finCongr h) = α.inChart e he w v
    congr 1
  right_inv β := by
    ext e he w v
    change β.inChart e he w ((v ∘ finCongr h) ∘ finCongr h.symm) = β.inChart e he w v
    congr 1
  map_add' _ _ := by ext e he w v; rfl
  map_smul' _ _ := by ext e he w v; rfl

@[simp]
lemma inChart_castDeg {m n : ℕ} (h : m = n) (α : SmoothDifferentialForm N M m)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (castDeg h α).inChart e he w = altDomCast h (α.inChart e he w) :=
  rfl

end SmoothDifferentialForm

/-- **Global Wedge Product `α ∧ β : Ω^p(M) →ₗ[ℂ] Ω^q(M) →ₗ[ℂ] Ω^{p+q}(M)`** on any complex
manifold `M`. -/
def globalWedge (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (p q : ℕ) :
    SmoothDifferentialForm N M p →ₗ[ℂ]
      SmoothDifferentialForm N M q →ₗ[ℂ] SmoothDifferentialForm N M (p + q) where
  toFun α :=
    { toFun := fun β ↦
        { inChart := fun e he w ↦ altWedge (α.inChart e he w) (β.inChart e he w)
          zero_outside := fun e he w hw ↦ by
            rw [α.zero_outside e he w hw, altWedge_zero_left_form]
          contDiffOn := fun e he ↦ contDiffOn_altWedge (α.contDiffOn e he) (β.contDiffOn e he)
          pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
            rw [altWedge_compContinuousLinearMap, α.pullback_compat e₁ he₁ e₂ he₂ w hw,
              β.pullback_compat e₁ he₁ e₂ he₂ w hw] }
      map_add' := fun β₁ β₂ ↦ by
        ext e he w v
        exact congrArg (fun f ↦ f v) (altWedge_add_right _ _ _)
      map_smul' := fun c β ↦ by
        ext e he w v
        exact congrArg (fun f ↦ f v) (altWedge_smul_right c _ _) }
  map_add' α₁ α₂ := by
    ext β e he w v
    exact congrArg (fun f ↦ f v) (altWedge_add_left _ _ _)
  map_smul' c α := by
    ext β e he w v
    exact congrArg (fun f ↦ f v) (altWedge_smul_left c _ _)

@[simp]
lemma globalWedge_inChart {N p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M p) (β : SmoothDifferentialForm N M q)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (globalWedge N M p q α β).inChart e he w = altWedge (α.inChart e he w) (β.inChart e he w) :=
  rfl

/-- **Global Graded Skew-Commutativity**: `β ∧ α = (-1)^{p*q} • (α ∧ β)`. -/
theorem globalWedge_comm {N p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M p) (β : SmoothDifferentialForm N M q) :
    SmoothDifferentialForm.castDeg (Nat.add_comm q p) (globalWedge N M q p β α) =
      ((-1 : ℂ) ^ (p * q)) • globalWedge N M p q α β := by
  ext e he w v
  exact congrArg (fun f ↦ f v) (altWedge_comm (α.inChart e he w) (β.inChart e he w))

/-- **Global Associativity of the Wedge Product**: `(α ∧ β) ∧ γ = α ∧ (β ∧ γ)`. -/
theorem globalWedge_assoc {N p q r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M p) (β : SmoothDifferentialForm N M q)
    (γ : SmoothDifferentialForm N M r) :
    SmoothDifferentialForm.castDeg (Nat.add_assoc p q r)
        (globalWedge N M (p + q) r (globalWedge N M p q α β) γ) =
      globalWedge N M p (q + r) α (globalWedge N M q r β γ) := by
  ext e he w v
  exact congrArg (fun f ↦ f v)
    (altWedge_assoc (α.inChart e he w) (β.inChart e he w) (γ.inChart e he w))

/-- **Global Graded Leibniz Rule on Any Complex Manifold `M`**:
`d(α ∧ β) = (dα) ∧ β + (-1)^p • (α ∧ dβ)`! -/
theorem globalExtDeriv_wedge {N p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M p) (β : SmoothDifferentialForm N M q) :
    globalExtDeriv N M (p + q) (globalWedge N M p q α β) =
      SmoothDifferentialForm.castDeg (Nat.succ_add p q)
        (globalWedge N M (p + 1) q (globalExtDeriv N M p α) β) +
      ((-1 : ℂ) ^ p) • globalWedge N M p (q + 1) α (globalExtDeriv N M q β) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [globalExtDeriv_inChart_of_mem _ e he hw]
    have hα : DifferentiableAt ℝ (α.inChart e he) w :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hβ : DifferentiableAt ℝ (β.inChart e he) w :=
      ((β.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hL := congrArg (fun f ↦ f v) (extDeriv_altWedge hα hβ)
    change extDeriv (fun y ↦ altWedge (α.inChart e he y) (β.inChart e he y)) w v = _
    rw [hL]
    simp only [SmoothDifferentialForm.inChart_add, SmoothDifferentialForm.inChart_castDeg,
      SmoothDifferentialForm.inChart_smul, globalWedge_inChart,
      globalExtDeriv_inChart_of_mem α e he hw, globalExtDeriv_inChart_of_mem β e he hw,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
  · rw [(globalExtDeriv N M (p + q) (globalWedge N M p q α β)).zero_outside e he w hw,
      (SmoothDifferentialForm.castDeg (Nat.succ_add p q)
        (globalWedge N M (p + 1) q (globalExtDeriv N M p α) β) +
        ((-1 : ℂ) ^ p) • globalWedge N M p (q + 1) α (globalExtDeriv N M q β)).zero_outside
          e he w hw]

lemma conjAltForm_norm_le {N k : ℕ} (a : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → Fin N → ℂ) :
    ‖(Complex.conjCLE.toLinearMap.compAlternatingMap a.toAlternatingMap) v‖ ≤
      ‖a‖ * ∏ i, ‖v i‖ := by
  change ‖star (a v)‖ ≤ ‖a‖ * ∏ i, ‖v i‖
  rw [norm_star]
  exact a.le_opNorm v

/-- Pointwise complex conjugation of a complex-valued alternating `k`-form on `Fin N → ℂ`. -/
def conjAltForm {N k : ℕ} :
    ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        (Complex.conjCLE.toLinearMap.compAlternatingMap a.toAlternatingMap).mkContinuous
          ‖a‖ (conjAltForm_norm_le a)
      map_add' := fun _ _ ↦ by ext v; exact map_add (starRingEnd ℂ) _ _
      map_smul' := fun r a ↦ by
        ext v
        change star ((r : ℂ) * a v) = (r : ℂ) * star (a v)
        simp }
    1
    (fun a ↦ by
      rw [one_mul]
      exact AlternatingMap.mkContinuous_norm_le _ (norm_nonneg a) (conjAltForm_norm_le a))

@[simp]
lemma conjAltForm_apply {N k : ℕ} (a : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Fin N → ℂ) :
    conjAltForm a v = star (a v) :=
  rfl

lemma conjAltForm_involutive {N k : ℕ} (a : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    conjAltForm (conjAltForm a) = a := by
  ext v; simp

lemma conjAltForm_smul_complex {N k : ℕ} (c : ℂ) (a : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    conjAltForm (c • a) = star c • conjAltForm a := by
  ext v; simp

lemma conjAltForm_compCLM {N₁ N₂ k : ℕ} (a : (Fin N₂ → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (L : (Fin N₁ → ℂ) →L[ℝ] (Fin N₂ → ℂ)) :
    (conjAltForm a).compContinuousLinearMap L = conjAltForm (a.compContinuousLinearMap L) := by
  ext v; rfl

lemma conjAltForm_altWedge {N p q : ℕ}
    (a : (Fin N → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (b : (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    conjAltForm (altWedge a b) = altWedge (conjAltForm a) (conjAltForm b) := by
  ext v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero p q)
  have h1 := congrArg star (altWedge_eq_perm_sum a b v)
  have hfact :
      star ((p.factorial * q.factorial : ℕ) : ℂ) = ((p.factorial * q.factorial : ℕ) : ℂ) := by
    simp
  rw [star_mul', hfact, star_sum] at h1
  rw [conjAltForm_apply, h1, altWedge_eq_perm_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [zsmul_eq_mul, star_mul', Complex.star_def, map_intCast, conjAltForm_apply]

/-- **Global Complex Conjugation `α ↦ conj α`** on smooth complex differential `k`-forms. -/
def conjForm (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    SmoothDifferentialForm N M k →ₗ[ℝ] SmoothDifferentialForm N M k where
  toFun α :=
    { inChart := fun e he w ↦ conjAltForm (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, _root_.map_zero]
      contDiffOn := fun e he ↦ conjAltForm.contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [conjAltForm_compCLM, α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  map_add' _ _ := by ext e he w v; simp
  map_smul' r α := by
    ext e he w v
    change star ((r : ℂ) * α.inChart e he w v) = (r : ℂ) * star (α.inChart e he w v)
    simp

@[simp]
lemma conjForm_inChart {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (conjForm N M k α).inChart e he w = conjAltForm (α.inChart e he w) :=
  rfl

lemma conjForm_involutive {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    conjForm N M k (conjForm N M k α) = α := by
  ext e he w v; simp

lemma conjForm_smul_complex {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (c : ℂ) (α : SmoothDifferentialForm N M k) :
    conjForm N M k (c • α) = star c • conjForm N M k α := by
  ext e he w v; simp

lemma conjForm_wedge {N p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M p) (β : SmoothDifferentialForm N M q) :
    conjForm N M (p + q) (globalWedge N M p q α β) =
      globalWedge N M p q (conjForm N M p α) (conjForm N M q β) := by
  ext e he w v
  exact congrArg (fun f ↦ f v) (conjAltForm_altWedge (α.inChart e he w) (β.inChart e he w))

/-- **Reality of Global Exterior Derivative**: `d(conj α) = conj(d α)`. -/
theorem globalExtDeriv_conjForm {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    globalExtDeriv N M k (conjForm N M k α) = conjForm N M (k + 1) (globalExtDeriv N M k α) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [globalExtDeriv_inChart_of_mem _ e he hw, conjForm_inChart,
      globalExtDeriv_inChart_of_mem _ e he hw]
    have hα : DifferentiableAt ℝ (α.inChart e he) w :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hconj : DifferentiableAt ℝ (fun y ↦ conjAltForm (α.inChart e he y)) w :=
      conjAltForm.differentiableAt.comp w hα
    change extDeriv (fun y ↦ conjAltForm (α.inChart e he y)) w v = _
    rw [extDeriv_apply hconj, conjAltForm_apply, extDeriv_apply hα, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi : DifferentiableAt ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w :=
      (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ (i.removeNth v)).differentiableAt.comp w hα
    have hcomp :
        (fun y ↦ conjAltForm (α.inChart e he y) (i.removeNth v)) =
          Complex.conjCLE.toContinuousLinearMap ∘ (fun y ↦ α.inChart e he y (i.removeNth v)) := rfl
    rw [hcomp, (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w hdi.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, zsmul_eq_mul, star_mul', Complex.star_def, map_intCast]
  · rw [(globalExtDeriv N M k (conjForm N M k α)).zero_outside e he w hw,
      (conjForm N M (k + 1) (globalExtDeriv N M k α)).zero_outside e he w hw]

open Classical in
/-- Constant global `0`-form `1` on any complex manifold `M`. -/
def globalUnitZeroForm (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    SmoothDifferentialForm N M 0 where
  inChart e _ w :=
    if w ∈ e.target then ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ)
    else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn _ _ :=
    (contDiffOn_const
      (c := ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ))).congr
      fun _ hw ↦ by simp [hw]
  pullback_compat e₁ _ e₂ _ w hw := by
    have h1 : w ∈ e₁.target := hw.1
    have h2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    simp only [h1, h2, ↓reduceIte]
    ext v
    rfl

open Classical in
lemma globalExtDeriv_unitZeroForm (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    globalExtDeriv N M 0 (globalUnitZeroForm N M) = 0 := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [globalExtDeriv_inChart_of_mem _ e he hw]
    have hev : (globalUnitZeroForm N M).inChart e he =ᶠ[𝓝 w]
        fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ) := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      dsimp [globalUnitZeroForm]
      simp [hy]
    rw [hev.extDeriv_eq, extDeriv_constOfIsEmpty, fderiv_const_apply]
    rfl
  · rw [(globalExtDeriv N M 0 (globalUnitZeroForm N M)).zero_outside e he w hw]
    rfl

/-- Iterated wedge power `η^m ∈ Ω^{2m}(M)` of any global `2`-form `η` on a complex manifold `M`. -/
def globalTwoFormPower {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (η : SmoothDifferentialForm N M 2) : (m : ℕ) → SmoothDifferentialForm N M (2 * m)
  | 0 => globalUnitZeroForm N M
  | m + 1 =>
      SmoothDifferentialForm.castDeg (by omega)
        (globalWedge N M (2 * m) 2 (globalTwoFormPower η m) η)

/-- Any wedge power `η^m` of a closed `2`-form (`dη = 0`) is closed (`d(η^m) = 0`)! -/
theorem globalExtDeriv_twoFormPower_of_closed {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {η : SmoothDifferentialForm N M 2} (hη : globalExtDeriv N M 2 η = 0) (m : ℕ) :
    globalExtDeriv N M (2 * m) (globalTwoFormPower η m) = 0 := by
  induction m with
  | zero => exact globalExtDeriv_unitZeroForm N M
  | succ m ih =>
    have hcast_ext : ∀ {a b : ℕ} (h : a = b) (α : SmoothDifferentialForm N M a),
        globalExtDeriv N M b (SmoothDifferentialForm.castDeg h α) =
          SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalExtDeriv N M a α) := by
      intro a b h α
      subst h
      have hcast_id : ∀ {k : ℕ} (γ : SmoothDifferentialForm N M k),
          SmoothDifferentialForm.castDeg rfl γ = γ := fun γ ↦ by
        ext e he w v
        rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      rw [hcast_id, hcast_id]
    change globalExtDeriv N M (2 * (m + 1))
        (SmoothDifferentialForm.castDeg (by omega)
          (globalWedge N M (2 * m) 2 (globalTwoFormPower η m) η)) = 0
    rw [hcast_ext, globalExtDeriv_wedge, ih, hη]
    ext e he w v
    simp

/-- The `m`-th wedge power `ω_FS^m ∈ Ω^{2m}(ℙ^N_ℂ(ℂ))` of the global Fubini–Study Kähler form. -/
def fubiniStudyPower (N m : ℕ) :
    SmoothDifferentialForm N (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * m) :=
  globalTwoFormPower (fubiniStudyGlobalForm.{u} N) m

/-- Every wedge power `ω_FS^m` of the Fubini–Study Kähler form on `ℙ^N_ℂ(ℂ)` is globally closed! -/
theorem globalExtDeriv_fubiniStudyPower (N m : ℕ) :
    globalExtDeriv N (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * m)
      (fubiniStudyPower.{u} N m) = 0 :=
  globalExtDeriv_twoFormPower_of_closed (globalExtDeriv_fubiniStudyGlobalForm.{u} N) m

/-- The canonical global **Fubini–Study volume `(2N)`-form** `ω_FS^N / N!` on `ℙ^N_ℂ(ℂ)`. -/
def fubiniStudyVolumeForm (N : ℕ) :
    SmoothDifferentialForm N (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * N) :=
  ((N.factorial : ℂ)⁻¹) • fubiniStudyPower.{u} N N

-- === SECTION 4: Arbitrary (p, q)-Bidegree Decomposition (Ω^k(M) = ⨁_{p+q=k} Ω^{p,q}(M)) ===

/-- Weight factor `∏_{j ∈ T} (if j ∈ S then -i else i)` for the `(p, q)`-slot projector. -/
def slotScale {k : ℕ} (S T : Finset (Fin k)) : ℂ :=
  ∏ j ∈ T, if j ∈ S then (-Complex.I) else Complex.I

/-- Multiply the `j`-th tangent vector by `Complex.I` for every `j ∈ T`. -/
def vecMulOn {N k : ℕ} (T : Finset (Fin k)) (v : Fin k → Fin N → ℂ) : Fin k → Fin N → ℂ :=
  fun j ↦ if j ∈ T then Complex.I • v j else v j

/-- Raw value of the slot-subset projector `P_S(η)(v)` making slots in `S` `ℂ`-linear and slots
outside `S` `ℂ`-antilinear. -/
def slotProjVal {N k : ℕ} (S : Finset (Fin k))
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Fin N → ℂ) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * ∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v)

lemma slotProjVal_update_smul {N k : ℕ} (S : Finset (Fin k))
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Fin N → ℂ)
    (j₀ : Fin k) (z : ℂ) :
    slotProjVal S η (Function.update v j₀ (z • v j₀)) =
      (if j₀ ∈ S then z else star z) * slotProjVal S η v := by
  dsimp only [slotProjVal]
  rw [← mul_assoc, mul_comm (if j₀ ∈ S then z else star z) ((2 : ℂ) ^ k)⁻¹, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  let F : Finset (Fin k) → ℂ := fun T ↦
    slotScale S T * η (vecMulOn T (Function.update v j₀ (z • v j₀)))
  let G : Finset (Fin k) → ℂ := fun T ↦
    (if j₀ ∈ S then z else star z) * (slotScale S T * η (vecMulOn T v))
  have hsplit : ∀ H : Finset (Fin k) → ℂ,
      ∑ T : Finset (Fin k), H T =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) ↦ j₀ ∉ T),
          (H T + H (insert j₀ T)) := by
    intro H
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun T ↦ j₀ ∉ T),
      Finset.sum_add_distrib]
    congr 1
    symm
    refine Finset.sum_bij (fun T _ ↦ insert j₀ T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT ⊢
      exact Finset.mem_insert_self j₀ T
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      have h1 := congrArg (fun U ↦ U.erase j₀) heq
      simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using h1
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hU
      refine ⟨U.erase j₀, ?_, Finset.insert_erase hU⟩
      simp
  change ∑ T : Finset (Fin k), F T = ∑ T : Finset (Fin k), G T
  rw [hsplit F, hsplit G]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hsc : slotScale S (insert j₀ T) =
      (if j₀ ∈ S then (-Complex.I) else Complex.I) * slotScale S T :=
    Finset.prod_insert hT
  let base : Fin k → Fin N → ℂ := vecMulOn T v
  have hv1 : vecMulOn T (Function.update v j₀ (z • v j₀)) =
      Function.update base j₀ (z • v j₀) := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [vecMulOn, base, hT]
    · simp [vecMulOn, base, hj]
  have hv2 : vecMulOn (insert j₀ T) (Function.update v j₀ (z • v j₀)) =
      Function.update base j₀ (Complex.I • (z • v j₀)) := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [vecMulOn, base]
    · simp [vecMulOn, base, hj]
  have hv3 : vecMulOn T v = Function.update base j₀ (v j₀) := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [vecMulOn, base, hT]
    · simp [vecMulOn, base, hj]
  have hv4 : vecMulOn (insert j₀ T) v = Function.update base j₀ (Complex.I • v j₀) := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [vecMulOn, base]
    · simp [vecMulOn, base, hj]
  have hz1 : z • v j₀ = z.re • v j₀ + z.im • (Complex.I • v j₀) := by
    ext m
    change z * v j₀ m = (z.re : ℂ) * v j₀ m + (z.im : ℂ) * (Complex.I * v j₀ m)
    have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hreim]
    ring
  have hz2 : Complex.I • (z • v j₀) =
      (-z.im) • v j₀ + z.re • (Complex.I • v j₀) := by
    ext m
    change Complex.I * (z * v j₀ m) = ((-z.im : ℝ) : ℂ) * v j₀ m + (z.re : ℂ) * (Complex.I * v j₀ m)
    have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hreim]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (z.im : ℂ) * v j₀ m * hI2
  dsimp only [F, G]
  rw [hsc, hv1, hv2, hv3, hv4, hz2, hz1, η.map_update_add, η.map_update_smul, η.map_update_smul,
    η.map_update_add, η.map_update_smul, η.map_update_smul]
  have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hconj : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  by_cases hjS : j₀ ∈ S
  · simp only [hjS, ↓reduceIte, Complex.real_smul, Complex.ofReal_neg]
    conv_rhs => rw [hreim]
    linear_combination
      slotScale S T * (z.im : ℂ) * η (Function.update base j₀ (Complex.I • v j₀)) * hI2
  · simp only [hjS, ↓reduceIte, Complex.real_smul, Complex.ofReal_neg]
    conv_rhs => rw [hconj]
    linear_combination
      slotScale S T * (z.im : ℂ) * η (Function.update base j₀ (Complex.I • v j₀)) * hI2

lemma slotProjVal_vecMulOn {N k : ℕ} (S T : Finset (Fin k))
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Fin N → ℂ) :
    slotProjVal S η (vecMulOn T v) =
      (∏ j ∈ T, if j ∈ S then Complex.I else (-Complex.I)) * slotProjVal S η v := by
  induction T using Finset.induction_on with
  | empty =>
    have hv : vecMulOn (∅ : Finset (Fin k)) v = v := by funext j; simp [vecMulOn]
    simp [hv]
  | insert j₀ T hj₀ ih =>
    have hupd : vecMulOn (insert j₀ T) v =
        Function.update (vecMulOn T v) j₀ (Complex.I • vecMulOn T v j₀) := by
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [vecMulOn, hj₀]
      · simp [vecMulOn, hj]
    rw [hupd, slotProjVal_update_smul, ih, Finset.prod_insert hj₀]
    have hst : star Complex.I = -Complex.I := by simp
    rw [hst]
    ring

lemma slotProjVal_z_smul {N k : ℕ} (S : Finset (Fin k))
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (z : ℂ) (v : Fin k → Fin N → ℂ) :
    slotProjVal S η (fun j ↦ z • v j) =
      z ^ S.card * (star z) ^ (k - S.card) * slotProjVal S η v := by
  have hgen : ∀ U : Finset (Fin k),
      slotProjVal S η (fun j ↦ if j ∈ U then z • v j else v j) =
        (∏ j ∈ U, if j ∈ S then z else star z) * slotProjVal S η v := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert j₀ U hj₀ ih =>
      have hupd : (fun j ↦ if j ∈ insert j₀ U then z • v j else v j) =
          Function.update (fun j ↦ if j ∈ U then z • v j else v j) j₀
            (z • (fun j ↦ if j ∈ U then z • v j else v j) j₀) := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [hj₀]
        · simp [hj]
      rw [hupd, slotProjVal_update_smul, ih, Finset.prod_insert hj₀]
      ring
  have hU := hgen Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at hU
  rw [hU]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j ↦ j ∈ S)]
  have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ∈ S),
      (if j ∈ S then z else star z) = z ^ S.card := by
    have hf : Finset.univ.filter (fun j : Fin k ↦ j ∈ S) = S := by ext j; simp
    rw [hf, Finset.prod_congr rfl (g := fun _ ↦ z) fun j hj ↦ by simp [hj], Finset.prod_const]
  have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ∉ S),
      (if j ∈ S then z else star z) = (star z) ^ (k - S.card) := by
    have hf : Finset.univ.filter (fun j : Fin k ↦ j ∉ S) = Sᶜ := by ext j; simp
    rw [hf, Finset.prod_congr rfl (g := fun _ ↦ star z) fun j hj ↦ by simp [Finset.mem_compl.mp hj],
      Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [h1, h2]

lemma slotProjVal_map_eq_zero_of_eq_in_same_side {N k : ℕ} (S : Finset (Fin k))
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) {v : Fin k → Fin N → ℂ} {a b : Fin k}
    (hv : v a = v b) (hab : a ≠ b) (hside : a ∈ S ↔ b ∈ S) :
    slotProjVal S η v = 0 := by
  let sw : Equiv.Perm (Fin k) := Equiv.swap a b
  have hsum :
      ∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v) =
        -(∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.finsetCongr sw) _ _ fun T ↦ ?_
    have hscale : slotScale S (Finset.map sw.toEmbedding T) = slotScale S T := by
      dsimp [slotScale]
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (if sw j ∈ S then (-Complex.I) else Complex.I) = _
      by_cases hja : j = a
      · subst hja; simp [sw, hside]
      · by_cases hjb : j = b
        · subst hjb; simp [sw, hside]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hja hjb]
    have hvec : vecMulOn (Finset.map sw.toEmbedding T) v = (vecMulOn T v) ∘ sw := by
      funext j
      have hvsw : v (sw j) = v j := Equiv.apply_swap_eq_self hv j
      have hmem : j ∈ Finset.map sw.toEmbedding T ↔ sw j ∈ T := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa [sw] using hx
        · intro hj; exact ⟨sw j, hj, by simp [sw]⟩
      change (if j ∈ Finset.map sw.toEmbedding T then Complex.I • v j else v j) =
        if sw j ∈ T then Complex.I • v (sw j) else v (sw j)
      rw [hvsw]
      by_cases hj : sw j ∈ T
      · simp only [hj, hmem.mpr hj, ↓reduceIte]
      · simp only [hj, mt hmem.mp hj, ↓reduceIte]
    have hperm : η ((vecMulOn T v) ∘ sw) = (Equiv.Perm.sign sw : ℤ) • η (vecMulOn T v) :=
      η.toAlternatingMap.map_perm (vecMulOn T v) sw
    change slotScale S T * η (vecMulOn T v) =
      -(slotScale S (Finset.map sw.toEmbedding T) * η (vecMulOn (Finset.map sw.toEmbedding T) v))
    rw [hscale, hvec, hperm, Equiv.Perm.sign_swap hab]
    simp
  have h0 : ∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v) = 0 := by
    have h2 : (2 : ℂ) * ∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simp [slotProjVal, h0]

/-- Algebraic `(p, k - p)` bidegree projection on alternating `k`-forms on `Fin N → ℂ`. -/
def pointwiseBidegreeProjAlg (N k p : ℕ) (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (Fin N → ℂ) [⋀^Fin k]→ₗ[ℝ] ℂ where
  toFun v := ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v
  map_update_add' v i x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp [slotProjVal]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← mul_add]
    congr 1
    by_cases hi : i ∈ T
    · have h1 : vecMulOn T (Function.update v i (x + y)) =
          Function.update (vecMulOn T v) i (Complex.I • x + Complex.I • y) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi, smul_add]
        · simp [vecMulOn, hj]
      have h2 : vecMulOn T (Function.update v i x) =
          Function.update (vecMulOn T v) i (Complex.I • x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      have h3 : vecMulOn T (Function.update v i y) =
          Function.update (vecMulOn T v) i (Complex.I • y) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      rw [h1, h2, h3, η.map_update_add]
    · have h1 : vecMulOn T (Function.update v i (x + y)) =
          Function.update (vecMulOn T v) i (x + y) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      have h2 : vecMulOn T (Function.update v i x) = Function.update (vecMulOn T v) i x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      have h3 : vecMulOn T (Function.update v i y) = Function.update (vecMulOn T v) i y := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      rw [h1, h2, h3, η.map_update_add]
  map_update_smul' v i r x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp [slotProjVal]
    change ((2 : ℂ) ^ k)⁻¹ * ∑ T : Finset (Fin k),
        slotScale S T * η (vecMulOn T (Function.update v i (r • x))) =
      (r : ℂ) * (((2 : ℂ) ^ k)⁻¹ * ∑ T : Finset (Fin k),
        slotScale S T * η (vecMulOn T (Function.update v i x)))
    conv_rhs => rw [← mul_assoc, mul_comm (r : ℂ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    conv_rhs => rw [← mul_assoc, mul_comm (r : ℂ), mul_assoc]
    congr 1
    by_cases hi : i ∈ T
    · have h1 : vecMulOn T (Function.update v i (r • x)) =
          Function.update (vecMulOn T v) i (r • (Complex.I • x)) := by
        funext j; by_cases hj : j = i
        · subst hj
          simp only [vecMulOn, hi, ↓reduceIte, Function.update_self]
          exact smul_comm Complex.I r x
        · simp [vecMulOn, hj]
      have h2 : vecMulOn T (Function.update v i x) =
          Function.update (vecMulOn T v) i (Complex.I • x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      rw [h1, h2, η.map_update_smul, Complex.real_smul]
    · have h1 : vecMulOn T (Function.update v i (r • x)) =
          Function.update (vecMulOn T v) i (r • x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      have h2 : vecMulOn T (Function.update v i x) = Function.update (vecMulOn T v) i x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [vecMulOn, hi]
        · simp [vecMulOn, hj]
      rw [h1, h2, η.map_update_smul, Complex.real_smul]
  map_eq_zero_of_eq' v a b hv hab := by
    let sw : Equiv.Perm (Fin k) := Equiv.swap a b
    have hneg :
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v =
          -(∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ ↦ Finset.map sw.toEmbedding S) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powersetCard] at hS ⊢
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_map, hS.2]
      · intro S₁ _ S₂ _ heq
        exact (Equiv.finsetCongr sw).injective heq
      · intro S hS
        refine ⟨Finset.map sw.toEmbedding S, ?_, ?_⟩
        · rw [Finset.mem_powersetCard] at hS ⊢
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_map, hS.2]
        · ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            simpa [sw] using hz
          · intro hx
            exact ⟨sw x, ⟨x, hx, rfl⟩, by simp [sw]⟩
      · intro S _
        dsimp [slotProjVal]
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Fintype.sum_equiv (Equiv.finsetCongr sw) _ _ fun T ↦ ?_
        have hscale :
            slotScale (Finset.map sw.toEmbedding S) (Finset.map sw.toEmbedding T) =
              slotScale S T := by
          dsimp [slotScale]
          rw [Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hmem : sw j ∈ Finset.map sw.toEmbedding S ↔ j ∈ S := by
            simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨x, hx, hEq⟩
              have : x = j := sw.injective hEq
              rwa [← this]
            · intro hj; exact ⟨j, hj, rfl⟩
          change (if sw j ∈ Finset.map sw.toEmbedding S then (-Complex.I) else Complex.I) = _
          by_cases hj : j ∈ S
          · simp only [hj, hmem.mpr hj, ↓reduceIte]
          · simp only [hj, mt hmem.mp hj, ↓reduceIte]
        have hvec : vecMulOn (Finset.map sw.toEmbedding T) v = (vecMulOn T v) ∘ sw := by
          funext j
          have hvsw : v (sw j) = v j := Equiv.apply_swap_eq_self hv j
          have hmem : j ∈ Finset.map sw.toEmbedding T ↔ sw j ∈ T := by
            simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨x, hx, rfl⟩; simpa [sw] using hx
            · intro hj; exact ⟨sw j, hj, by simp [sw]⟩
          change (if j ∈ Finset.map sw.toEmbedding T then Complex.I • v j else v j) =
            if sw j ∈ T then Complex.I • v (sw j) else v (sw j)
          rw [hvsw]
          by_cases hj : sw j ∈ T
          · simp only [hj, hmem.mpr hj, ↓reduceIte]
          · simp only [hj, mt hmem.mp hj, ↓reduceIte]
        have hperm : η ((vecMulOn T v) ∘ sw) = (Equiv.Perm.sign sw : ℤ) • η (vecMulOn T v) :=
          η.toAlternatingMap.map_perm (vecMulOn T v) sw
        change slotScale S T * η (vecMulOn T v) =
          -(slotScale (Finset.map sw.toEmbedding S) (Finset.map sw.toEmbedding T) *
            η (vecMulOn (Finset.map sw.toEmbedding T) v))
        rw [hscale, hvec, hperm, Equiv.Perm.sign_swap hab]
        simp
    have h2 : (2 : ℂ) * ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)),
        slotProjVal S η v = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma pointwiseBidegreeProjAlg_norm_le {N k p : ℕ}
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Fin N → ℂ) :
    ‖pointwiseBidegreeProjAlg N k p η v‖ ≤
      (Nat.choose k p : ℝ) * ‖η‖ * ∏ j : Fin k, ‖v j‖ := by
  change ‖∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v‖ ≤ _
  have hslot : ∀ S : Finset (Fin k),
      ‖slotProjVal S η v‖ ≤ ‖η‖ * ∏ j : Fin k, ‖v j‖ := by
    intro S
    dsimp [slotProjVal]
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hsum :
        ‖∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v)‖ ≤
          (2 : ℝ) ^ k * (‖η‖ * ∏ j : Fin k, ‖v j‖) := by
      calc
        ‖∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v)‖
          ≤ ∑ T : Finset (Fin k), ‖slotScale S T * η (vecMulOn T v)‖ := norm_sum_le _ _
        _ ≤ ∑ _T : Finset (Fin k), (‖η‖ * ∏ j : Fin k, ‖v j‖) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            have hsc : ‖slotScale S T‖ = 1 := by
              dsimp [slotScale]
              rw [norm_prod]
              refine Finset.prod_eq_one fun j _ ↦ ?_
              split_ifs <;> simp
            have hvn : ∀ j, ‖vecMulOn T v j‖ = ‖v j‖ := by
              intro j
              dsimp [vecMulOn]
              split_ifs
              · rw [norm_smul, Complex.norm_I, one_mul]
              · rfl
            rw [norm_mul, hsc, one_mul]
            simpa [hvn] using η.le_opNorm (vecMulOn T v)
        _ = (2 : ℝ) ^ k * (‖η‖ * ∏ j : Fin k, ‖v j‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((2 : ℝ) ^ k)⁻¹ * ‖∑ T : Finset (Fin k), slotScale S T * η (vecMulOn T v)‖
        ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (‖η‖ * ∏ j : Fin k, ‖v j‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖η‖ * ∏ j : Fin k, ‖v j‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  calc
    ‖∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v‖
      ≤ ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), ‖slotProjVal S η v‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)),
          (‖η‖ * ∏ j : Fin k, ‖v j‖) := Finset.sum_le_sum fun S _ ↦ hslot S
    _ = (Nat.choose k p : ℝ) * ‖η‖ * ∏ j : Fin k, ‖v j‖ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- **Pointwise `(p, k - p)`-Bidegree Projection** as a continuous `ℝ`-linear operator on
alternating `k`-forms on `Fin N → ℂ`. -/
def pointwiseBidegreeProj (N k p : ℕ) :
    ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  AlternatingMap.mkContinuousLinear
    { toFun := pointwiseBidegreeProjAlg N k p
      map_add' := fun η₁ η₂ ↦ by
        ext v
        change ∑ S ∈ Finset.powersetCard p Finset.univ, slotProjVal S (η₁ + η₂) v =
          (∑ S ∈ Finset.powersetCard p Finset.univ, slotProjVal S η₁ v) +
          (∑ S ∈ Finset.powersetCard p Finset.univ, slotProjVal S η₂ v)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [slotProjVal, ContinuousAlternatingMap.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun r η ↦ by
        ext v
        change ∑ S ∈ Finset.powersetCard p Finset.univ, slotProjVal S (r • η) v =
          r • ∑ S ∈ Finset.powersetCard p Finset.univ, slotProjVal S η v
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [slotProjVal, ContinuousAlternatingMap.smul_apply, Complex.real_smul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ by ring }
    (Nat.choose k p : ℝ)
    (fun η v ↦ pointwiseBidegreeProjAlg_norm_le η v)

lemma pointwiseBidegreeProj_apply {N k p : ℕ}
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Fin N → ℂ) :
    pointwiseBidegreeProj N k p η v =
      ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v :=
  rfl

lemma pointwiseBidegreeProj_smul_complex {N k p : ℕ} (c : ℂ)
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    pointwiseBidegreeProj N k p (c • η) = c • pointwiseBidegreeProj N k p η := by
  ext v
  simp only [pointwiseBidegreeProj_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, slotProjVal]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  refine Finset.sum_congr rfl fun T _ ↦ by ring

/-- Pointwise `(p, k - p)`-projection commutes with pullback along ANY `ℝ`-linear map commuting
with `Complex.I • ·` (in particular, all holomorphic Jacobians!). -/
lemma pointwiseBidegreeProj_compCLM {N₁ N₂ k p : ℕ}
    (η : (Fin N₂ → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (L : (Fin N₁ → ℂ) →L[ℝ] (Fin N₂ → ℂ))
    (hL : ∀ u, L (Complex.I • u) = Complex.I • L u) :
    (pointwiseBidegreeProj N₂ k p η).compContinuousLinearMap L =
      pointwiseBidegreeProj N₁ k p (η.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    pointwiseBidegreeProj_apply, slotProjVal]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  have hvec : vecMulOn T (L ∘ v) = L ∘ vecMulOn T v := by
    funext j
    dsimp [vecMulOn]
    split_ifs
    · exact (hL (v j)).symm
    · rfl
  rw [hvec]

/-- **`ℂ^×`-Weight Formula for `(p, k - p)`-Projected Forms**:
`(π_p η)(z • v) = z^p * (star z)^{k - p} * (π_p η)(v)` for all `p ≤ k`! -/
theorem pointwiseBidegreeProj_z_smul {N k p : ℕ}
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (z : ℂ) (v : Fin k → Fin N → ℂ) :
    pointwiseBidegreeProj N k p η (fun j ↦ z • v j) =
      z ^ p * (star z) ^ (k - p) * pointwiseBidegreeProj N k p η v := by
  simp only [pointwiseBidegreeProj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2
  rw [slotProjVal_z_smul, hcard]

/-- **Pointwise Resolution of the Identity (`∑_{p=0}^k π_p η = η`)**. -/
theorem sum_pointwiseBidegreeProj {N k : ℕ} (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    ∑ p ∈ Finset.range (k + 1), pointwiseBidegreeProj N k p η = η := by
  ext v
  rw [ContinuousAlternatingMap.sum_apply]
  simp_rw [pointwiseBidegreeProj_apply]
  have hpart :
      ∑ p ∈ Finset.range (k + 1),
          ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)), slotProjVal S η v =
        ∑ S : Finset (Fin k), slotProjVal S η v := by
    have hEq := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin k))))
      (t := Finset.range (k + 1)) (g := Finset.card) (f := fun S ↦ slotProjVal S η v)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
    rw [← hEq]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpart]
  dsimp [slotProjVal]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hT : ∀ T : Finset (Fin k),
      ∑ S : Finset (Fin k), slotScale S T * η (vecMulOn T v) =
        if T = ∅ then ((2 : ℂ) ^ k) * η v else 0 := by
    intro T
    rw [← Finset.sum_mul]
    by_cases hT0 : T = ∅
    · subst hT0
      have hvec : vecMulOn (∅ : Finset (Fin k)) v = v := by ext j; simp [vecMulOn]
      simp [slotScale, hvec, Fintype.card_finset, Fintype.card_fin]
    · simp only [hT0, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hT0
      -- Involution toggling `j₀ ∈ S` negates `slotScale S T`!
      let tog : Finset (Fin k) ≃ Finset (Fin k) :=
        { toFun := fun S ↦ if j₀ ∈ S then S.erase j₀ else insert j₀ S
          invFun := fun S ↦ if j₀ ∈ S then S.erase j₀ else insert j₀ S
          left_inv := fun S ↦ by
            by_cases h : j₀ ∈ S
            · simp [h, Finset.insert_erase h]
            · simp [h, Finset.erase_insert h]
          right_inv := fun S ↦ by
            by_cases h : j₀ ∈ S
            · simp [h, Finset.insert_erase h]
            · simp [h, Finset.erase_insert h] }
      have hneg : ∑ S : Finset (Fin k), slotScale S T = -(∑ S : Finset (Fin k), slotScale S T) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv tog _ _ fun S ↦ ?_
        dsimp [slotScale]
        rw [← Finset.mul_prod_erase T _ hj₀, ← Finset.mul_prod_erase T _ hj₀, ← neg_mul]
        congr 1
        · by_cases h : j₀ ∈ S <;> simp [tog, h]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          by_cases h : j₀ ∈ S <;> simp [tog, h, hjne]
      have h0 : ∑ S : Finset (Fin k), slotScale S T = 0 := by
        have h2 : (2 : ℂ) * ∑ S : Finset (Fin k), slotScale S T = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, zero_mul]
  simp_rw [hT]
  simp

/-- **Pointwise Mutual Orthogonality and Idempotency (`π_{p₁} ∘ π_{p₂} = δ_{p₁, p₂} π_{p₁}`)**:
proved in one shot from the `slotProjVal_vecMulOn` eigenvalue identity! -/
theorem pointwiseBidegreeProj_comp {N k p₁ p₂ : ℕ}
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    pointwiseBidegreeProj N k p₁ (pointwiseBidegreeProj N k p₂ η) =
      if p₁ = p₂ then pointwiseBidegreeProj N k p₁ η else 0 := by
  ext v
  -- Compute `slotProjVal S₁` on `pointwiseBidegreeProj N k p₂ η`:
  have hslot_comp : ∀ S₁ S₂ : Finset (Fin k),
      ((2 : ℂ) ^ k)⁻¹ * ∑ T : Finset (Fin k), slotScale S₁ T * slotProjVal S₂ η (vecMulOn T v) =
        if S₁ = S₂ then slotProjVal S₂ η v else 0 := by
    intro S₁ S₂
    simp_rw [slotProjVal_vecMulOn, ← mul_assoc, ← Finset.sum_mul]
    have hcoeff :
        ∑ T : Finset (Fin k),
            slotScale S₁ T * (∏ j ∈ T, if j ∈ S₂ then Complex.I else -Complex.I) =
          ∏ j : Fin k, (1 + if j ∈ S₁ ↔ j ∈ S₂ then (1 : ℂ) else -1) := by
      have hterm : ∀ T : Finset (Fin k),
          slotScale S₁ T * (∏ j ∈ T, if j ∈ S₂ then Complex.I else -Complex.I) =
            ∏ j ∈ T, if j ∈ S₁ ↔ j ∈ S₂ then (1 : ℂ) else -1 := by
        intro T
        dsimp [slotScale]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [h1, h2, hI2]
      simp_rw [hterm]
      rw [Finset.prod_one_add]
      rfl
    rw [hcoeff]
    by_cases hEq : S₁ = S₂
    · subst hEq
      have hprod : ∏ _j : Fin k, (1 + (1 : ℂ)) = (2 : ℂ) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
      simp only [iff_self, ↓reduceIte, hprod]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]
    · simp only [hEq, ↓reduceIte]
      have hex : ∃ j : Fin k, ¬ (j ∈ S₁ ↔ j ∈ S₂) := by
        by_contra hall
        push Not at hall
        exact hEq (Finset.ext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hzero : ∏ j : Fin k, (1 + if j ∈ S₁ ↔ j ∈ S₂ then (1 : ℂ) else -1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hzero, zero_mul, mul_zero]
  rw [pointwiseBidegreeProj_apply]
  have h1 : ∀ S₁ : Finset (Fin k),
      slotProjVal S₁ (pointwiseBidegreeProj N k p₂ η) v =
        ∑ S₂ ∈ Finset.powersetCard p₂ (Finset.univ : Finset (Fin k)),
          if S₁ = S₂ then slotProjVal S₂ η v else 0 := by
    intro S₁
    conv_lhs => dsimp only [slotProjVal]
    simp_rw [pointwiseBidegreeProj_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    exact hslot_comp S₁ S₂
  simp_rw [h1]
  by_cases hp : p₁ = p₂
  · subst hp
    simp only [↓reduceIte, pointwiseBidegreeProj_apply]
    refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp [hS₁]
  · simp only [hp, ↓reduceIte]
    change _ = (0 : ℂ)
    refine Finset.sum_eq_zero fun S₁ hS₁ ↦ Finset.sum_eq_zero fun S₂ hS₂ ↦ ?_
    have hne : S₁ ≠ S₂ := by
      intro hEq
      subst hEq
      exact hp ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)
    simp [hne]

/-- Helper: polynomial linear independence of `{(X + i)^r * (X - i)^{k - r}}_{r = 0}^k` over `ℂ`,
evaluated at real scalars `t ∈ ℝ` (via `z = t + i`). -/
lemma complex_bidegree_coeff_eq_zero {k : ℕ} (c : ℕ → ℂ)
    (h : ∀ z : ℂ, ∑ r ∈ Finset.range (k + 1), c r * (z ^ r * (star z) ^ (k - r)) = 0) :
    ∀ r ∈ Finset.range (k + 1), c r = 0 := by
  let P : Polynomial ℂ :=
    ∑ r ∈ Finset.range (k + 1),
      Polynomial.C (c r) * ((Polynomial.X + Polynomial.C Complex.I) ^ r *
        (Polynomial.X - Polynomial.C Complex.I) ^ (k - r))
  have hP_eval_real : ∀ t : ℝ, Polynomial.eval (t : ℂ) P = 0 := by
    intro t
    have hz := h ((t : ℂ) + Complex.I)
    have hconj : star ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
      simp [sub_eq_add_neg]
    rw [hconj] at hz
    have hsum_eval :
        Polynomial.eval (t : ℂ) P =
          ∑ r ∈ Finset.range (k + 1),
            Polynomial.eval (t : ℂ)
              (Polynomial.C (c r) * ((Polynomial.X + Polynomial.C Complex.I) ^ r *
                (Polynomial.X - Polynomial.C Complex.I) ^ (k - r))) := by
      simpa only [Polynomial.coe_evalRingHom] using
        map_sum (Polynomial.evalRingHom (t : ℂ)) _ (Finset.range (k + 1))
    rw [hsum_eval]
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hz
  have hP_zero : P = 0 := by
    by_contra hPne
    have hinf : Set.Infinite {z : ℂ | Polynomial.eval z P = 0} :=
      (Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
        rintro _ ⟨t, rfl⟩
        exact hP_eval_real t)
    have hfin : {z : ℂ | Polynomial.eval z P = 0}.Finite :=
      (Polynomial.roots P).toFinset.finite_toSet.subset fun z hz ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
          Polynomial.IsRoot.def]
        exact hz
    exact hinf hfin
  -- Peel off `c 0, c 1, ..., c k` by induction evaluating at `X = -I` and dividing by `X + I`!
  suffices hpeel : ∀ (m : ℕ), m ≤ k + 1 →
      (∑ r ∈ Finset.Ico m (k + 1),
        Polynomial.C (c r) * ((Polynomial.X + Polynomial.C Complex.I) ^ (r - m) *
          (Polynomial.X - Polynomial.C Complex.I) ^ (k - r))) = 0 →
      ∀ r ∈ Finset.Ico m (k + 1), c r = 0 by
    have hIco : Finset.Ico 0 (k + 1) = Finset.range (k + 1) := by ext r; simp
    have h0 := hpeel 0 (Nat.zero_le _) (by simpa [hIco] using hP_zero)
    intro r hr
    exact h0 r (hIco.symm ▸ hr)
  have hstep : ∀ d : ℕ, ∀ m : ℕ, k + 1 - m = d → m ≤ k + 1 →
      (∑ r ∈ Finset.Ico m (k + 1),
        Polynomial.C (c r) * ((Polynomial.X + Polynomial.C Complex.I) ^ (r - m) *
          (Polynomial.X - Polynomial.C Complex.I) ^ (k - r))) = 0 →
      ∀ r ∈ Finset.Ico m (k + 1), c r = 0 := by
    intro d
    induction d with
    | zero =>
      intro m hdm hm _ r hr
      simp only [Finset.mem_Ico] at hr
      omega
    | succ d ih =>
      intro m hdm hm hsum
      have hmlt : m < k + 1 := by omega
      have hm_mem : m ∈ Finset.Ico m (k + 1) := Finset.mem_Ico.mpr ⟨le_rfl, hmlt⟩
      -- Evaluate at `X = -I` to kill all `r > m`:
      have heval := congrArg (Polynomial.evalRingHom (-Complex.I)) hsum
      rw [map_zero, map_sum, ← Finset.add_sum_erase _ _ hm_mem] at heval
      have hrest :
          ∑ r ∈ (Finset.Ico m (k + 1)).erase m,
            Polynomial.evalRingHom (-Complex.I)
              (Polynomial.C (c r) * ((Polynomial.X + Polynomial.C Complex.I) ^ (r - m) *
                (Polynomial.X - Polynomial.C Complex.I) ^ (k - r))) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrm : m < r := lt_of_le_of_ne (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hr)).1
          (Ne.symm (Finset.ne_of_mem_erase hr))
        have hpos : 0 < r - m := Nat.sub_pos_of_lt hrm
        simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_pow hpos.ne']
      rw [hrest, add_zero] at heval
      simp only [Nat.sub_self, pow_zero, one_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at heval
      have hne : (-Complex.I - Complex.I) ^ (k - m) ≠ 0 := by
        refine pow_ne_zero _ ?_
        have : (-Complex.I - Complex.I : ℂ) = (-2 : ℂ) * Complex.I := by ring
        rw [this]
        exact mul_ne_zero (by norm_num) Complex.I_ne_zero
      have hcm : c m = 0 := (mul_eq_zero.mp heval).resolve_right hne
      -- Factor out `(X + I)` from the remaining sum over `Ico (m + 1) (k + 1)`:
      have herase : (Finset.Ico m (k + 1)).erase m = Finset.Ico (m + 1) (k + 1) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [← Finset.add_sum_erase _ _ hm_mem, hcm, map_zero, zero_mul, zero_add, herase] at hsum
      have hfac :
          (Polynomial.X + Polynomial.C Complex.I) *
            (∑ r ∈ Finset.Ico (m + 1) (k + 1),
              Polynomial.C (c r) * ((Polynomial.X + Polynomial.C Complex.I) ^ (r - (m + 1)) *
                (Polynomial.X - Polynomial.C Complex.I) ^ (k - r))) = 0 := by
        rw [Finset.mul_sum, ← hsum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : m + 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hexp : r - m = (r - (m + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hXne : (Polynomial.X + Polynomial.C Complex.I : Polynomial ℂ) ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp [Complex.I_ne_zero] at this
      have hnext := (mul_eq_zero.mp hfac).resolve_left hXne
      have htail := ih (m + 1) (by omega) (by omega) hnext
      intro r hr
      rcases eq_or_lt_of_le (Finset.mem_Ico.mp hr).1 with rfl | hlt
      · exact hcm
      · exact htail r (Finset.mem_Ico.mpr ⟨hlt, (Finset.mem_Ico.mp hr).2⟩)
  intro m hm hsum
  exact hstep (k + 1 - m) m rfl hm hsum

/-- **Exact `ℂ^×`-Weight Characterization of `(p, k - p)`-Forms**:
for `p ≤ k`, `π_p η = η` iff `∀ z v, η (z • v) = z^p * (star z)^{k - p} * η v`! -/
theorem pointwiseBidegreeProj_eq_self_iff {N k p : ℕ} (hp : p ≤ k)
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    pointwiseBidegreeProj N k p η = η ↔
      ∀ (z : ℂ) (v : Fin k → Fin N → ℂ),
        η (fun j ↦ z • v j) = z ^ p * (star z) ^ (k - p) * η v := by
  constructor
  · intro h z v
    rw [← h]
    exact pointwiseBidegreeProj_z_smul η z v
  · intro hz
    have hvan : ∀ r ∈ Finset.range (k + 1), r ≠ p → pointwiseBidegreeProj N k r η = 0 := by
      intro r hr hrp
      ext v
      let c : ℕ → ℂ := fun m ↦
        if m = p then pointwiseBidegreeProj N k p η v - η v else pointwiseBidegreeProj N k m η v
      have hc0 : ∀ z : ℂ, ∑ m ∈ Finset.range (k + 1), c m * (z ^ m * (star z) ^ (k - m)) = 0 := by
        intro z
        have hsum_all :
            ∑ m ∈ Finset.range (k + 1),
              pointwiseBidegreeProj N k m η v * (z ^ m * (star z) ^ (k - m)) =
            η (fun j ↦ z • v j) := by
          have h1 := congrArg (fun f ↦ f (fun j ↦ z • v j)) (sum_pointwiseBidegreeProj η)
          rw [ContinuousAlternatingMap.sum_apply] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pointwiseBidegreeProj_z_smul]
          ring
        have hsplit :
            ∑ m ∈ Finset.range (k + 1), c m * (z ^ m * (star z) ^ (k - m)) =
              (∑ m ∈ Finset.range (k + 1),
                pointwiseBidegreeProj N k m η v * (z ^ m * (star z) ^ (k - m))) -
              η v * (z ^ p * (star z) ^ (k - p)) := by
          have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
          rw [← Finset.add_sum_erase _ _ hp_mem,
            ← Finset.add_sum_erase (s := Finset.range (k + 1)) (a := p) _ hp_mem]
          have hrest :
              ∑ m ∈ (Finset.range (k + 1)).erase p, c m * (z ^ m * (star z) ^ (k - m)) =
              ∑ m ∈ (Finset.range (k + 1)).erase p,
                pointwiseBidegreeProj N k m η v * (z ^ m * (star z) ^ (k - m)) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp [c, Finset.ne_of_mem_erase hm]
          rw [hrest]
          simp only [c, ↓reduceIte]
          ring
        rw [hsplit, hsum_all, hz z v]
        ring
      have hcr := complex_bidegree_coeff_eq_zero c hc0 r hr
      simpa [c, hrp] using hcr
    have hsum := sum_pointwiseBidegreeProj η
    have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
    rw [← Finset.add_sum_erase _ _ hp_mem] at hsum
    have hrest : ∑ r ∈ (Finset.range (k + 1)).erase p, pointwiseBidegreeProj N k r η = 0 :=
      Finset.sum_eq_zero fun r hr ↦
        hvan r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
    rw [hrest, add_zero] at hsum
    exact hsum

/-- **Dimension Vanishing for `(p, q)`-Forms**:
on `ℂ^N`, if `N < p` or `N < k - p`, then `pointwiseBidegreeProj N k p = 0`! -/
theorem pointwiseBidegreeProj_eq_zero_of_gt {N k p : ℕ} (hgt : N < p ∨ N < k - p)
    (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    pointwiseBidegreeProj N k p η = 0 := by
  ext v
  rw [pointwiseBidegreeProj_apply]
  change _ = (0 : ℂ)
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2
  -- Helper: if a subset `U` of slots all lie on the same side of `S` (`U ⊆ S` or `Disjoint U S`)
  -- and `N < U.card`, then `slotProjVal S η v = 0` by linear dependence in `Fin N → ℂ`!
  have hdep : ∀ (U : Finset (Fin k)) (hU : N < U.card)
      (hside : (∀ j ∈ U, j ∈ S) ∨ (∀ j ∈ U, j ∉ S)),
      slotProjVal S η v = 0 := by
    intro U hU hside
    have hnot : ¬ LinearIndependent ℂ (fun j : U ↦ v j.val) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot
    obtain ⟨g, hsum, ⟨j₀, hj₀⟩⟩ := hnot
    have hvj₀ : v j₀.val = ∑ j ∈ Finset.univ.erase j₀, (-(g j₀)⁻¹ * g j) • v j.val := by
      have h1 : g j₀ • v j₀.val + ∑ j ∈ Finset.univ.erase j₀, g j • v j.val = 0 := by
        rwa [Finset.add_sum_erase Finset.univ (fun i : U ↦ g i • v i.val) (Finset.mem_univ j₀)]
      have h2 : g j₀ • v j₀.val = -(∑ j ∈ Finset.univ.erase j₀, g j • v j.val) :=
        eq_neg_of_add_eq_zero_left h1
      calc
        v j₀.val = (g j₀)⁻¹ • (g j₀ • v j₀.val) := by rw [inv_smul_smul₀ hj₀]
        _ = (g j₀)⁻¹ • (-(∑ j ∈ Finset.univ.erase j₀, g j • v j.val)) := by rw [h2]
        _ = ∑ j ∈ Finset.univ.erase j₀, (-(g j₀)⁻¹ * g j) • v j.val := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← neg_smul, smul_smul, neg_mul]
    have hupd_eq : v = Function.update v j₀.val
        (∑ j ∈ Finset.univ.erase j₀, (-(g j₀)⁻¹ * g j) • v j.val) := by
      funext m
      by_cases hm : m = j₀.val
      · subst hm; rw [Function.update_self]; exact hvj₀
      · simp [hm]
    -- `slotProjVal S η` is additive in slot `j₀.val`!
    have hadd_slot : ∀ (s : Finset U) (w : U → Fin N → ℂ),
        slotProjVal S η (Function.update v j₀.val (∑ j ∈ s, w j)) =
          ∑ j ∈ s, slotProjVal S η (Function.update v j₀.val (w j)) := by
      intro s w
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        dsimp [slotProjVal]
        have hz : ∀ T : Finset (Fin k), η (vecMulOn T (Function.update v j₀.val 0)) = 0 := by
          intro T
          have h0 : vecMulOn T (Function.update v j₀.val 0) =
              Function.update (vecMulOn T v) j₀.val 0 := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn]
            · simp [vecMulOn, hm]
          rw [h0, η.map_update_zero]
        simp [hz]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        dsimp [slotProjVal]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← mul_add]
        congr 1
        by_cases hT : j₀.val ∈ T
        · have h1 : vecMulOn T (Function.update v j₀.val (w a + ∑ j ∈ s, w j)) =
              Function.update (vecMulOn T v) j₀.val
                (Complex.I • w a + Complex.I • ∑ j ∈ s, w j) := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn, hT, smul_add]
            · simp [vecMulOn, hm]
          have h2 : vecMulOn T (Function.update v j₀.val (w a)) =
              Function.update (vecMulOn T v) j₀.val (Complex.I • w a) := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn, hT]
            · simp [vecMulOn, hm]
          have h3 : vecMulOn T (Function.update v j₀.val (∑ j ∈ s, w j)) =
              Function.update (vecMulOn T v) j₀.val (Complex.I • ∑ j ∈ s, w j) := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn, hT]
            · simp [vecMulOn, hm]
          rw [h1, h2, h3, η.map_update_add]
        · have h1 : vecMulOn T (Function.update v j₀.val (w a + ∑ j ∈ s, w j)) =
              Function.update (vecMulOn T v) j₀.val (w a + ∑ j ∈ s, w j) := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn, hT]
            · simp [vecMulOn, hm]
          have h2 : vecMulOn T (Function.update v j₀.val (w a)) =
              Function.update (vecMulOn T v) j₀.val (w a) := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn, hT]
            · simp [vecMulOn, hm]
          have h3 : vecMulOn T (Function.update v j₀.val (∑ j ∈ s, w j)) =
              Function.update (vecMulOn T v) j₀.val (∑ j ∈ s, w j) := by
            funext m; by_cases hm : m = j₀.val
            · subst hm; simp [vecMulOn, hT]
            · simp [vecMulOn, hm]
          rw [h1, h2, h3, η.map_update_add]
    conv_lhs => rw [hupd_eq]
    rw [hadd_slot]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjne : j.val ≠ j₀.val := fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h)
    have hsm := slotProjVal_update_smul S η (Function.update v j₀.val (v j.val))
      j₀.val (-(g j₀)⁻¹ * g j)
    have hupd_id :
        Function.update (Function.update v j₀.val (v j.val)) j₀.val
          ((-(g j₀)⁻¹ * g j) • Function.update v j₀.val (v j.val) j₀.val) =
        Function.update v j₀.val ((-(g j₀)⁻¹ * g j) • v j.val) := by
      ext m; by_cases hm : m = j₀.val <;> simp [hm]
    rw [hupd_id] at hsm
    rw [hsm]
    have heq_side : j₀.val ∈ S ↔ j.val ∈ S := by
      rcases hside with h1 | h2
      · exact ⟨fun _ ↦ h1 j.val j.property, fun _ ↦ h1 j₀.val j₀.property⟩
      · exact ⟨fun h ↦ (h2 j₀.val j₀.property h).elim, fun h ↦ (h2 j.val j.property h).elim⟩
    have hzero := slotProjVal_map_eq_zero_of_eq_in_same_side S η
      (v := Function.update v j₀.val (v j.val)) (a := j₀.val) (b := j.val)
      (by simp [hjne]) hjne.symm heq_side
    rw [hzero, mul_zero]
  rcases hgt with hp | hq
  · exact hdep S (by omega) (Or.inl fun j hj ↦ hj)
  · exact hdep Sᶜ (by rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
      (Or.inr fun j hj ↦ Finset.mem_compl.mp hj)

/-- **Global `(p, k - p)`-Bidegree Projection `π_{p, k-p} : Ω^k(M) →ₗ[ℂ] Ω^k(M)`** on any
complex manifold `M`, chart-compatible since holomorphic Jacobians commute with `Complex.I • ·`. -/
def globalBidegreeProj (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k p : ℕ) :
    SmoothDifferentialForm N M k →ₗ[ℂ] SmoothDifferentialForm N M k where
  toFun α :=
    { inChart := fun e he w ↦ pointwiseBidegreeProj N k p (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, map_zero]
      contDiffOn := fun e he ↦
        (pointwiseBidegreeProj N k p).contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [pointwiseBidegreeProj_compCLM _ _ (chartTransition_fderiv_real_I_smul he₁ he₂ hw),
          α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  map_add' α β := by
    ext e he w v
    exact congrArg (fun f ↦ f v) (map_add (pointwiseBidegreeProj N k p) (α.inChart e he w)
      (β.inChart e he w))
  map_smul' c _ := by
    ext e he w v
    exact congrArg (fun f ↦ f v) (pointwiseBidegreeProj_smul_complex c _)

@[simp]
lemma globalBidegreeProj_inChart {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (globalBidegreeProj N M k p α).inChart e he w =
      pointwiseBidegreeProj N k p (α.inChart e he w) :=
  rfl

theorem globalBidegreeProj_comp {N k p₁ p₂ : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    globalBidegreeProj N M k p₁ (globalBidegreeProj N M k p₂ α) =
      if p₁ = p₂ then globalBidegreeProj N M k p₁ α else 0 := by
  ext e he w v
  have h := congrArg (fun f ↦ f v)
    (pointwiseBidegreeProj_comp (p₁ := p₁) (p₂ := p₂) (α.inChart e he w))
  split_ifs at h ⊢
  · exact h
  · exact h

theorem globalBidegreeProj_idem {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    globalBidegreeProj N M k p (globalBidegreeProj N M k p α) =
      globalBidegreeProj N M k p α := by
  simpa using globalBidegreeProj_comp (p₁ := p) (p₂ := p) α

theorem sum_globalBidegreeProj {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    ∑ p ∈ Finset.range (k + 1), globalBidegreeProj N M k p α = α := by
  ext e he w v
  have hin : ∀ (s : Finset ℕ) (f : ℕ → SmoothDifferentialForm N M k),
      (∑ p ∈ s, f p).inChart e he w = ∑ p ∈ s, (f p).inChart e he w := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothDifferentialForm.inChart_add, ih]
  rw [hin]
  exact congrArg (fun f ↦ f v) (sum_pointwiseBidegreeProj (α.inChart e he w))

/-- The submodule **`Ω^{p, k - p}(M) ≤ Ω^k(M)`** of global smooth `(p, k - p)`-forms on `M`. -/
def BidegreeForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k p : ℕ) : Submodule ℂ (SmoothDifferentialForm N M k) :=
  LinearMap.range (globalBidegreeProj N M k p)

lemma mem_bidegreeForms_iff_proj_eq {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {α : SmoothDifferentialForm N M k} :
    α ∈ BidegreeForms N M k p ↔ globalBidegreeProj N M k p α = α := by
  constructor
  · rintro ⟨β, rfl⟩
    exact globalBidegreeProj_idem β
  · intro h
    exact ⟨α, h⟩

/-- **`ℂ^×`-Weight Characterization of Global `(p, k - p)`-Forms**:
for `p ≤ k`, `α ∈ Ω^{p, k-p}(M)` iff in every chart `α(z • v) = z^p * (star z)^{k-p} * α(v)`! -/
theorem mem_bidegreeForms_iff_z_smul {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hp : p ≤ k) {α : SmoothDifferentialForm N M k} :
    α ∈ BidegreeForms N M k p ↔
      ∀ e he w (z : ℂ) (v : Fin k → Fin N → ℂ),
        α.inChart e he w (fun j ↦ z • v j) = z ^ p * (star z) ^ (k - p) * α.inChart e he w v := by
  rw [mem_bidegreeForms_iff_proj_eq]
  constructor
  · intro h e he w z v
    have h1 := congrArg (fun β ↦ β.inChart e he w) h
    exact (pointwiseBidegreeProj_eq_self_iff hp (α.inChart e he w)).mp h1 z v
  · intro h
    ext e he w v
    exact congrArg (fun f ↦ f v)
      ((pointwiseBidegreeProj_eq_self_iff hp (α.inChart e he w)).mpr (h e he w))

/-- **GLOBAL ARBITRARY `(p, q)`-BIDEGREE DECOMPOSITION (`Ω^k(M) = ⨁_{p+q=k} Ω^{p,q}(M)`)**:
On ANY complex manifold `M`, the space of global smooth `k`-forms decomposes as the internal
direct sum of its `(p, k - p)` bidegree submodules! -/
theorem isInternal_bidegreeForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    DirectSum.IsInternal (fun p : Fin (k + 1) ↦ BidegreeForms N M k p.val) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro p
    rw [Submodule.disjoint_def]
    intro α hαp hαsup
    have hfix : globalBidegreeProj N M k p.val α = α :=
      mem_bidegreeForms_iff_proj_eq.mp hαp
    have hkill : globalBidegreeProj N M k p.val α = 0 := by
      have hle : (⨆ (j : Fin (k + 1)) (_ : j ≠ p), BidegreeForms N M k j.val) ≤
          LinearMap.ker (globalBidegreeProj N M k p.val) := by
        refine iSup₂_le fun j hjp ↦ ?_
        rintro _ ⟨β, rfl⟩
        rw [LinearMap.mem_ker, globalBidegreeProj_comp]
        have hne : p.val ≠ j.val := fun h ↦ hjp (Fin.ext h.symm)
        simp [hne]
      exact hle hαsup
    exact hfix.symm.trans hkill
  · rw [eq_top_iff]
    intro α _
    have hsum : ∑ p : Fin (k + 1), globalBidegreeProj N M k p.val α = α := by
      rw [Fin.sum_univ_eq_sum_range (fun p ↦ globalBidegreeProj N M k p α)]
      exact sum_globalBidegreeProj α
    rw [← hsum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.mem_iSup_of_mem p ⟨α, rfl⟩

/-- Wedge product preserves `(p, q)`-bidegrees: `Ω^{p₁, k₁-p₁} ∧ Ω^{p₂, k₂-p₂} ⊆ Ω^{p₁+p₂, ...}`. -/
theorem globalWedge_mem_bidegreeForms {N k₁ k₂ p₁ p₂ : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hp₁ : p₁ ≤ k₁) (hp₂ : p₂ ≤ k₂)
    {α : SmoothDifferentialForm N M k₁} {β : SmoothDifferentialForm N M k₂}
    (hα : α ∈ BidegreeForms N M k₁ p₁) (hβ : β ∈ BidegreeForms N M k₂ p₂) :
    globalWedge N M k₁ k₂ α β ∈ BidegreeForms N M (k₁ + k₂) (p₁ + p₂) := by
  rw [mem_bidegreeForms_iff_z_smul (Nat.add_le_add hp₁ hp₂)]
  have hα' := (mem_bidegreeForms_iff_z_smul hp₁).mp hα
  have hβ' := (mem_bidegreeForms_iff_z_smul hp₂).mp hβ
  intro e he w z v
  apply mul_left_cancel₀ (fact_mul_fact_ne_zero k₁ k₂)
  rw [globalWedge_inChart, altWedge_eq_perm_sum, ← mul_assoc,
    mul_comm ((k₁.factorial * k₂.factorial : ℕ) : ℂ), mul_assoc, altWedge_eq_perm_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 := hα' e he w z (fun i ↦ v (τ (Fin.castAdd k₂ i)))
  have h2 := hβ' e he w z (fun j ↦ v (τ (Fin.natAdd k₁ j)))
  rw [h1, h2]
  have hexp : k₁ + k₂ - (p₁ + p₂) = (k₁ - p₁) + (k₂ - p₂) := by omega
  rw [hexp, pow_add, pow_add]
  simp only [zsmul_eq_mul]
  ring

/-- Complex conjugation swaps `(p, k - p)` to `(k - p, p)`. -/
theorem conjForm_mem_bidegreeForms {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hp : p ≤ k) {α : SmoothDifferentialForm N M k} (hα : α ∈ BidegreeForms N M k p) :
    conjForm N M k α ∈ BidegreeForms N M k (k - p) := by
  rw [mem_bidegreeForms_iff_z_smul (Nat.sub_le k p)]
  have hα' := (mem_bidegreeForms_iff_z_smul hp).mp hα
  intro e he w z v
  rw [conjForm_inChart, conjAltForm_apply, conjAltForm_apply, hα' e he w z v]
  have hexp : k - (k - p) = p := Nat.sub_sub_self hp
  rw [hexp]
  simp only [star_mul', star_pow, star_star]
  ring

/-- Top-degree bidegree vanishing on `N`-dimensional complex manifolds: `Ω^{p, k - p}(M) = ⊥`
whenever `N < p` or `N < k - p`! -/
theorem bidegreeForms_eq_bot_of_gt {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hgt : N < p ∨ N < k - p) :
    BidegreeForms N M k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨α, rfl⟩
  ext e he w v
  exact congrArg (fun f ↦ f v) (pointwiseBidegreeProj_eq_zero_of_gt hgt (α.inChart e he w))

/-- Compatibility with Phase 17's `OneZeroForms`: `Ω^{1, 0}(M) = OneZeroForms N M`. -/
theorem bidegreeForms_one_one_eq_OneZeroForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    BidegreeForms N M 1 1 = OneZeroForms N M := by
  ext α
  rw [mem_bidegreeForms_iff_z_smul le_rfl]
  constructor
  · intro h e he w v
    simpa using h e he w Complex.I v
  · intro h e he w z v
    have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hv : (fun j : Fin 1 ↦ z • v j) =
        Function.update v 0 (z.re • v 0 + z.im • (Complex.I • v 0)) := by
      ext j m
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change z * v 0 m = (z.re : ℂ) * v 0 m + (z.im : ℂ) * (Complex.I * v 0 m)
      conv_lhs => rw [hreim]
      ring
    have hv0 : Function.update v 0 (v 0) = v := Function.update_eq_self 0 v
    have hvI : Function.update v 0 (Complex.I • v 0) = fun j ↦ Complex.I • v j := by
      funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
    rw [hv, (α.inChart e he w).map_update_add, (α.inChart e he w).map_update_smul,
      (α.inChart e he w).map_update_smul, hv0, hvI, h e he w v]
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one, Complex.real_smul]
    conv_rhs => rw [hreim]
    ring

/-- Compatibility with Phase 17's `ZeroOneForms`: `Ω^{0, 1}(M) = ZeroOneForms N M`. -/
theorem bidegreeForms_one_zero_eq_ZeroOneForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    BidegreeForms N M 1 0 = ZeroOneForms N M := by
  ext α
  rw [mem_bidegreeForms_iff_z_smul (Nat.zero_le 1)]
  constructor
  · intro h e he w v
    simpa using h e he w Complex.I v
  · intro h e he w z v
    have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hconj : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp)
    have hv : (fun j : Fin 1 ↦ z • v j) =
        Function.update v 0 (z.re • v 0 + z.im • (Complex.I • v 0)) := by
      ext j m
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change z * v 0 m = (z.re : ℂ) * v 0 m + (z.im : ℂ) * (Complex.I * v 0 m)
      conv_lhs => rw [hreim]
      ring
    have hv0 : Function.update v 0 (v 0) = v := Function.update_eq_self 0 v
    have hvI : Function.update v 0 (Complex.I • v 0) = fun j ↦ Complex.I • v j := by
      funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
    rw [hv, (α.inChart e he w).map_update_add, (α.inChart e he w).map_update_smul,
      (α.inChart e he w).map_update_smul, hv0, hvI, h e he w v]
    simp only [Nat.sub_zero, pow_zero, pow_one, one_mul, Complex.real_smul, hconj]
    ring

-- === SECTION 5: Global ∂, ∂̄, d = ∂ + ∂̄ in All Degrees and DolbeaultComplexPackage ===

/-- **Key Integrability Lemma (`d(Ω^{p, q}) ⊆ Ω^{p+1, q} ⊕ Ω^{p, q+1}`)**:
if `α` is a smooth `(p, k - p)`-form (`p ≤ k`), then its exterior derivative `d α` decomposes
EXACTLY as `π_{p+1}(d α) + π_p(d α)` (all other bidegree components vanish identically)! -/
theorem globalExtDeriv_bidegree_decomp {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hp : p ≤ k) {α : SmoothDifferentialForm N M k} (hα : α ∈ BidegreeForms N M k p) :
    globalExtDeriv N M k α =
      globalBidegreeProj N M (k + 1) (p + 1) (globalExtDeriv N M k α) +
      globalBidegreeProj N M (k + 1) p (globalExtDeriv N M k α) := by
  have hαz := (mem_bidegreeForms_iff_z_smul hp).mp hα
  -- Show every component `r ∉ {p, p + 1}` of `d α` vanishes in every chart!
  have hvan : ∀ r ∈ Finset.range (k + 2), r ≠ p + 1 → r ≠ p →
      globalBidegreeProj N M (k + 1) r (globalExtDeriv N M k α) = 0 := by
    intro r hr hr1 hr0
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [globalBidegreeProj_inChart, globalExtDeriv_inChart_of_mem α e he hw]
      have hdiff : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      let A : ℂ := ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) -
         (Complex.I / 2 : ℂ) *
           fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))
      let B : ℂ := ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
         (Complex.I / 2 : ℂ) *
           fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))
      have hd_z : ∀ z : ℂ,
          extDeriv (α.inChart e he) w (fun j ↦ z • v j) =
            A * (z ^ (p + 1) * (star z) ^ (k + 1 - (p + 1))) +
            B * (z ^ p * (star z) ^ (k + 1 - p)) := by
        intro z
        rw [extDeriv_apply hdiff]
        have hterm : ∀ i : Fin (k + 1),
            (-1 : ℤ) ^ i.val •
              fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth (fun j ↦ z • v j))) w (z • v i) =
            (z ^ (p + 1) * (star z) ^ (k + 1 - (p + 1))) *
              ((-1 : ℤ) ^ i.val •
                ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) -
                 (Complex.I / 2 : ℂ) *
                   fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))) +
            (z ^ p * (star z) ^ (k + 1 - p)) *
              ((-1 : ℤ) ^ i.val •
                ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
                 (Complex.I / 2 : ℂ) *
                   fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))) := by
          intro i
          have hrem : i.removeNth (fun j ↦ z • v j) = fun j ↦ z • (i.removeNth v j) := rfl
          have hfun : (fun y ↦ α.inChart e he y (i.removeNth (fun j ↦ z • v j))) =
              fun y ↦ (z ^ p * (star z) ^ (k - p)) * α.inChart e he y (i.removeNth v) := by
            ext y
            rw [hrem, hαz e he y z (i.removeNth v)]
          have hdi : DifferentiableAt ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w :=
            (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ (i.removeNth v)).differentiableAt.comp
              w hdiff
          rw [hfun, (hdi.hasFDerivAt.const_mul (z ^ p * (star z) ^ (k - p))).fderiv]
          have hz_split : z • v i = z.re • v i + z.im • (Complex.I • v i) := by
            ext m
            change z * v i m = (z.re : ℂ) * v i m + (z.im : ℂ) * (Complex.I * v i m)
            conv_lhs => rw [(Complex.re_add_im z).symm]
            ring
          change (-1 : ℤ) ^ i.val • ((z ^ p * (star z) ^ (k - p)) *
            fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (z • v i)) = _
          rw [hz_split, map_add, map_smul, map_smul]
          have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
          have hconj : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I :=
            Complex.ext (by simp) (by simp)
          have he1 : k + 1 - (p + 1) = k - p := by omega
          have he2 : k + 1 - p = (k - p) + 1 := by omega
          rw [he1, he2, pow_succ, pow_succ]
          simp only [Complex.real_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          -- Compare coefficients of `D(v i)` and `D(I • v i)`:
          have hadd_z : z + star z = 2 * (z.re : ℂ) :=
            Complex.ext (by simp; ring) (by simp)
          have hsub_z : z - star z = 2 * (z.im : ℂ) * Complex.I :=
            Complex.ext (by simp) (by simp; ring)
          have hlin :
              z * ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) -
                (Complex.I / 2 : ℂ) *
                  fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i)) +
              star z * ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
                (Complex.I / 2 : ℂ) *
                  fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i)) =
              (z.re : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
                (z.im : ℂ) *
                  fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i) := by
            linear_combination
              (1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) * hadd_z -
              (Complex.I / 2 : ℂ) *
                fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i) * hsub_z -
              (z.im : ℂ) *
                fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i) * hI2
          linear_combination -((-1 : ℂ) ^ i.val * (z ^ p * (star z) ^ (k - p))) * hlin
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [A, B]
        ring
      let c : ℕ → ℂ := fun m ↦
        pointwiseBidegreeProj N (k + 1) m (extDeriv (α.inChart e he) w) v -
          (if m = p + 1 then A else 0) - (if m = p then B else 0)
      have hc0 : ∀ z : ℂ,
          ∑ m ∈ Finset.range (k + 2), c m * (z ^ m * (star z) ^ (k + 1 - m)) = 0 := by
        intro z
        have hsum_all :
            ∑ m ∈ Finset.range (k + 2),
              pointwiseBidegreeProj N (k + 1) m (extDeriv (α.inChart e he) w) v *
                (z ^ m * (star z) ^ (k + 1 - m)) =
            extDeriv (α.inChart e he) w (fun j ↦ z • v j) := by
          have h1 := congrArg (fun f ↦ f (fun j ↦ z • v j))
            (sum_pointwiseBidegreeProj (extDeriv (α.inChart e he) w))
          rw [ContinuousAlternatingMap.sum_apply] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pointwiseBidegreeProj_z_smul]
          ring
        have hp1_mem : p + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
        have hp0_mem : p ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
        have hexp :
            ∑ m ∈ Finset.range (k + 2), c m * (z ^ m * (star z) ^ (k + 1 - m)) =
              (∑ m ∈ Finset.range (k + 2),
                pointwiseBidegreeProj N (k + 1) m (extDeriv (α.inChart e he) w) v *
                  (z ^ m * (star z) ^ (k + 1 - m))) -
              (∑ m ∈ Finset.range (k + 2),
                (if m = p + 1 then A else 0) * (z ^ m * (star z) ^ (k + 1 - m))) -
              (∑ m ∈ Finset.range (k + 2),
                (if m = p then B else 0) * (z ^ m * (star z) ^ (k + 1 - m))) := by
          simp only [c, sub_mul, Finset.sum_sub_distrib]
        rw [hexp, hsum_all, hd_z z]
        have hs1 : ∑ m ∈ Finset.range (k + 2),
            (if m = p + 1 then A else 0) * (z ^ m * (star z) ^ (k + 1 - m)) =
            A * (z ^ (p + 1) * (star z) ^ (k + 1 - (p + 1))) := by
          simp [Finset.sum_ite_eq', hp1_mem]
        have hs2 : ∑ m ∈ Finset.range (k + 2),
            (if m = p then B else 0) * (z ^ m * (star z) ^ (k + 1 - m)) =
            B * (z ^ p * (star z) ^ (k + 1 - p)) := by
          simp [Finset.sum_ite_eq', hp0_mem]
        rw [hs1, hs2]
        ring
      have hcr := complex_bidegree_coeff_eq_zero c hc0 r hr
      simpa [c, hr1, hr0] using hcr
    · rw [(globalBidegreeProj N M (k + 1) r (globalExtDeriv N M k α)).zero_outside e he w hw]
      rfl
  have hsum := sum_globalBidegreeProj (globalExtDeriv N M k α)
  have hp1_mem : p + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  have hp0_mem : p ∈ (Finset.range (k + 2)).erase (p + 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hp1_mem, ← Finset.add_sum_erase _ _ hp0_mem] at hsum
  have hrest :
      ∑ r ∈ ((Finset.range (k + 2)).erase (p + 1)).erase p,
        globalBidegreeProj N M (k + 1) r (globalExtDeriv N M k α) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr0 : r ≠ p := Finset.ne_of_mem_erase hr
    have hr' := Finset.mem_of_mem_erase hr
    have hr1 : r ≠ p + 1 := Finset.ne_of_mem_erase hr'
    exact hvan r (Finset.mem_of_mem_erase hr') hr1 hr0
  rw [hrest, add_zero] at hsum
  exact hsum.symm

/-- **Global Holomorphic Exterior Differential `∂ : Ω^k(M) →ₗ[ℂ] Ω^{k+1}(M)`** in ALL degrees `k`:
`∂ α = ∑_{p=0}^k π_{p+1}(d(π_p α))`. -/
def globalDel (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    SmoothDifferentialForm N M k →ₗ[ℂ] SmoothDifferentialForm N M (k + 1) :=
  ∑ p ∈ Finset.range (k + 1),
    ((globalBidegreeProj N M (k + 1) (p + 1)).comp (globalExtDeriv N M k)).comp
      (globalBidegreeProj N M k p)

/-- **Global Antiholomorphic (Dolbeault) Differential `∂̄ : Ω^k(M) →ₗ[ℂ] Ω^{k+1}(M)`** in ALL
degrees `k`: `∂̄ α = ∑_{p=0}^k π_p(d(π_p α))`. -/
def globalDbar (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    SmoothDifferentialForm N M k →ₗ[ℂ] SmoothDifferentialForm N M (k + 1) :=
  ∑ p ∈ Finset.range (k + 1),
    ((globalBidegreeProj N M (k + 1) p).comp (globalExtDeriv N M k)).comp
      (globalBidegreeProj N M k p)

lemma globalDel_apply_bidegree {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hp : p ≤ k) {α : SmoothDifferentialForm N M k} (hα : α ∈ BidegreeForms N M k p) :
    globalDel N M k α = globalBidegreeProj N M (k + 1) (p + 1) (globalExtDeriv N M k α) := by
  have hfix : globalBidegreeProj N M k p α = α := mem_bidegreeForms_iff_proj_eq.mp hα
  dsimp [globalDel]
  rw [LinearMap.sum_apply]
  have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
  rw [← Finset.add_sum_erase _ _ hp_mem]
  have hrest : ∑ r ∈ (Finset.range (k + 1)).erase p,
      globalBidegreeProj N M (k + 1) (r + 1)
        (globalExtDeriv N M k (globalBidegreeProj N M k r α)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrp : r ≠ p := Finset.ne_of_mem_erase hr
    rw [← hfix, globalBidegreeProj_comp, ite_eq_right hrp, map_zero, map_zero]
  simp only [LinearMap.comp_apply, hfix, hrest, add_zero]

lemma globalDbar_apply_bidegree {N k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (hp : p ≤ k) {α : SmoothDifferentialForm N M k} (hα : α ∈ BidegreeForms N M k p) :
    globalDbar N M k α = globalBidegreeProj N M (k + 1) p (globalExtDeriv N M k α) := by
  have hfix : globalBidegreeProj N M k p α = α := mem_bidegreeForms_iff_proj_eq.mp hα
  dsimp [globalDbar]
  rw [LinearMap.sum_apply]
  have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
  rw [← Finset.add_sum_erase _ _ hp_mem]
  have hrest : ∑ r ∈ (Finset.range (k + 1)).erase p,
      globalBidegreeProj N M (k + 1) r
        (globalExtDeriv N M k (globalBidegreeProj N M k r α)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrp : r ≠ p := Finset.ne_of_mem_erase hr
    rw [← hfix, globalBidegreeProj_comp, ite_eq_right hrp, map_zero, map_zero]
  simp only [LinearMap.comp_apply, hfix, hrest, add_zero]

/-- **ALL-DEGREE GLOBAL DECOMPOSITION `d = ∂ + ∂̄`** on ANY complex manifold `M`! -/
theorem globalExtDeriv_eq_del_add_dbar {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    globalExtDeriv N M k α = globalDel N M k α + globalDbar N M k α := by
  conv_lhs => rw [← sum_globalBidegreeProj α]
  rw [map_sum]
  dsimp [globalDel, globalDbar]
  rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  exact globalExtDeriv_bidegree_decomp hple ⟨α, rfl⟩

/-- **Global Dolbeault Double Complex Identities (`∂² = 0`, `∂̄² = 0`, `∂ ∂̄ + ∂̄ ∂ = 0`)** in
EVERY degree `k : ℕ` on ANY complex manifold `M`, from `d² = 0` and bidegree orthogonality! -/
theorem globalDolbeault_identities {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    globalDel N M (k + 1) (globalDel N M k α) = 0 ∧
    globalDbar N M (k + 1) (globalDbar N M k α) = 0 ∧
    globalDel N M (k + 1) (globalDbar N M k α) +
      globalDbar N M (k + 1) (globalDel N M k α) = 0 := by
  -- Prove all three on each bidegree component `β = π_p α`, then sum over `p ∈ range (k + 1)`!
  have hcomp : ∀ p ∈ Finset.range (k + 1),
      let β := globalBidegreeProj N M k p α
      globalDel N M (k + 1) (globalDel N M k β) = 0 ∧
      globalDbar N M (k + 1) (globalDbar N M k β) = 0 ∧
      globalDel N M (k + 1) (globalDbar N M k β) +
        globalDbar N M (k + 1) (globalDel N M k β) = 0 := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : β ∈ BidegreeForms N M k p := ⟨α, rfl⟩
    have hdβ : globalDel N M k β ∈ BidegreeForms N M (k + 1) (p + 1) := by
      rw [globalDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : globalDbar N M k β ∈ BidegreeForms N M (k + 1) p := by
      rw [globalDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hdd : globalDel N M (k + 1) (globalDel N M k β) ∈ BidegreeForms N M (k + 2) (p + 2) := by
      rw [globalDel_apply_bidegree (Nat.add_le_add_right hple 1) hdβ]; exact ⟨_, rfl⟩
    have hbb : globalDbar N M (k + 1) (globalDbar N M k β) ∈ BidegreeForms N M (k + 2) p := by
      rw [globalDbar_apply_bidegree (Nat.le_succ_of_le hple) hbβ]; exact ⟨_, rfl⟩
    have hdb : globalDel N M (k + 1) (globalDbar N M k β) ∈ BidegreeForms N M (k + 2) (p + 1) := by
      rw [globalDel_apply_bidegree (Nat.le_succ_of_le hple) hbβ]; exact ⟨_, rfl⟩
    have hbd : globalDbar N M (k + 1) (globalDel N M k β) ∈ BidegreeForms N M (k + 2) (p + 1) := by
      rw [globalDbar_apply_bidegree (Nat.add_le_add_right hple 1) hdβ]; exact ⟨_, rfl⟩
    have hsum0 :
        globalDel N M (k + 1) (globalDel N M k β) +
        (globalDel N M (k + 1) (globalDbar N M k β) +
          globalDbar N M (k + 1) (globalDel N M k β)) +
        globalDbar N M (k + 1) (globalDbar N M k β) = 0 := by
      have hsq := globalExtDeriv_sq β
      rw [globalExtDeriv_eq_del_add_dbar β, map_add,
        globalExtDeriv_eq_del_add_dbar (globalDel N M k β),
        globalExtDeriv_eq_del_add_dbar (globalDbar N M k β)] at hsq
      rw [← hsq]
      abel
    have hproj : ∀ q : ℕ,
        globalBidegreeProj N M (k + 2) q
          (globalDel N M (k + 1) (globalDel N M k β)) +
        globalBidegreeProj N M (k + 2) q
          (globalDel N M (k + 1) (globalDbar N M k β) +
            globalDbar N M (k + 1) (globalDel N M k β)) +
        globalBidegreeProj N M (k + 2) q
          (globalDbar N M (k + 1) (globalDbar N M k β)) = 0 := by
      intro q
      simpa only [map_add, map_zero] using congrArg (globalBidegreeProj N M (k + 2) q) hsum0
    have hkill : ∀ {q r : ℕ} {γ : SmoothDifferentialForm N M (k + 2)},
        γ ∈ BidegreeForms N M (k + 2) r → q ≠ r → globalBidegreeProj N M (k + 2) q γ = 0 := by
      intro q r γ hγ hqr
      rw [← mem_bidegreeForms_iff_proj_eq.mp hγ, globalBidegreeProj_comp, ite_eq_right hqr]
    have h1 : globalDel N M (k + 1) (globalDel N M k β) = 0 := by
      have hp2 := hproj (p + 2)
      rw [mem_bidegreeForms_iff_proj_eq.mp hdd,
        hkill (Submodule.add_mem _ hdb hbd) (by omega),
        hkill hbb (by omega), add_zero, add_zero] at hp2
      exact hp2
    have h2 : globalDbar N M (k + 1) (globalDbar N M k β) = 0 := by
      have hp0 := hproj p
      rw [hkill hdd (by omega), hkill (Submodule.add_mem _ hdb hbd) (by omega),
        mem_bidegreeForms_iff_proj_eq.mp hbb, zero_add, zero_add] at hp0
      exact hp0
    have h3 : globalDel N M (k + 1) (globalDbar N M k β) +
        globalDbar N M (k + 1) (globalDel N M k β) = 0 := by
      rw [h1, h2, zero_add, add_zero] at hsum0
      exact hsum0
    exact ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← sum_globalBidegreeProj α]
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ (hcomp p hp).1
  · conv_lhs => rw [← sum_globalBidegreeProj α]
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ (hcomp p hp).2.1
  · conv_lhs => rw [← sum_globalBidegreeProj α]
    simp only [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p hp ↦ (hcomp p hp).2.2

/-- Reality conjugation relation between `∂` and `∂̄`: `conj(∂ α) = ∂̄(conj α)` and
`conj(∂̄ α) = ∂(conj α)`! -/
theorem conjForm_del_and_dbar {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    conjForm N M (k + 1) (globalDel N M k α) = globalDbar N M k (conjForm N M k α) ∧
    conjForm N M (k + 1) (globalDbar N M k α) = globalDel N M k (conjForm N M k α) := by
  have hcomp : ∀ p ∈ Finset.range (k + 1),
      let β := globalBidegreeProj N M k p α
      conjForm N M (k + 1) (globalDel N M k β) = globalDbar N M k (conjForm N M k β) := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : β ∈ BidegreeForms N M k p := ⟨α, rfl⟩
    have hconjβ : conjForm N M k β ∈ BidegreeForms N M k (k - p) :=
      conjForm_mem_bidegreeForms hple hβ
    have hdβ : globalDel N M k β ∈ BidegreeForms N M (k + 1) (p + 1) := by
      rw [globalDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : globalDbar N M k β ∈ BidegreeForms N M (k + 1) p := by
      rw [globalDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have h1 : conjForm N M (k + 1) (globalDel N M k β) ∈
        BidegreeForms N M (k + 1) (k - p) := by
      have hsub : k + 1 - (p + 1) = k - p := by omega
      simpa [hsub] using conjForm_mem_bidegreeForms (Nat.add_le_add_right hple 1) hdβ
    have h2 : conjForm N M (k + 1) (globalDbar N M k β) ∈
        BidegreeForms N M (k + 1) (k - p + 1) := by
      have hsub : k + 1 - p = k - p + 1 := by omega
      simpa [hsub] using conjForm_mem_bidegreeForms (Nat.le_succ_of_le hple) hbβ
    have htot :
        conjForm N M (k + 1) (globalDel N M k β) +
          conjForm N M (k + 1) (globalDbar N M k β) =
        globalExtDeriv N M k (conjForm N M k β) := by
      rw [← map_add, ← globalExtDeriv_eq_del_add_dbar β, globalExtDeriv_conjForm]
    have hproj := congrArg (globalBidegreeProj N M (k + 1) (k - p)) htot
    rw [map_add, mem_bidegreeForms_iff_proj_eq.mp h1,
      ← mem_bidegreeForms_iff_proj_eq.mp h2, globalBidegreeProj_comp,
      ite_eq_right (by omega), add_zero] at hproj
    rw [hproj, ← globalDbar_apply_bidegree (Nat.sub_le k p) hconjβ]
  have hfirst : ∀ γ : SmoothDifferentialForm N M k,
      conjForm N M (k + 1) (globalDel N M k γ) = globalDbar N M k (conjForm N M k γ) := by
    intro γ
    conv_lhs => rw [← sum_globalBidegreeProj γ]
    conv_rhs => rw [← sum_globalBidegreeProj γ]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : globalBidegreeProj N M k p γ ∈ BidegreeForms N M k p := ⟨γ, rfl⟩
    have hconjβ : conjForm N M k (globalBidegreeProj N M k p γ) ∈ BidegreeForms N M k (k - p) :=
      conjForm_mem_bidegreeForms hple hβ
    have hdβ : globalDel N M k (globalBidegreeProj N M k p γ) ∈
        BidegreeForms N M (k + 1) (p + 1) := by
      rw [globalDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : globalDbar N M k (globalBidegreeProj N M k p γ) ∈ BidegreeForms N M (k + 1) p := by
      rw [globalDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have h1 : conjForm N M (k + 1) (globalDel N M k (globalBidegreeProj N M k p γ)) ∈
        BidegreeForms N M (k + 1) (k - p) := by
      have hsub : k + 1 - (p + 1) = k - p := by omega
      simpa [hsub] using conjForm_mem_bidegreeForms (Nat.add_le_add_right hple 1) hdβ
    have h2 : conjForm N M (k + 1) (globalDbar N M k (globalBidegreeProj N M k p γ)) ∈
        BidegreeForms N M (k + 1) (k - p + 1) := by
      have hsub : k + 1 - p = k - p + 1 := by omega
      simpa [hsub] using conjForm_mem_bidegreeForms (Nat.le_succ_of_le hple) hbβ
    have htot :
        conjForm N M (k + 1) (globalDel N M k (globalBidegreeProj N M k p γ)) +
          conjForm N M (k + 1) (globalDbar N M k (globalBidegreeProj N M k p γ)) =
        globalExtDeriv N M k (conjForm N M k (globalBidegreeProj N M k p γ)) := by
      rw [← map_add, ← globalExtDeriv_eq_del_add_dbar, globalExtDeriv_conjForm]
    have hproj := congrArg (globalBidegreeProj N M (k + 1) (k - p)) htot
    rw [map_add, mem_bidegreeForms_iff_proj_eq.mp h1,
      ← mem_bidegreeForms_iff_proj_eq.mp h2, globalBidegreeProj_comp,
      ite_eq_right (by omega), add_zero] at hproj
    rw [hproj, ← globalDbar_apply_bidegree (Nat.sub_le k p) hconjβ]
  refine ⟨hfirst α, ?_⟩
  have h2 := congrArg (conjForm N M (k + 1)) (hfirst (conjForm N M k α))
  rw [conjForm_involutive, conjForm_involutive] at h2
  exact h2.symm

/-- **Total Graded Space of Smooth Complex Differential Forms `A•(M) = ⨁_k Ω^k(M)`**. -/
abbrev TotalSmoothForms (N : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    Type u :=
  ⨁ k : ℕ, SmoothDifferentialForm N M k

/-- **Concrete Instantiation of Phase 11's `DolbeaultComplexPackage` on ANY Complex Manifold `M`**:
ZERO free fields, ZERO axioms — built directly from `SmoothDifferentialForm`, `globalDel`,
`globalDbar`, and `globalDolbeault_identities`! -/
def complexManifoldDolbeaultPackage (N : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    DolbeaultComplexPackage.{u} where
  Forms := TotalSmoothForms N M
  del := DirectSum.toModule ℂ ℕ (TotalSmoothForms N M) fun k ↦
    (DirectSum.lof ℂ ℕ (SmoothDifferentialForm N M) (k + 1)).comp (globalDel N M k)
  dbar := DirectSum.toModule ℂ ℕ (TotalSmoothForms N M) fun k ↦
    (DirectSum.lof ℂ ℕ (SmoothDifferentialForm N M) (k + 1)).comp (globalDbar N M k)
  del_sq := by
    apply DirectSum.linearMap_ext ℂ
    intro k
    ext α
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply,
      (globalDolbeault_identities α).1, map_zero]
  dbar_sq := by
    apply DirectSum.linearMap_ext ℂ
    intro k
    ext α
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply,
      (globalDolbeault_identities α).2.1, map_zero]
  del_dbar_anticomm := by
    apply DirectSum.linearMap_ext ℂ
    intro k
    ext α
    simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
      LinearMap.zero_apply, ← map_add, (globalDolbeault_identities α).2.2, map_zero]

-- === SECTION 6: Holomorphic Pullback (pullbackForm) & Projective Submanifold Kähler Form ===

/-- A holomorphic (`ContMDiff ω`) map between complex manifolds `M₁` (dim `n`) and `M₂`
(dim `N`). -/
structure HolomorphicMap (n N : ℕ) (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂] where
  /-- Underlying map `M₁ → M₂`. -/
  toFun : M₁ → M₂
  /-- Complex-analytic (`C^ω`) manifold smoothness. -/
  contMDiff : ContMDiff (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, Fin N → ℂ)) ω toFun

/-- A holomorphic immersion `ι : M₁ ↪ M₂` whose differential is injective at every point in every
chart (e.g., any smooth complex projective submanifold `X(ℂ) ↪ ℙ^N_ℂ(ℂ)`). -/
structure HolomorphicImmersion (n N : ℕ) (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    extends HolomorphicMap n N M₁ M₂ where
  /-- Injectivity of the chart differential at every point. -/
  fderiv_injective :
    ∀ (e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)), e₁ ∈ atlas (Fin n → ℂ) M₁ →
    ∀ (e₂ : OpenPartialHomeomorph M₂ (Fin N → ℂ)), e₂ ∈ atlas (Fin N → ℂ) M₂ →
    ∀ w ∈ e₁.target, toFun (e₁.symm w) ∈ e₂.source →
      Function.Injective (fderiv ℝ (e₂ ∘ toFun ∘ e₁.symm) w)

lemma HolomorphicMap.contDiffOn_inCharts {n N : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂)
    {e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)} (he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁)
    {e₂ : OpenPartialHomeomorph M₂ (Fin N → ℂ)} (he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂) :
    ContDiffOn ℂ ω (e₂ ∘ f.toFun ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) := by
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
  intro w hw
  let x : M₁ := e₁.symm w
  let y : M₂ := f.toFun x
  have hx : x ∈ e₁.source := e₁.map_target hw.1
  have hfx : y ∈ e₂.source := hw.2
  let c₁ := chartAt (Fin n → ℂ) x
  let c₂ := chartAt (Fin N → ℂ) y
  have hc₁ : c₁ ∈ atlas (Fin n → ℂ) M₁ := chart_mem_atlas _ _
  have hc₂ : c₂ ∈ atlas (Fin N → ℂ) M₂ := chart_mem_atlas _ _
  have hmid : ContDiffOn ℂ ω (c₂ ∘ f.toFun ∘ c₁.symm)
      (c₁.target ∩ c₁.symm ⁻¹' (f.toFun ⁻¹' c₂.source)) := by
    have h0 := (contMDiff_iff.mp f.contMDiff).2 x y
    simpa [c₁, c₂, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      PartialEquiv.trans_source, PartialEquiv.trans_target, Set.preimage_id,
      Set.inter_univ, Set.univ_inter] using h0
  have htr1 : ContDiffOn ℂ ω (e₁.symm.trans c₁) (e₁.symm.trans c₁).source := by
    intro z hz
    have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin n → ℂ))).compatible he₁ hc₁).1 z
      ⟨by simpa using hz, ⟨z, rfl⟩⟩
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id, Set.inter_univ] using hmem
  have htr2 : ContDiffOn ℂ ω (c₂.symm.trans e₂) (c₂.symm.trans e₂).source := by
    intro z hz
    have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin N → ℂ))).compatible hc₂ he₂).1 z
      ⟨by simpa using hz, ⟨z, rfl⟩⟩
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id, Set.inter_univ] using hmem
  have h1_mem : w ∈ (e₁.symm.trans c₁).source := ⟨hw.1, mem_chart_source _ _⟩
  have h1_at : ContDiffAt ℂ ω (e₁.symm.trans c₁) w :=
    htr1.contDiffAt ((e₁.symm.trans c₁).open_source.mem_nhds h1_mem)
  have hmid_open : IsOpen (c₁.target ∩ c₁.symm ⁻¹' (f.toFun ⁻¹' c₂.source)) :=
    c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage f.contMDiff.continuous)
  have hmid_mem : (e₁.symm.trans c₁) w ∈ c₁.target ∩ c₁.symm ⁻¹' (f.toFun ⁻¹' c₂.source) := by
    refine ⟨c₁.map_source (mem_chart_source _ _), ?_⟩
    change f.toFun (c₁.symm (c₁ x)) ∈ c₂.source
    rw [c₁.left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _
  have hmid_at : ContDiffAt ℂ ω (c₂ ∘ f.toFun ∘ c₁.symm) ((e₁.symm.trans c₁) w) :=
    hmid.contDiffAt (hmid_open.mem_nhds hmid_mem)
  have h2_mem : (c₂ ∘ f.toFun ∘ c₁.symm) ((e₁.symm.trans c₁) w) ∈ (c₂.symm.trans e₂).source := by
    have hval : (c₂ ∘ f.toFun ∘ c₁.symm) ((e₁.symm.trans c₁) w) = c₂ y := by
      change c₂ (f.toFun (c₁.symm (c₁ x))) = c₂ y
      rw [c₁.left_inv (mem_chart_source _ _)]
    rw [hval]
    refine ⟨c₂.map_source (mem_chart_source _ _), ?_⟩
    change c₂.symm (c₂ y) ∈ e₂.source
    rw [c₂.left_inv (mem_chart_source _ _)]
    exact hfx
  have h2_at : ContDiffAt ℂ ω (c₂.symm.trans e₂)
      ((c₂ ∘ f.toFun ∘ c₁.symm) ((e₁.symm.trans c₁) w)) :=
    htr2.contDiffAt ((c₂.symm.trans e₂).open_source.mem_nhds h2_mem)
  have hcomp_at : ContDiffAt ℂ ω
      ((c₂.symm.trans e₂) ∘ (c₂ ∘ f.toFun ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) w :=
    h2_at.comp w (hmid_at.comp w h1_at)
  have hev : (e₂ ∘ f.toFun ∘ e₁.symm) =ᶠ[𝓝 w]
      ((c₂.symm.trans e₂) ∘ (c₂ ∘ f.toFun ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) := by
    have hnhds1 : (e₁.symm.trans c₁).source ∈ 𝓝 w :=
      (e₁.symm.trans c₁).open_source.mem_nhds h1_mem
    have hnhds2 : (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' c₂.source)) ∈ 𝓝 w :=
      (e₁.isOpen_inter_preimage_symm (c₂.open_source.preimage f.contMDiff.continuous)).mem_nhds
        ⟨hw.1, mem_chart_source _ _⟩
    filter_upwards [hnhds1, hnhds2] with z hz1 hz2
    have hzc1 : e₁.symm z ∈ c₁.source := hz1.2
    have hzc2 : f.toFun (e₁.symm z) ∈ c₂.source := hz2.2
    change e₂ (f.toFun (e₁.symm z)) =
      e₂ (c₂.symm (c₂ (f.toFun (c₁.symm (c₁ (e₁.symm z))))))
    rw [c₁.left_inv hzc1, c₂.left_inv hzc2]
  exact (hcomp_at.congr_of_eventuallyEq hev).contDiffWithinAt

lemma HolomorphicMap.fderiv_real_I_smul {n N : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂)
    {e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)} (he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁)
    {e₂ : OpenPartialHomeomorph M₂ (Fin N → ℂ)} (he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂)
    {w : Fin n → ℂ} (hw : w ∈ e₁.target) (hfx : f.toFun (e₁.symm w) ∈ e₂.source)
    (v : Fin n → ℂ) :
    fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w (Complex.I • v) =
      Complex.I • fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w v := by
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
  have hdiffC : DifferentiableAt ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w :=
    ((f.contDiffOn_inCharts he₁ he₂).contDiffAt
      (hopen.mem_nhds ⟨hw, hfx⟩)).differentiableAt (by simp)
  rw [(hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w).map_smul Complex.I v

/-- Independence of chart choice in the target manifold for pulling back a smooth differential
form along a holomorphic map `f : M₁ → M₂`. -/
lemma pullbackForm_chart_indep {n N k : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂) (α : SmoothDifferentialForm N M₂ k)
    {e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)} (he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁)
    {e₂ e₂' : OpenPartialHomeomorph M₂ (Fin N → ℂ)}
    (he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂) (he₂' : e₂' ∈ atlas (Fin N → ℂ) M₂)
    {w : Fin n → ℂ} (hw : w ∈ e₁.target)
    (hf2 : f.toFun (e₁.symm w) ∈ e₂.source) (hf2' : f.toFun (e₁.symm w) ∈ e₂'.source) :
    (α.inChart e₂ he₂ (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
        (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) =
      (α.inChart e₂' he₂' (e₂' (f.toFun (e₁.symm w)))).compContinuousLinearMap
        (fderiv ℝ (e₂' ∘ f.toFun ∘ e₁.symm) w) := by
  let g : (Fin n → ℂ) → (Fin N → ℂ) := e₂ ∘ f.toFun ∘ e₁.symm
  let g' : (Fin n → ℂ) → (Fin N → ℂ) := e₂' ∘ f.toFun ∘ e₁.symm
  let φ : (Fin N → ℂ) → (Fin N → ℂ) := e₂.symm.trans e₂'
  have hgw : g w ∈ (e₂.symm.trans e₂').source := by
    refine ⟨e₂.map_source hf2, ?_⟩
    simpa [g, e₂.left_inv hf2] using hf2'
  have hcompat := α.pullback_compat e₂ he₂ e₂' he₂' (g w) hgw
  have hφgw : φ (g w) = e₂' (f.toFun (e₁.symm w)) := by
    simp [φ, g, e₂.left_inv hf2]
  have hopen1 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
  have hopen2 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂'.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂'.open_source.preimage f.contMDiff.continuous)
  have hdg : DifferentiableAt ℝ g w :=
    (((f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ).contDiffAt
      (hopen1.mem_nhds ⟨hw, hf2⟩)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ (g w) :=
    ((chartTransition_contDiffOn_real he₂ he₂').contDiffAt
      ((e₂.symm.trans e₂').open_source.mem_nhds hgw)).differentiableAt (by simp)
  have hev : g' =ᶠ[𝓝 w] φ ∘ g := by
    filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨⟨hw, hf2⟩, ⟨hw, hf2'⟩⟩] with x hx
    change e₂' (f.toFun (e₁.symm x)) = e₂' (e₂.symm (e₂ (f.toFun (e₁.symm x))))
    rw [e₂.left_inv hx.1.2]
  have hfderiv : fderiv ℝ g' w = (fderiv ℝ φ (g w)).comp (fderiv ℝ g w) := by
    rw [hev.fderiv_eq, fderiv_comp w hdφ hdg]
  rw [← hφgw]
  change (α.inChart e₂ he₂ (g w)).compContinuousLinearMap (fderiv ℝ g w) =
    (α.inChart e₂' he₂' (φ (g w))).compContinuousLinearMap (fderiv ℝ g' w)
  rw [← hcompat, hfderiv]
  ext v
  rfl

open Classical in
/-- **Holomorphic Pullback `f^* : Ω^k(M₂) →ₗ[ℂ] Ω^k(M₁)`** along ANY holomorphic map
`f : M₁ → M₂` between complex manifolds! -/
def pullbackForm {n N : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂) (k : ℕ) :
    SmoothDifferentialForm N M₂ k →ₗ[ℂ] SmoothDifferentialForm n M₁ k where
  toFun α :=
    { inChart := fun e₁ _ w ↦
        if w ∈ e₁.target then
          let e₂ := chartAt (Fin N → ℂ) (f.toFun (e₁.symm w))
          (α.inChart e₂ (chart_mem_atlas _ _) (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
            (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w)
        else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e₁ he₁ w hw ↦ by
        let e₂ := chartAt (Fin N → ℂ) (f.toFun (e₁.symm w))
        have he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂ := chart_mem_atlas _ _
        have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
        let U : Set (Fin n → ℂ) := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
        have hU_open : IsOpen U :=
          e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
        have hU_mem : w ∈ U := ⟨hw, hf2⟩
        let g : (Fin n → ℂ) → (Fin N → ℂ) := e₂ ∘ f.toFun ∘ e₁.symm
        have hg_cd : ContDiffOn ℝ ω g U := (f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ
        have hα_cd : ContDiffOn ℝ ω (fun x ↦ α.inChart e₂ he₂ (g x)) U :=
          (α.contDiffOn e₂ he₂).comp hg_cd fun x hx ↦ e₂.map_source hx.2
        have hdg_cd : ContDiffOn ℝ ω (fderiv ℝ g) U := by
          have hfw : ContDiffOn ℝ ω (fderivWithin ℝ g U) U :=
            hg_cd.fderivWithin hU_open.uniqueDiffOn (by simp)
          exact hfw.congr fun x hx ↦ (fderivWithin_of_isOpen hU_open hx).symm
        have hcomp_cd : ContDiffOn ℝ ω
            (fun x ↦ (α.inChart e₂ he₂ (g x)).compContinuousLinearMap (fderiv ℝ g x)) U := by
          -- Basis expansion in `Fin N → ℂ` expresses `(α(g x))(Dg_x ∘ v)` as a finite sum of
          -- products of `C^ω` scalar functions!
          let bfN := Module.finBasis ℝ (Fin N → ℂ)
          let mN := Module.finrank ℝ (Fin N → ℂ)
          have hbasisN : ∀ (η : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (u : Fin k → Fin N → ℂ),
              η u = ∑ t : Fin k → Fin mN, (∏ j : Fin k, bfN.repr (u j) (t j)) • η (bfN ∘ t) := by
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
          have hsmooth_eval : ∀ (v : Fin k → Fin n → ℂ),
              ContDiffOn ℝ ω (fun x ↦ (α.inChart e₂ he₂ (g x)) (fderiv ℝ g x ∘ v)) U := by
            intro v
            have hEq : (fun x ↦ (α.inChart e₂ he₂ (g x)) (fderiv ℝ g x ∘ v)) =
                fun x ↦ ∑ t : Fin k → Fin mN,
                  Complex.ofRealCLM (∏ j : Fin k, bfN.repr (fderiv ℝ g x (v j)) (t j)) *
                    (α.inChart e₂ he₂ (g x)) (bfN ∘ t) := by
              funext x
              simpa [Complex.real_smul] using hbasisN (α.inChart e₂ he₂ (g x)) (fderiv ℝ g x ∘ v)
            rw [hEq]
            refine ContDiffOn.sum fun t _ ↦ ?_
            refine ContDiffOn.mul ?_ ?_
            · refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
              refine contDiffOn_prod fun j _ ↦ ?_
              have hcoord : ContDiff ℝ ω (fun y : Fin N → ℂ ↦ bfN.repr y (t j)) :=
                (LinearMap.toContinuousLinearMap (bfN.coord (t j))).contDiff
              exact hcoord.comp_contDiffOn
                ((ContinuousLinearMap.apply ℝ (Fin N → ℂ) (v j)).contDiff.comp_contDiffOn hdg_cd)
            · exact (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ
                (bfN ∘ t)).contDiff.comp_contDiffOn hα_cd
          let bf := Module.finBasis ℝ (Fin n → ℂ)
          let m := Module.finrank ℝ (Fin n → ℂ)
          let coords : ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin m) → ℂ) :=
            { toFun := fun η t ↦ η (bf ∘ t)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hcoords_inj : Function.Injective coords := by
            intro η₁ η₂ hEq
            ext v
            have hbasis_eq : ∀ (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (u : Fin k → Fin n → ℂ),
                η u = ∑ t : Fin k → Fin m, (∏ j : Fin k, bf.repr (u j) (t j)) • η (bf ∘ t) := by
              intro η u
              have hu : u = fun j ↦ ∑ i : Fin m, bf.repr (u j) i • bf i :=
                funext fun j ↦ (bf.sum_repr (u j)).symm
              conv_lhs => rw [hu]
              change η.toAlternatingMap.toMultilinearMap
                  (fun j ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)), bf.repr (u j) i • bf i) = _
              rw [MultilinearMap.map_sum_finset]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              change η (fun j ↦ bf.repr (u j) (t j) • bf (t j)) = _
              rw [η.map_smul_univ]
              rfl
            rw [hbasis_eq η₁ v, hbasis_eq η₂ v]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have ht := congrFun hEq t
            exact congrArg _ ht
          have hfin : Module.Finite ℝ ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
            Module.Finite.of_injective coords hcoords_inj
          obtain ⟨recLin, hrec⟩ := coords.exists_leftInverse_of_injective
            (LinearMap.ker_eq_bot.mpr hcoords_inj)
          let recCLM : ((Fin k → Fin m) → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
            LinearMap.toContinuousLinearMap recLin
          have hrec_eq : ∀ x, recCLM (coords ((α.inChart e₂ he₂ (g x)).compContinuousLinearMap
              (fderiv ℝ g x))) = (α.inChart e₂ he₂ (g x)).compContinuousLinearMap (fderiv ℝ g x) :=
            fun x ↦ LinearMap.congr_fun hrec _
          have hcoords_cd : ContDiffOn ℝ ω
              (fun x ↦ coords ((α.inChart e₂ he₂ (g x)).compContinuousLinearMap
                (fderiv ℝ g x))) U := by
            rw [contDiffOn_pi]
            intro t
            exact hsmooth_eval (bf ∘ t)
          exact (recCLM.contDiff.comp_contDiffOn hcoords_cd).congr fun x _ ↦ (hrec_eq x).symm
        have hev :
            (fun x ↦ if x ∈ e₁.target then
                let e₂' := chartAt (Fin N → ℂ) (f.toFun (e₁.symm x))
                (α.inChart e₂' (chart_mem_atlas _ _)
                  (e₂' (f.toFun (e₁.symm x)))).compContinuousLinearMap
                    (fderiv ℝ (e₂' ∘ f.toFun ∘ e₁.symm) x)
              else 0) =ᶠ[𝓝 w]
            fun x ↦ (α.inChart e₂ he₂ (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
          filter_upwards [hU_open.mem_nhds hU_mem] with x hx
          simp only [hx.1, ↓reduceIte]
          exact pullbackForm_chart_indep f α he₁ (chart_mem_atlas _ _) he₂ hx.1
            (mem_chart_source _ _) hx.2
        exact ((hcomp_cd.contDiffAt
          (hU_open.mem_nhds hU_mem)).congr_of_eventuallyEq hev).contDiffWithinAt
      pullback_compat := fun e₁ he₁ e₁' he₁' w hw ↦ by
        have hw1 : w ∈ e₁.target := hw.1
        have hw2 : (e₁.symm.trans e₁') w ∈ e₁'.target := e₁'.map_source hw.2
        simp only [hw1, hw2, ↓reduceIte]
        have hpt : e₁'.symm ((e₁.symm.trans e₁') w) = e₁.symm w := e₁'.left_inv hw.2
        let e₂ := chartAt (Fin N → ℂ) (f.toFun (e₁.symm w))
        have he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂ := chart_mem_atlas _ _
        have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
        simp only [hpt]
        let g : (Fin n → ℂ) → (Fin N → ℂ) := e₂ ∘ f.toFun ∘ e₁.symm
        let g' : (Fin n → ℂ) → (Fin N → ℂ) := e₂ ∘ f.toFun ∘ e₁'.symm
        let ψ : (Fin n → ℂ) → (Fin n → ℂ) := e₁.symm.trans e₁'
        have hopen_tr : IsOpen (e₁.symm.trans e₁').source := (e₁.symm.trans e₁').open_source
        have hopen_g' : IsOpen (e₁'.target ∩ e₁'.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
          e₁'.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
        have hdψ : DifferentiableAt ℝ ψ w :=
          ((chartTransition_contDiffOn_real he₁ he₁').contDiffAt
            (hopen_tr.mem_nhds hw)).differentiableAt (by simp)
        have hmem_g' : ψ w ∈ e₁'.target ∩ e₁'.symm ⁻¹' (f.toFun ⁻¹' e₂.source) := by
          refine ⟨hw2, ?_⟩
          change f.toFun (e₁'.symm ((e₁.symm.trans e₁') w)) ∈ e₂.source
          rwa [hpt]
        have hdg' : DifferentiableAt ℝ g' (ψ w) :=
          (((f.contDiffOn_inCharts he₁' he₂).restrict_scalars ℝ).contDiffAt
            (hopen_g'.mem_nhds hmem_g')).differentiableAt (by simp)
        have hev : g =ᶠ[𝓝 w] g' ∘ ψ := by
          filter_upwards [hopen_tr.mem_nhds hw] with x hx
          have hx2 : e₁.symm x ∈ e₁'.source := hx.2
          change e₂ (f.toFun (e₁.symm x)) = e₂ (f.toFun (e₁'.symm (e₁' (e₁.symm x))))
          rw [e₁'.left_inv hx2]
        have hfderiv : fderiv ℝ g w = (fderiv ℝ g' (ψ w)).comp (fderiv ℝ ψ w) := by
          rw [hev.fderiv_eq, fderiv_comp w hdg' hdψ]
        rw [hfderiv]
        ext v
        rfl }
  map_add' α β := by
    ext e₁ he₁ w v
    by_cases hw : w ∈ e₁.target <;> simp [hw]
  map_smul' c α := by
    ext e₁ he₁ w v
    by_cases hw : w ∈ e₁.target <;> simp [hw]

lemma pullbackForm_inChart_of_mem {n N k : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂) (α : SmoothDifferentialForm N M₂ k)
    {e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)} (he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁)
    {e₂ : OpenPartialHomeomorph M₂ (Fin N → ℂ)} (he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂)
    {w : Fin n → ℂ} (hw : w ∈ e₁.target) (hf2 : f.toFun (e₁.symm w) ∈ e₂.source) :
    (pullbackForm f k α).inChart e₁ he₁ w =
      (α.inChart e₂ he₂ (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
        (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) := by
  classical
  change (if w ∈ e₁.target then _ else 0) = _
  simp only [hw, ↓reduceIte]
  exact pullbackForm_chart_indep f α he₁ (chart_mem_atlas _ _) he₂ hw (mem_chart_source _ _) hf2

/-- **Holomorphic Pullback Commutes with Global Exterior Derivative**: `d(f^* α) = f^*(d α)`! -/
theorem globalExtDeriv_pullbackForm {n N k : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂) (α : SmoothDifferentialForm N M₂ k) :
    globalExtDeriv n M₁ k (pullbackForm f k α) =
      pullbackForm f (k + 1) (globalExtDeriv N M₂ k α) := by
  ext e₁ he₁ w v
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt (Fin N → ℂ) (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    let U : Set (Fin n → ℂ) := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
    have hU_open : IsOpen U :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
    let g : (Fin n → ℂ) → (Fin N → ℂ) := e₂ ∘ f.toFun ∘ e₁.symm
    have hev : (pullbackForm f k α).inChart e₁ he₁ =ᶠ[𝓝 w]
        fun x ↦ (α.inChart e₂ he₂ (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
      filter_upwards [hU_open.mem_nhds ⟨hw, hf2⟩] with x hx
      exact pullbackForm_inChart_of_mem f α he₁ he₂ hx.1 hx.2
    have hα_diff : DifferentiableAt ℝ (α.inChart e₂ he₂) (g w) :=
      ((α.contDiffOn e₂ he₂).contDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hf2))).differentiableAt (by simp)
    have hg_cd : ContDiffAt ℝ ω g w :=
      ((f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ).contDiffAt
        (hU_open.mem_nhds ⟨hw, hf2⟩)
    rw [globalExtDeriv_inChart_of_mem _ e₁ he₁ hw, hev.extDeriv_eq,
      extDeriv_pullback hα_diff hg_cd (by simp),
      pullbackForm_inChart_of_mem f (globalExtDeriv N M₂ k α) he₁ he₂ hw hf2,
      globalExtDeriv_inChart_of_mem α e₂ he₂ (e₂.map_source hf2)]
    rfl
  · rw [(globalExtDeriv n M₁ k (pullbackForm f k α)).zero_outside e₁ he₁ w hw,
      (pullbackForm f (k + 1) (globalExtDeriv N M₂ k α)).zero_outside e₁ he₁ w hw]

/-- **Holomorphic Pullback Commutes with Global Wedge Product**: `f^*(α ∧ β) = f^* α ∧ f^* β`! -/
theorem pullbackForm_wedge {n N p q : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂)
    (α : SmoothDifferentialForm N M₂ p) (β : SmoothDifferentialForm N M₂ q) :
    pullbackForm f (p + q) (globalWedge N M₂ p q α β) =
      globalWedge n M₁ p q (pullbackForm f p α) (pullbackForm f q β) := by
  ext e₁ he₁ w v
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt (Fin N → ℂ) (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    rw [pullbackForm_inChart_of_mem f _ he₁ he₂ hw hf2, globalWedge_inChart,
      globalWedge_inChart, pullbackForm_inChart_of_mem f α he₁ he₂ hw hf2,
      pullbackForm_inChart_of_mem f β he₁ he₂ hw hf2, altWedge_compContinuousLinearMap]
  · rw [(pullbackForm f (p + q) (globalWedge N M₂ p q α β)).zero_outside e₁ he₁ w hw,
      (globalWedge n M₁ p q (pullbackForm f p α) (pullbackForm f q β)).zero_outside e₁ he₁ w hw]

/-- **Holomorphic Pullback Preserves All `(p, q)`-Bidegrees**: `f^*(π_p α) = π_p(f^* α)`! -/
theorem pullbackForm_bidegreeProj {n N k p : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin N → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M₂]
    (f : HolomorphicMap n N M₁ M₂) (α : SmoothDifferentialForm N M₂ k) :
    pullbackForm f k (globalBidegreeProj N M₂ k p α) =
      globalBidegreeProj n M₁ k p (pullbackForm f k α) := by
  ext e₁ he₁ w v
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt (Fin N → ℂ) (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin N → ℂ) M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    rw [pullbackForm_inChart_of_mem f _ he₁ he₂ hw hf2, globalBidegreeProj_inChart,
      globalBidegreeProj_inChart, pullbackForm_inChart_of_mem f α he₁ he₂ hw hf2,
      pointwiseBidegreeProj_compCLM _ _ (f.fderiv_real_I_smul he₁ he₂ hw hf2)]
  · rw [(pullbackForm f k (globalBidegreeProj N M₂ k p α)).zero_outside e₁ he₁ w hw,
      (globalBidegreeProj n M₁ k p (pullbackForm f k α)).zero_outside e₁ he₁ w hw]

/-- **Induced Global Kähler `(1, 1)`-Form `ι^* ω_FS`** on ANY complex manifold `M` holomorphically
immersed in `ℙ^N_ℂ(ℂ)`. -/
def HolomorphicImmersion.inducedKahlerForm {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    SmoothDifferentialForm n M 2 :=
  pullbackForm ι.toHolomorphicMap 2 (fubiniStudyGlobalForm.{u} N)

/-- The induced Kähler form `ι^* ω_FS` on ANY complex projective submanifold is globally closed! -/
theorem HolomorphicImmersion.inducedKahlerForm_closed {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    globalExtDeriv n M 2 ι.inducedKahlerForm = 0 := by
  dsimp [HolomorphicImmersion.inducedKahlerForm]
  rw [globalExtDeriv_pullbackForm, globalExtDeriv_fubiniStudyGlobalForm, map_zero]

/-- The induced Kähler form `ι^* ω_FS` is globally of `(1, 1)`-type (`ι^* ω_FS ∈ Ω^{1, 1}(M)`). -/
theorem HolomorphicImmersion.inducedKahlerForm_mem_oneOneForms {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    ι.inducedKahlerForm ∈ OneOneForms n M := by
  intro e₁ he₁ w u v
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt (Fin N → ℂ) (ι.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) :=
      chart_mem_atlas _ _
    have hf2 : ι.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    dsimp [HolomorphicImmersion.inducedKahlerForm]
    rw [pullbackForm_inChart_of_mem ι.toHolomorphicMap _ he₁ he₂ hw hf2]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hcomp1 :
        fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w ∘ ![Complex.I • u, Complex.I • v] =
          ![Complex.I • fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w u,
            Complex.I • fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w v] := by
      funext k
      fin_cases k
      · exact ι.toHolomorphicMap.fderiv_real_I_smul he₁ he₂ hw hf2 u
      · exact ι.toHolomorphicMap.fderiv_real_I_smul he₁ he₂ hw hf2 v
    have hcomp2 :
        fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w ∘ ![u, v] =
          ![fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w u,
            fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w v] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp1, hcomp2]
    exact fubiniStudyGlobalForm_mem_oneOneForms N e₂ he₂ _ _ _
  · rw [ι.inducedKahlerForm.zero_outside e₁ he₁ w hw]
    rfl

/-- **Strict Kähler Positivity of `ι^* ω_FS`** on EVERY complex manifold holomorphically immersed
into `ℙ^N_ℂ(ℂ)`! -/
theorem HolomorphicImmersion.inducedKahlerForm_kahlerPos {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N)))
    (e₁ : OpenPartialHomeomorph M (Fin n → ℂ)) (he₁ : e₁ ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e₁.target) {u : Fin n → ℂ} (hu : u ≠ 0) :
    0 < (ι.inducedKahlerForm.inChart e₁ he₁ w ![u, Complex.I • u]).re := by
  let e₂ := chartAt (Fin N → ℂ) (ι.toFun (e₁.symm w))
  have he₂ : e₂ ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) :=
    chart_mem_atlas _ _
  have hf2 : ι.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
  dsimp [HolomorphicImmersion.inducedKahlerForm]
  rw [pullbackForm_inChart_of_mem ι.toHolomorphicMap _ he₁ he₂ hw hf2]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hcomp :
      fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w ∘ ![u, Complex.I • u] =
        ![fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w u,
          Complex.I • fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w u] := by
    funext k
    fin_cases k
    · rfl
    · exact ι.toHolomorphicMap.fderiv_real_I_smul he₁ he₂ hw hf2 u
  have hne : fderiv ℝ (e₂ ∘ ι.toFun ∘ e₁.symm) w u ≠ 0 := by
    intro h0
    apply hu
    exact ι.fderiv_injective e₁ he₁ e₂ he₂ w hw hf2 (h0.trans (map_zero _).symm)
  rw [hcomp]
  exact fubiniStudyGlobalForm_kahlerPos N e₂ he₂ _ hne

/-- The identity holomorphic immersion `id : ℙ^N_ℂ(ℂ) ↪ ℙ^N_ℂ(ℂ)`. -/
def projSpaceIdImmersion (N : ℕ) :
    HolomorphicImmersion N N
      (ComplexPoints (projSpaceToSpecC.{u} N))
      (ComplexPoints (projSpaceToSpecC.{u} N)) where
  toFun := id
  contMDiff := contMDiff_id
  fderiv_injective e₁ he₁ e₂ he₂ w hw hf2 := by
    have htr_mem : w ∈ (e₁.symm.trans e₂).source := ⟨hw, hf2⟩
    have hopen : IsOpen (e₁.symm.trans e₂).source := (e₁.symm.trans e₂).open_source
    have hinv_open : IsOpen (e₂.symm.trans e₁).source := (e₂.symm.trans e₁).open_source
    have htr2_mem : (e₁.symm.trans e₂) w ∈ (e₂.symm.trans e₁).source := by
      refine ⟨e₂.map_source hf2, ?_⟩
      have hf2' : e₁.symm w ∈ e₂.source := hf2
      change e₂.symm (e₂ (e₁.symm w)) ∈ e₁.source
      rw [e₂.left_inv hf2']
      exact e₁.map_target hw
    have hd1 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
      ((chartTransition_contDiffOn_real he₁ he₂).contDiffAt
        (hopen.mem_nhds htr_mem)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (e₂.symm.trans e₁) ((e₁.symm.trans e₂) w) :=
      ((chartTransition_contDiffOn_real he₂ he₁).contDiffAt
        (hinv_open.mem_nhds htr2_mem)).differentiableAt (by simp)
    have hev : (e₂.symm.trans e₁) ∘ (e₁.symm.trans e₂) =ᶠ[𝓝 w] id := by
      filter_upwards [hopen.mem_nhds htr_mem] with x hx
      have hx1 : x ∈ e₁.target := hx.1
      have hx2 : e₁.symm x ∈ e₂.source := hx.2
      change e₁ (e₂.symm (e₂ (e₁.symm x))) = x
      rw [e₂.left_inv hx2, e₁.right_inv hx1]
    have hcomp :
        (fderiv ℝ (e₂.symm.trans e₁) ((e₁.symm.trans e₂) w)).comp
            (fderiv ℝ (e₁.symm.trans e₂) w) = ContinuousLinearMap.id ℝ (Fin N → ℂ) := by
      rw [← fderiv_comp w hd2 hd1, hev.fderiv_eq, fderiv_id]
    have hEq : (e₂ ∘ id ∘ e₁.symm) = (e₁.symm.trans e₂) := rfl
    rw [hEq]
    intro u v huv
    have := congrArg (fderiv ℝ (e₂.symm.trans e₁) ((e₁.symm.trans e₂) w)) huv
    simpa [ContinuousLinearMap.comp_apply] using
      (congrArg (fun L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) ↦ L u) hcomp).symm.trans
        (this.trans (congrArg (fun L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) ↦ L v) hcomp))

/-- Global closed volume form `(ι^* ω_FS)^n / n!` on ANY complex manifold holomorphically
immersed into `ℙ^N_ℂ(ℂ)`. -/
def HolomorphicImmersion.inducedVolumeForm {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    SmoothDifferentialForm n M (2 * n) :=
  ((n.factorial : ℂ)⁻¹) • globalTwoFormPower ι.inducedKahlerForm n

theorem HolomorphicImmersion.inducedVolumeForm_closed {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    globalExtDeriv n M (2 * n) ι.inducedVolumeForm = 0 := by
  dsimp [HolomorphicImmersion.inducedVolumeForm]
  rw [map_smul, globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed n, smul_zero]

end HodgeConjecture.Cohomology
