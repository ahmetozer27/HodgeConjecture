/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.ComplexGeometry
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Linear Kähler Geometry, `(1,0) ⊕ (0,1)` Splitting, and Lefschetz `𝔰𝔩₂`-Theory

This file formalizes the linear-algebraic core of Kähler geometry:
1. Complexification `V_ℂ = ℂ ⊗[ℝ] V` of a real vector space with an almost complex structure
   `J` (`J² = -id`), explicit projections `π_{1,0}`, `π_{0,1}`, the eigenspace decomposition
   `V_ℂ = V^{1,0} ⊕ V^{0,1}` (`isCompl_V10_V01`), and conjugation symmetry `V^{1,0} ↔ V^{0,1}`.
2. Linear Kähler spaces `(V, J, g)` and the fundamental Kähler 2-form `ω(u, v) = g(J u, v)`,
   proved to be alternating, skew-symmetric, and nondegenerate.
3. The graded **Lefschetz `𝔰𝔩₂`-package** `(H, Λ, L)` bridged directly to Mathlib's
   `IsSl2Triple` (`Mathlib.Algebra.Lie.Sl2`), proving Hard Lefschetz injectivity (`L^{n-k} x ≠ 0`)
   and primitive vanishing (`L^{n-k+1} x = 0`) on primitive classes `P^k = ker Λ ∩ A^k`.
4. A concrete dimension-1 model (`stdDim1Lefschetz`) verifying the entire `𝔰𝔩₂` package on
   `⋀^0 ⊕ ⋀^1 ⊕ ⋀^2` of `ℂ¹`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture.ComplexGeometry

-- === SECTION 1: Real Complexification (ℂ ⊗_ℝ V) and Decomposition V_ℂ = V^{1,0} ⊕ V^{0,1} ===

/-- Complexification `ℂ ⊗[ℝ] V` of a real vector space `V`. -/
abbrev RealComplexification (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  TensorProduct ℝ ℂ V

/-- Complex conjugation on `ℂ ⊗[ℝ] V`, acting by `z ⊗ v ↦ z̄ ⊗ v`. -/
def realComplexificationConj (V : Type*) [AddCommGroup V] [Module ℝ V] :
    RealComplexification V →ₗ[ℝ] RealComplexification V :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

@[simp]
lemma realComplexificationConj_tmul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ) (v : V) :
    realComplexificationConj V (z ⊗ₜ[ℝ] v) = (starRingEnd ℂ z) ⊗ₜ[ℝ] v :=
  rfl

lemma realComplexificationConj_involutive {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : RealComplexification V) :
    realComplexificationConj V (realComplexificationConj V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma realComplexificationConj_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℂ) (x : RealComplexification V) :
    realComplexificationConj V (c • x) = (starRingEnd ℂ c) • realComplexificationConj V x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    simp [TensorProduct.smul_tmul', map_mul]
  | add a b ha hb =>
    rw [smul_add, map_add, ha, hb, ← smul_add, ← map_add]

namespace AlmostComplexStructure

/-- `ℂ`-linear extension `J_ℂ : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ ⊗[ℝ] V` of an almost complex structure `J`. -/
def complexify {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) :
    RealComplexification V →ₗ[ℂ] RealComplexification V :=
  acs.J.baseChange ℂ

@[simp]
lemma complexify_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (z : ℂ) (v : V) :
    acs.complexify (z ⊗ₜ[ℝ] v) = z ⊗ₜ[ℝ] (acs.J v) :=
  rfl

lemma complexify_apply_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (x : RealComplexification V) :
    acs.complexify (acs.complexify x) = -x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    simp [acs.apply_apply, TensorProduct.tmul_neg]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, neg_add]

lemma complexify_comm_conj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (x : RealComplexification V) :
    acs.complexify (realComplexificationConj V x) =
      realComplexificationConj V (acs.complexify x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The holomorphic `(1, 0)`-eigenspace `V^{1,0} = { x ∈ V_ℂ | J_ℂ x = i • x }`. -/
def V10 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) : Submodule ℂ (RealComplexification V) :=
  LinearMap.ker (acs.complexify - Complex.I • LinearMap.id)

/-- The anti-holomorphic `(0, 1)`-eigenspace `V^{0,1} = { x ∈ V_ℂ | J_ℂ x = -i • x }`. -/
def V01 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) : Submodule ℂ (RealComplexification V) :=
  LinearMap.ker (acs.complexify + Complex.I • LinearMap.id)

lemma mem_V10_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) {x : RealComplexification V} :
    x ∈ acs.V10 ↔ acs.complexify x = Complex.I • x := by
  simp [V10, sub_eq_zero]

lemma mem_V01_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) {x : RealComplexification V} :
    x ∈ acs.V01 ↔ acs.complexify x = -(Complex.I • x) := by
  simp [V01, add_eq_zero_iff_eq_neg]

/-- Canonical projection `π_{1,0} = ½(id - i J_ℂ)` onto `V^{1,0}`. -/
def proj10 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) :
    RealComplexification V →ₗ[ℂ] RealComplexification V :=
  ((2 : ℂ)⁻¹) • (LinearMap.id - Complex.I • acs.complexify)

/-- Canonical projection `π_{0,1} = ½(id + i J_ℂ)` onto `V^{0,1}`. -/
def proj01 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) :
    RealComplexification V →ₗ[ℂ] RealComplexification V :=
  ((2 : ℂ)⁻¹) • (LinearMap.id + Complex.I • acs.complexify)

lemma proj10_add_proj01 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (x : RealComplexification V) :
    acs.proj10 x + acs.proj01 x = x := by
  simp only [proj10, proj01, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.id_coe, id_eq]
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ x, smul_smul]
  norm_num

lemma proj10_mem_V10 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (x : RealComplexification V) :
    acs.proj10 x ∈ acs.V10 := by
  rw [mem_V10_iff]
  simp only [proj10, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
    map_smul, map_sub, acs.complexify_apply_apply]
  rw [smul_comm Complex.I ((2 : ℂ)⁻¹)]
  congr 1
  rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, sub_neg_eq_add,
    sub_neg_eq_add, add_comm]

lemma proj01_mem_V01 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (x : RealComplexification V) :
    acs.proj01 x ∈ acs.V01 := by
  rw [mem_V01_iff]
  simp only [proj01, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq,
    map_smul, map_add, acs.complexify_apply_apply]
  rw [smul_comm Complex.I ((2 : ℂ)⁻¹), ← smul_neg]
  congr 1
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, neg_add, neg_neg,
    add_comm]

/-- **Fundamental `(1,0) ⊕ (0,1)` Decomposition**: For any almost complex structure `J`,
`V_ℂ = V^{1,0} ⊕ V^{0,1}`. -/
theorem isCompl_V10_V01 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) :
    IsCompl acs.V10 acs.V01 := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx10 hx01
    rw [mem_V10_iff] at hx10
    rw [mem_V01_iff] at hx01
    have hEq : Complex.I • x = -(Complex.I • x) := hx10.symm.trans hx01
    have h2 : (2 * Complex.I) • x = 0 := by
      rw [mul_smul, two_smul]
      exact eq_neg_iff_add_eq_zero.mp hEq
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (smul_eq_zero.mp h2).resolve_left hne
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← acs.proj10_add_proj01 x]
    exact Submodule.add_mem_sup (acs.proj10_mem_V10 x) (acs.proj01_mem_V01 x)

/-- Conjugation symmetry: complex conjugation maps `V^{1,0}` bijectively onto `V^{0,1}`. -/
theorem conj_mem_V01_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (acs : AlmostComplexStructure V) (x : RealComplexification V) :
    realComplexificationConj V x ∈ acs.V01 ↔ x ∈ acs.V10 := by
  rw [mem_V01_iff, mem_V10_iff, acs.complexify_comm_conj]
  constructor
  · intro h
    have h' := congrArg (realComplexificationConj V) h
    rw [realComplexificationConj_involutive, map_neg, realComplexificationConj_smul,
      realComplexificationConj_involutive, Complex.conj_I, neg_smul, neg_neg] at h'
    exact h'
  · intro h
    rw [h, realComplexificationConj_smul, Complex.conj_I, neg_smul]

end AlmostComplexStructure

-- === SECTION 2: Linear Kähler Space and Kähler 2-Form ω(u, v) = g(J u, v) ===

/-- A **linear Kähler space** is a real vector space `V` equipped with an almost complex structure
`J` and a `J`-invariant positive-definite symmetric bilinear form `g`. -/
structure LinearKahlerSpace (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The almost complex structure `J` (`J² = -id`). -/
  acs : AlmostComplexStructure V
  /-- The Euclidean metric `g : V × V → ℝ`. -/
  metric : LinearMap.BilinForm ℝ V
  /-- Symmetry of the metric `g(u, v) = g(v, u)`. -/
  metric_symm : metric.IsSymm
  /-- Positive definiteness: `g(v, v) > 0` for all `v ≠ 0`. -/
  metric_pos : ∀ v : V, v ≠ 0 → 0 < metric v v
  /-- `J`-invariance (Hermitian compatibility): `g(J u, J v) = g(u, v)`. -/
  metric_J_inv : ∀ u v : V, metric (acs.J u) (acs.J v) = metric u v

namespace LinearKahlerSpace

/-- The fundamental **Kähler 2-form** `ω(u, v) = g(J u, v)`. -/
def kahlerForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : LinearKahlerSpace V) : LinearMap.BilinForm ℝ V :=
  K.metric.comp K.acs.J LinearMap.id

@[simp]
lemma kahlerForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : LinearKahlerSpace V) (u v : V) :
    K.kahlerForm u v = K.metric (K.acs.J u) v :=
  rfl

/-- The Kähler 2-form is skew-symmetric: `ω(u, v) = -ω(v, u)`. -/
theorem kahlerForm_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : LinearKahlerSpace V) (u v : V) :
    K.kahlerForm u v = -K.kahlerForm v u := by
  have h1 : K.metric (K.acs.J u) v = K.metric (K.acs.J (K.acs.J u)) (K.acs.J v) :=
    (K.metric_J_inv (K.acs.J u) v).symm
  rw [kahlerForm_apply, kahlerForm_apply, h1, K.acs.apply_apply, map_neg, LinearMap.neg_apply,
    K.metric_symm.eq]

/-- The Kähler 2-form is alternating: `ω(u, u) = 0`. -/
theorem kahlerForm_isAlt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : LinearKahlerSpace V) : K.kahlerForm.IsAlt := by
  intro u
  have h := K.kahlerForm_skew u u
  linarith

/-- The Kähler 2-form is nondegenerate (`ω(u, ·) = 0 → u = 0` and `ω(·, v) = 0 → v = 0`). -/
theorem kahlerForm_nondegenerate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : LinearKahlerSpace V) : K.kahlerForm.Nondegenerate := by
  constructor
  · intro u hu
    by_contra hu0
    have hzero : K.kahlerForm u (K.acs.J u) = 0 := hu (K.acs.J u)
    rw [kahlerForm_apply, K.metric_J_inv] at hzero
    linarith [K.metric_pos u hu0]
  · intro v hv
    by_contra hv0
    have hzero : K.kahlerForm (K.acs.J v) v = 0 := hv (K.acs.J v)
    rw [kahlerForm_apply, K.acs.apply_apply, map_neg, LinearMap.neg_apply] at hzero
    linarith [K.metric_pos v hv0]

end LinearKahlerSpace

-- === SECTION 3: Lefschetz Operators (H, Λ, L), Mathlib `IsSl2Triple`, and Hard Lefschetz ===

/-- A graded **Lefschetz `𝔰𝔩₂`-package** of complex dimension `n` on a finite-dimensional
complex vector space `A = ⨁_{k : ℕ} A^k`, carrying:
- counting operator `H` acting on `A^k` by `(n - k) • id`,
- Lefschetz operator `L` of degree `+2` (`L : A^k → A^{k + 2}`),
- dual Lefschetz operator `Λ` of degree `-2` (`Λ : A^{k + 2} → A^k`, vanishing on `A^0, A^1`),
- Kähler commutator identity `⁅Λ, L⁆ = H` in `Module.End ℂ A`. -/
structure LefschetzSl2Package (n : ℕ) (A : Type*)
    [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A] where
  /-- Graded components `A^k` (for `0 ≤ k ≤ 2n`). -/
  piece : ℕ → Submodule ℂ A
  /-- Direct sum decomposition `A = ⨁_k A^k`. -/
  isInternal : DirectSum.IsInternal piece
  /-- Counting operator `H` acting as `(n - k) • id` on `A^k`. -/
  H : Module.End ℂ A
  /-- Lefschetz raising operator `L` (`ω ∧ ·`). -/
  L : Module.End ℂ A
  /-- Dual Lefschetz lowering operator `Λ` (`L^*`). -/
  Λ : Module.End ℂ A
  /-- Action of `H` on degree-`k` forms. -/
  H_apply_piece : ∀ (k : ℕ) (x : A), x ∈ piece k → H x = ((n : ℂ) - (k : ℂ)) • x
  /-- `L` raises degree by 2. -/
  L_maps_piece : ∀ (k : ℕ) (x : A), x ∈ piece k → L x ∈ piece (k + 2)
  /-- `Λ` lowers degree by 2 on `A^{k + 2}`. -/
  Λ_maps_piece : ∀ (k : ℕ) (x : A), x ∈ piece (k + 2) → Λ x ∈ piece k
  /-- `Λ` vanishes on degree `0`. -/
  Λ_piece_zero : ∀ x : A, x ∈ piece 0 → Λ x = 0
  /-- `Λ` vanishes on degree `1`. -/
  Λ_piece_one : ∀ x : A, x ∈ piece 1 → Λ x = 0
  /-- Kähler commutator relation `⁅Λ, L⁆ = H`. -/
  comm_Λ_L : ⁅Λ, L⁆ = H
  /-- Non-degeneracy `H ≠ 0` (holds whenever `n ≥ 1` and `A^0 ≠ 0`). -/
  H_ne_zero : H ≠ 0

namespace LefschetzSl2Package

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]

/-- Canonical `DirectSum.Decomposition` instance for the graded algebra `A = ⨁_k A^k`. -/
instance instDecomposition (P : LefschetzSl2Package n A) : DirectSum.Decomposition P.piece :=
  P.isInternal.chooseDecomposition

lemma lie_H_Λ (P : LefschetzSl2Package n A) : ⁅P.H, P.Λ⁆ = 2 • P.Λ := by
  classical
  ext x
  let d := DirectSum.decompose P.piece x
  have hsum : x = ∑ k ∈ d.support, (d k : A) := (DirectSum.sum_support_decompose P.piece x).symm
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change P.H (P.Λ (d k)) - P.Λ (P.H (d k)) = (2 • P.Λ) (d k)
  match k with
  | 0 =>
    have h0 := P.Λ_piece_zero (d 0) (d 0).property
    rw [h0, map_zero, P.H_apply_piece 0 (d 0) (d 0).property, map_smul, h0, smul_zero, sub_self]
    simp [h0]
  | 1 =>
    have h1 := P.Λ_piece_one (d 1) (d 1).property
    rw [h1, map_zero, P.H_apply_piece 1 (d 1) (d 1).property, map_smul, h1, smul_zero, sub_self]
    simp [h1]
  | k + 2 =>
    rw [P.H_apply_piece k _ (P.Λ_maps_piece k (d (k + 2)) (d (k + 2)).property),
      P.H_apply_piece (k + 2) (d (k + 2)) (d (k + 2)).property, map_smul, ← sub_smul]
    have hcoeff : ((n : ℂ) - (k : ℂ)) - ((n : ℂ) - ((k + 2 : ℕ) : ℂ)) = 2 := by
      push_cast
      ring
    rw [hcoeff, two_smul]
    simp [two_smul]

lemma lie_H_L (P : LefschetzSl2Package n A) : ⁅P.H, P.L⁆ = -(2 • P.L) := by
  classical
  ext x
  let d := DirectSum.decompose P.piece x
  have hsum : x = ∑ k ∈ d.support, (d k : A) := (DirectSum.sum_support_decompose P.piece x).symm
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change P.H (P.L (d k)) - P.L (P.H (d k)) = (-(2 • P.L)) (d k)
  rw [P.H_apply_piece (k + 2) _ (P.L_maps_piece k (d k) (d k).property),
    P.H_apply_piece k (d k) (d k).property, map_smul, ← sub_smul]
  have hcoeff : ((n : ℂ) - ((k + 2 : ℕ) : ℂ)) - ((n : ℂ) - (k : ℂ)) = -2 := by
    push_cast
    ring
  rw [hcoeff, neg_smul, two_smul]
  simp [two_smul]

/-- **Lefschetz `𝔰𝔩₂`-Triple Theorem**: `(H, Λ, L)` forms a genuine Mathlib `IsSl2Triple`
inside the Lie algebra `Module.End ℂ A`. -/
theorem isSl2Triple (P : LefschetzSl2Package n A) : IsSl2Triple P.H P.Λ P.L where
  h_ne_zero := P.H_ne_zero
  lie_e_f := P.comm_Λ_L
  lie_h_e_nsmul := P.lie_H_Λ
  lie_h_f_nsmul := P.lie_H_L

/-- The subspace `P^k = ker Λ ∩ A^k` of **primitive degree-`k` classes**. -/
def primitiveSubspace (P : LefschetzSl2Package n A) (k : ℕ) : Submodule ℂ A :=
  LinearMap.ker P.Λ ⊓ P.piece k

/-- Every nonzero primitive class `x ∈ P^k` (`k ≤ n`) is a Mathlib `IsSl2Triple` primitive
vector of weight `n - k`. -/
lemma hasPrimitiveVectorWith_of_mem_primitive (P : LefschetzSl2Package n A)
    {k : ℕ} (hk : k ≤ n) {x : A} (hx : x ∈ P.primitiveSubspace k) (hx0 : x ≠ 0) :
    P.isSl2Triple.HasPrimitiveVectorWith x (((n - k : ℕ) : ℂ)) where
  ne_zero := hx0
  lie_h := by
    change P.H x = ((n - k : ℕ) : ℂ) • x
    rw [P.H_apply_piece k x hx.2, Nat.cast_sub hk]
  lie_e := by
    change P.Λ x = 0
    exact LinearMap.mem_ker.mp hx.1

/-- **Hard Lefschetz Injectivity on Primitive Classes**: For `k ≤ n` and any nonzero primitive
class `x ∈ P^k`, `(L ^ i) x ≠ 0` for all `i ≤ n - k` (in particular, `L^{n-k} x ≠ 0`). -/
theorem hardLefschetz_primitive_ne_zero (P : LefschetzSl2Package n A)
    {k : ℕ} (hk : k ≤ n) {x : A} (hx : x ∈ P.primitiveSubspace k) (hx0 : x ≠ 0)
    {i : ℕ} (hi : i ≤ n - k) :
    (P.L ^ i) x ≠ 0 := by
  have hprim := P.hasPrimitiveVectorWith_of_mem_primitive hk hx hx0
  simpa using hprim.pow_toEnd_f_ne_zero_of_eq_nat (R := ℂ) (L := Module.End ℂ A) (M := A) rfl hi

/-- **Primitive Vanishing Theorem**: For `k ≤ n` and any primitive class `x ∈ P^k`,
`L^{n - k + 1} x = 0`. -/
theorem hardLefschetz_primitive_vanish (P : LefschetzSl2Package n A)
    {k : ℕ} (hk : k ≤ n) {x : A} (hx : x ∈ P.primitiveSubspace k) :
    (P.L ^ (n - k + 1)) x = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hprim := P.hasPrimitiveVectorWith_of_mem_primitive hk hx hx0
    simpa using hprim.pow_toEnd_f_eq_zero_of_eq_nat (R := ℂ) (L := Module.End ℂ A) (M := A) rfl

end LefschetzSl2Package

-- === SECTION 4: Concrete Lefschetz 𝔰𝔩₂ Model for Dimension n = 1 (⋀⁰ ⊕ ⋀¹ ⊕ ⋀²) ===

/-- Concrete model of the exterior algebra `⋀^0(ℂ) ⊕ ⋀^1(ℂ) ⊕ ⋀^2(ℂ) ≅ ℂ × (ℂ × ℂ) × ℂ`
in complex dimension `n = 1`. -/
abbrev Dim1Exterior : Type := ℂ × (ℂ × ℂ) × ℂ

/-- Degree-`k` component of `Dim1Exterior`: `k = 0` (`⋀^0`), `k = 1` (`⋀^1`), `k = 2` (`⋀^2`). -/
def dim1Piece : ℕ → Submodule ℂ Dim1Exterior
  | 0 => { carrier := {p | p.2.1 = 0 ∧ p.2.2 = 0}
           add_mem' := by rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩; simp [ha1, ha2, hb1, hb2]
           zero_mem' := by simp
           smul_mem' := by rintro c a ⟨ha1, ha2⟩; simp [ha1, ha2] }
  | 1 => { carrier := {p | p.1 = 0 ∧ p.2.2 = 0}
           add_mem' := by rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩; simp [ha1, ha2, hb1, hb2]
           zero_mem' := by simp
           smul_mem' := by rintro c a ⟨ha1, ha2⟩; simp [ha1, ha2] }
  | 2 => { carrier := {p | p.1 = 0 ∧ p.2.1 = 0}
           add_mem' := by rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩; simp [ha1, ha2, hb1, hb2]
           zero_mem' := by simp
           smul_mem' := by rintro c a ⟨ha1, ha2⟩; simp [ha1, ha2] }
  | _ + 3 => ⊥

/-- Explicit Lefschetz `𝔰𝔩₂`-package in complex dimension `n = 1`:
`H(a, v, b) = (a, 0, -b)`, `L(a, v, b) = (0, 0, a)`, `Λ(a, v, b) = (b, 0, 0)`. -/
def stdDim1Lefschetz : LefschetzSl2Package 1 Dim1Exterior where
  piece := dim1Piece
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro i
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      match i with
      | 0 =>
        let S0 : Submodule ℂ Dim1Exterior :=
          { carrier := {p | p.1 = 0}
            add_mem' := by
              rintro a b (ha : a.1 = 0) (hb : b.1 = 0)
              change a.1 + b.1 = 0
              simp [ha, hb]
            zero_mem' := rfl
            smul_mem' := by
              rintro c a (ha : a.1 = 0)
              change c * a.1 = 0
              simp [ha] }
        have hle : (⨆ (j : ℕ) (_ : j ≠ 0), dim1Piece j) ≤ S0 := by
          refine iSup₂_le fun j hj ↦ ?_
          match j with
          | 0 => exact absurd rfl hj
          | 1 => intro p hp; exact hp.1
          | 2 => intro p hp; exact hp.1
          | j' + 3 => simp [dim1Piece]
        have hx0 : x.1 = 0 := hle hx2
        rcases hx1 with ⟨h21, h22⟩
        rcases x with ⟨a, v, b⟩
        simp only at hx0 h21 h22
        simp [hx0, h21, h22]
      | 1 =>
        let S1 : Submodule ℂ Dim1Exterior :=
          { carrier := {p | p.2.1 = 0}
            add_mem' := by
              rintro a b (ha : a.2.1 = 0) (hb : b.2.1 = 0)
              change a.2.1 + b.2.1 = 0
              simp [ha, hb]
            zero_mem' := rfl
            smul_mem' := by
              rintro c a (ha : a.2.1 = 0)
              change c • a.2.1 = 0
              simp [ha] }
        have hle : (⨆ (j : ℕ) (_ : j ≠ 1), dim1Piece j) ≤ S1 := by
          refine iSup₂_le fun j hj ↦ ?_
          match j with
          | 0 => intro p hp; exact hp.1
          | 1 => exact absurd rfl hj
          | 2 => intro p hp; exact hp.2
          | j' + 3 => simp [dim1Piece]
        have hx0 : x.2.1 = 0 := hle hx2
        rcases hx1 with ⟨h1, h22⟩
        rcases x with ⟨a, v, b⟩
        simp only at hx0 h1 h22
        simp [h1, hx0, h22]
      | 2 =>
        let S2 : Submodule ℂ Dim1Exterior :=
          { carrier := {p | p.2.2 = 0}
            add_mem' := by
              rintro a b (ha : a.2.2 = 0) (hb : b.2.2 = 0)
              change a.2.2 + b.2.2 = 0
              simp [ha, hb]
            zero_mem' := rfl
            smul_mem' := by
              rintro c a (ha : a.2.2 = 0)
              change c * a.2.2 = 0
              simp [ha] }
        have hle : (⨆ (j : ℕ) (_ : j ≠ 2), dim1Piece j) ≤ S2 := by
          refine iSup₂_le fun j hj ↦ ?_
          match j with
          | 0 => intro p hp; exact hp.2
          | 1 => intro p hp; exact hp.2
          | 2 => exact absurd rfl hj
          | j' + 3 => simp [dim1Piece]
        have hx0 : x.2.2 = 0 := hle hx2
        rcases hx1 with ⟨h1, h21⟩
        rcases x with ⟨a, v, b⟩
        simp only at hx0 h1 h21
        simp [h1, h21, hx0]
      | i' + 3 =>
        simpa [dim1Piece] using hx1
    · refine le_antisymm le_top ?_
      intro x _
      rcases x with ⟨a, v, b⟩
      have hsplit : (a, v, b) = (a, (0, 0), 0) + ((0, v, 0) + (0, (0, 0), b)) := by
        ext <;> simp
      rw [hsplit]
      refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 ⟨rfl, rfl⟩) ?_
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 1 ⟨rfl, rfl⟩)
        (Submodule.mem_iSup_of_mem 2 ⟨rfl, rfl⟩)
  H :=
    { toFun := fun p ↦ (p.1, 0, -p.2.2)
      map_add' := fun a b ↦ by
        ext
        · rfl
        · simp
        · simp
        · exact neg_add a.2.2 b.2.2
      map_smul' := fun c a ↦ by ext <;> simp }
  L :=
    { toFun := fun p ↦ (0, 0, p.1)
      map_add' := fun a b ↦ by ext <;> simp
      map_smul' := fun c a ↦ by ext <;> simp }
  Λ :=
    { toFun := fun p ↦ (p.2.2, 0, 0)
      map_add' := fun a b ↦ by ext <;> simp
      map_smul' := fun c a ↦ by ext <;> simp }
  H_apply_piece := by
    intro k x hx
    match k with
    | 0 =>
      rcases hx with ⟨h21, h22⟩
      rcases x with ⟨a, v, b⟩
      simp only at h21 h22
      subst h21; subst h22
      ext <;> simp
    | 1 =>
      rcases hx with ⟨h1, h22⟩
      rcases x with ⟨a, v, b⟩
      simp only at h1 h22
      subst h1; subst h22
      ext <;> simp
    | 2 =>
      rcases hx with ⟨h1, h21⟩
      rcases x with ⟨a, v, b⟩
      simp only at h1 h21
      subst h1; subst h21
      ext
      · simp
      · simp
      · simp
      · simp; ring
    | k' + 3 =>
      simp only [dim1Piece, Submodule.mem_bot] at hx
      subst hx
      simp
  L_maps_piece := by
    intro k x hx
    match k with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 =>
      rcases hx with ⟨h1, _⟩
      simp [dim1Piece, h1]
    | 2 =>
      rcases hx with ⟨h1, _⟩
      simp [dim1Piece, h1]
    | k' + 3 =>
      simp only [dim1Piece, Submodule.mem_bot] at hx
      subst hx
      exact Submodule.zero_mem _
  Λ_maps_piece := by
    intro k x hx
    match k with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 =>
      simp only [dim1Piece, Submodule.mem_bot] at hx
      subst hx
      exact Submodule.zero_mem _
    | 2 =>
      simp only [dim1Piece, Submodule.mem_bot] at hx
      subst hx
      exact Submodule.zero_mem _
    | k' + 3 =>
      simp only [dim1Piece, Submodule.mem_bot] at hx
      subst hx
      exact Submodule.zero_mem _
  Λ_piece_zero := by
    intro x hx
    rcases hx with ⟨_, h22⟩
    ext <;> simp [h22]
  Λ_piece_one := by
    intro x hx
    rcases hx with ⟨_, h22⟩
    ext <;> simp [h22]
  comm_Λ_L := by
    ext <;> simp [Ring.lie_def]
  H_ne_zero := by
    intro h
    have h1 := LinearMap.congr_fun h (1, (0, 0), 0)
    have hfst := congrArg Prod.fst h1
    simp at hfst

end HodgeConjecture.ComplexGeometry
