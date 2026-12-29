/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.HodgeStructure
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polarized Rational Hodge Structures and Semisimplicity

This file formalizes:
- Complexification of `ℚ`-subspaces `W ↦ W_ℂ ⊆ ℂ ⊗[ℚ] V` and its exact characterization via
  `ℚ`-linear retractions `ℂ →ₗ[ℚ] ℚ`.
- Hodge substructures `HodgeSubstructure V`.
- The Weil operator `C : V_ℂ →ₗ[ℂ] V_ℂ` acting on `H^{p, k - p}` by `i^{2p - k}`.
- Polarizations `Polarization V` satisfying the first and second **Hodge–Riemann bilinear
  relations** (orthogonality and positive definiteness of `h_Q(u, v) = Q_ℂ(C u, v̄)`).
- **Semisimplicity Theorem** (`PolarizedHodgeStructure.orthogonalHodgeSubstructure` and
  `PolarizedHodgeStructure.isCompl_orthogonal`): for every Hodge substructure `W` of a
  polarized pure `ℚ`-Hodge structure `V`, the `Q`-orthogonal complement `W^⊥` is again a
  Hodge substructure and satisfies `IsCompl W W^⊥` (`V = W ⊕ W^⊥`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture

-- === SECTION 1: Complexification of Subspaces and Retraction Characterization ===

/-- Canonical `DirectSum.Decomposition` instance associated to a pure Hodge structure. -/
instance PureHodgeStructure.instDecomposition {k : ℤ} (V : PureHodgeStructure k) :
    DirectSum.Decomposition V.hodgePiece :=
  V.isInternal.chooseDecomposition

/-- For any `ℚ`-linear functional `π : ℂ →ₗ[ℚ] ℚ`, the induced `ℚ`-linear retraction
`ℂ ⊗[ℚ] V →ₗ[ℚ] V` mapping `z ⊗ v ↦ (π z) • v`. -/
def complexificationRetract {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π : ℂ →ₗ[ℚ] ℚ) : Complexification V →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (TensorProduct.map π LinearMap.id)

@[simp]
lemma complexificationRetract_tmul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π : ℂ →ₗ[ℚ] ℚ) (z : ℂ) (v : V) :
    complexificationRetract π (z ⊗ₜ[ℚ] v) = (π z) • v :=
  rfl

/-- Canonical inclusion `v ↦ 1 ⊗ v` from `V` into `ℂ ⊗[ℚ] V` is injective. -/
theorem complexificationMap_injective (V : Type*) [AddCommGroup V] [Module ℚ V] :
    Function.Injective (complexificationMap V) := by
  have hinj : Function.Injective (Algebra.linearMap ℚ ℂ) :=
    RingHom.injective (algebraMap ℚ ℂ)
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hπ1 : π 1 = 1 := by
    have h := LinearMap.congr_fun hπ 1
    simpa using h
  intro v₁ v₂ h
  have hr := congrArg (complexificationRetract π) h
  simpa [complexificationMap, hπ1] using hr

/-- The complexification `W_ℂ ⊆ ℂ ⊗[ℚ] V` of a `ℚ`-subspace `W ≤ V`. -/
def complexifySubmodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) : Submodule ℂ (Complexification V) :=
  Submodule.span ℂ (complexificationMap V '' (W : Set V))

lemma complexificationMap_mem_complexifySubmodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} {w : V} (hw : w ∈ W) :
    complexificationMap V w ∈ complexifySubmodule W :=
  Submodule.subset_span ⟨w, hw, rfl⟩

lemma tmul_mem_complexifySubmodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} (z : ℂ) {w : V} (hw : w ∈ W) :
    z ⊗ₜ[ℚ] w ∈ complexifySubmodule W := by
  have h : z ⊗ₜ[ℚ] w = z • complexificationMap V w := by
    simp [complexificationMap, TensorProduct.smul_tmul']
  rw [h]
  exact (complexifySubmodule W).smul_mem z (complexificationMap_mem_complexifySubmodule hw)

lemma complexificationRetract_mem_of_mem_complexifySubmodule
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} (π : ℂ →ₗ[ℚ] ℚ) {x : Complexification V}
    (hx : x ∈ complexifySubmodule W) :
    complexificationRetract π x ∈ W := by
  revert π
  induction hx using Submodule.span_induction with
  | mem y hy =>
    intro π
    rcases hy with ⟨w, hw, rfl⟩
    simpa [complexificationMap] using W.smul_mem (π 1) hw
  | zero =>
    intro π
    simp
  | add a b _ _ ha hb =>
    intro π
    rw [map_add]
    exact W.add_mem (ha π) (hb π)
  | smul c a _ ha =>
    intro π
    let πc : ℂ →ₗ[ℚ] ℚ := π.comp ((LinearMap.mul ℚ ℂ c).restrictScalars ℚ)
    have hshift : ∀ y : Complexification V,
        complexificationRetract π (c • y) = complexificationRetract πc y := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul z v =>
        simp [πc, TensorProduct.smul_tmul']
      | add u₁ u₂ hu₁ hu₂ =>
        rw [smul_add, map_add, map_add, hu₁, hu₂]
    rw [hshift]
    exact ha πc

/-- Exact retraction criterion: `x ∈ W_ℂ` if and only if every `ℚ`-linear retraction
`π : ℂ →ₗ[ℚ] ℚ` sends `x` into `W`. -/
theorem mem_complexifySubmodule_iff_forall_retract
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} (x : Complexification V) :
    x ∈ complexifySubmodule W ↔ ∀ π : ℂ →ₗ[ℚ] ℚ, complexificationRetract π x ∈ W := by
  constructor
  · intro hx π
    exact complexificationRetract_mem_of_mem_complexifySubmodule π hx
  · intro h
    classical
    let b := Module.Basis.ofVectorSpace ℚ ℂ
    let coord : Module.Basis.ofVectorSpaceIndex ℚ ℂ → (ℂ →ₗ[ℚ] ℚ) :=
      fun i ↦ (Finsupp.lapply i).comp b.repr.toLinearMap
    have hdecomp : ∀ y : Complexification V,
        ∃ s : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ),
          (∀ i ∉ s, complexificationRetract (coord i) y = 0) ∧
          y = ∑ i ∈ s, b i ⊗ₜ[ℚ] complexificationRetract (coord i) y := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul z v =>
        refine ⟨(b.repr z).support, ?_, ?_⟩
        · intro i hi
          have hz : b.repr z i = 0 := Finsupp.notMem_support_iff.mp hi
          simp [coord, hz]
        · have hzsum : z = ∑ i ∈ (b.repr z).support, (b.repr z i) • b i := by
            have hl := b.linearCombination_repr z
            rw [Finsupp.linearCombination_apply] at hl
            exact hl.symm
          conv_lhs => rw [hzsum]
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.smul_tmul]
          rfl
      | add y₁ y₂ hy₁ hy₂ =>
        rcases hy₁ with ⟨s₁, hzero₁, hsum₁⟩
        rcases hy₂ with ⟨s₂, hzero₂, hsum₂⟩
        refine ⟨s₁ ∪ s₂, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_union, not_or] at hi
          rw [map_add, hzero₁ i hi.1, hzero₂ i hi.2, add_zero]
        · have hs₁ :
              ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[ℚ] complexificationRetract (coord i) y₁ =
                ∑ i ∈ s₁, b i ⊗ₜ[ℚ] complexificationRetract (coord i) y₁ :=
            (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
              simp [hzero₁ i hi]).symm
          have hs₂ :
              ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[ℚ] complexificationRetract (coord i) y₂ =
                ∑ i ∈ s₂, b i ⊗ₜ[ℚ] complexificationRetract (coord i) y₂ :=
            (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
              simp [hzero₂ i hi]).symm
          simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
          rw [hs₁, hs₂, ← hsum₁, ← hsum₂]
    rcases hdecomp x with ⟨s, -, hxsum⟩
    rw [hxsum]
    exact Submodule.sum_mem _ fun i _ ↦ tmul_mem_complexifySubmodule (b i) (h (coord i))

lemma complexificationConj_mem_complexifySubmodule
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} {x : Complexification V}
    (hx : x ∈ complexifySubmodule W) :
    complexificationConj V x ∈ complexifySubmodule W := by
  rw [mem_complexifySubmodule_iff_forall_retract] at hx ⊢
  intro π
  let π' : ℂ →ₗ[ℚ] ℚ := π.comp complexConjQLinear
  have hcomp : ∀ y : Complexification V,
      complexificationRetract π (complexificationConj V y) = complexificationRetract π' y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul z v => simp [π']
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  rw [hcomp]
  exact hx π'

-- === SECTION 2: Hodge Substructures (HodgeSubstructure) ===

/-- A **Hodge substructure** of a pure `ℚ`-Hodge structure `V` of weight `k` is a `ℚ`-subspace
`W ≤ V_ℚ` whose complexification `W_ℂ` is closed under projection onto every `H^{p, k - p}`. -/
structure HodgeSubstructure {k : ℤ} (V : PureHodgeStructure k) where
  /-- The underlying `ℚ`-subspace `W ≤ V_ℚ`. -/
  toSubmodule : Submodule ℚ V.carrier
  /-- Closure under Hodge decomposition: every element of `W_ℂ` decomposes inside `W_ℂ`. -/
  hodge_decomp :
    ∀ x ∈ complexifySubmodule toSubmodule,
      ∀ p : ℤ,
        ((DirectSum.decompose V.hodgePiece x) p : Complexification V.carrier) ∈
          complexifySubmodule toSubmodule

-- === SECTION 3: Weil Operator C (Multiplication by i^{2p - k} on H^{p, k - p}) ===

/-- The **Weil operator** `C : V_ℂ →ₗ[ℂ] V_ℂ` of a pure Hodge structure of weight `k`,
acting on each Hodge component `H^{p, k - p}` by scalar multiplication by `i^{2p - k}`. -/
def PureHodgeStructure.weilOperator {k : ℤ} (V : PureHodgeStructure k) :
    Complexification V.carrier →ₗ[ℂ] Complexification V.carrier :=
  (DirectSum.toModule ℂ ℤ (Complexification V.carrier) fun p ↦
    (Complex.I ^ (2 * p - k)) • (V.hodgePiece p).subtype).comp
    (DirectSum.decomposeLinearEquiv V.hodgePiece).toLinearMap

/-- On a pure `(p, k - p)` element `x ∈ H^{p, k - p}`, the Weil operator multiplies by
`i^{2p - k}`. -/
lemma PureHodgeStructure.weilOperator_apply_of_mem {k : ℤ} (V : PureHodgeStructure k)
    {p : ℤ} {x : Complexification V.carrier} (hx : x ∈ V.hodgePiece p) :
    V.weilOperator x = (Complex.I ^ (2 * p - k)) • x := by
  have hdec : DirectSum.decompose V.hodgePiece x =
      DirectSum.of (fun r ↦ V.hodgePiece r) p ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem V.hodgePiece hx
  change DirectSum.toModule ℂ ℤ (Complexification V.carrier)
    (fun r ↦ (Complex.I ^ (2 * r - k)) • (V.hodgePiece r).subtype)
    (DirectSum.decompose V.hodgePiece x) = (Complex.I ^ (2 * p - k)) • x
  rw [hdec]
  change (DirectSum.toModule ℂ ℤ (Complexification V.carrier)
    (fun r ↦ (Complex.I ^ (2 * r - k)) • (V.hodgePiece r).subtype))
    (DirectSum.lof ℂ ℤ (fun r ↦ V.hodgePiece r) p ⟨x, hx⟩) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Every Hodge substructure `W` is invariant under the Weil operator `C` on `W_ℂ`. -/
lemma HodgeSubstructure.weilOperator_mem {k : ℤ} {V : PureHodgeStructure k}
    (W : HodgeSubstructure V) {x : Complexification V.carrier}
    (hx : x ∈ complexifySubmodule W.toSubmodule) :
    V.weilOperator x ∈ complexifySubmodule W.toSubmodule := by
  classical
  let d := DirectSum.decompose V.hodgePiece x
  have hsum : x = ∑ p ∈ d.support, (d p : Complexification V.carrier) :=
    (DirectSum.sum_support_decompose V.hodgePiece x).symm
  have hC :
      V.weilOperator x = ∑ p ∈ d.support, V.weilOperator (d p : Complexification V.carrier) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
  rw [hC]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [V.weilOperator_apply_of_mem (d p).property]
  exact (complexifySubmodule W.toSubmodule).smul_mem _ (W.hodge_decomp x hx p)

-- === SECTION 4: Complexified Bilinear Form Q_ℂ and Polarization ===

/-- Extension of a `ℚ`-bilinear form `Q : BilinForm ℚ V` to a `ℂ`-bilinear form
`Q_ℂ : BilinForm ℂ (ℂ ⊗[ℚ] V)` satisfying `Q_ℂ (z₁ ⊗ v₁) (z₂ ⊗ v₂) = (z₁ * z₂) * (Q v₁ v₂)`. -/
def complexifyBilinForm {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) : LinearMap.BilinForm ℂ (Complexification V) :=
  LinearMap.BilinForm.tensorDistrib ℚ ℂ ((LinearMap.mul ℂ ℂ) ⊗ₜ[ℚ] Q)

@[simp]
lemma complexifyBilinForm_tmul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (z₁ z₂ : ℂ) (v₁ v₂ : V) :
    complexifyBilinForm Q (z₁ ⊗ₜ[ℚ] v₁) (z₂ ⊗ₜ[ℚ] v₂) = (Q v₁ v₂ : ℂ) * (z₁ * z₂) := by
  simp [complexifyBilinForm, Algebra.smul_def]

/-- Retraction compatibility: for any `w ∈ V`, `z ∈ V_ℂ`, and `π : ℂ →ₗ[ℚ] ℚ`,
`Q w (retract π z) = π (Q_ℂ (1 ⊗ w) z)`. -/
lemma bilinForm_retract_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (π : ℂ →ₗ[ℚ] ℚ) (w : V) (z : Complexification V) :
    Q w (complexificationRetract π z) =
      π (complexifyBilinForm Q (complexificationMap V w) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c v =>
    have hmul : (Q w v : ℂ) * c = (Q w v) • c := by
      simp [Algebra.smul_def]
    simp [complexificationMap, hmul, map_smul, mul_comm]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add, map_add, map_add, hz₁, hz₂]

/-- The complexification of the `Q`-orthogonal complement equals the `Q_ℂ`-orthogonal
complement of the complexification: `(W^{⊥_Q})_ℂ = (W_ℂ)^{⊥_{Q_ℂ}}`. -/
theorem complexifySubmodule_orthogonal_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (W : Submodule ℚ V) :
    complexifySubmodule (Q.orthogonal W) =
      (complexifyBilinForm Q).orthogonal (complexifySubmodule W) := by
  apply le_antisymm
  · rw [complexifySubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨w, hw, rfl⟩
      have h0 : Q w v = 0 := hv w hw
      simp [complexificationMap, h0]
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha =>
      rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  · intro z hz
    rw [mem_complexifySubmodule_iff_forall_retract]
    intro π w hw
    rw [bilinForm_retract_eq Q π w z]
    have hzero : complexifyBilinForm Q (complexificationMap V w) z = 0 :=
      hz (complexificationMap V w) (complexificationMap_mem_complexifySubmodule hw)
    rw [hzero, map_zero]

/-- A **polarization** on a pure `ℚ`-Hodge structure `V` of weight `k` is a `ℚ`-bilinear form
`Q : V_ℚ × V_ℚ → ℚ` satisfying parity symmetry and the two **Hodge–Riemann bilinear relations**:
1. *Orthogonality*: `Q_ℂ(H^{p, k-p}, H^{r, k-r}) = 0` whenever `p + r ≠ k`.
2. *Positivity*: `Q_ℂ(C u, ū).re > 0` for every nonzero `u ∈ V_ℂ`. -/
structure Polarization {k : ℤ} (V : PureHodgeStructure k) where
  /-- The rational bilinear polarization form `Q : V_ℚ × V_ℚ → ℚ`. -/
  form : LinearMap.BilinForm ℚ V.carrier
  /-- Parity symmetry: `Q(x, y) = (-1)^k Q(y, x)` (symmetric for even `k`, alternating for odd). -/
  parity_symm : ∀ x y : V.carrier, form x y = (-1 : ℚ) ^ k * form y x
  /-- First Hodge–Riemann bilinear relation (orthogonality of non-conjugate bidegrees). -/
  hodgeRiemann_ortho :
    ∀ (p r : ℤ), p + r ≠ k →
      ∀ u ∈ V.hodgePiece p, ∀ v ∈ V.hodgePiece r,
        complexifyBilinForm form u v = 0
  /-- Second Hodge–Riemann bilinear relation (positive definiteness of `Q_ℂ(C u, ū)`). -/
  hodgeRiemann_pos :
    ∀ u : Complexification V.carrier, u ≠ 0 →
      0 < (complexifyBilinForm form (V.weilOperator u) (complexificationConj V.carrier u)).re

namespace Polarization

/-- Any polarization form is reflexive (`Q(x, y) = 0 → Q(y, x) = 0`), covering both
symmetric (even weight) and alternating (odd weight) cases uniformly. -/
lemma isRefl {k : ℤ} {V : PureHodgeStructure k} (P : Polarization V) :
    P.form.IsRefl := by
  intro x y hxy
  have h := P.parity_symm y x
  rw [hxy, mul_zero] at h
  exact h

end Polarization

/-- A **polarized pure `ℚ`-Hodge structure** of weight `k`: a `PureHodgeStructure k` together
with a `Polarization`. -/
structure PolarizedHodgeStructure (k : ℤ) where
  /-- Underlying pure `ℚ`-Hodge structure. -/
  toPureHodgeStructure : PureHodgeStructure k
  /-- Polarization form satisfying the Hodge–Riemann bilinear relations. -/
  polarization : Polarization toPureHodgeStructure

-- === SECTION 5: Semisimplicity Theorem (Semisimplicity of Polarized Hodge Structures) ===

namespace PolarizedHodgeStructure

/-- For any Hodge substructure `W` of a polarized Hodge structure `V`, `W` and its
`Q`-orthogonal complement `W^⊥` are disjoint (`W ∩ W^⊥ = ⊥`). -/
theorem disjoint_orthogonal {k : ℤ} (V : PolarizedHodgeStructure k)
    (W : HodgeSubstructure V.toPureHodgeStructure) :
    Disjoint W.toSubmodule (V.polarization.form.orthogonal W.toSubmodule) := by
  rw [Submodule.disjoint_def]
  intro x hxW hxPerp
  by_contra hx0
  let u : Complexification V.toPureHodgeStructure.carrier :=
    complexificationMap V.toPureHodgeStructure.carrier x
  have hu0 : u ≠ 0 := by
    intro h
    apply hx0
    apply complexificationMap_injective V.toPureHodgeStructure.carrier
    simpa [u] using h
  have huW : u ∈ complexifySubmodule W.toSubmodule :=
    complexificationMap_mem_complexifySubmodule hxW
  have hCuW : V.toPureHodgeStructure.weilOperator u ∈ complexifySubmodule W.toSubmodule :=
    W.weilOperator_mem huW
  have huPerp : u ∈ (complexifyBilinForm V.polarization.form).orthogonal
      (complexifySubmodule W.toSubmodule) := by
    rw [← complexifySubmodule_orthogonal_eq]
    exact complexificationMap_mem_complexifySubmodule hxPerp
  have hzero :
      complexifyBilinForm V.polarization.form
        (V.toPureHodgeStructure.weilOperator u)
        (complexificationConj V.toPureHodgeStructure.carrier u) = 0 := by
    rw [complexificationConj_complexificationMap]
    exact huPerp _ hCuW
  have hpos := V.polarization.hodgeRiemann_pos u hu0
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- **Complementation Theorem**: Every Hodge substructure `W` of a polarized pure `ℚ`-Hodge
structure `V` has `W^⊥` as an algebraic direct-sum complement (`V_ℚ = W ⊕ W^⊥`). -/
theorem isCompl_orthogonal {k : ℤ} (V : PolarizedHodgeStructure k)
    (W : HodgeSubstructure V.toPureHodgeStructure) :
    IsCompl W.toSubmodule (V.polarization.form.orthogonal W.toSubmodule) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint V.polarization.isRefl).mpr
    (V.disjoint_orthogonal W)

/-- **Semisimplicity Theorem (Hodge Substructure Complement)**: The `Q`-orthogonal complement
`W^⊥` of any Hodge substructure `W` is itself a `HodgeSubstructure` of `V`. -/
def orthogonalHodgeSubstructure {k : ℤ} (V : PolarizedHodgeStructure k)
    (W : HodgeSubstructure V.toPureHodgeStructure) :
    HodgeSubstructure V.toPureHodgeStructure where
  toSubmodule := V.polarization.form.orthogonal W.toSubmodule
  hodge_decomp := by
    classical
    intro z hz p
    rw [complexifySubmodule_orthogonal_eq] at hz ⊢
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    let dw := DirectSum.decompose V.toPureHodgeStructure.hodgePiece w
    have hwsum : w = ∑ r ∈ dw.support, (dw r : Complexification V.toPureHodgeStructure.carrier) :=
      (DirectSum.sum_support_decompose V.toPureHodgeStructure.hodgePiece w).symm
    conv_lhs => rw [hwsum]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrp : r + p = k
    · let dz := DirectSum.decompose V.toPureHodgeStructure.hodgePiece z
      have hzsum : z = ∑ q ∈ dz.support, (dz q : Complexification V.toPureHodgeStructure.carrier) :=
        (DirectSum.sum_support_decompose V.toPureHodgeStructure.hodgePiece z).symm
      have hpair_z :
          complexifyBilinForm V.polarization.form
            (dw r : Complexification V.toPureHodgeStructure.carrier) z = 0 :=
        hz _ (W.hodge_decomp w hw r)
      rw [hzsum, map_sum] at hpair_z
      have hsingle :
          (∑ q ∈ dz.support,
            complexifyBilinForm V.polarization.form
              (dw r : Complexification V.toPureHodgeStructure.carrier)
              (dz q : Complexification V.toPureHodgeStructure.carrier)) =
            complexifyBilinForm V.polarization.form
              (dw r : Complexification V.toPureHodgeStructure.carrier)
              (dz p : Complexification V.toPureHodgeStructure.carrier) := by
        by_cases hp : p ∈ dz.support
        · refine Finset.sum_eq_single p ?_ (fun h ↦ absurd hp h)
          intro q _ hqp
          apply V.polarization.hodgeRiemann_ortho r q
          · intro hEq
            apply hqp
            omega
          · exact (dw r).property
          · exact (dz q).property
        · have hzp : (dz p : Complexification V.toPureHodgeStructure.carrier) = 0 := by
            have : dz p = 0 := by
              simpa [DFinsupp.mem_support_toFun] using hp
            simp [this]
          rw [hzp, map_zero]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          apply V.polarization.hodgeRiemann_ortho r q
          · intro hEq
            have hqp : q = p := by omega
            subst hqp
            exact hp hq
          · exact (dw r).property
          · exact (dz q).property
      rw [← hsingle]
      exact hpair_z
    · exact V.polarization.hodgeRiemann_ortho r p hrp (dw r) (dw r).property
        (DirectSum.decompose V.toPureHodgeStructure.hodgePiece z p)
        (DirectSum.decompose V.toPureHodgeStructure.hodgePiece z p).property

/-- Summary statement of **Semisimplicity**: every Hodge substructure `W` of a polarized pure
`ℚ`-Hodge structure `V` admits a complementary Hodge substructure `W'` with `IsCompl W W'`. -/
theorem exists_hodge_complement {k : ℤ} (V : PolarizedHodgeStructure k)
    (W : HodgeSubstructure V.toPureHodgeStructure) :
    ∃ W' : HodgeSubstructure V.toPureHodgeStructure, IsCompl W.toSubmodule W'.toSubmodule :=
  ⟨V.orthogonalHodgeSubstructure W, V.isCompl_orthogonal W⟩

end PolarizedHodgeStructure

end HodgeConjecture
