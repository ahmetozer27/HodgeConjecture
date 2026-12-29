/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.PolarizedHodge
public import HodgeConjecture.Foundations.HodgeOperations
public import HodgeConjecture.Research.K3IsometryGap
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Track 1: Rosati Involution, Cayley Isometry Transform, and the CM vs. RM K3 Dichotomy

This file establishes the exact algebraic chasm separating **Complex Multiplication (CM)** K3
surfaces (solved via Buskin's theorem on Hodge isometries) from **Real Multiplication (RM)** K3
surfaces (one of the sharpest open frontiers of the Hodge Conjecture in 2026):

1. **Nondegeneracy & Rosati Adjoint Involution** (`PolarizedHodgeStructure.form_nondegenerate`,
   `rosatiAdjoint`, `rosatiAdjoint_hodgeEnd`):
   On any finite-dimensional polarized pure `ℚ`-Hodge structure `(V, Q)`, the polarization form `Q`
   is nondegenerate, and every Hodge endomorphism `φ ∈ End_HS(V)` admits a unique `Q`-adjoint
   `φ† ∈ End_HS(V)` satisfying `Q (φ u) v = Q u (φ† v)`. Moreover `φ†` is an anti-involution
   (`(φ†)† = φ`, `(φ * ψ)† = ψ† * φ†`) and characterizes Hodge isometries via `φ† * φ = 1`.
2. **Cayley Transform Isometry Theorem** (`cayleyTransform_isHodgeIsometry`):
   On a simple finite-dimensional polarized Hodge structure `V`, for EVERY skew-adjoint element
   `α ∈ End_HS(V)` (`α† = -α`), `1 + α` is automatically invertible in `End_HS(V)` and its Cayley
   transform `c(α) := (1 - α) * (1 + α)⁻¹` is a **Hodge isometry**!
3. **CM K3 Full Algebraicity from Isometries** (`cm_subalgebra_eq_top_of_isometries`):
   If `End_HS(V)` is commutative (Zarhin's theorem for K3 surfaces) and has a nonzero skew-adjoint
   element `α₀ ≠ 0` (CM type), then ANY `ℚ`-subalgebra `A ≤ End_HS(V)` containing all Hodge
   isometries (e.g., algebraic correspondences via Buskin's theorem) equals **ALL** of `End_HS(V)`!
4. **RM K3 Rigidity Theorem** (`rm_isometries_eq_pm_one`, `rm_isometry_subalgebra_eq_bot`):
   Conversely, if the Rosati involution is trivial (`φ† = φ` for all `φ`, i.e., totally real RM
   type), then the ONLY Hodge isometries in `End_HS(V)` are `±1`, so Hodge isometries generate
   only `ℚ · 1` and CANNOT generate any non-scalar RM endomorphism!
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Non-Degeneracy of the Polarization Form and Rosati Adjoint (φ†) ===

/-- Complexified parity symmetry: `Q_ℂ(x, y) = (-1)^k * Q_ℂ(y, x)` for all `x, y ∈ V_ℂ`. -/
lemma complexifyBilinForm_parity_symm {k : ℤ} (V : PolarizedHodgeStructure k)
    (x y : Complexification V.toPureHodgeStructure.carrier) :
    complexifyBilinForm V.polarization.form x y =
      ((-1 : ℚ) ^ k : ℂ) * complexifyBilinForm V.polarization.form y x := by
  induction x using TensorProduct.inductionOn with
  | tmul z₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul z₂ v₂ =>
      simp only [complexifyBilinForm_tmul, V.polarization.parity_symm v₁ v₂, Rat.cast_mul,
        Rat.cast_zpow, Rat.cast_neg, Rat.cast_one]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, LinearMap.add_apply, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, mul_add, hx₁, hx₂]

/-- Every polarization form `Q` on a pure `ℚ`-Hodge structure is **nondegenerate**. -/
theorem polarized_form_nondegenerate {k : ℤ} (V : PolarizedHodgeStructure k) :
    V.polarization.form.Nondegenerate := by
  have hleft : ∀ x : V.toPureHodgeStructure.carrier,
      (∀ y, V.polarization.form x y = 0) → x = 0 := by
    intro x hx
    by_contra hx0
    let u := complexificationMap V.toPureHodgeStructure.carrier x
    have hu0 : u ≠ 0 := fun h ↦ hx0 (complexificationMap_injective _ (by simpa [u] using h))
    have hzero_right : ∀ z : Complexification V.toPureHodgeStructure.carrier,
        complexifyBilinForm V.polarization.form u z = 0 := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c y => simp [u, hx y]
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
    have hpos := V.polarization.hodgeRiemann_pos u hu0
    have hpair0 :
        complexifyBilinForm V.polarization.form
          (V.toPureHodgeStructure.weilOperator u)
          (complexificationConj V.toPureHodgeStructure.carrier u) = 0 := by
      rw [complexificationConj_complexificationMap]
      rw [complexifyBilinForm_parity_symm V]
      rw [hzero_right, mul_zero]
    rw [hpair0] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  have h := V.polarization.parity_symm y x
  rw [hy x, mul_zero] at h
  exact h

/-- For a finite-dimensional polarized Hodge structure `V`, `v ↦ Q(·, v)` is a linear equivalence
`V ≃ₗ[ℚ] Dual ℚ V`. -/
def polarized_flipEquiv {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier] :
    V.toPureHodgeStructure.carrier ≃ₗ[ℚ] Module.Dual ℚ V.toPureHodgeStructure.carrier := by
  have hinj : Function.Injective V.polarization.form.flip := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    exact (polarized_form_nondegenerate V).2 v fun u ↦ LinearMap.congr_fun hv u
  have hfin : Module.finrank ℚ V.toPureHodgeStructure.carrier =
      Module.finrank ℚ (Module.Dual ℚ V.toPureHodgeStructure.carrier) :=
    (Subspace.dual_finrank_eq (K := ℚ) (V := V.toPureHodgeStructure.carrier)).symm
  have hbij : Function.Bijective V.polarization.form.flip :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact LinearEquiv.ofBijective V.polarization.form.flip hbij

/-- The rational **Rosati adjoint** `f† : V →ₗ[ℚ] V` of any `ℚ`-linear endomorphism `f`,
uniquely characterized by `Q (f u) v = Q u (f† v)`. -/
def rosatiAdjointLinear {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (f : Module.End ℚ V.toPureHodgeStructure.carrier) :
    Module.End ℚ V.toPureHodgeStructure.carrier where
  toFun v := (polarized_flipEquiv V).symm ((V.polarization.form.flip v).comp f)
  map_add' v₁ v₂ := by
    apply (polarized_flipEquiv V).injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    ext u
    simp
  map_smul' q v := by
    apply (polarized_flipEquiv V).injective
    simp only [LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    ext u
    simp

/-- Defining adjunction identity: `Q (f u) v = Q u (f† v)`. -/
@[simp]
theorem rosatiAdjointLinear_spec {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (f : Module.End ℚ V.toPureHodgeStructure.carrier)
    (u v : V.toPureHodgeStructure.carrier) :
    V.polarization.form u (rosatiAdjointLinear V f v) = V.polarization.form (f u) v := by
  have h := LinearMap.congr_fun
    ((polarized_flipEquiv V).apply_symm_apply ((V.polarization.form.flip v).comp f)) u
  exact h

/-- Complexified adjunction identity: `Q_ℂ(x, (f†)_ℂ y) = Q_ℂ(f_ℂ x, y)`. -/
lemma complexifyBilinForm_rosatiAdjoint {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (f : Module.End ℚ V.toPureHodgeStructure.carrier)
    (x y : Complexification V.toPureHodgeStructure.carrier) :
    complexifyBilinForm V.polarization.form x
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjointLinear V f) y) =
      complexifyBilinForm V.polarization.form
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f x) y := by
  induction x using TensorProduct.inductionOn with
  | tmul z₁ u =>
    induction y using TensorProduct.inductionOn with
    | tmul z₂ v =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, complexifyBilinForm_tmul,
        rosatiAdjointLinear_spec]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hx₁, hx₂]

/-- **Rosati Hodge Preservation Theorem**: If `φ ∈ End_HS(V)` preserves the Hodge decomposition,
then its Rosati adjoint `φ†` ALSO lies in `End_HS(V)`! -/
theorem rosatiAdjoint_mem_hodgeEnd {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjointLinear V φ.val ∈ HodgeEndSubalgebra V.toPureHodgeStructure := by
  classical
  intro p y hy
  set w : Complexification V.toPureHodgeStructure.carrier :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjointLinear V φ.val) y
  let d := DirectSum.decompose V.toPureHodgeStructure.hodgePiece w
  have hwsum : w = ∑ q ∈ d.support, (d q : Complexification V.toPureHodgeStructure.carrier) :=
    (DirectSum.sum_support_decompose V.toPureHodgeStructure.hodgePiece w).symm
  have hzero_ne : ∀ q ∈ d.support, q ≠ p →
      (d q : Complexification V.toPureHodgeStructure.carrier) = 0 := by
    intro q hq_supp hqp
    by_contra hdq0
    let conjdq := complexificationConj V.toPureHodgeStructure.carrier (d q)
    have hconjdq_mem : conjdq ∈ V.toPureHodgeStructure.hodgePiece (k - q) :=
      V.toPureHodgeStructure.hodgeSymmetry q (d q) (d q).property
    have hpair_eq :
        complexifyBilinForm V.polarization.form conjdq w =
          complexifyBilinForm V.polarization.form conjdq (d q) := by
      conv_lhs => rw [hwsum]
      rw [map_sum]
      refine Finset.sum_eq_single q (fun r _ hrq ↦ ?_) (fun hq ↦ absurd hq_supp hq)
      exact V.polarization.hodgeRiemann_ortho (k - q) r (by omega)
        conjdq hconjdq_mem (d r) (d r).property
    have hpair_zero : complexifyBilinForm V.polarization.form conjdq w = 0 := by
      change complexifyBilinForm V.polarization.form conjdq
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjointLinear V φ.val) y) = 0
      rw [complexifyBilinForm_rosatiAdjoint]
      exact V.polarization.hodgeRiemann_ortho (k - q) p (by omega)
        _ (φ.property (k - q) conjdq hconjdq_mem) y hy
    have hdq_pair_zero : complexifyBilinForm V.polarization.form conjdq (d q) = 0 := by
      rw [← hpair_eq, hpair_zero]
    have hpos := V.polarization.hodgeRiemann_pos (d q) hdq0
    have hCdq :
        complexifyBilinForm V.polarization.form
          (V.toPureHodgeStructure.weilOperator (d q)) conjdq = 0 := by
      rw [V.toPureHodgeStructure.weilOperator_apply_of_mem (d q).property]
      rw [map_smul, LinearMap.smul_apply]
      rw [complexifyBilinForm_parity_symm V (d q) conjdq, hdq_pair_zero, mul_zero, smul_zero]
    rw [hCdq] at hpos
    exact lt_irrefl 0 hpos
  rw [hwsum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  by_cases hqp : q = p
  · subst hqp
    exact (d q).property
  · rw [hzero_ne q hq hqp]
    exact (V.toPureHodgeStructure.hodgePiece p).zero_mem

/-- The **Rosati involution** `φ ↦ φ†` on `HodgeEndSubalgebra V` of a finite-dimensional
polarized pure Hodge structure `V`. -/
def rosatiAdjoint {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    HodgeEndSubalgebra V.toPureHodgeStructure :=
  ⟨rosatiAdjointLinear V φ.val, rosatiAdjoint_mem_hodgeEnd V φ⟩

-- === SECTION 2: Rosati Involution Rules and Isometry Characterization ===

@[simp]
lemma rosatiAdjoint_val_spec {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure)
    (u v : V.toPureHodgeStructure.carrier) :
    V.polarization.form u ((rosatiAdjoint V φ).val v) = V.polarization.form (φ.val u) v :=
  rosatiAdjointLinear_spec V φ.val u v

lemma rosatiAdjoint_unique {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    {φ ψ : HodgeEndSubalgebra V.toPureHodgeStructure}
    (h : ∀ u v, V.polarization.form u (ψ.val v) = V.polarization.form (φ.val u) v) :
    ψ = rosatiAdjoint V φ := by
  apply Subtype.ext
  ext v
  apply sub_eq_zero.mp
  apply (polarized_form_nondegenerate V).2
  intro u
  rw [map_sub, h u v, rosatiAdjoint_val_spec, sub_self]

@[simp]
theorem rosatiAdjoint_one {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier] :
    rosatiAdjoint V (1 : HodgeEndSubalgebra V.toPureHodgeStructure) = 1 :=
  (rosatiAdjoint_unique V (fun _ _ ↦ rfl)).symm

@[simp]
theorem rosatiAdjoint_add {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ ψ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjoint V (φ + ψ) = rosatiAdjoint V φ + rosatiAdjoint V ψ :=
  (rosatiAdjoint_unique V fun u v ↦ by
    change V.polarization.form u ((rosatiAdjoint V φ).val v + (rosatiAdjoint V ψ).val v) =
      V.polarization.form (φ.val u + ψ.val u) v
    rw [map_add, map_add, LinearMap.add_apply, rosatiAdjoint_val_spec,
      rosatiAdjoint_val_spec]).symm

@[simp]
theorem rosatiAdjoint_neg {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjoint V (-φ) = -(rosatiAdjoint V φ) :=
  (rosatiAdjoint_unique V fun u v ↦ by
    change V.polarization.form u (-(rosatiAdjoint V φ).val v) =
      V.polarization.form (-(φ.val u)) v
    rw [map_neg, map_neg, LinearMap.neg_apply, rosatiAdjoint_val_spec]).symm

@[simp]
theorem rosatiAdjoint_sub {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ ψ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjoint V (φ - ψ) = rosatiAdjoint V φ - rosatiAdjoint V ψ := by
  rw [sub_eq_add_neg, rosatiAdjoint_add, rosatiAdjoint_neg, ← sub_eq_add_neg]

@[simp]
theorem rosatiAdjoint_mul {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ ψ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjoint V (φ * ψ) = rosatiAdjoint V ψ * rosatiAdjoint V φ :=
  (rosatiAdjoint_unique V fun u v ↦ by
    change V.polarization.form u ((rosatiAdjoint V ψ).val ((rosatiAdjoint V φ).val v)) =
      V.polarization.form (φ.val (ψ.val u)) v
    rw [rosatiAdjoint_val_spec, rosatiAdjoint_val_spec]).symm

@[simp]
theorem rosatiAdjoint_involutive {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjoint V (rosatiAdjoint V φ) = φ :=
  (rosatiAdjoint_unique V fun u v ↦ by
    rw [V.polarization.parity_symm u (φ.val v)]
    rw [V.polarization.parity_symm ((rosatiAdjoint V φ).val u) v]
    rw [rosatiAdjoint_val_spec]).symm

/-- **Isometry Characterization via Rosati Involution**:
`φ ∈ End_HS(V)` is a Hodge isometry (`Q(φ u, φ v) = Q(u, v)`) if and only if `φ† * φ = 1`. -/
theorem isHodgeIsometry_iff_rosati_mul_self_eq_one {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism φ) ↔
      rosatiAdjoint V φ * φ = 1 := by
  constructor
  · intro hiso
    apply Subtype.ext
    ext v
    apply sub_eq_zero.mp
    apply (polarized_form_nondegenerate V).2
    intro u
    change V.polarization.form u ((rosatiAdjoint V φ).val (φ.val v) - v) = 0
    rw [map_sub, rosatiAdjoint_val_spec]
    exact sub_eq_zero.mpr (hiso u v)
  · intro hmul u v
    have h1 := LinearMap.congr_fun (congrArg Subtype.val hmul) v
    have h2 : V.polarization.form u ((rosatiAdjoint V φ).val (φ.val v)) =
        V.polarization.form u v := by
      simpa using congrArg (V.polarization.form u) h1
    rwa [rosatiAdjoint_val_spec] at h2

-- === SECTION 3: Inverse Closure of Subalgebras in a Finite-Dimensional Division Algebra ===

/-- In a finite-dimensional `ℚ`-subalgebra `A ≤ End_HS(V)` of a simple pure Hodge structure `V`,
every nonzero element `a ∈ A` has its two-sided inverse INSIDE `A`! -/
theorem subalgebra_exists_inv_mem {k : ℤ} {V : PureHodgeStructure k}
    [Module.Finite ℚ V.carrier]
    (hV : PureHodgeStructure.IsSimple V)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V))
    {a : HodgeEndSubalgebra V} (ha : a ∈ A) (ha0 : a ≠ 0) :
    ∃ b ∈ A, a * b = 1 ∧ b * a = 1 := by
  obtain ⟨aInv, haR, haL⟩ := exists_hodgeEnd_inv_of_ne_zero hV a ha0
  let mulL : A →ₗ[ℚ] A :=
    { toFun := fun x ↦ ⟨a * x.val, A.mul_mem ha x.property⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x.val y.val)
      map_smul' := fun q x ↦ Subtype.ext (by simp [Algebra.mul_smul_comm]) }
  have hinj : Function.Injective mulL := by
    intro x y hxy
    have hval : a * x.val = a * y.val := congrArg Subtype.val hxy
    apply Subtype.ext
    have h2 := congrArg (fun t ↦ aInv * t) hval
    simpa [← mul_assoc, haL] using h2
  have hsurj : Function.Surjective mulL :=
    (LinearMap.injective_iff_surjective (f := mulL)).mp hinj
  obtain ⟨⟨b, hbA⟩, hbEq⟩ := hsurj ⟨1, A.one_mem⟩
  have hab : a * b = 1 := congrArg Subtype.val hbEq
  have hb_eq_inv : b = aInv := by
    calc
      b = 1 * b := (one_mul b).symm
      _ = (aInv * a) * b := by rw [haL]
      _ = aInv * (a * b) := by rw [mul_assoc]
      _ = aInv := by rw [hab, mul_one]
  exact ⟨b, hbA, hab, hb_eq_inv ▸ haL⟩

-- === SECTION 4: Cayley Transform and CM K3 Full Algebraicity vs. RM K3 Rigidity Dichotomy ===

/-- **Cayley Transform Isometry Theorem**: On any nontrivial simple finite-dimensional polarized
Hodge structure `V`, for EVERY skew-adjoint Hodge endomorphism `α` (`α† = -α`):
1. `1 + α` is nonzero, hence invertible in `End_HS(V)`, and
2. `c(α) = (1 - α) * (1 + α)⁻¹` is a **Hodge isometry**! -/
theorem cayleyTransform_exists_isometry {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    [Nontrivial V.toPureHodgeStructure.carrier]
    (hV : PureHodgeStructure.IsSimple V.toPureHodgeStructure)
    (α : HodgeEndSubalgebra V.toPureHodgeStructure)
    (hskew : rosatiAdjoint V α = -α) :
    ∃ (u : HodgeEndSubalgebra V.toPureHodgeStructure),
      IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u) ∧
      (1 + u) * (1 + α) = (2 : ℚ) • (1 : HodgeEndSubalgebra V.toPureHodgeStructure) := by
  have h1ne : (1 : HodgeEndSubalgebra V.toPureHodgeStructure) ≠ 0 := by
    intro h10
    obtain ⟨v, hv⟩ := exists_ne (0 : V.toPureHodgeStructure.carrier)
    have h0 := LinearMap.congr_fun (congrArg Subtype.val h10) v
    exact hv (by simpa using h0)
  have h1a_ne : (1 : HodgeEndSubalgebra V.toPureHodgeStructure) + α ≠ 0 := by
    intro h0
    have hα : α = -1 := eq_neg_of_add_eq_zero_right h0
    have hdag := congrArg (rosatiAdjoint V) hα
    rw [hskew, rosatiAdjoint_neg, rosatiAdjoint_one, hα, neg_neg] at hdag
    have htwo : (2 : ℚ) • (1 : HodgeEndSubalgebra V.toPureHodgeStructure) = 0 := by
      have hsub : (1 : HodgeEndSubalgebra V.toPureHodgeStructure) + 1 = 0 := by
        calc
          (1 : HodgeEndSubalgebra V.toPureHodgeStructure) + 1 = 1 + (-1) := by
            conv_rhs => rw [← hdag]
          _ = 0 := add_neg_cancel 1
      rw [two_smul]
      exact hsub
    have hone0 : (1 : HodgeEndSubalgebra V.toPureHodgeStructure) = 0 := by
      have := congrArg (fun t ↦ ((2 : ℚ)⁻¹) • t) htwo
      simp [smul_smul] at this
    exact h1ne hone0
  obtain ⟨inv1a, hR, hL⟩ := exists_hodgeEnd_inv_of_ne_zero hV (1 + α) h1a_ne
  let u : HodgeEndSubalgebra V.toPureHodgeStructure := (1 - α) * inv1a
  have hdag_inv_mul : rosatiAdjoint V inv1a * (1 - α) = 1 := by
    have h := congrArg (rosatiAdjoint V) hR
    rw [rosatiAdjoint_mul, rosatiAdjoint_add, rosatiAdjoint_one, hskew, ← sub_eq_add_neg] at h
    exact h
  have hu_iso : IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u) := by
    rw [isHodgeIsometry_iff_rosati_mul_self_eq_one]
    change rosatiAdjoint V ((1 - α) * inv1a) * ((1 - α) * inv1a) = 1
    rw [rosatiAdjoint_mul, rosatiAdjoint_sub, rosatiAdjoint_one, hskew, sub_neg_eq_add]
    calc
      rosatiAdjoint V inv1a * (1 + α) * ((1 - α) * inv1a)
          = rosatiAdjoint V inv1a * ((1 + α) * (1 - α)) * inv1a := by simp [mul_assoc]
      _ = rosatiAdjoint V inv1a * ((1 - α) * (1 + α)) * inv1a := by
            have hc : (1 + α) * (1 - α) = (1 - α) * (1 + α) := by noncomm_ring
            rw [hc]
      _ = (rosatiAdjoint V inv1a * (1 - α)) * ((1 + α) * inv1a) := by simp [mul_assoc]
      _ = 1 * 1 := by rw [hdag_inv_mul, hR]
      _ = 1 := one_mul 1
  refine ⟨u, hu_iso, ?_⟩
  change (1 + (1 - α) * inv1a) * (1 + α) = (2 : ℚ) • 1
  have hclean : (1 - α) * inv1a * (1 + α) = 1 - α := by rw [mul_assoc, hL, mul_one]
  calc
    (1 + (1 - α) * inv1a) * (1 + α) = (1 + α) + (1 - α) * inv1a * (1 + α) := by
      rw [add_mul, one_mul]
    _ = (1 + α) + (1 - α) := by rw [hclean]
    _ = (2 : ℚ) • 1 := by rw [two_smul]; abel

/-- **CM K3 Full Algebraicity Theorem (Buskin + Cayley Transform)**:
Let `V` be a simple finite-dimensional polarized pure Hodge structure (such as `T(S)_ℚ` of a
K3 surface) whose endomorphism algebra `End_HS(V)` is commutative (Zarhin's theorem) and of
**CM type** (there exists a nonzero skew-adjoint element `α₀† = -α₀`).
Then ANY `ℚ`-subalgebra `A ≤ End_HS(V)` containing all Hodge isometries equals **ALL** of
`End_HS(V)` (`A = ⊤`)! -/
theorem cm_subalgebra_eq_top_of_isometries {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (hV : PureHodgeStructure.IsSimple V.toPureHodgeStructure)
    (hcomm : ∀ x y : HodgeEndSubalgebra V.toPureHodgeStructure, x * y = y * x)
    (α₀ : HodgeEndSubalgebra V.toPureHodgeStructure)
    (hα₀_ne : α₀ ≠ 0)
    (hα₀_skew : rosatiAdjoint V α₀ = -α₀)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V.toPureHodgeStructure))
    (hIso : ∀ u : HodgeEndSubalgebra V.toPureHodgeStructure,
      IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u) → u ∈ A) :
    A = ⊤ := by
  have : Nontrivial V.toPureHodgeStructure.carrier := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hα₀_ne
    apply Subtype.ext
    ext v
    exact Subsingleton.elim _ _
  -- Step 1: Every skew-adjoint element α lies in A via Cayley transform + inverse closure
  have hskew_mem : ∀ α : HodgeEndSubalgebra V.toPureHodgeStructure,
      rosatiAdjoint V α = -α → α ∈ A := by
    intro α hskew
    obtain ⟨u, huIso, huEq⟩ := cayleyTransform_exists_isometry V hV α hskew
    have huA : u ∈ A := hIso u huIso
    have h1uA : 1 + u ∈ A := A.add_mem A.one_mem huA
    have h1u_ne : 1 + u ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at huEq
      have h10 : (1 : HodgeEndSubalgebra V.toPureHodgeStructure) = 0 := by
        have := congrArg (fun t ↦ ((2 : ℚ)⁻¹) • t) huEq.symm
        simp [smul_smul] at this
      exact hα₀_ne (by simpa [h10] using (mul_one α₀).symm)
    obtain ⟨w, hwA, _, hwL⟩ := subalgebra_exists_inv_mem hV A h1uA h1u_ne
    have h1α_eq : 1 + α = (2 : ℚ) • w := by
      calc
        1 + α = 1 * (1 + α) := (one_mul _).symm
        _ = (w * (1 + u)) * (1 + α) := by rw [hwL]
        _ = w * ((1 + u) * (1 + α)) := by rw [mul_assoc]
        _ = w * ((2 : ℚ) • (1 : HodgeEndSubalgebra V.toPureHodgeStructure)) := by rw [huEq]
        _ = (2 : ℚ) • w := by simp [Algebra.mul_smul_comm]
    have h1αA : 1 + α ∈ A := by
      rw [h1α_eq]
      exact A.smul_mem hwA 2
    have hαA : (1 + α) - 1 ∈ A := A.sub_mem h1αA A.one_mem
    simpa using hαA
  -- Step 2: Every self-adjoint element x satisfies (x * α₀)† = -(x * α₀), hence x ∈ A
  have hα₀A : α₀ ∈ A := hskew_mem α₀ hα₀_skew
  obtain ⟨α₀Inv, hα₀InvA, hα₀R, _⟩ := subalgebra_exists_inv_mem hV A hα₀A hα₀_ne
  have hself_mem : ∀ x : HodgeEndSubalgebra V.toPureHodgeStructure,
      rosatiAdjoint V x = x → x ∈ A := by
    intro x hx
    have hxα_skew : rosatiAdjoint V (x * α₀) = -(x * α₀) := by
      rw [rosatiAdjoint_mul, hα₀_skew, hx, hcomm (-α₀) x, mul_neg]
    have hxαA : x * α₀ ∈ A := hskew_mem (x * α₀) hxα_skew
    have hxA : (x * α₀) * α₀Inv ∈ A := A.mul_mem hxαA hα₀InvA
    simpa [mul_assoc, hα₀R] using hxA
  -- Step 3: Split every φ ∈ End_HS(V) into (1/2)(φ + φ†) + (1/2)(φ - φ†)
  refine le_antisymm le_top fun φ _ ↦ ?_
  have hplus : rosatiAdjoint V (φ + rosatiAdjoint V φ) = φ + rosatiAdjoint V φ := by
    rw [rosatiAdjoint_add, rosatiAdjoint_involutive, add_comm]
  have hminus : rosatiAdjoint V (φ - rosatiAdjoint V φ) = -(φ - rosatiAdjoint V φ) := by
    rw [rosatiAdjoint_sub, rosatiAdjoint_involutive, neg_sub]
  have hsumA : (φ + rosatiAdjoint V φ) + (φ - rosatiAdjoint V φ) ∈ A :=
    A.add_mem (hself_mem _ hplus) (hskew_mem _ hminus)
  have h2φ : (2 : ℚ) • φ ∈ A := by
    have heq : (φ + rosatiAdjoint V φ) + (φ - rosatiAdjoint V φ) = (2 : ℚ) • φ := by
      rw [two_smul]
      abel
    rwa [heq] at hsumA
  have hφA : ((2 : ℚ)⁻¹) • ((2 : ℚ) • φ) ∈ A := A.smul_mem h2φ (2 : ℚ)⁻¹
  simpa [smul_smul] using hφA

/-- **RM K3 Rigidity Theorem**: If `V` is a simple finite-dimensional polarized Hodge structure
with **trivial Rosati involution** (`φ† = φ` for all `φ ∈ End_HS(V)`, i.e., totally real RM type),
then EVERY Hodge isometry `u ∈ End_HS(V)` equals `1` or `-1`! -/
theorem rm_isometries_eq_pm_one {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (hV : PureHodgeStructure.IsSimple V.toPureHodgeStructure)
    (hRM : ∀ φ : HodgeEndSubalgebra V.toPureHodgeStructure, rosatiAdjoint V φ = φ)
    (u : HodgeEndSubalgebra V.toPureHodgeStructure)
    (hu : IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u)) :
    u = 1 ∨ u = -1 := by
  have hsq : u * u = 1 := by
    have h := (isHodgeIsometry_iff_rosati_mul_self_eq_one V u).mp hu
    rwa [hRM u] at h
  have hfac : (u - 1) * (u + 1) = 0 := by
    calc
      (u - 1) * (u + 1) = u * u - 1 := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hsq
  by_cases h1 : u - 1 = 0
  · exact Or.inl (sub_eq_zero.mp h1)
  · right
    obtain ⟨w, _, hwL⟩ := exists_hodgeEnd_inv_of_ne_zero hV (u - 1) h1
    have h2 : u + 1 = 0 := by
      have := congrArg (fun t ↦ w * t) hfac
      simpa [← mul_assoc, hwL] using this
    exact eq_neg_of_add_eq_zero_left h2

/-- **RM K3 Isometry Subalgebra Collapse**: Under trivial Rosati involution (RM type), the
`ℚ`-subalgebra generated by ALL Hodge isometries is strictly `⊥` (`ℚ · 1`), showing formally why
Buskin's isometry theorem alone CANNOT solve Real Multiplication K3 surfaces! -/
theorem rm_isometry_subalgebra_eq_bot {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (hV : PureHodgeStructure.IsSimple V.toPureHodgeStructure)
    (hRM : ∀ φ : HodgeEndSubalgebra V.toPureHodgeStructure, rosatiAdjoint V φ = φ) :
    Algebra.adjoin ℚ
      {u : HodgeEndSubalgebra V.toPureHodgeStructure |
        IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u)} = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [Algebra.adjoin_le_iff]
  intro u hu
  rcases rm_isometries_eq_pm_one V hV hRM u hu with rfl | rfl
  · exact (⊥ : Subalgebra ℚ (HodgeEndSubalgebra V.toPureHodgeStructure)).one_mem
  · exact (⊥ : Subalgebra ℚ (HodgeEndSubalgebra V.toPureHodgeStructure)).neg_mem
      (⊥ : Subalgebra ℚ (HodgeEndSubalgebra V.toPureHodgeStructure)).one_mem

end HodgeConjecture.Research
