/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge
public import HodgeConjecture.Research.NormalFunctionSingularityBridge

/-!
# Phase 27A: Primitive Hodge–Riemann Definite Sign Index and Universal Upper-Half Bertini Reduction
# (`PrimitiveIndexAndBertiniReduction`)

This module extends the results of Phase 25A (`CanonicalHardLefschetz`), Phase 26B (`BertiniAndLowDimHodge`), and Phase 26C
(`NormalFunctionSingularityBridge`) to all dimensions and codimensions, sharply narrowing the general
`ClayMillenniumHodgeConjecture` target:

1. **Universal Even-Dimensional Primitive Hodge–Riemann Definite Sign Index
   (`primitive_hodgeClasses_poincareSelfPairing_pos`)**:
   For every smooth complex projective `2m`-fold `X / Spec ℂ` and every nonzero primitive middle Hodge
   class `γ ∈ P^{2m}(X, ℚ) ∩ Hdg^m(X)`,
   $$0 < (-1)^m \cdot \langle \gamma, \gamma \rangle_X.$$
   In particular, on every 4-fold (`m = 2`) the self-intersection is strictly positive (`0 < ⟨γ, γ⟩_X`), `γ = 0` if and
   only if `⟨γ, γ⟩_X = 0`, and every `W ≤ P^{2m}(X) ∩ Hdg^m(X)` splits via its orthogonal complement.
2. **Bertini Hyperplane Injectivity (`bertini_pullback_injective_of_lt_dim`)**:
   By Hard Lefschetz + the Gysin projection formula (without Morse theory, in 3 lines), for every
   `i : Y^{d'} ⟶ X^{d'+1}` (`i_*(1_Y) = H`) and every `k ≤ d'`, `i^* : H^k(X, ℚ) → H^k(Y, ℚ)` is
   injective.
3. **Universal Upper-Half Collapse (`satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle`) and
   Surface Classes in All Dimensions (`surfaceClasses_allDims_of_fourfold_hodge`)**:
   If the middle-codimension Hodge Conjecture `HC(2q, q)` holds for `(2q)`-folds for a fixed `q : ℕ`,
   then `HC(d, d - q)` holds unconditionally in **ALL** dimensions `d ≥ 2q`! In particular, for `q = 2`:
   **Hodge Conjecture on 4-folds $\implies$ all algebraic surface classes (`p = d - 2`) in ALL dimensions `d ≥ 4`
   hold unconditionally!**
4. **Lower-Half Open Core Reduction
   (`clayMillennium_of_lowerHalf_normalFunctionSingularityDetection`)**:
   The open Clay Millennium triangle (`4 ≤ d, 2 ≤ p ≤ d - 2`) is cut in half, reducing the full
   `ClayMillenniumHodgeConjecture` exclusively to the **lower half (`4 ≤ d ∧ 2 ≤ p ∧ 2 * p ≤ d`)** and, on the middle
   line (`2 * p = d`), exclusively to **primitive classes**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Statement
  HodgeConjecture.Research
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Universal Even-Dimensional Primitive Hodge–Riemann Definite Sign Index ===

section PrimitiveHodgeRiemannIndex

/-- Exact parity identity: `(-1 : ℚ) ^ (2 * m * (2 * m - 1) / 2) = (-1 : ℚ) ^ m` for every
`m : ℕ`. -/
private lemma neg_one_pow_two_mul_pred_div_two (m : ℕ) :
    (-1 : ℚ) ^ (2 * m * (2 * m - 1) / 2) = (-1 : ℚ) ^ m := by
  rcases m with _ | m'
  · simp
  · have hdiv : 2 * (m' + 1) * (2 * (m' + 1) - 1) / 2 = (2 * m' + 1) * (m' + 1) := by
      have h1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      rw [h1]
      have h2 : 2 * (m' + 1) * (2 * m' + 1) = 2 * ((2 * m' + 1) * (m' + 1)) := by ring
      rw [h2, Nat.mul_div_right _ (by omega)]
    rw [hdiv, pow_mul]
    have hodd : (-1 : ℚ) ^ (2 * m' + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hodd]

/-- **Canonical Symmetric Middle-Degree Rational Poincaré Pairing
(`smoothProjective_middlePairing`)**:
For any smooth projective `2m`-fold `X / Spec ℂ`, pairs `x, y ∈ H^{2m}(X(ℂ), ℚ)` via
`⟨x, y⟩_X := traceTop(x ⌣ y) ∈ ℚ` without arithmetic subtraction casts `2 * m - m`. -/
def smoothProjective_middlePairing {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) →ₗ[ℚ] ℚ where
  toFun x :=
    { toFun := fun y ↦
        smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
          (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) x y))
      map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r y ↦ by rw [map_smul, map_smul, map_smul]; rfl }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
          (x₁ + x₂) y)) = _
    rw [map_add, LinearMap.add_apply, map_add, map_add]
    rfl
  map_smul' r x := LinearMap.ext fun y ↦ by
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
          (r • x) y)) = _
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]
    rfl

/-- On fourfolds (`m = 2`), `smoothProjective_middlePairing` coincides identically with
`smoothProjective_poincareFunctional (d := 4) (p := 2)`. -/
theorem smoothProjective_middlePairing_fourfold_eq {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) x y =
      smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX) (by omega : 2 ≤ 4) x y := by
  rw [smoothProjective_poincareFunctional_apply]
  rfl

/-- **UNCONDITIONAL EVEN-DIMENSIONAL PRIMITIVE HODGE–RIEMANN DEFINITENESS THEOREM
(`primitive_hodgeClasses_poincareSelfPairing_pos`)**:
For **EVERY** smooth complex projective `2m`-fold `X / Spec ℂ` (`d = 2 * m`) with projective
embedding `e`, and **EVERY** nonzero primitive middle rational Hodge class
`γ ∈ P^{2m}(X, ℚ) ∩ Hdg^m(X)` (`γ ≠ 0`), the signed Poincaré self-intersection is **STRICTLY
POSITIVE**:
$$0 < (-1)^m \cdot \langle \gamma, \gamma \rangle_X \in \mathbb{Q}.$$ -/
theorem primitive_hodgeClasses_poincareSelfPairing_pos {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hprim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m))
    (hhdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hne : γ ≠ 0) :
    0 < (-1 : ℚ) ^ m * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ γ := by
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
    (le_rfl : 2 * m ≤ 2 * m)
  let Vp := W.toPureHodgeStructure
  let P_prim : Polarization Vp :=
    smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
  let x : Vp.carrier := ⟨γ, hprim⟩
  let u : Complexification Vp.carrier := complexificationMap Vp.carrier x
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hx0 : x = 0 :=
      complexificationMap_injective (V := Vp.carrier) (hu0.trans (map_zero _).symm)
    exact hne (congrArg Subtype.val hx0)
  have hu_mem : u ∈ Vp.hodgePiece (m : ℤ) := by
    change LinearMap.baseChange ℂ W.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] x) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
        (2 * m)).hodgePiece (m : ℤ)
    rw [LinearMap.baseChange_tmul]
    exact hhdg
  have hweil : Vp.weilOperator u = u := by
    rw [Vp.weilOperator_apply_of_mem hu_mem]
    have hexp : 2 * (m : ℤ) - ((2 * m : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hexp, zpow_zero, one_smul]
  have hconj : complexificationConj Vp.carrier u = u := by
    change complexificationConj Vp.carrier ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] x
    simp [complexificationConj]
  have hpos_real : 0 < (complexifyBilinForm P_prim.form (Vp.weilOperator u)
      (complexificationConj Vp.carrier u)).re :=
    P_prim.hodgeRiemann_pos u hu_ne
  rw [hweil, hconj] at hpos_real
  have hcf_eq : complexifyBilinForm P_prim.form u u = ((P_prim.form x x : ℚ) : ℂ) := by
    change complexifyBilinForm P_prim.form ((1 : ℂ) ⊗ₜ[ℚ] x) ((1 : ℂ) ⊗ₜ[ℚ] x) = _
    rw [complexifyBilinForm_tmul]
    simp
  rw [hcf_eq] at hpos_real
  have hre : (((P_prim.form x x : ℚ) : ℂ)).re = (P_prim.form x x : ℝ) := by simp
  rw [hre] at hpos_real
  have hpos_q : 0 < P_prim.form x x := Rat.cast_pos.mp hpos_real
  -- Identify `P_prim.form x x` with `(-1)^m * ⟨γ, γ⟩_X`!
  have hform_eq : P_prim.form x x =
      (-1 : ℚ) ^ m * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ γ := by
    change (-1 : ℚ) ^ (2 * m * (2 * m - 1) / 2) *
        smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
          (cohomCast (by omega : 2 * m + (2 * m + 2 * (2 * m - 2 * m)) = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m)
              (2 * m + 2 * (2 * m - 2 * m)) γ
              (e.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m) γ))) = _
    rw [neg_one_pow_two_mul_pred_div_two m]
    congr 1
    have hL0 : ∀ {r : ℕ} (hr : r = 0),
        cohomCast (by omega : 2 * m + (2 * m + 2 * r) = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m + 2 * r)
              γ (e.canonicalLefschetzPowGeneral (2 * m) r γ)) =
          cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
              γ γ) := by
      rintro _ rfl; rfl
    exact congrArg (smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX))
      (hL0 (Nat.sub_self (2 * m)))
  rwa [← hform_eq]

/-- **FOURFOLD POSITIVE-DEFINITE SELF-INTERSECTION COROLLARY
(`fourfold_primitive_selfIntersection_pos`)**:
On **EVERY** smooth complex projective fourfold `X / Spec ℂ` (`d = 4`), EVERY nonzero primitive
middle Hodge class `γ ∈ P⁴(X, ℚ) ∩ Hdg²(X)` satisfies **`0 < ⟨γ, γ⟩_X`**! -/
theorem fourfold_primitive_selfIntersection_pos {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hprim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4))
    (hhdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses)
    (hne : γ ≠ 0) :
    0 < smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX)
      (by omega : 2 ≤ 4) γ γ := by
  have hgen : ∀ (d : ℕ) (hd : d = 2 * 2) [SmoothOfRelativeDimension d toSpecX]
      (γ' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * 2)),
      cohomCast hd.symm γ' ∈
        smoothProjective_rationalPrimitiveSubspace (d := d) e (le_rfl : d ≤ d) →
      γ' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) 2).hodgeClasses →
      γ' ≠ 0 →
      0 < smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecX)
        (by omega : 2 ≤ d) γ' (cohomCast (by omega : 2 * 2 = 2 * (d - 2)) γ') := by
    rintro _ rfl _ γ' hp' hh' hne'
    change γ' ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * 2) e
      (le_rfl : 2 * 2 ≤ 2 * 2) at hp'
    have h := primitive_hodgeClasses_poincareSelfPairing_pos (m := 2) e hp' hh' hne'
    have h1 : (-1 : ℚ) ^ 2 = 1 := by norm_num
    rw [h1, one_mul] at h
    have hEq : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) γ' γ' =
        smoothProjective_poincareFunctional (d := 2 * 2) (toSpecC := toSpecX)
          (by omega : 2 ≤ 2 * 2) γ' (cohomCast rfl γ') := by
      rw [smoothProjective_poincareFunctional_apply]
      rfl
    rwa [hEq] at h
  exact hgen 4 rfl γ hprim hhdg hne

/-- **EXACT SELF-INTERSECTION VANISHING CRITERION
(`primitive_hodgeClasses_eq_zero_iff_selfPairing`)**:
On **EVERY** smooth complex projective `2m`-fold `X / Spec ℂ`, a primitive middle Hodge class
`γ ∈ P^{2m}(X, ℚ) ∩ Hdg^m(X)` equals `0` **IF AND ONLY IF** its Poincaré self-intersection vanishes
(`⟨γ, γ⟩_X = 0`)! -/
theorem primitive_hodgeClasses_eq_zero_iff_selfPairing {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hprim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m))
    (hhdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    γ = 0 ↔ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ γ = 0 := by
  constructor
  · rintro rfl
    exact map_zero _
  · intro h0
    by_contra hne
    have hpos := primitive_hodgeClasses_poincareSelfPairing_pos (m := m) e hprim hhdg hne
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- The primitive middle Hodge subspace `P^{2m}(X, ℚ) ∩ Hdg^m(X)` of a smooth projective
`2m`-fold `X / Spec ℂ`. -/
def primitiveMiddleHodgeSubspace {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
  smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) ⊓
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses

/-- The Poincaré-orthogonal complement of a subspace `W ≤ P^{2m}(X, ℚ) ∩ Hdg^m(X)` inside
`P^{2m}(X, ℚ) ∩ Hdg^m(X)`. -/
def primitiveMiddleHodgeOrtho {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (W : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e)) :
    Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e) where
  carrier := { γ | ∀ w ∈ W,
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val γ.val = 0 }
  add_mem' := fun {a b} ha hb w hw ↦ by
    change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val (a.val + b.val) = 0
    rw [map_add, ha w hw, hb w hw, add_zero]
  zero_mem' := fun w _ ↦ by
    change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val 0 = 0
    exact map_zero _
  smul_mem' := fun q {a} ha w hw ↦ by
    change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val (q • a.val) = 0
    rw [map_smul, ha w hw, smul_zero]

/-- **UNCONDITIONAL DEFINITE ORTHOGONAL SPLITTING OF `P^{2m}(X) ∩ Hdg^m(X)`
(`primitiveMiddleHodge_isCompl_ortho`)**:
Because the Poincaré pairing is strictly definite (`(-1)^m ⟨γ, γ⟩_X > 0`) on
`P^{2m}(X, ℚ) ∩ Hdg^m(X)`, **EVERY** `ℚ`-subspace `W ≤ P^{2m}(X) ∩ Hdg^m(X)` (including primitive
algebraic classes!) admits an exact orthogonal complement `IsCompl W W^⊥`! -/
theorem primitiveMiddleHodge_isCompl_ortho {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (W : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e)) :
    IsCompl W (primitiveMiddleHodgeOrtho (m := m) e W) := by
  let P := primitiveMiddleHodgeSubspace (m := m) e
  let W' := primitiveMiddleHodgeOrtho (m := m) e W
  have hdisj : Disjoint W W' := by
    rw [Submodule.disjoint_def]
    intro x hxW hxW'
    apply Subtype.ext
    exact (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e x.prop.1 x.prop.2).mpr
      (hxW' x hxW)
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  let Φ : P →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun x ↦
        { toFun := fun w ↦
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val.val x.val
          map_add' := fun w₁ w₂ ↦ by
            change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
              (w₁.val.val + w₂.val.val) x.val = _
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun q w ↦ by
            change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
              (q • w.val.val) x.val = _
            rw [map_smul, LinearMap.smul_apply]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun w ↦ by
        change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          w.val.val (x₁.val + x₂.val) = _
        exact map_add _ _ _
      map_smul' := fun q x ↦ LinearMap.ext fun w ↦ by
        change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          w.val.val (q • x.val) = _
        rw [map_smul]; rfl }
  have hker : LinearMap.ker Φ = W' := by
    ext x
    constructor
    · intro hx w hw
      exact LinearMap.congr_fun hx ⟨w, hw⟩
    · intro hx
      apply LinearMap.ext; rintro ⟨w, hw⟩
      exact hx w hw
  have hcodisj : Codisjoint W W' := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W W'
    have hinf0 : Module.finrank ℚ (W ⊓ W' : Submodule ℚ P) = 0 := by
      rw [hdisj.eq_bot, finrank_bot]
    rw [hinf0, add_zero] at hsup
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker] at hrk
    have hle_dual : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ W := by
      have h1 : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ (Module.Dual ℚ W) :=
        Submodule.finrank_le _
      rwa [Subspace.dual_finrank_eq] at h1
    have hle_top : Module.finrank ℚ (W ⊔ W' : Submodule ℚ P) ≤ Module.finrank ℚ P :=
      Submodule.finrank_le _
    dsimp only [P, W'] at hsup hrk hle_dual hle_top ⊢
    omega
  exact ⟨hdisj, hcodisj⟩

end PrimitiveHodgeRiemannIndex

-- === SECTION 2: Bertini Hyperplane Injectivity and Lefschetz Algebraicity Transfer ===

section BertiniInjectivityAndLefschetzTransfer

/-- **3-LINE BERTINI HYPERPLANE INJECTIVITY THEOREM (`bertini_pullback_injective_of_lt_dim`)**:
For **EVERY** smooth complex projective `(d' + 1)`-fold `X` with projective embedding `e`, EVERY
smooth projective `d'`-fold `i : Y ⟶ X` with `i_*(1_Y) = e.hyperplaneClass`, and EVERY degree
`k ≤ d'` (i.e. `k < dim X`), the rational pullback
$$i^* : H^k(X(\mathbb{C}), \mathbb{Q}) \longrightarrow H^k(Y(\mathbb{C}), \mathbb{Q})$$
is **INJECTIVE** — proved unconditionally in 3 lines purely from Hard Lefschetz + Gysin projection
formula, with ZERO Morse theory! -/
theorem bertini_pullback_injective_of_lt_dim {Y X : Scheme.{u}} {d' k : ℕ} (hk : k ≤ d')
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d' toSpecY] [SmoothOfRelativeDimension (d' + 1) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY)
    (hfund : smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) = e.hyperplaneClass) :
    Function.Injective (smoothProjective_pullback (d₁ := d') (d₂ := d' + 1) i hi k) := by
  rw [injective_iff_map_eq_zero]
  intro α hpb0
  -- Projection formula: `H ⌣ α = i_*(1_Y) ⌣ α = i_*(1_Y ⌣ i^* α) = 0`!
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := d') (d₂ := d' + 1)
    (k₁ := 0) (k₂ := 2) (m := k) i hi (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) α
  rw [hfund, hpb0, map_zero, map_zero] at hproj
  have hcomm := smoothProjective_cup_comm (d := d' + 1) (toSpecC := toSpecX) e.hyperplaneClass α
  have hev : Even (2 * k) := ⟨k, by ring⟩
  rw [hev.neg_one_pow, one_smul, ← hproj] at hcomm
  have hLα : e.canonicalLefschetzOpGeneral k α = 0 := by
    have hback := congrArg (cohomCast (by omega : 2 + k = k + 2)) hcomm
    rw [cohomCast_comp, map_zero] at hback
    exact hback
  -- Apply `L_e^{d' - k}` to deduce `L_e^{(d' + 1) - k}(α) = 0`, hence `α = 0` by Hard Lefschetz!
  have hpow : e.canonicalLefschetzPowGeneral k ((d' + 1) - k) α = 0 := by
    have hsplit : ∀ {r : ℕ} (hr : (d' + 1) - k = r + 1),
        e.canonicalLefschetzPowGeneral k ((d' + 1) - k) α = 0 := by
      intro r hr
      rw [hr]
      have hsucc : ∀ (m : ℕ) (x : RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecX)) k),
          e.canonicalLefschetzPowGeneral k (m + 1) x =
            cohomCast (by omega : (k + 2) + 2 * m = k + 2 * (m + 1))
              (e.canonicalLefschetzPowGeneral (k + 2) m (e.canonicalLefschetzOpGeneral k x)) := by
        intro m
        induction m with
        | zero =>
          intro x; rfl
        | succ m' ih =>
          intro x
          change e.canonicalLefschetzOpGeneral (k + 2 * (m' + 1))
              (e.canonicalLefschetzPowGeneral k (m' + 1) x) =
            cohomCast (by omega : (k + 2) + 2 * (m' + 1) = k + 2 * (m' + 1 + 1))
              (e.canonicalLefschetzOpGeneral ((k + 2) + 2 * m')
                (e.canonicalLefschetzPowGeneral (k + 2) m' (e.canonicalLefschetzOpGeneral k x)))
          rw [ih x]
          have hcastOp : ∀ {a b : ℕ} (hab : a = b)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
              e.canonicalLefschetzOpGeneral b (cohomCast hab y) =
                cohomCast (by omega : a + 2 = b + 2) (e.canonicalLefschetzOpGeneral a y) := by
            rintro a _ rfl y; rfl
          exact hcastOp (by omega) _
      rw [hsucc r α, hLα, map_zero, map_zero]
    exact hsplit (by omega : (d' + 1) - k = (d' - k) + 1)
  exact (smoothProjective_hardLefschetz_bijective (d := d' + 1) e (k := k) (by omega)).1
    (hpow.trans (map_zero _).symm)

/-- **UNCONDITIONAL BERTINI–LEFSCHETZ ALGEBRAICITY TRANSFER
(`bertini_lefschetzStep_mem_algebraicClasses`)**:
For **EVERY** smooth complex projective `(d' + 1)`-fold `X` with projective embedding `e`, EVERY
smooth projective `d'`-fold `i : Y ⟶ X` with `i_*(1_Y) = e.hyperplaneClass`, and EVERY codimension
`p ≤ d'`: if `SatisfiesClayHodgeConjectureAt d' toSpecY p` holds on `Y`, then for **EVERY**
`α ∈ Hdg^p(X)`, its Lefschetz multiple `e.canonicalLefschetzStep p α = α ⌣ H` lies in
`canonicalAlgebraicClasses (d' + 1) toSpecX (p + 1)`! -/
theorem bertini_lefschetzStep_mem_algebraicClasses {Y X : Scheme.{u}} {d' p : ℕ} (hp : p ≤ d')
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d' toSpecY] [SmoothOfRelativeDimension (d' + 1) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY)
    (hfund : smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) = e.hyperplaneClass)
    (hY : SatisfiesClayHodgeConjectureAt d' toSpecY p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d' + 1)
      (toSpecC := toSpecX) p).hodgeClasses) :
    e.canonicalLefschetzStep p α ∈ canonicalAlgebraicClasses (d' + 1) toSpecX (p + 1) := by
  let iα := smoothProjective_pullback (d₁ := d') (d₂ := d' + 1) i hi (2 * p) α
  have hiα_hdg : iα ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d')
      (toSpecC := toSpecY) p).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := d') (d₂ := d' + 1) i hi p hα
  have hiα_alg : iα ∈ canonicalAlgebraicClasses d' toSpecY p := hY iα hiα_hdg
  have hpush_alg := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    (d_Y := d') (d_X := d' + 1) (q := p) (p_X := p + 1) i hi hp (by omega) (by omega) hiα_alg
  -- Show `i_*(i^* α) = H ⌣ α = α ⌣ H = e.canonicalLefschetzStep p α`!
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := d') (d₂ := d' + 1)
    (k₁ := 0) (k₂ := 2) (m := 2 * p) i hi (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) α
  rw [hfund] at hproj
  have hone : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * p)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) iα =
      cohomCast (by omega : 2 * p = 0 + 2 * p) iα := by
    have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecY)) (2 * p) iα
    have hback := congrArg (cohomCast (by omega : 2 * p = 0 + 2 * p)) h0
    rw [cohomCast_comp] at hback
    exact hback
  rw [show smoothProjective_pullback (d₁ := d') (d₂ := d' + 1) i hi (2 * p) α = iα from rfl,
    hone] at hproj
  have hcomm := smoothProjective_cup_comm (d := d' + 1) (toSpecC := toSpecX) e.hyperplaneClass α
  have hev : Even (2 * (2 * p)) := ⟨2 * p, by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  have hstep_eq : e.canonicalLefschetzStep p α =
      smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
        (by omega : 2 * p ≤ 2 * d') (by omega : 2 * (p + 1) ≤ 2 * (d' + 1)) (by omega) iα := by
    have h1 := congrArg (cohomCast (by omega : 2 + 2 * p = 2 * (p + 1))) hcomm
    rw [cohomCast_comp] at h1
    have h2 : cohomCast (by omega : 2 + 2 * p = 2 * (p + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 (2 * p)
          e.hyperplaneClass α) =
        cohomCast (by omega : 2 + 2 * p = 2 * (p + 1))
          (smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
            (by omega) (by omega) (by omega)
            (cohomCast (by omega : 2 * p = 0 + 2 * p) iα)) :=
      congrArg (cohomCast (by omega : 2 + 2 * p = 2 * (p + 1))) hproj.symm
    have hcast_push : ∀ {a b : ℕ} (ha : a = 2 * p) (hb : b = 2 * (p + 1))
        (h1a : a ≤ 2 * d') (h2b : b ≤ 2 * (d' + 1))
        (hdeg : 2 * d' - a = 2 * (d' + 1) - b) (u : RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecY)) a),
        cohomCast hb (smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
            h1a h2b hdeg u) =
          smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
            (by omega : 2 * p ≤ 2 * d') (by omega : 2 * (p + 1) ≤ 2 * (d' + 1)) (by omega)
            (cohomCast ha u) := by
      rintro _ _ rfl rfl h1a h2b hdeg u; rfl
    rw [hcast_push (by omega : 0 + 2 * p = 2 * p) (by omega : 2 + 2 * p = 2 * (p + 1)),
      cohomCast_comp] at h2
    exact h1.trans h2
  rw [hstep_eq]
  exact hpush_alg

end BertiniInjectivityAndLefschetzTransfer

-- === SECTION 3: Universal Upper-Half Collapse (`2p > d`) & Surface Classes (`p = d - 2`) ===

section UniversalUpperHalfCollapse

/-- **UNCONDITIONAL UPPER-HALF BERTINI–LEFSCHETZ COLLAPSE THEOREM
(`satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle`)**:
Fix ANY `q : ℕ`. If the **middle-dimensional Hodge Conjecture at codimension `q`** holds for EVERY
smooth complex projective `(2q)`-fold (`∀ W^{2q}, SatisfiesClayHodgeConjectureAt (2 * q) W q`),
then **`SatisfiesClayHodgeConjectureAt d toSpecX (d - q)`** holds **UNCONDITIONALLY** for **EVERY**
smooth complex projective variety `X / Spec ℂ` of **EVERY dimension `d ≥ 2 * q`**! -/
theorem satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle (q : ℕ)
    (hMid : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * q) toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt (2 * q) toSpecW q) :
    ∀ (r : ℕ) (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * q + r) toSpecX] [IsProjectiveOverSpecC toSpecX],
      SatisfiesClayHodgeConjectureAt (2 * q + r) toSpecX (q + r) := by
  intro r
  induction r with
  | zero =>
    intro X toSpecX _ _
    exact hMid X toSpecX
  | succ r' ih =>
    intro X toSpecX _ _
    refine satisfiesClayHodgeConjectureAt_of_irreducible (d := 2 * q + (r' + 1))
      (p := q + (r' + 1)) (toSpecC := toSpecX) ?_
    intro Z toSpecZ _ hprojZ _ α hα
    let e : ProjectiveEmbedding toSpecZ := Classical.choice hprojZ.exists_closedImmersion
    obtain ⟨Y, i, _, _, _, hi_fund⟩ :=
      exists_smooth_hyperplane_section_bertini (d' := 2 * q + r') (toSpecC := toSpecZ) e
    -- By Hard Lefschetz on Hodge classes, `L_e^{r' + 1} : Hdg^q(Z) ≃ Hdg^{q + r' + 1}(Z)`!
    have hbij := smoothProjective_hardLefschetz_hodgeClasses_bijective (d := 2 * q + (r' + 1))
      (toSpecC := toSpecZ) e (p := q) (by omega)
    have hα_cast_hdg : cohomCast (by omega : 2 * (q + (r' + 1)) = 2 * (2 * q + (r' + 1) - q)) α ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * q + (r' + 1))
          (toSpecC := toSpecZ) (2 * q + (r' + 1) - q)).hodgeClasses := by
      have haux : ∀ {a b : ℕ} (hab : a = b)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * a)),
          u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * q + (r' + 1))
            (toSpecC := toSpecZ) a).hodgeClasses →
          cohomCast (by omega : 2 * a = 2 * b) u ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * q + (r' + 1))
              (toSpecC := toSpecZ) b).hodgeClasses := by
        rintro a _ rfl u hu; exact hu
      exact haux (by omega : q + (r' + 1) = 2 * q + (r' + 1) - q) α hα
    obtain ⟨⟨β, hβ⟩, hLβ⟩ := hbij.2 ⟨_, hα_cast_hdg⟩
    have hα_eq : (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
          (2 * (q + (r' + 1)))) =
        cohomCast (by omega : 2 * (q + (2 * q + (r' + 1) - 2 * q)) = 2 * (q + (r' + 1)))
          (e.canonicalLefschetzPow q (2 * q + (r' + 1) - 2 * q) β) := by
      let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
          (2 * (q + (r' + 1))) := α
      have hval := congrArg (cohomCast (by omega : 2 * (2 * q + (r' + 1) - q) =
          2 * (q + (r' + 1)))) (congrArg Subtype.val hLβ)
      change cohomCast (by omega : 2 * (2 * q + (r' + 1) - q) = 2 * (q + (r' + 1)))
          (cohomCast (by omega : 2 * (q + (2 * q + (r' + 1) - 2 * q)) =
            2 * (2 * q + (r' + 1) - q))
            (e.canonicalLefschetzPow q (2 * q + (r' + 1) - 2 * q) β)) =
        cohomCast (by omega : 2 * (2 * q + (r' + 1) - q) = 2 * (q + (r' + 1)))
          (cohomCast (by omega : 2 * (q + (r' + 1)) = 2 * (2 * q + (r' + 1) - q)) α') at hval
      rw [cohomCast_comp, cohomCast_comp] at hval
      exact hval.symm
    let γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * (q + r')) :=
      e.canonicalLefschetzPow q r' β
    have hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * q + (r' + 1))
        (toSpecC := toSpecZ) (q + r')).hodgeClasses :=
      smoothProjective_canonicalLefschetzPow_mem_hodgePiece (d := 2 * q + (r' + 1)) e q r' hβ
    have hα_step : (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
          (2 * (q + (r' + 1)))) = e.canonicalLefschetzStep (q + r') γ := by
      rw [hα_eq]
      have haux : ∀ {s : ℕ} (hs : s = r' + 1),
          cohomCast (by omega : 2 * (q + s) = 2 * (q + (r' + 1)))
              (e.canonicalLefschetzPow q s β) =
            e.canonicalLefschetzStep (q + r') (e.canonicalLefschetzPow q r' β) := by
        rintro _ rfl; rfl
      exact haux (by omega : 2 * q + (r' + 1) - 2 * q = r' + 1)
    change (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
      (2 * (q + (r' + 1)))) ∈ canonicalAlgebraicClasses (2 * q + (r' + 1)) toSpecZ (q + (r' + 1))
    rw [hα_step]
    exact bertini_lefschetzStep_mem_algebraicClasses (d' := 2 * q + r') (p := q + r')
      (by omega) e i rfl hi_fund (ih Y (i ≫ toSpecZ)) hγ_hdg

/-- Clean `(d, p)`-indexed wrapper for `satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle`:
for ANY `d, p` with `p ≤ d` and `d < 2 * p`, the even-dimensional middle-codimension Hodge
Conjecture at `q = d - p` unconditionally implies `SatisfiesClayHodgeConjectureAt d toSpecX p`! -/
theorem satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle {X : Scheme.{u}} {d p : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hpd : p ≤ d) (hgt : d < 2 * p)
    (hMid : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * (d - p)) toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt (2 * (d - p)) toSpecW (d - p)) :
    SatisfiesClayHodgeConjectureAt d toSpecX p := by
  have hd_eq : 2 * (d - p) + (2 * p - d) = d := by omega
  have hp_eq : (d - p) + (2 * p - d) = p := by omega
  have haux : ∀ {d₁ p₁ : ℕ} (hd : d₁ = d) (hp : p₁ = p)
      [SmoothOfRelativeDimension d₁ toSpecX],
      SatisfiesClayHodgeConjectureAt d₁ toSpecX p₁ →
      SatisfiesClayHodgeConjectureAt d toSpecX p := by
    rintro _ _ rfl rfl _ h; exact h
  have hsm : SmoothOfRelativeDimension (2 * (d - p) + (2 * p - d)) toSpecX :=
    hd_eq.symm ▸ inferInstance
  exact haux hd_eq hp_eq
    (satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle (d - p) hMid (2 * p - d) X toSpecX)

/-- **ALL-DIMENSIONS SURFACE-CLASS REDUCTION (`surfaceClasses_allDims_of_fourfold_hodge`)**:
If the **Fourfold Hodge Conjecture** (`d = 4, p = 2`) holds for all smooth complex projective
fourfolds, then **`SatisfiesClayHodgeConjectureAt d toSpecX (d - 2)`** (ALL rational algebraic
surface classes!) holds **UNCONDITIONALLY** on **EVERY** smooth complex projective variety `X` of
**EVERY** dimension `d ≥ 4` (5-folds at `p = 3`, 6-folds at `p = 4`, ..., arbitrary `d`-folds at
`p = d - 2`)! -/
theorem surfaceClasses_allDims_of_fourfold_hodge
    (hFour : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt 4 toSpecW 2)
    {X : Scheme.{u}} (d : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX] (hd : 4 ≤ d) :
    SatisfiesClayHodgeConjectureAt d toSpecX (d - 2) := by
  by_cases hd4 : d = 4
  · subst hd4; exact hFour X toSpecX
  · refine satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle toSpecX (by omega)
      (by omega) ?_
    intro W toSpecW hsmW hprW
    have hq : d - (d - 2) = 2 := by omega
    have haux : ∀ {a : ℕ} (ha : a = 2) [SmoothOfRelativeDimension (2 * a) toSpecW],
        SatisfiesClayHodgeConjectureAt (2 * a) toSpecW a := by
      rintro _ rfl _; exact hFour W toSpecW
    exact haux hq

/-- Explicit 5-fold specialization: Fourfold Hodge (`d = 4, p = 2`) implies `p = 3` on EVERY
smooth complex projective fivefold! -/
theorem fivefold_codimThree_of_fourfold_hodge
    (hFour : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt 4 toSpecW 2)
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    SatisfiesClayHodgeConjectureAt 5 toSpecX 3 :=
  surfaceClasses_allDims_of_fourfold_hodge hFour 5 toSpecX (by omega)

/-- Explicit 6-fold specialization: Fourfold Hodge (`d = 4, p = 2`) implies `p = 4` on EVERY
smooth complex projective sixfold! -/
theorem sixfold_codimFour_of_fourfold_hodge
    (hFour : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt 4 toSpecW 2)
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 6 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    SatisfiesClayHodgeConjectureAt 6 toSpecX 4 :=
  surfaceClasses_allDims_of_fourfold_hodge hFour 6 toSpecX (by omega)

end UniversalUpperHalfCollapse

-- === SECTION 4: Lower-Half (`2 ≤ p ≤ d/2`) and Middle-Primitive Open Core Reduction ===

section LowerHalfOpenCoreReduction

/-- **LOWER-HALF + MIDDLE-PRIMITIVE NORMAL-FUNCTION SINGULARITY DETECTION
(`LowerHalfNormalFunctionSingularityDetection`)**:
Strictly sharper than `NormalFunctionSingularityDetection` (Phase 26C):
1. Cuts the open Clay Millennium triangle `(4 ≤ d, 2 ≤ p ≤ d - 2)` **IN HALF** to ONLY the lower
   half **`4 ≤ d ∧ 2 ≤ p ∧ 2 * p ≤ d`** (all upper-half cases `d < 2 * p` are discharged
   automatically via `satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle`!); AND
2. On the entire even-dimensional middle boundary `d = 2 * m, p = m`, restricts detection
   **STRICTLY TO PRIMITIVE MIDDLE HODGE CLASSES `γ ∈ P^{2m}(X) ∩ Hdg^m(X)`**! -/
def LowerHalfNormalFunctionSingularityDetection : Prop :=
  (∀ (X : Scheme.{u}) (d : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      (p : ℕ), 4 ≤ d → 2 ≤ p → 2 * p < d →
      ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d - p)),
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecX) (d - p)).hodgeClasses →
        (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
            [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
            (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
            d_Y < d → d - d_Y ≤ p →
            smoothProjective_pullback (d₁ := d_Y) (d₂ := d) f hi (2 * (d - p)) γ = 0) →
        γ = 0) ∧
  (∀ (X : Scheme.{u}) (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX],
      2 ≤ m →
      ∀ (e : ProjectiveEmbedding toSpecX)
        (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
        γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) →
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) m).hodgeClasses →
        (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
            [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
            (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
            m ≤ d_Y → d_Y < 2 * m →
            smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0) →
        γ = 0)

private lemma lh_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

private lemma lh_submodule_le_finset_sum_of_mem {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty i hi).elim
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact le_sup_left
    · exact le_trans (ih hit) le_sup_right

private lemma lh_pullback_eq_zero_of_ortho_gysinRange {Y X : Scheme.{u}} {d_Y d_X q p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hp : p ≤ d_X) (hdeg : d_Y - q = d_X - p)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d_X - p))}
    (hortho : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega) η) γ = 0) :
    smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ = 0 := by
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf a z) := by
    rintro a _ rfl z; rfl
  have hpair_zero : ∀ β : RationalSingularCohomology
      (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
        (by omega : 2 * q ≤ 2 * d_Y) β
        (cohomCast (by omega : 2 * (d_X - p) = 2 * d_Y - 2 * q)
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ)) = 0 := by
    intro β
    have h1 := hortho β
    rw [smoothProjective_poincareFunctional_apply,
      smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) f hf
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega),
      hpb_cast, cohomCast_comp] at h1
    exact h1
  have hsymm : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - q) ≤ 2 * d_Y)
      (cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ)) = 0 := by
    apply LinearMap.ext; intro u
    have hu := hpair_zero (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - q) = 2 * q) u)
    have hs := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY) hq
      (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - q) = 2 * q) u)
      (cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ))
    rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
      cohomCast_comp, cohomCast_comp, cohomCast_comp, lh_cohomCast_self] at hs
    rw [← hs]
    exact hu
  have h0_cast : cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
      (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ) = 0 :=
    smoothProjective_rationalPoincarePairing_nondegenerate (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - q) ≤ 2 * d_Y) (hsymm.trans (map_zero _).symm)
  have h0_back := congrArg (cohomCast (by omega : 2 * (d_Y - q) = 2 * (d_X - p))) h0_cast
  rw [cohomCast_comp, map_zero] at h0_back
  exact h0_back

private lemma lh_hodge_mem_gysinSpan_of_no_phantom {X : Scheme.{u}} {d p : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hle : p ≤ d)
    (hNoPh : ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d - p)),
      γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) (d - p)).hodgeClasses →
      (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
          (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
          d_Y < d → d - d_Y ≤ p →
          smoothProjective_pullback (d₁ := d_Y) (d₂ := d) f hi (2 * (d - p)) γ = 0) →
      γ = 0)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p))
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) p).hodgeClasses) :
    α ∈ Submodule.span ℚ
      (Set.ofPred fun β ↦
        ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
          (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : d_Y < d) (_ : d - d_Y ≤ p)
          (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * (p - (d - d_Y)))),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
            (by omega : 2 * (p - (d - d_Y)) ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d)
            (by omega) η = β) := by
  classical
  let GenSet : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
    Set.ofPred fun β ↦
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : d_Y < d) (_ : d - d_Y ≤ p)
        (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (p - (d - d_Y)))),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
          (by omega : 2 * (p - (d - d_Y)) ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d)
          (by omega) η = β
  let S : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
    Submodule.span ℚ GenSet
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
    smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecX) (2 * p)
  obtain ⟨F, hF_eq⟩ := IsNoetherian.noetherian S
  have hF_fin : ∀ x ∈ F, ∃ t : Finset
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)),
      (t : Set _) ⊆ GenSet ∧ x ∈ Submodule.span ℚ (t : Set _) := fun x hxF ↦ by
    have hxS : x ∈ Submodule.span ℚ GenSet := by
      have : x ∈ S := by rw [← hF_eq]; exact Submodule.subset_span hxF
      exact this
    rw [Submodule.mem_span_set] at hxS
    obtain ⟨c, hc_supp, hc_sum⟩ := hxS
    refine ⟨c.support, fun y hy ↦ hc_supp hy, ?_⟩
    rw [← hc_sum, Finsupp.sum]
    exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span hy)
  choose t_of ht_sub ht_mem using hF_fin
  let T : Finset (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
    F.attach.biUnion fun x ↦ t_of x.val x.prop
  have hT_sub : (T : Set _) ⊆ GenSet := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, _, hy_tx⟩
    exact ht_sub x.val x.prop hy_tx
  have hS_eq_spanT : S = Submodule.span ℚ (T : Set _) := by
    apply le_antisymm
    · rw [← hF_eq, Submodule.span_le]
      intro x hxF
      have hsub : t_of x hxF ⊆ T := fun y hy ↦
        Finset.mem_biUnion.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, hy⟩
      exact Submodule.span_mono (Finset.coe_subset.mpr hsub) (ht_mem x hxF)
    · exact Submodule.span_mono hT_sub
  have hprobe_ex : ∀ β : T,
      ∃ P : SmoothGysinProbe d toSpecX p,
        β.val ∈ P.gysinRange hle ∧ P.gysinRange hle ≤ S := by
    intro ⟨β, hβT⟩
    rcases hT_sub hβT with ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hdY, hcod, η, hη⟩
    let P : SmoothGysinProbe d toSpecX p :=
      { src := Y, dimSrc := d_Y, toSpecSrc := toSpecY, isSmoothSrc := hsm, isProjSrc := hpr,
        hom := f, comm := hi, codimSrc := p - (d - d_Y), hq := by omega, hdeg := by omega }
    refine ⟨P, ⟨η, hη⟩, ?_⟩
    rintro _ ⟨η', rfl⟩
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hdY, hcod, η', rfl⟩
  choose P_of hP_mem hP_le using hprobe_ex
  have hS_eq_sum : S = ∑ b ∈ T.attach, (P_of b).gysinRange hle := by
    apply le_antisymm
    · rw [hS_eq_spanT, Submodule.span_le]
      intro β hβT
      exact lh_submodule_le_finset_sum_of_mem
        (F := fun b ↦ (P_of b).gysinRange hle)
        (Finset.mem_attach T ⟨β, hβT⟩) (hP_mem ⟨β, hβT⟩)
    · have hsum_le : ∀ (t : Finset {x // x ∈ T}),
          (∑ b ∈ t, (P_of b).gysinRange hle) ≤ S := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact bot_le
        | @insert b₀ t' hb₀ ih_t =>
          rw [Finset.sum_insert hb₀, Submodule.add_eq_sup]
          exact sup_le (hP_le b₀) ih_t
      exact hsum_le T.attach
  change α ∈ S
  rw [hS_eq_sum, mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses hle T.attach P_of hα]
  intro γ hγ_hdg hγ_T
  have hγ_S : ∀ u ∈ S,
      smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecX) hle u γ = 0 := by
    intro u hu
    rw [hS_eq_sum] at hu
    have hrec : ∀ (t : Finset {x // x ∈ T}),
        (∀ b ∈ t, smoothProjective_pullback (d₁ := (P_of b).dimSrc) (d₂ := d)
          (P_of b).hom (P_of b).comm (2 * (d - p)) γ = 0) →
        ∀ v ∈ (∑ b ∈ t, (P_of b).gysinRange hle),
          smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecX) hle v γ = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _ v hv
        simp only [Finset.sum_empty] at hv
        rw [(Submodule.mem_bot ℚ).mp hv, map_zero, LinearMap.zero_apply]
      | @insert b₀ t' hb₀ ih_t =>
        intro ht v hv
        rw [Finset.sum_insert hb₀, Submodule.add_eq_sup, Submodule.mem_sup] at hv
        rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [map_add, LinearMap.add_apply]
        have h1 :=
          (mem_range_gysinPushforward_iff_ortho_ker_pullback (P_of b₀).hom (P_of b₀).comm
            (P_of b₀).hq hle (P_of b₀).hdeg v₁).mp hv₁ γ
            (ht b₀ (Finset.mem_insert_self b₀ t'))
        have h2 := ih_t (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)) v₂ hv₂
        rw [h1, h2, add_zero]
    exact hrec T.attach hγ_T u hu
  have hγ0 : γ = 0 := hNoPh γ hγ_hdg fun Y d_Y toSpecY _ _ f hi hdY hcod ↦
    lh_pullback_eq_zero_of_ortho_gysinRange f hi (q := p - (d - d_Y)) (p := p)
      (by omega) hle (by omega) fun η ↦
      hγ_S _ (Submodule.subset_span
        ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, hdY, hcod, η, rfl⟩)
  rw [hγ0, map_zero]

private lemma lh_canonicalPolarizationEven_nonempty {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    Nonempty (Polarization (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p)) := by
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p
  obtain ⟨e⟩ := (inferInstance : IsProjectiveOverSpecC toSpecC).exists_closedImmersion
  let P_raw := smoothProjective_canonicalPolarization (d := d) e (2 * p)
  refine ⟨{
    form := P_raw.form
    parity_symm := P_raw.parity_symm
    hodgeRiemann_ortho := fun r₁ r₂ hne u hu v hv ↦
      P_raw.hodgeRiemann_ortho r₁ r₂ hne u hu v hv
    hodgeRiemann_pos := fun u hu ↦ by
      have hweil : V.weilOperator u =
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
            (2 * p)).weilOperator u := by
        classical
        let H2 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * p)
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
          H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier)) (du r).prop]
        congr 2
      rw [hweil]; exact P_raw.hodgeRiemann_pos u hu }⟩

private lemma lh_hodge_decomp_in_finset_sum {p : ℕ}
    (V : PureHodgeStructure.{u} (2 * (p : ℤ))) (P : Polarization V)
    (s : Finset (HodgeSubstructure V)) :
    ∀ x : V.carrier, x ∈ V.hodgeClasses → x ∈ (∑ W ∈ s, W.toSubmodule) →
      ∃ g : HodgeSubstructure V → V.carrier,
        (∀ W ∈ s, g W ∈ W.toSubmodule ∧ g W ∈ V.hodgeClasses) ∧
        ∑ W ∈ s, g W = x := by
  classical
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
    have hdec_add : (DirectSum.decompose V.hodgePiece (a + b) r : Complexification V.carrier) =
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
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by rw [Finset.sum_empty, hx]⟩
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
        LinearMap.baseChange ℂ addMap y ∈ V.hodgePiece (r + ((p : ℤ) - (p : ℤ))) := by
      intro r y hy
      rw [sub_self, add_zero]
      change y ∈ _ ⊔ _ at hy
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [map_add]
      let subW₀ : W₀.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₀.toSubmodule.subtype
      let subUt : U_t.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := U_t.toSubmodule.subtype
      have hL : LinearMap.baseChange ℂ addMap
          (LinearMap.baseChange ℂ
            (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier) a) =
          LinearMap.baseChange ℂ subW₀ a := by
        have hc : addMap.comp (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
            U_t.toPureHodgeStructure.carrier) = subW₀ := by
          ext v; exact add_zero _
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
      have hR : LinearMap.baseChange ℂ addMap
          (LinearMap.baseChange ℂ
            (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier) b) =
          LinearMap.baseChange ℂ subUt b := by
        have hc : addMap.comp (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
            U_t.toPureHodgeStructure.carrier) = subUt := by
          ext v; exact zero_add _
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
      rw [hL, hR]
      exact Submodule.add_mem _ (ha : _ ∈ V.hodgePiece r) (hb : _ ∈ V.hodgePiece r)
    have hx_range : x ∈ LinearMap.range addMap := by
      rw [Submodule.add_eq_sup, ← hU_t, Submodule.mem_sup] at hx_mem
      rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    obtain ⟨⟨a, b⟩, hab_hdg, hab_eq⟩ :=
      exists_hodgeClass_of_mem_range_shift (V₁ := Vprod) (V₂ := V) Pprod addMap
        hadd_shift hx_hdg hx_range
    have ha_hdg : a.val ∈ V.hodgeClasses := by
      have hfst : LinearMap.baseChange ℂ
          (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
            U_t.toPureHodgeStructure.carrier)
          (complexificationMap Vprod.carrier (a, b)) =
          complexificationMap W₀.toPureHodgeStructure.carrier a := by
        change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] (a, b)) = (1 : ℂ) ⊗ₜ[ℚ] a
        rw [LinearMap.baseChange_tmul]; rfl
      have hmem_a : complexificationMap W₀.toPureHodgeStructure.carrier a ∈
          W₀.toPureHodgeStructure.hodgePiece (p : ℤ) := by
        rw [← hfst]
        have hmem : complexificationMap Vprod.carrier (a, b) ∈ Vprod.hodgePiece (p : ℤ) := hab_hdg
        change _ ∈ _ ⊔ _ at hmem
        rw [Submodule.mem_sup] at hmem
        rcases hmem with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩
        rw [← hEq, map_add]
        have h1 : LinearMap.baseChange ℂ
            (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier)
            (LinearMap.baseChange ℂ (LinearMap.inl ℚ _ _) u) = u := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier).comp (LinearMap.inl ℚ _ _) =
              LinearMap.id := by ext _; rfl
          rw [hc, LinearMap.baseChange_id, LinearMap.id_apply]
        have h2 : LinearMap.baseChange ℂ
            (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier)
            (LinearMap.baseChange ℂ (LinearMap.inr ℚ _ _) v) = 0 := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier).comp (LinearMap.inr ℚ _ _) = 0 := by
            ext _; rfl
          rw [hc]; simp
        rw [h1, h2, add_zero]; exact hu
      let a' : W₀.toSubmodule := a
      have hsub_a : LinearMap.baseChange ℂ W₀.toSubmodule.subtype
          (complexificationMap W₀.toPureHodgeStructure.carrier a) =
          complexificationMap V.carrier a.val := by
        change LinearMap.baseChange ℂ W₀.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] a') =
          (1 : ℂ) ⊗ₜ[ℚ] a'.val
        exact LinearMap.baseChange_tmul (R := ℚ) (A := ℂ) W₀.toSubmodule.subtype 1 a'
      change complexificationMap V.carrier a.val ∈ V.hodgePiece (p : ℤ)
      rw [← hsub_a]
      exact hmem_a
    have hb_hdg : b.val ∈ V.hodgeClasses := by
      have hba : b.val = x - a.val := eq_sub_of_add_eq' hab_eq
      rw [hba]
      exact V.hodgeClasses.sub_mem hx_hdg ha_hdg
    have hb_mem : b.val ∈ ∑ W ∈ t, W.toSubmodule := by
      rw [← hU_t]; exact b.prop
    obtain ⟨g_t, hg_t_mem, hg_t_sum⟩ := ih_s b.val hb_hdg hb_mem
    refine ⟨fun W ↦ if W = W₀ then a.val else g_t W, fun W hW ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hW with rfl | hWt
      · simp [a.prop, ha_hdg]
      · have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne, hg_t_mem W hWt]
    · rw [Finset.sum_insert hW₀]
      simp only [↓reduceIte]
      have hsum_t : ∑ W ∈ t, (if W = W₀ then a.val else g_t W) = ∑ W ∈ t, g_t W := by
        refine Finset.sum_congr rfl fun W hWt ↦ ?_
        have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne]
      rw [hsum_t, hg_t_sum]
      exact hab_eq

private lemma lh_middle_phantom_eq_zero_of_primitive {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [hprojX : IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hNoPrim : ∀ (e : ProjectiveEmbedding toSpecX)
        (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
      γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) →
      γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecX) m).hodgeClasses →
      (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
          (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
          m ≤ d_Y → d_Y < 2 * m →
          smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0) →
      γ = 0)
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hγ_kill : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
        d_Y < 2 * m → 2 * m - d_Y ≤ m →
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0) :
    γ = 0 := by
  obtain ⟨e⟩ := hprojX.exists_closedImmersion
  have hd_eq : (2 * m - 1) + 1 = 2 * m := by omega
  have hsm_succ : SmoothOfRelativeDimension ((2 * m - 1) + 1) toSpecX :=
    hd_eq.symm ▸ inferInstance
  obtain ⟨Y_b, i_b, _, hsm_b, hpr_b, hi_b_fund⟩ :=
    exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecX) e
  have hγ_pb : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := (2 * m - 1) + 1)
      i_b rfl ((2 * m - 1) + 1) (cohomCast hd_eq.symm γ) = 0 := by
    have hkill := hγ_kill Y_b (2 * m - 1) (i_b ≫ toSpecX) i_b rfl (by omega) (by omega)
    have haux : ∀ {d₂ : ℕ} (hd : d₂ = 2 * m) [SmoothOfRelativeDimension d₂ toSpecX],
        smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := d₂) i_b rfl d₂
          (cohomCast hd.symm γ) = 0 := by
      rintro _ rfl _; exact hkill
    exact haux hd_eq
  have hprim_cast := bertini_pullback_zero_implies_primitive (d' := 2 * m - 1) (by omega)
    e i_b rfl hi_b_fund hγ_pb
  have hprim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m) := by
    have haux : ∀ {d₂ : ℕ} (hd : d₂ = 2 * m) [SmoothOfRelativeDimension d₂ toSpecX],
        cohomCast hd.symm γ ∈ smoothProjective_rationalPrimitiveSubspace (d := d₂) e le_rfl →
        γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e le_rfl := by
      rintro _ rfl _ h; exact h
    exact haux hd_eq hprim_cast
  exact hNoPrim e γ hprim hγ_hdg fun Y d_Y toSpecY _ _ f hi hmY hdY ↦
    hγ_kill Y d_Y toSpecY f hi hdY (by omega)

/-- **UNCONDITIONAL LOWER-HALF + MIDDLE-PRIMITIVE MILLENNIUM REDUCTION
(`clayMillennium_of_lowerHalf_normalFunctionSingularityDetection`)**:
`LowerHalfNormalFunctionSingularityDetection.{u}` (restricted purely to the lower half
`4 ≤ d ∧ 2 ≤ p ∧ 2 * p ≤ d`, and strictly to primitive classes on the middle diagonal `d = 2m,
p = m`) implies the **FULL official zero-free-field `ClayMillenniumHodgeConjecture.{u}`** across
ALL dimensions `d` and ALL codimensions `p`! -/
theorem clayMillennium_of_lowerHalf_normalFunctionSingularityDetection
    (hLH : LowerHalfNormalFunctionSingularityDetection.{u}) :
    ClayMillenniumHodgeConjecture.{u} := by
  classical
  have hmain : ∀ (p : ℕ) (X : Scheme.{u}) (d : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX],
      SatisfiesClayHodgeConjectureAt d toSpecX p := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro X d toSpecX _ _
      by_cases hp0 : p = 0
      · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecX
      by_cases hp1 : p = 1
      · subst hp1; exact clay_lefschetz_one_one_unconditional d toSpecX
      by_cases hd3 : d ≤ 3
      · exact clayHodgeConjecture_of_dim_le_three_unconditional d toSpecX hd3 p
      by_cases hpgt : d < p
      · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecX hpgt
      by_cases hpeq : p = d
      · rw [hpeq]; exact satisfiesClayHodgeConjectureAt_dim d toSpecX
      by_cases hppred : p = d - 1
      · rw [hppred]
        exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional d toSpecX (by omega)
      -- Upper half `d < 2 * p`: discharged immediately via `ih` at `q = d - p < p` + Bertini!
      by_cases hupper : d < 2 * p
      · exact satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle toSpecX (by omega)
          hupper fun W toSpecW _ _ ↦ ih (d - p) (by omega) W (2 * (d - p)) toSpecW
      -- Now `4 ≤ d`, `2 ≤ p`, `2 * p ≤ d`! Reduce to irreducible `Z`!
      refine satisfiesClayHodgeConjectureAt_of_irreducible (d := d) (p := p)
        (toSpecC := toSpecX) ?_
      intro Z toSpecZ _ _ _
      have hle : p ≤ d := by omega
      have hNoPh : ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
            (2 * (d - p)),
          γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecZ) (d - p)).hodgeClasses →
          (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
              [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
              (f : Y ⟶ Z) (hi : f ≫ toSpecZ = toSpecY),
              d_Y < d → d - d_Y ≤ p →
              smoothProjective_pullback (d₁ := d_Y) (d₂ := d) f hi (2 * (d - p)) γ = 0) →
          γ = 0 := by
        by_cases hlt : 2 * p < d
        · exact hLH.1 Z d toSpecZ p (by omega) (by omega) hlt
        · have hd2p : d = 2 * p := by omega
          subst hd2p
          have hsub : 2 * p - p = p := by omega
          intro γ hγ_hdg hγ_kill
          have haux : ∀ {a : ℕ} (ha : a = p)
              (γ₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * a)),
              γ₀ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * p)
                (toSpecC := toSpecZ) a).hodgeClasses →
              (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
                  [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
                  (f : Y ⟶ Z) (hi : f ≫ toSpecZ = toSpecY),
                  d_Y < 2 * p → 2 * p - d_Y ≤ p →
                  smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * p) f hi (2 * a) γ₀ = 0) →
              γ₀ = 0 := by
            rintro a rfl γ₀ h0 hk0
            exact lh_middle_phantom_eq_zero_of_primitive (m := a) (by omega) toSpecZ
              (hLH.2 Z a toSpecZ (by omega)) γ₀ h0 hk0
          exact haux hsub γ hγ_hdg hγ_kill
      intro α hα
      let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * p) := α
      have hα_in_S := lh_hodge_mem_gysinSpan_of_no_phantom toSpecZ hle hNoPh α' hα
      rw [Submodule.mem_span_set] at hα_in_S
      obtain ⟨c, hc_supp, hc_sum⟩ := hα_in_S
      let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecZ) p
      obtain ⟨P_V⟩ := lh_canonicalPolarizationEven_nonempty (d := d) (toSpecC := toSpecZ) p
      have hgen_sub : ∀ β ∈ c.support,
          ∃ W : HodgeSubstructure V, β ∈ W.toSubmodule ∧
            ∀ x ∈ W.toSubmodule, x ∈ V.hodgeClasses →
              x ∈ canonicalAlgebraicClasses d toSpecZ p := by
        intro β hβ
        rcases hc_supp hβ with ⟨Y, d_Y, toSpecY, _, _, f, hi, hdY, hcod, η₀, hη₀⟩
        let q := p - (d - d_Y)
        have hq_lt : q < p := by omega
        have hq_le : q ≤ d_Y := by omega
        have hdeg_q : d_Y - q = d - p := by omega
        let gMap : (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
            (toSpecC := toSpecY) q).carrier →ₗ[ℚ] V.carrier :=
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
            (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d) (by omega)
        let W : HodgeSubstructure V :=
          hodgeSubstructure_range_of_shift gMap ((p : ℤ) - (q : ℤ))
            (fun r y hy ↦ by
              have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d_Y) (d₂ := d)
                f hi (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d) (by omega) r y hy
              have hidx : r + ((d : ℤ) - (d_Y : ℤ)) = r + ((p : ℤ) - (q : ℤ)) := by omega
              rwa [hidx] at h1)
        refine ⟨W, ⟨η₀, hη₀⟩, fun x hxW hx_hdg ↦ ?_⟩
        obtain ⟨η, hη_hdg, hη_eq⟩ :=
          smoothProjective_gysinPushforward_strict_hodgeClasses (d₁ := d_Y) (d₂ := d)
            (p₁ := q) (p₂ := p) f hi hq_le hle hdeg_q hx_hdg hxW
        have hη_alg : η ∈ canonicalAlgebraicClasses d_Y toSpecY q :=
          ih q hq_lt Y d_Y toSpecY η hη_hdg
        have hpush := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
          (d_Y := d_Y) (d_X := d) (q := q) (p_X := p) f hi hq_le hle hdeg_q hη_alg
        rwa [← hη_eq]
      choose W_of hW_mem hW_alg using hgen_sub
      let sW : Finset (HodgeSubstructure V) := c.support.attach.image fun b ↦ W_of b.val b.prop
      have hα_in_sW : (α : V.carrier) ∈ ∑ W ∈ sW, W.toSubmodule := by
        change α' ∈ ∑ W ∈ sW, W.toSubmodule
        rw [← hc_sum, Finsupp.sum]
        refine Submodule.sum_mem _ fun β hβ ↦ ?_
        refine Submodule.smul_mem _ (c β) ?_
        have hWβ : W_of β hβ ∈ sW := Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩
        exact lh_submodule_le_finset_sum_of_mem (F := fun W : HodgeSubstructure V ↦ W.toSubmodule)
          hWβ (hW_mem β hβ)
      obtain ⟨g, hg_mem, hg_sum⟩ := lh_hodge_decomp_in_finset_sum V P_V sW α hα hα_in_sW
      change (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * p)) ∈
        canonicalAlgebraicClasses d toSpecZ p
      rw [← hg_sum]
      refine Submodule.sum_mem _ fun W hWs ↦ ?_
      obtain ⟨⟨β, hβ⟩, _, rfl⟩ := Finset.mem_image.mp hWs
      exact hW_alg β hβ (g (W_of β hβ)) (hg_mem _ hWs).1 (hg_mem _ hWs).2
  intro X d toSpecX _ _ p
  exact hmain p X d toSpecX

end LowerHalfOpenCoreReduction

end HodgeConjecture.Cohomology
