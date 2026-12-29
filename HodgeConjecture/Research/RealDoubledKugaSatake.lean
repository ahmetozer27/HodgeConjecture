/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.CayleySpinAbsorption

/-!
# Track 1: Real-Coefficient Base-Change of Doubled Kuga–Satake `J_+` & Irrational RM Eigenvalues

For a general degree-`m` totally real multiplication (RM) field `F ↪ ℝ` (`m ≥ 2`, e.g.,
`F = ℚ(√d)` or a cubic/quartic totally real number field), a self-adjoint RM generator `φ ∈ F` acts
on the transcendental 2-plane `(H^{2,0} ⊕ H^{0,2})_ℝ = ℝ · e₁ ⊕ ℝ · e₂` by an **irrational real
eigenvalue `μ = σ(φ) ∈ ℝ`** rather than a rational number `μ ∈ ℚ`.

This file bridges the rational even Clifford algebra `Cl⁺(V ⊕ V)` to its realification
`ℝ ⊗[ℚ] Cl⁺(V ⊕ V)` and proves (with zero `sorry`):
1. **Exact `AlmostComplexStructure` on the Real Doubled Kuga–Satake Summand `ℝ ⊗[ℚ] M_+`
   (`doubledSummandAlmostComplex`, `doubledSummand_isCompl_V10_V01`)**:
   Base-changing `L_{J_+}` on `M_+` to `ℝ ⊗[ℚ] M_+` satisfies `J² = -id` and yields the canonical
   weight-1 Hodge decomposition `(M_+)_ℂ = V^{1,0} ⊕ V^{0,1}`!
2. **Real-Eigenvalue Cayley–Spin Scalar Absorption over `ℝ` (`realCayleySpinLeftOp`,
   `realCayleySpinLeftOp_scalar_absorption`)**:
   For **ANY real eigenvalue `μ ∈ ℝ`** (rational or irrational of arbitrary RM degree `m`!),
   the real Cayley–Spin left-multiplication operator
   `𝓛_Σ(μ) := id - μ • (L_K)_ℝ + μ² • (L_{B₁B₂})_ℝ` on `ℝ ⊗[ℚ] Cl⁺(V ⊕ V)` satisfies:
   - `𝓛_Σ(μ) ∘ (L_{J_+})_ℝ = (1 + μ²) • (L_{J_+})_ℝ = (L_{J_+})_ℝ ∘ 𝓛_Σ(μ)`,
   - `𝓛_Σ(μ) ∘ (L_{P_+})_ℝ = (1 + μ²) • (L_{P_+})_ℝ = (L_{P_+})_ℝ ∘ 𝓛_Σ(μ)`,
   with `1 + μ² > 0` in `ℝ` for every `μ ∈ ℝ`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.ComplexGeometry

-- === SECTION 1: Canonical AlmostComplexStructure and V^{1,0} ⊕ V^{0,1} Decomposition on M_+ ⊗ ℝ ===

/-- Left multiplication by `J_+` restricted to a `ℚ`-linear endomorphism of the doubled Kuga–Satake
summand `M_+ = doubledKugaSatakeSummand P`. -/
def doubledSummandLeftJPlus {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) : Module.End ℚ (doubledKugaSatakeSummand P) where
  toFun x := ⟨doubledJPlus P * x.val, (doubledSummand_JPlus_sq P x.val x.property).1⟩
  map_add' x y := Subtype.ext (mul_add (doubledJPlus P) x.val y.val)
  map_smul' q x := Subtype.ext (Algebra.mul_smul_comm q (doubledJPlus P) x.val)

/-- On the doubled Kuga–Satake summand `M_+`, `(doubledSummandLeftJPlus P)² = -id`. -/
theorem doubledSummandLeftJPlus_sq {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    (doubledSummandLeftJPlus P).comp (doubledSummandLeftJPlus P) = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (doubledSummand_JPlus_sq P x.val x.property).2

/-- **Doubled Kuga–Satake Almost Complex Structure** on the realification `ℝ ⊗[ℚ] M_+`:
base-changing `doubledSummandLeftJPlus P` to `ℝ` yields an exact Mathlib `AlmostComplexStructure`
(`J² = -id`)! -/
def doubledSummandAlmostComplex {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    AlmostComplexStructure (TensorProduct ℚ ℝ (doubledKugaSatakeSummand P)) where
  J := (doubledSummandLeftJPlus P).baseChange ℝ
  J_sq := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.neg_apply,
        LinearMap.id_apply]
      have hsq := LinearMap.congr_fun (doubledSummandLeftJPlus_sq P) a
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hsq
      rw [hsq, TensorProduct.tmul_neg]
    | add u v hu hv =>
      simp only [map_add, LinearMap.neg_apply, LinearMap.id_apply] at hu hv ⊢
      rw [hu, hv]

/-- **Weight-1 Hodge Decomposition of the Doubled Kuga–Satake Summand `M_+`**:
The complexified summand `(ℝ ⊗[ℚ] M_+)_ℂ` splits as `V^{1,0} ⊕ V^{0,1}` under `J_+`! -/
theorem doubledSummand_isCompl_V10_V01 {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    IsCompl (doubledSummandAlmostComplex P).V10 (doubledSummandAlmostComplex P).V01 :=
  (doubledSummandAlmostComplex P).isCompl_V10_V01

-- === SECTION 2: Scalar Absorption Theorem for Irrational Real RM Eigenvalues (μ ∈ ℝ) ===

/-- Left multiplication by any element `a ∈ Cl⁺(V ⊕ V)` as a `ℚ`-linear endomorphism. -/
def evenCliffordLeftMul {k : ℤ} {W : PolarizedHodgeStructure k}
    (a : PolarizedEvenClifford W) : Module.End ℚ (PolarizedEvenClifford W) where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' q x := Algebra.mul_smul_comm q a x

/-- `evenCliffordLeftMul` is a homomorphism with respect to multiplication:
`L_a ∘ L_b = L_{a * b}`. -/
lemma evenCliffordLeftMul_comp {k : ℤ} {W : PolarizedHodgeStructure k}
    (a b : PolarizedEvenClifford W) :
    (evenCliffordLeftMul a).comp (evenCliffordLeftMul b) = evenCliffordLeftMul (a * b) := by
  apply LinearMap.ext
  intro x
  change a * (b * x) = (a * b) * x
  rw [mul_assoc]

/-- Base-changed `ℝ`-linear left multiplication `(L_a)_ℝ` on `ℝ ⊗[ℚ] Cl⁺(V ⊕ V)`. -/
def realEvenCliffordLeftMul {k : ℤ} {W : PolarizedHodgeStructure k}
    (a : PolarizedEvenClifford W) :
    Module.End ℝ (TensorProduct ℚ ℝ (PolarizedEvenClifford W)) :=
  (evenCliffordLeftMul a).baseChange ℝ

/-- Base-changed left multiplication preserves composition:
`(L_a)_ℝ ∘ (L_b)_ℝ = (L_{a * b})_ℝ`. -/
lemma realEvenCliffordLeftMul_comp {k : ℤ} {W : PolarizedHodgeStructure k}
    (a b : PolarizedEvenClifford W) :
    (realEvenCliffordLeftMul a).comp (realEvenCliffordLeftMul b) =
      realEvenCliffordLeftMul (a * b) := by
  dsimp [realEvenCliffordLeftMul]
  rw [← LinearMap.baseChange_comp, evenCliffordLeftMul_comp]

/-- `(L_0)_ℝ = 0`. -/
lemma realEvenCliffordLeftMul_zero {k : ℤ} {W : PolarizedHodgeStructure k} :
    realEvenCliffordLeftMul (0 : PolarizedEvenClifford W) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    change r ⊗ₜ[ℚ] ((0 : PolarizedEvenClifford W) * a) = 0
    rw [zero_mul, TensorProduct.tmul_zero]
  | add u v hu hv =>
    simp only [LinearMap.zero_apply] at hu hv ⊢
    rw [map_add, hu, hv, add_zero]

/-- **Real-Eigenvalue Cayley–Spin Left Operator `𝓛_Σ(μ)` for ANY `μ ∈ ℝ`**
(including irrational real algebraic RM eigenvalues `μ = √d, ∛2, ...` of arbitrary degree `m`!):
`𝓛_Σ(μ) := id - μ • (L_K)_ℝ + μ² • (L_{B₁ * B₂})_ℝ` on `ℝ ⊗[ℚ] Cl⁺(V ⊕ V)`. -/
def realCayleySpinLeftOp {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℝ) :
    Module.End ℝ (TensorProduct ℚ ℝ (PolarizedEvenClifford (polarizedDirectSum V V))) :=
  LinearMap.id - μ • realEvenCliffordLeftMul (doubledK P) +
    (μ ^ 2) • realEvenCliffordLeftMul (doubledB1 P * doubledB2 P)

/-- **IRRATIONAL REAL RM EIGENVALUE SCALAR ABSORPTION THEOREM**:
For **EVERY real number `μ ∈ ℝ`** (rational or irrational algebraic of ANY RM degree `m`!), the
real Cayley–Spin operator `𝓛_Σ(μ)` on `ℝ ⊗[ℚ] Cl⁺(V ⊕ V)` commutes with `(L_{J_+})_ℝ` and
`(L_{P_+})_ℝ` and absorbs into the **strictly positive real scalar `1 + μ² > 0`**:
1. `0 < 1 + μ²`,
2. `𝓛_Σ(μ) ∘ (L_{J_+})_ℝ = (1 + μ²) • (L_{J_+})_ℝ = (L_{J_+})_ℝ ∘ 𝓛_Σ(μ)`,
3. `𝓛_Σ(μ) ∘ (L_{P_+})_ℝ = (1 + μ²) • (L_{P_+})_ℝ = (L_{P_+})_ℝ ∘ 𝓛_Σ(μ)`! -/
theorem realCayleySpinLeftOp_scalar_absorption {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℝ) :
    0 < 1 + μ ^ 2 ∧
    (realCayleySpinLeftOp P μ).comp (realEvenCliffordLeftMul (doubledJPlus P)) =
      (1 + μ ^ 2) • realEvenCliffordLeftMul (doubledJPlus P) ∧
    (realEvenCliffordLeftMul (doubledJPlus P)).comp (realCayleySpinLeftOp P μ) =
      (1 + μ ^ 2) • realEvenCliffordLeftMul (doubledJPlus P) ∧
    (realCayleySpinLeftOp P μ).comp (realEvenCliffordLeftMul (doubledIdempotent P)) =
      (1 + μ ^ 2) • realEvenCliffordLeftMul (doubledIdempotent P) ∧
    (realEvenCliffordLeftMul (doubledIdempotent P)).comp (realCayleySpinLeftOp P μ) =
      (1 + μ ^ 2) • realEvenCliffordLeftMul (doubledIdempotent P) := by
  obtain ⟨hKJL, hKJR, hKPL, hKPR⟩ := doubledK_annihilates_JPlus_and_idempotent P
  obtain ⟨hBPL, hBPR, hBJL, hBJR⟩ := doubledB1B2_mul_idempotent_and_JPlus P
  have hpos : 0 < 1 + μ ^ 2 := by positivity
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · dsimp [realCayleySpinLeftOp]
    rw [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.smul_comp,
      LinearMap.smul_comp, realEvenCliffordLeftMul_comp, realEvenCliffordLeftMul_comp,
      hKJL, hBJL, realEvenCliffordLeftMul_zero, smul_zero, sub_zero, add_smul, one_smul]
  · dsimp [realCayleySpinLeftOp]
    rw [LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_smul,
      LinearMap.comp_smul, realEvenCliffordLeftMul_comp, realEvenCliffordLeftMul_comp,
      hKJR, hBJR, realEvenCliffordLeftMul_zero, smul_zero, sub_zero, add_smul, one_smul]
  · dsimp [realCayleySpinLeftOp]
    rw [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.smul_comp,
      LinearMap.smul_comp, realEvenCliffordLeftMul_comp, realEvenCliffordLeftMul_comp,
      hKPL, hBPL, realEvenCliffordLeftMul_zero, smul_zero, sub_zero, add_smul, one_smul]
  · dsimp [realCayleySpinLeftOp]
    rw [LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_smul,
      LinearMap.comp_smul, realEvenCliffordLeftMul_comp, realEvenCliffordLeftMul_comp,
      hKPR, hBPR, realEvenCliffordLeftMul_zero, smul_zero, sub_zero, add_smul, one_smul]

end HodgeConjecture.Research
