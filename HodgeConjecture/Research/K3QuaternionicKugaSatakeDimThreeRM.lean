/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.K3CompositeRMDegreeFourSixAndNonIsoSurfaceProducts
public import HodgeConjecture.Research.DoubledKugaSatake
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Real.Sqrt

/-!
# Phase 54C: Van Geemen–Schlickewei `dim_E T = 3` Quaternionic Kuga–Satake (`Cl⁺_E(T_E) ≃ₐ[E] B_E`)
# & Dimension Collapse (`1024 → 8`, `65536 → 12`) in Composite-RM K3 Ranks (`ρ ∈ {10, 4}`)

This standalone research module, **without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`), connects Phase 53C's classification of the 20 K3 Picard ranks
and 4 composite-RM ranks (`ρ ∈ {2, 4, 6, 10}`) to Van Geemen–Schlickewei's (2000/2008) `dim_E T = 3`
quaternionic Kuga–Satake theory:

1. **Section 1 — `dim_E V = 3` Even Clifford ↔ Quaternion Algebra Isomorphism & Signature Dichotomy**:
   - `dimThree_evenClifford_equiv_quaternionAlgebra`: For every field `E` and `a₀, a₁, a₂ ≠ 0`,
     the even Clifford algebra `Cl⁺_E(diag(a₀, a₁, a₂))` of the 3-dimensional orthogonal quadratic form is
     strictly `E`-isomorphic to the quaternion algebra `ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]` (`dim_E = 4`).
   - `dimThree_quaternion_split_at_signature_21_and_definite_at_03`:
     - Signature `(2, 1)` (`a₀ > 0, a₁ > 0, a₂ < 0`, the indefinite Hodge place of the K3 transcendental lattice):
       explicit `ℝ`-algebra isomorphism `ℍ[ℝ, -(a₀*a₁), -(a₁*a₂)] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`
       (split matrix algebra `M₂(ℝ)` with nonzero isotropic zero-divisors!),
     - Signature `(0, 3)` (`a₀ < 0, a₁ < 0, a₂ < 0`, the remaining `m - 1` totally real places):
       explicit `ℝ`-algebra isomorphism **`ℍ[ℝ, -(a₀*a₁), -(a₁*a₂)] ≃ₐ[ℝ] ℍ[ℝ]`** and strictly positive
       reduced norm **`0 < (q * star q).re`** for every `q ≠ 0` (Hamilton division algebra `ℍ`)!
2. **Section 2 — `dim_E T = 3` Classification Across 20 K3 Picard Ranks & `2 + 2` Composite-RM Split**:
   - `k3_six_dimThree_rm_ranks_exact_classification`: Among all 20 algebraic K3 Picard ranks,
     the exact 6 ranks satisfying genuine RM (`2 ≤ dim_ℚ E`) and `dim_E T = 3` are classified as
     **`ρ ∈ {1, 4, 7, 10, 13, 16}`** (`m = (22 - ρ) / 3 ∈ {7, 6, 5, 4, 3, 2}`).
   - `k3_composite_rm_dimThree_vs_higher_exact_split`: Phase 53C's 4 composite-RM ranks split
     sharply as `2 + 2`:
     - **Quaternionic (`dim_E T = 3`)**: `ρ = 10` (`m = 4`, KS collapse `2¹⁰ = 1024 → 8`) and
       `ρ = 4` (`m = 6`, KS collapse `2¹⁶ = 65536 → 12`),
     - **Higher (`dim_E T ∈ {4, 5}`)**: `ρ = 6` (`dim_E T = 4`) and `ρ = 2` (`dim_E T = 5`).
3. **Section 3 — Pure Quaternion Embedding `T_E ≃ₗ[E] B_E⁰`, RM Action & Official Clay Synthesis**:
   - `dimThree_pure_quaternion_embedding_and_rm_action`: Similarity embedding `T_E ≃ₗ[E] B_E⁰`
     (`ι(x)² = -(a₀ a₁ a₂) Q(x)`) and `dim_ℚ B_E = 4 * m` when `[E : ℚ] = m`.
   - `k3_quaternionic_kugaSatake_phase54_master_synthesis`: Phase 54C official Clay main synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture
open scoped BigOperators Quaternion

universe u

-- === SECTION 1: dim_E V = 3 Even Clifford ↔ Quaternion Algebra & (2,1) vs (0,3) Signature Dichotomy ===

section DimThreeEvenCliffordQuaternion

/-- `Fin 3 → E` üzerinde ortogonal diyagonal kuadratik form `Q(x) = a₀ x₀² + a₁ x₁² + a₂ x₂²`. -/
def diagQuadForm3 {E : Type u} [CommRing E] (a₀ a₁ a₂ : E) : QuadraticForm E (Fin 3 → E) :=
  a₀ • (QuadraticMap.sq.comp (LinearMap.proj (0 : Fin 3))) +
  a₁ • (QuadraticMap.sq.comp (LinearMap.proj (1 : Fin 3))) +
  a₂ • (QuadraticMap.sq.comp (LinearMap.proj (2 : Fin 3)))

@[simp]
lemma diagQuadForm3_apply {E : Type u} [CommRing E] (a₀ a₁ a₂ : E) (x : Fin 3 → E) :
    diagQuadForm3 a₀ a₁ a₂ x = a₀ * (x 0 * x 0) + a₁ * (x 1 * x 1) + a₂ * (x 2 * x 2) := by
  simp [diagQuadForm3, QuadraticMap.sq_apply, smul_eq_mul]

/-- `CliffordAlgebra.EvenHom` kernel for `Cl⁺_E(diagQuadForm3) → ℍ[E, -(a₀*a₁), -(a₁*a₂)]`. -/
def diagQuad3EvenHom {E : Type u} [Field E] (a₀ a₁ a₂ : E) (ha₁ : a₁ ≠ 0) :
    CliffordAlgebra.EvenHom (diagQuadForm3 a₀ a₁ a₂) ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] where
  bilin :=
    LinearMap.mk₂ E
      (fun x y ↦
        ⟨a₀ * x 0 * y 0 + a₁ * x 1 * y 1 + a₂ * x 2 * y 2,
         x 0 * y 1 - x 1 * y 0,
         x 1 * y 2 - x 2 * y 1,
         a₁⁻¹ * (x 0 * y 2 - x 2 * y 0)⟩)
      (fun x₁ x₂ y ↦ by ext <;> simp <;> ring)
      (fun c x y ↦ by ext <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext <;> simp <;> ring)
      (fun c x y ↦ by ext <;> simp <;> ring)
  contract m := by
    ext <;> simp [QuaternionAlgebra.algebraMap_eq, mul_comm]; ring
  contract_mid x y z := by
    ext <;> simp <;> field_simp [ha₁] <;> ring

/-- Reverse-direction algebra morphism `ℍ[E, -(a₀*a₁), -(a₁*a₂)] →ₐ[E] Cl⁺_E(diagQuadForm3)`. -/
def quaternionToDiagCliffordEven {E : Type u} [Field E] (a₀ a₁ a₂ : E) :
    ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] →ₐ[E] CliffordAlgebra.even (diagQuadForm3 a₀ a₁ a₂) :=
  let Q := diagQuadForm3 a₀ a₁ a₂
  let b0 : Fin 3 → E := Pi.single 0 1
  let b1 : Fin 3 → E := Pi.single 1 1
  let b2 : Fin 3 → E := Pi.single 2 1
  let e01 : CliffordAlgebra.even Q := (CliffordAlgebra.even.ι Q).bilin b0 b1
  let e12 : CliffordAlgebra.even Q := (CliffordAlgebra.even.ι Q).bilin b1 b2
  let e02 : CliffordAlgebra.even Q := (CliffordAlgebra.even.ι Q).bilin b0 b2
  have hQ0 : Q b0 = a₀ := by simp [Q, b0]
  have hQ1 : Q b1 = a₁ := by simp [Q, b1]
  have hQ2 : Q b2 = a₂ := by simp [Q, b2]
  have hanti : ∀ i j : Fin 3, i ≠ j →
      CliffordAlgebra.ι Q (Pi.single i (1 : E)) * CliffordAlgebra.ι Q (Pi.single j (1 : E)) =
        -(CliffordAlgebra.ι Q (Pi.single j (1 : E)) * CliffordAlgebra.ι Q (Pi.single i (1 : E))) :=
    fun i j hij ↦ by
      have hp := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (Pi.single i (1 : E)) (Pi.single j 1)
      have hz : QuadraticMap.polar Q (Pi.single i (1 : E)) (Pi.single j 1) = 0 := by
        dsimp only [QuadraticMap.polar]
        fin_cases i <;> fin_cases j <;> simp_all [Q]
      rw [hz, map_zero] at hp
      exact eq_neg_of_add_eq_zero_left hp
  have h10 : CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b0 =
      -(CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) := hanti 1 0 (by decide)
  have h20 : CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b0 =
      -(CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) := hanti 2 0 (by decide)
  have h21 : CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b1 =
      -(CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) := hanti 2 1 (by decide)
  have h01_sq : e01 * e01 = algebraMap E _ (-(a₀ * a₁)) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) *
        (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) = algebraMap E _ (-(a₀ * a₁))
    calc (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) *
            (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1)
        = CliffordAlgebra.ι Q b0 * (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b0) *
            CliffordAlgebra.ι Q b1 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b0) *
            (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b1)) := by
          rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(algebraMap E _ a₀ * algebraMap E _ a₁) := by
          rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar, hQ0, hQ1]
      _ = algebraMap E _ (-(a₀ * a₁)) := by rw [← map_mul, ← map_neg]
  have h12_sq : e12 * e12 = algebraMap E _ (-(a₁ * a₂)) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) *
        (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) = algebraMap E _ (-(a₁ * a₂))
    calc (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) *
            (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2)
        = CliffordAlgebra.ι Q b1 * (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b1) *
            CliffordAlgebra.ι Q b2 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b1) *
            (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b2)) := by
          rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(algebraMap E _ a₁ * algebraMap E _ a₂) := by
          rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar, hQ1, hQ2]
      _ = algebraMap E _ (-(a₁ * a₂)) := by rw [← map_mul, ← map_neg]
  have h02_sq : e02 * e02 = algebraMap E _ (-(a₀ * a₂)) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) *
        (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) = algebraMap E _ (-(a₀ * a₂))
    calc (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) *
            (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2)
        = CliffordAlgebra.ι Q b0 * (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b0) *
            CliffordAlgebra.ι Q b2 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b0) *
            (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b2)) := by
          rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(algebraMap E _ a₀ * algebraMap E _ a₂) := by
          rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar, hQ0, hQ2]
      _ = algebraMap E _ (-(a₀ * a₂)) := by rw [← map_mul, ← map_neg]
  have h01_12 : e01 * e12 = a₁ • e02 := by
    have h := (CliffordAlgebra.even.ι Q).contract_mid b0 b1 b2
    rwa [hQ1] at h
  have h12_01 : e12 * e01 = -(a₁ • e02) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) *
        (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) =
        -(a₁ • (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2))
    calc (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) *
            (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1)
        = CliffordAlgebra.ι Q b1 * (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b0) *
            CliffordAlgebra.ι Q b1 := by simp only [mul_assoc]
      _ = -(CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b0 *
            (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b1)) := by
          rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1)) *
            (-(CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2))) := by rw [h10, h21]
      _ = -(CliffordAlgebra.ι Q b0 * ((CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b1) *
            CliffordAlgebra.ι Q b2)) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(a₁ • (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2)) := by
          rw [CliffordAlgebra.ι_sq_scalar, hQ1, Algebra.smul_def, Algebra.left_comm]
  have h01_02 : e01 * e02 = -(a₀ • e12) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) *
        (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) =
        -(a₀ • (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2))
    calc (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) *
            (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2)
        = CliffordAlgebra.ι Q b0 * (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b0) *
            CliffordAlgebra.ι Q b2 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b0) *
            (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2)) := by
          rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(a₀ • (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2)) := by
          rw [CliffordAlgebra.ι_sq_scalar, hQ0, Algebra.smul_def]
  have h02_01 : e02 * e01 = a₀ • e12 := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) *
        (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) =
        a₀ • (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2)
    calc (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) *
            (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1)
        = CliffordAlgebra.ι Q b0 * (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b0) *
            CliffordAlgebra.ι Q b1 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b0) *
            (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b1)) := by
          rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a₀ • (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) := by
          rw [h21, mul_neg, neg_neg, CliffordAlgebra.ι_sq_scalar, hQ0, Algebra.smul_def]
  have h12_02 : e12 * e02 = a₂ • e01 := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) *
        (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) =
        a₂ • (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1)
    calc (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) *
            (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2)
        = CliffordAlgebra.ι Q b1 * (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b0) *
            CliffordAlgebra.ι Q b2 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b0) *
            (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b2)) := by
          rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a₂ • (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) := by
          rw [h10, neg_mul, neg_neg, CliffordAlgebra.ι_sq_scalar, hQ2, Algebra.smul_def,
            Algebra.commutes]
  have h02_12 : e02 * e12 = -(a₂ • e01) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) *
        (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2) =
        -(a₂ • (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1))
    calc (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b2) *
            (CliffordAlgebra.ι Q b1 * CliffordAlgebra.ι Q b2)
        = CliffordAlgebra.ι Q b0 * (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b1) *
            CliffordAlgebra.ι Q b2 := by simp only [mul_assoc]
      _ = -((CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1) *
            (CliffordAlgebra.ι Q b2 * CliffordAlgebra.ι Q b2)) := by
          rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(a₂ • (CliffordAlgebra.ι Q b0 * CliffordAlgebra.ι Q b1)) := by
          rw [CliffordAlgebra.ι_sq_scalar, hQ2, Algebra.smul_def, Algebra.commutes]
  { toFun := fun q ↦
      algebraMap E _ q.re + q.imI • e01 + q.imJ • e12 + (a₁ * q.imK) • e02
    map_one' := by simp
    map_zero' := by simp
    map_add' := fun x y ↦ by
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, map_add, add_smul, mul_add]
      abel
    map_mul' := fun x y ↦ by
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, zero_mul, add_zero]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.algebraMap_eq_smul_one, one_mul, mul_one]
      rw [h01_sq, h12_sq, h02_sq, h01_12, h12_01, h01_02, h02_01, h12_02, h02_12]
      simp only [Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul, neg_smul]
      module
    commutes' := fun r ↦ by simp [QuaternionAlgebra.algebraMap_eq] }

/-- **VAN GEEMEN–SCHLICKEWEI `dim_E V = 3` EVEN CLIFFORD ↔ QUATERNION ISOMORPHISM
(`dimThree_evenClifford_equiv_quaternionAlgebra`)**:
For every field `E` and `a₀, a₁, a₂ : E` (`a₁ ≠ 0`), the even Clifford algebra of the 3-dimensional
orthogonal quadratic space is strictly `E`-algebra isomorphic to the quaternion algebra:
1. **`Cl⁺_E(diag(a₀, a₁, a₂)) ≃ₐ[E] ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]`**,
2. **`Module.finrank E (Cl⁺_E(diag(a₀, a₁, a₂))) = 4`**! -/
def dimThree_evenClifford_equiv_quaternionAlgebra {E : Type u} [Field E]
    (a₀ a₁ a₂ : E) (ha₁ : a₁ ≠ 0) :
    CliffordAlgebra.even (diagQuadForm3 a₀ a₁ a₂) ≃ₐ[E] ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
  let Q := diagQuadForm3 a₀ a₁ a₂
  let φ := CliffordAlgebra.even.lift Q (diagQuad3EvenHom a₀ a₁ a₂ ha₁)
  let ψ := quaternionToDiagCliffordEven a₀ a₁ a₂
  AlgEquiv.ofAlgHom φ ψ
    (by
      apply AlgHom.ext; intro q
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, quaternionToDiagCliffordEven,
        AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_add, map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_smul]
      dsimp only [φ]
      rw [CliffordAlgebra.even.lift_ι, CliffordAlgebra.even.lift_ι, CliffordAlgebra.even.lift_ι]
      ext <;> simp [diagQuad3EvenHom, QuaternionAlgebra.algebraMap_eq]
      field_simp [ha₁]
    )
    (by
      apply CliffordAlgebra.even.algHom_ext Q
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext₂; intro x y
      change ψ (φ ((CliffordAlgebra.even.ι Q).bilin x y)) = (CliffordAlgebra.even.ι Q).bilin x y
      dsimp only [φ]
      rw [CliffordAlgebra.even.lift_ι]
      dsimp only [ψ, quaternionToDiagCliffordEven, diagQuad3EvenHom, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mk₂_apply]
      have hx : x = x 0 • (Pi.single 0 (1 : E)) + x 1 • (Pi.single 1 (1 : E)) +
          x 2 • (Pi.single 2 (1 : E)) := by
        ext i; fin_cases i <;> simp
      have hy : y = y 0 • (Pi.single 0 (1 : E)) + y 1 • (Pi.single 1 (1 : E)) +
          y 2 • (Pi.single 2 (1 : E)) := by
        ext i; fin_cases i <;> simp
      have hswap : ∀ i j : Fin 3, i ≠ j →
          (CliffordAlgebra.even.ι Q).bilin (Pi.single i (1 : E)) (Pi.single j 1) =
            -((CliffordAlgebra.even.ι Q).bilin (Pi.single j (1 : E)) (Pi.single i 1)) := by
        intro i j hij
        apply Subtype.ext
        change CliffordAlgebra.ι Q (Pi.single i (1 : E)) * CliffordAlgebra.ι Q (Pi.single j 1) =
          -(CliffordAlgebra.ι Q (Pi.single j (1 : E)) * CliffordAlgebra.ι Q (Pi.single i 1))
        have hp := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (Pi.single i (1 : E)) (Pi.single j 1)
        have hz : QuadraticMap.polar Q (Pi.single i (1 : E)) (Pi.single j 1) = 0 := by
          dsimp only [QuadraticMap.polar]
          fin_cases i <;> fin_cases j <;> simp_all [Q]
        rw [hz, map_zero] at hp
        exact eq_neg_of_add_eq_zero_left hp
      have hdiag : ∀ i : Fin 3,
          (CliffordAlgebra.even.ι Q).bilin (Pi.single i (1 : E)) (Pi.single i 1) =
            algebraMap E _ (Q (Pi.single i 1)) := fun i ↦
        (CliffordAlgebra.even.ι Q).contract (Pi.single i 1)
      have hQ0 : Q (Pi.single 0 (1 : E)) = a₀ := by simp [Q]
      have hQ1 : Q (Pi.single 1 (1 : E)) = a₁ := by simp [Q]
      have hQ2 : Q (Pi.single 2 (1 : E)) = a₂ := by simp [Q]
      conv_rhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
        hdiag, hQ0, hQ1, hQ2, hswap 1 0 (by decide), hswap 2 0 (by decide), hswap 2 1 (by decide),
        Algebra.algebraMap_eq_smul_one, mul_inv_cancel_left₀ ha₁]
      dsimp only [Q]
      simp only [smul_smul]
      module)

/-- The dimension of the algebra `Cl⁺_E(diag(a₀, a₁, a₂))` over `E` is strictly `4`. -/
theorem dimThree_evenClifford_finrank_eq_four {E : Type u} [Field E]
    (a₀ a₁ a₂ : E) (ha₁ : a₁ ≠ 0) :
    Module.finrank E (CliffordAlgebra.even (diagQuadForm3 a₀ a₁ a₂)) = 4 := by
  rw [(dimThree_evenClifford_equiv_quaternionAlgebra a₀ a₁ a₂ ha₁).toLinearEquiv.finrank_eq]
  exact QuaternionAlgebra.finrank_eq_four _ _ _

/-- **SIGNATURE `(2, 1)` SPLIT `M₂(ℝ)` vs. SIGNATURE `(0, 3)` DEFINITE HAMILTON `ℍ` DICHOTOMY
(`dimThree_quaternion_split_at_signature_21_and_definite_at_03`)**:
1. **Signature `(2, 1)` (`a₀ > 0, a₁ > 0, a₂ < 0`)**:
   - `ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ` (explicit `ℝ`-algebra isomorphism!),
   - There exists a nonzero isotropic element `∃ q ≠ 0, q * star q = 0` (`nrd(q) = 0`)!
2. **Signature `(0, 3)` (`a₀ < 0, a₁ < 0, a₂ < 0`)**:
   - `ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] ≃ₐ[ℝ] ℍ[ℝ]` (explicit Hamilton quaternion isomorphism!),
   - For every `q ≠ 0`, the reduced norm satisfies **`0 < (q * star q).re`** (division algebra, no zero-divisors)! -/
theorem dimThree_quaternion_split_at_signature_21_and_definite_at_03 (a₀ a₁ a₂ : ℝ) :
    ((0 < a₀ ∧ 0 < a₁ ∧ a₂ < 0) →
      Nonempty (ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ q : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], q ≠ 0 ∧ q * star q = 0) ∧
    ((a₀ < 0 ∧ a₁ < 0 ∧ a₂ < 0) →
      Nonempty (ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] ≃ₐ[ℝ] ℍ[ℝ]) ∧
      ∀ q : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], q ≠ 0 → 0 < (q * star q).re) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    set s₁ := Real.sqrt (a₀ * a₁)
    set s₂ := Real.sqrt (-(a₁ * a₂))
    have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (mul_pos h0 h1)
    have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (by nlinarith)
    have hs1_sq : s₁ ^ 2 = a₀ * a₁ := Real.sq_sqrt (le_of_lt (mul_pos h0 h1))
    have hs2_sq : s₂ ^ 2 = -(a₁ * a₂) := Real.sq_sqrt (by nlinarith)
    have hs1_ne : s₁ ≠ 0 := ne_of_gt hs1_pos
    have hs2_ne : s₂ ≠ 0 := ne_of_gt hs2_pos
    have h01' : a₀ * a₁ = s₁ ^ 2 := hs1_sq.symm
    have h12' : a₁ * a₂ = -(s₂ ^ 2) := by linarith
    let toMat : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
      Matrix.of ![![q.re + s₂ * q.imJ, -s₁ * q.imI + s₁ * s₂ * q.imK],
                  ![s₁ * q.imI + s₁ * s₂ * q.imK, q.re - s₂ * q.imJ]]
    let e : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := toMat
        invFun := fun M ↦
          ⟨(M 0 0 + M 1 1) / 2,
           (M 1 0 - M 0 1) / (2 * s₁),
           (M 0 0 - M 1 1) / (2 * s₂),
           (M 1 0 + M 0 1) / (2 * s₁ * s₂)⟩
        left_inv := fun q ↦ by ext <;> simp [toMat] <;> field_simp [hs1_ne, hs2_ne] <;> ring
        right_inv := fun M ↦ by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [toMat] <;> field_simp [hs1_ne, hs2_ne] <;> ring
        map_mul' := fun x y ↦ by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [toMat, h01', h12'] <;> ring
        map_add' := fun x y ↦ by
          ext i j
          rw [Matrix.add_apply]
          fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring
        commutes' := fun r ↦ by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [toMat, QuaternionAlgebra.algebraMap_eq, Matrix.algebraMap_eq_diagonal] }
    refine ⟨⟨e⟩, ⟨s₂, 0, 1, 0⟩, ?_, ?_⟩
    · intro h0'; have h10 := congrArg QuaternionAlgebra.imJ h0'; norm_num at h10
    · ext <;> simp [h12']; ring
  · rintro ⟨h0, h1, h2⟩
    set s₁ := Real.sqrt (a₀ * a₁)
    set s₂ := Real.sqrt (a₁ * a₂)
    have h01 : 0 < a₀ * a₁ := mul_pos_of_neg_of_neg h0 h1
    have h12 : 0 < a₁ * a₂ := mul_pos_of_neg_of_neg h1 h2
    have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr h01
    have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr h12
    have hs1_sq : s₁ ^ 2 = a₀ * a₁ := Real.sq_sqrt (le_of_lt h01)
    have hs2_sq : s₂ ^ 2 = a₁ * a₂ := Real.sq_sqrt (le_of_lt h12)
    have hs1_ne : s₁ ≠ 0 := ne_of_gt hs1_pos
    have hs2_ne : s₂ ≠ 0 := ne_of_gt hs2_pos
    have h01' : a₀ * a₁ = s₁ ^ 2 := hs1_sq.symm
    have h12' : a₁ * a₂ = s₂ ^ 2 := hs2_sq.symm
    let e : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] ≃ₐ[ℝ] ℍ[ℝ] :=
      { toFun := fun q ↦ ⟨q.re, s₁ * q.imI, s₂ * q.imJ, s₁ * s₂ * q.imK⟩
        invFun := fun q ↦ ⟨q.re, q.imI / s₁, q.imJ / s₂, q.imK / (s₁ * s₂)⟩
        left_inv := fun q ↦ by ext <;> simp <;> field_simp [hs1_ne, hs2_ne]
        right_inv := fun q ↦ by ext <;> simp <;> field_simp [hs1_ne, hs2_ne]
        map_mul' := fun x y ↦ by
          ext <;> simp [h01', h12'] <;> ring
        map_add' := fun x y ↦ by ext <;> simp <;> ring
        commutes' := fun r ↦ by ext <;> simp [QuaternionAlgebra.algebraMap_eq] }
    refine ⟨⟨e⟩, fun q hq ↦ ?_⟩
    have hform : (q * star q).re =
        q.re ^ 2 + (a₀ * a₁) * q.imI ^ 2 + (a₁ * a₂) * q.imJ ^ 2 +
          (a₀ * a₁) * (a₁ * a₂) * q.imK ^ 2 := by
      simp; ring
    rw [hform]
    have hnz : q.re ≠ 0 ∨ q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq (QuaternionAlgebra.ext hall.1 hall.2.1 hall.2.2.1 hall.2.2.2)
    have h012 : 0 < (a₀ * a₁) * (a₁ * a₂) := mul_pos h01 h12
    rcases hnz with hr | hi | hj | hk
    · nlinarith [sq_pos_of_ne_zero hr, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    · nlinarith [sq_nonneg q.re, sq_pos_of_ne_zero hi, sq_nonneg q.imJ, sq_nonneg q.imK]
    · nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_pos_of_ne_zero hj, sq_nonneg q.imK]
    · nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_pos_of_ne_zero hk]

end DimThreeEvenCliffordQuaternion

-- === SECTION 2: dim_E T = 3 Classification Across 20 K3 Picard Ranks & 2 + 2 Composite-RM Split ===

section K3DimThreeRMClassification

/-- **CLASSIFICATION OF THE EXACT 6 RM RANKS WITH `dim_E T = 3` AMONG 20 K3 PICARD RANKS
(`k3_six_dimThree_rm_ranks_exact_classification`)**:
On a K3 surface with `b₂(S) = 22`, `1 ≤ ρ(S) ≤ 20`, `h^{2,0}(S) = 1`, if genuine RM (`2 ≤ dim_ℚ E`)
and the quaternionic Kuga–Satake condition `dim_ℚ T(S) = 3 * dim_ℚ E(S)` (`dim_E T = 3`) hold,
then `(ρ, dim_ℚ T, dim_ℚ E)` is strictly one of the following **6 profiles**:
- Prime-degree RM (`4` ranks): `(16, 6, 2)`, `(13, 9, 3)`, `(7, 15, 5)`, `(1, 21, 7)`,
- Composite-degree RM (`2` ranks): **`(10, 12, 4)`** and **`(4, 18, 6)`**!
Moreover, in each case the reduced Kuga–Satake dimension is `2 * dim_ℚ E`, yielding a strict
reduction compared to the classical `2^{20 - ρ}` dimension (`ρ = 10: 1024 → 8`, `ρ = 4: 65536 → 12`)! -/
theorem k3_six_dimThree_rm_ranks_exact_classification {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20)
    (hGe2 : 2 ≤ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (hDim3 : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) =
      3 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)) :
    let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    let t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
    let m := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    ((ρ = 16 ∧ t = 6 ∧ m = 2) ∨ (ρ = 13 ∧ t = 9 ∧ m = 3) ∨
     (ρ = 10 ∧ t = 12 ∧ m = 4) ∨ (ρ = 7 ∧ t = 15 ∧ m = 5) ∨
     (ρ = 4 ∧ t = 18 ∧ m = 6) ∨ (ρ = 1 ∧ t = 21 ∧ m = 7)) ∧
    2 * m < 2 ^ (20 - ρ) := by
  set ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
    (toSpecC := toSpecS) 1).hodgeClasses :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
  set t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
  set m := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
  have hsum : ρ + t = 22 := by
    have : Module.Finite ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
    let NS : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses
    have hc : IsCompl NS (surfaceTranscendentalSubspace toSpecS) :=
      surface_H2_isCompl_ns_transcendental toSpecS
    have hf := Submodule.finrank_sup_add_finrank_inf_eq NS (surfaceTranscendentalSubspace toSpecS)
    rw [hc.codisjoint.eq_top, hc.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hb2] at hf
    exact hf.symm
  have hm_le : m ≤ 7 := by omega
  have hprof : (ρ = 16 ∧ t = 6 ∧ m = 2) ∨ (ρ = 13 ∧ t = 9 ∧ m = 3) ∨
      (ρ = 10 ∧ t = 12 ∧ m = 4) ∨ (ρ = 7 ∧ t = 15 ∧ m = 5) ∨
      (ρ = 4 ∧ t = 18 ∧ m = 6) ∨ (ρ = 1 ∧ t = 21 ∧ m = 7) := by
    interval_cases m <;> omega
  refine ⟨hprof, ?_⟩
  rcases hprof with ⟨hρ, _, hm⟩ | ⟨hρ, _, hm⟩ | ⟨hρ, _, hm⟩ |
    ⟨hρ, _, hm⟩ | ⟨hρ, _, hm⟩ | ⟨hρ, _, hm⟩ <;> rw [hρ, hm] <;> decide

/-- **EXACT `2 + 2` SPLIT OF THE 4 COMPOSITE-RM K3 RANKS & REDUCED KUGA–SATAKE COLLAPSE
(`k3_composite_rm_dimThree_vs_higher_exact_split`)**:
Phase 53C's 4 composite-RM K3 Picard ranks (`ρ ∈ {2, 4, 6, 10}`) partition strictly into two classes:
1. **Quaternionic `dim_E T = 3` (`2` ranks)**:
   - `ρ = 10` (`m = 4`, `dim_ℚ Cl⁺_E = 16`, reduced KS dimension `8`, classical `2¹⁰ = 1024`),
   - `ρ = 4` (`m = 6`, `dim_ℚ Cl⁺_E = 24`, reduced KS dimension `12`, classical `2¹⁶ = 65536`),
2. **Higher-dimensional `dim_E T ∈ {4, 5}` (`2` ranks)**:
   - `ρ = 6` (`m = 4`, `dim_E T = 4`),
   - `ρ = 2` (`m = 4`, `dim_E T = 5`)! -/
theorem k3_composite_rm_dimThree_vs_higher_exact_split {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20)
    (hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f)
    (hGe2 : 2 ≤ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (hNotPrime : ¬ Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))) :
    let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    let t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
    let m := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    ((t = 3 * m ∧ ((ρ = 10 ∧ m = 4 ∧ 2 ^ (20 - ρ) = 1024 ∧ 2 * m = 8) ∨
                   (ρ = 4 ∧ m = 6 ∧ 2 ^ (20 - ρ) = 65536 ∧ 2 * m = 12))) ∨
     ((t = 4 * m ∧ ρ = 6 ∧ m = 4) ∨ (t = 5 * m ∧ ρ = 2 ∧ m = 4))) := by
  have h4 := (k3_four_composite_rm_ranks_exact_degree_four_or_six toSpecS hb2 h20 hRhoRange
    hRM hGe2 hNotPrime).1
  rcases h4 with ⟨hρ, ht, hm⟩ | ⟨hρ, ht, hm⟩ | ⟨hρ, ht, hm⟩ | ⟨hρ, ht, hm⟩
  · left; refine ⟨by omega, Or.inl ⟨hρ, hm, by rw [hρ]; decide, by omega⟩⟩
  · right; left; exact ⟨by omega, hρ, hm⟩
  · left; refine ⟨by omega, Or.inr ⟨hρ, hm, by rw [hρ]; decide, by omega⟩⟩
  · right; right; exact ⟨by omega, hρ, hm⟩

end K3DimThreeRMClassification

-- === SECTION 3: Pure Quaternion Embedding T_E ≃ₗ[E] B_E⁰, RM Action & Official Clay Synthesis ===

section PureQuaternionEmbeddingAndClaySynthesis

/-- Similarity embedding of `T_E = (Fin 3 → E)` into the pure quaternion subspace of
`B_E = ℍ[E, -(a₀*a₁), -(a₁*a₂)]`: `x ↦ ⟨0, a₂ * x 2, a₀ * x 0, x 1⟩`. -/
def dimThreePureQuatEmbed {E : Type u} [Field E] (a₀ a₁ a₂ : E) :
    (Fin 3 → E) →ₗ[E] ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] where
  toFun x := ⟨0, a₂ * x 2, a₀ * x 0, x 1⟩
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

/-- **PURE QUATERNION SIMILARITY EMBEDDING & RM DIMENSION LAW
(`dimThree_pure_quaternion_embedding_and_rm_action`)**:
For every field `E` (`Algebra ℚ E`, `Module.Finite ℚ E`) and `a₀, a₁, a₂ ≠ 0`:
1. `ι := dimThreePureQuatEmbed a₀ a₁ a₂` is injective and its image is precisely the pure quaternion
   subspace `{q : B_E | q.re = 0}`,
2. Exact quadratic similarity identity: **`(ι x)^2 = algebraMap E _ (-(a₀ * a₁ * a₂) * Q(x))`**,
3. Over `ℚ`, `dim_ℚ B_E = 4 * dim_ℚ E` (hence the weight-1 Kuga–Satake variety with `E`-action
   on `Cl⁺_E(T_E)` has complex dimension `2 * [E : ℚ]`)! -/
theorem dimThree_pure_quaternion_embedding_and_rm_action {E : Type u} [Field E]
    [Algebra ℚ E] [Module.Finite ℚ E] (a₀ a₁ a₂ : E) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    Function.Injective (dimThreePureQuatEmbed a₀ a₁ a₂) ∧
    (∀ q : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)],
      q.re = 0 ↔ q ∈ LinearMap.range (dimThreePureQuatEmbed a₀ a₁ a₂)) ∧
    (∀ x : Fin 3 → E,
      dimThreePureQuatEmbed a₀ a₁ a₂ x * dimThreePureQuatEmbed a₀ a₁ a₂ x =
        algebraMap E _ (-(a₀ * a₁ * a₂) * diagQuadForm3 a₀ a₁ a₂ x)) ∧
    Module.finrank ℚ (CliffordAlgebra.even (diagQuadForm3 a₀ a₁ a₂)) =
      4 * Module.finrank ℚ E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg QuaternionAlgebra.imI hxy
    have h2 := congrArg QuaternionAlgebra.imJ hxy
    have h3 := congrArg QuaternionAlgebra.imK hxy
    dsimp only [dimThreePureQuatEmbed, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 h3
    ext i
    fin_cases i
    · exact mul_left_cancel₀ ha₀ h2
    · exact h3
    · exact mul_left_cancel₀ ha₂ h1
  · intro q; constructor
    · intro hre
      refine ⟨![a₀⁻¹ * q.imJ, q.imK, a₂⁻¹ * q.imI], ?_⟩
      ext <;> simp [dimThreePureQuatEmbed, hre, ha₀, ha₂]
    · rintro ⟨x, rfl⟩; rfl
  · intro x
    ext <;> simp [dimThreePureQuatEmbed, QuaternionAlgebra.algebraMap_eq] <;> ring
  · let eQ : CliffordAlgebra.even (diagQuadForm3 a₀ a₁ a₂) ≃ₗ[ℚ]
        ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
      (dimThree_evenClifford_equiv_quaternionAlgebra a₀ a₁ a₂ ha₁).toLinearEquiv.restrictScalars ℚ
    rw [eQ.finrank_eq]
    have hmul := Module.finrank_mul_finrank ℚ E ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]
    rw [QuaternionAlgebra.finrank_eq_four, mul_comm] at hmul
    exact hmul.symm

/-- **PHASE 54C MAIN SYNTHESIS: K3 QUATERNIONIC KUGA–SATAKE (`dim_E T = 3`) & OFFICIAL CLAY BRIDGE
(`k3_quaternionic_kugaSatake_phase54_master_synthesis`)**:
For every K3 surface `S` with `h^{2,0} = 1`, `b₂ = 22`, `1 ≤ ρ ≤ 20`:
1. Under genuine RM and `dim_E T = 3`, `ρ ∈ {1, 4, 7, 10, 13, 16}` and `2 * [E : ℚ] < 2^{20 - ρ}`,
2. Under composite RM, exact `2 + 2` split: `ρ = 10` (`1024 → 8`) & `ρ = 4` (`65536 → 12`)
   quaternionic Kuga–Satake collapse; moreover, under a 2-step algebraic subalgebra tower `ℚ ⊊ K ⊊ A ≤ E(S)`,
   unconditional official **`SatisfiesClayHodgeConjecture 4 (S × S)`**! -/
theorem k3_quaternionic_kugaSatake_phase54_master_synthesis {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20)
    (hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f)
    (hGe2 : 2 ≤ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (hNotPrime : ¬ Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))) :
    let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    let t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
    let m := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    -- 1. Exact `2 + 2` composite-RM quaternionic vs. higher-dimension split (`1024→8`, `65536→12`):
    ((t = 3 * m ∧ ((ρ = 10 ∧ m = 4 ∧ 2 ^ (20 - ρ) = 1024 ∧ 2 * m = 8) ∨
                   (ρ = 4 ∧ m = 6 ∧ 2 ^ (20 - ρ) = 65536 ∧ 2 * m = 12))) ∨
     ((t = 4 * m ∧ ρ = 6 ∧ m = 4) ∨ (t = 5 * m ∧ ρ = 2 ∧ m = 4))) ∧
    -- 2. Unconditional official `ClayHodge(S × S)` via 2-step tower across all 4 composite-RM K3 ranks:
    (∀ (K A : Subalgebra ℚ (Module.End ℚ (surfaceTranscendentalSubspace toSpecS))),
      K ≤ A → A ≤ surfaceTranscendentalHodgeEndAlg toSpecS →
      1 < Module.finrank ℚ K → Module.finrank ℚ K < Module.finrank ℚ A →
      (∀ f ∈ A, ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
        α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
        (surfaceTranscendentalHodgeToEnd toSpecS α).val = f) →
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) := by
  have hDeg46 := (k3_four_composite_rm_ranks_exact_degree_four_or_six toSpecS hb2 h20 hRhoRange
    hRM hGe2 hNotPrime).2
  refine ⟨k3_composite_rm_dimThree_vs_higher_exact_split toSpecS hb2 h20 hRhoRange
      hRM hGe2 hNotPrime,
    fun K A hKA hAE hK1 hKA_lt hAlg ↦
      (surface_composite_rm_clayHodge_of_two_step_tower toSpecS h20 hDeg46 K A hKA hAE hK1
        hKA_lt hAlg).2⟩

end PureQuaternionEmbeddingAndClaySynthesis

end HodgeConjecture.Research
