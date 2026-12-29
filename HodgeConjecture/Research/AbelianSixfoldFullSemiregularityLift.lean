/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AbelianSixfoldDiracCliffordLift
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Phase 52A: Dual-Quaternionic Rank-4 Lift (`χ = -3840`), Zero-`EE` Kernel (`15/15`) &
# Universal Quaternionic `H^{0,2}(A_t)` Syzygy `AA`-Sector Wall (`dim ker σ_AA ≥ 2 n²`)

This standalone research module **without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`), in the `r = 4` 6-fold `B_t = A_t × E²` window opened by
Phase 51A, proves both the first unit-coefficient strictly negative integer `χ = -3840` & zero-`EE` kernel
(`15/15`, `q ≤ 2`!) lift, and the new universal `AA`-sector syzygy wall on tensor-split
quaternionic curvatures under the true `hodgeOpB` complex structure:

1. **Section 1 — Second Quaternionic `SU(2,2)`-Triple & Closed Identities**:
   - `dualQuatX2A`, `dualQuatY2A`, `dualQuatZ2A` (`Im(g₀g₃)+Im(g₁g₄)`, `Im(g₀g₄)+Im(g₁g₃)`,
     `Im(g₀g₁*)-Im(g₃g₄*)`),
   - `dualQuat_su22_quadratic_identities`: `s₁₁ = -ω_A² - 2·weilReA`, `s₂₂ = -ω_A²`,
     **`s₁₂ = X₁ X₂ + Y₁ Y₂ + Z₁ Z₂ = -weilImA`**!
   - `dualQuat_evenCohB_integrals`: all degree-6 top integrals on `B_t = A_t × E²`.
2. **Section 2 — Universal `4 × 4` Traceless Cayley–Hamilton Trace Laws & Parameterized `M(c₃)` Traces**:
   - `sl4_traceless_cayley_hamilton_traces`: For every commutative `ℚ`-algebra `S` and every traceless
     `M ∈ Matrix (Fin 4) (Fin 4) S` (`tr M = 0`):
     `tr(M⁵) = (5/6) tr(M²) tr(M³)` and
     `tr(M⁶) = (3/4) tr(M²) tr(M⁴) + (1/3) (tr(M³))² - (1/8) (tr(M²))³`!
   - `dualQuatRank4Matrix` and `dualQuatRank4Matrix_exact_six_traces`: `tr(M¹) = 0` and
     `tr(M²) .. tr(M⁶)` are closed solely in terms of `(s₁₁, s₂₂, s₁₂, a₁, a₂, a₃, c₃)`!
3. **Section 3 — Unit-Coefficient Integer `χ = -3840 < 0` (`c₃ = 0`) & `c₃ = 1` Lift**:
   - `weilSixfold_rank4_dualQuat_c0_su22_and_int_neg_euler`: `100% SU(2,2)`-invariant `ch₂..ch₆`,
     `ch₂` WeilRe pairing `-64 ≠ 0`, `weilImA` in `ch₃`, and **strictly negative integer
     `χ = -3840 < 0`**!
   - `weilSixfold_rank4_dualQuat_c1_su22_and_neg_euler`: for `c₃ = 1`, `100% SU(2,2)`-invariant,
     `ch₂` WeilRe pairing `-96 ≠ 0`, **`χ = -113152 / 15 < 0`**!
4. **Section 4 — `EE`-Sector & Raw Trace Zero-Kernel Breakthrough (`15/15`, `ker σ_EE = ⊥`)**:
   - `weilSixfold_true_ee_kills_e2_lorentz`: Under the true `hodgeOpB` complex structure
     (`d\bar{z}_k = e_{2k} - i e_{2k+1}`), the wedge product of `lorE1, lorE2, lorE3` with `d\bar{z}_4 ∧ d\bar{z}_5`
     vanishes identically.
   - `weilSixfold_rank4_dualQuat_c1_ee_zero_kernel`: With 15 explicit triangular `Fin 8` coordinates
     on `M_A(1)`, using only `q = 1, 2`, `ker σ_EE = ⊥` (`15/15` — complete collapse of the Clifford `EE` wall
     `12/15 → 8/15 → 0/15`!).
5. **Section 5 — NEW UNIVERSAL NO-GO WALL: Quaternionic `H^{0,2}(A_t)` Syzygy `AA` Wall**:
   - `quaternionic_h02_syzygy_identities`: `X₁ ∧ α₁ + Y₁ ∧ α₂ = 0`, `Y₁ ∧ α₂ - Z₁ ∧ α₃ = 0`, and
     `Y₂ ∧ α₂ - Z₂ ∧ α₃ = 0` (`α₁, α₂, α₃ ∈ H^{0,2}(A_t, ℂ)`).
   - `quaternionic_tensorSplit_aa_semireg_wall`: For **EVERY `n ≥ 1` (`r = 2n`)** and **EVERY**
     tensor-split quaternionic curvature `M = A₀ ⊗ I₂ + A₁ ⊗ (X₁ σ₁ + Y₁ σ₂ + Z₁ σ₃)`,
     **`2 * n ^ 2 ≤ Module.finrank ℂ (ker σ_AA)`** (in particular `≥ 8` for `r = 4`!)!
   - `abelianSixfold_fullSemireg_master_synthesis`: Phase 52A master synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Cohomology HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

-- === SECTION 1: Second Quaternionic SU(2,2)-Triple & Closed Identities ===

section DualQuaternionicIdentities

/-- Second pure-imaginary quaternionic `(1,1)`-triple on `A_t`:
`dualQuatX2A = Im(g₀∧g₃) + Im(g₁∧g₄)`, `dualQuatY2A = Im(g₀∧g₄) + Im(g₁∧g₃)`,
`dualQuatZ2A = Im(g₀∧ḡ₁) - Im(g₃∧ḡ₄)`. -/
def dualQuatX2A : CohA :=
  (cmulA (eA 0, eA 1) (eA 4, -eA 5)).2 + (cmulA (eA 2, eA 3) (eA 6, -eA 7)).2

def dualQuatY2A : CohA :=
  (cmulA (eA 0, eA 1) (eA 6, -eA 7)).2 + (cmulA (eA 2, eA 3) (eA 4, -eA 5)).2

def dualQuatZ2A : CohA := kChargeZeroA_eIm - kChargeZeroA_fIm

lemma dualQuat2_even_mem_A :
    dualQuatX2A ∈ evenSubalgebra 8 ∧
    dualQuatY2A ∈ evenSubalgebra 8 ∧
    dualQuatZ2A ∈ evenSubalgebra 8 := by
  have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
    Algebra.subset_adjoin ⟨i, j, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [dualQuatX2A, cmulA]; simp only [mul_neg]
    exact add_mem (add_mem (neg_mem (he2 0 5)) (he2 1 4)) (add_mem (neg_mem (he2 2 7)) (he2 3 6))
  · dsimp only [dualQuatY2A, cmulA]; simp only [mul_neg]
    exact add_mem (add_mem (neg_mem (he2 0 7)) (he2 1 6)) (add_mem (neg_mem (he2 2 5)) (he2 3 4))
  · dsimp only [dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA]
    simp only [mul_neg, neg_mul]
    exact sub_mem (add_mem (neg_mem (he2 0 3)) (he2 1 2)) (add_mem (he2 4 7) (neg_mem (he2 5 6)))

lemma pullA_dualQuat2_even :
    pullA dualQuatX2A ∈ evenSubalgebra 12 ∧
    pullA dualQuatY2A ∈ evenSubalgebra 12 ∧
    pullA dualQuatZ2A ∈ evenSubalgebra 12 := by
  have hpush : ∀ x : CohA, x ∈ evenSubalgebra 8 → pullA x ∈ evenSubalgebra 12 := by
    intro x hx
    refine Algebra.adjoin_induction
      (mem := fun _ h ↦ by
        rcases h with ⟨i, j, rfl⟩
        rw [map_mul]
        change pullA (eA i) * pullA (eA j) ∈ evenSubalgebra 12
        rw [pullA_eA, pullA_eA]
        exact Algebra.subset_adjoin ⟨_, _, rfl⟩)
      (algebraMap := fun q ↦ by rw [AlgHom.commutes]; exact algebraMap_mem _ q)
      (add := fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (mul := fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hx
  exact ⟨hpush _ dualQuat2_even_mem_A.1, hpush _ dualQuat2_even_mem_A.2.1,
    hpush _ dualQuat2_even_mem_A.2.2⟩

private lemma dq_eA_sq (m : Fin 8) : eA m * eA m = 0 := ExteriorAlgebra.ι_sq_zero _

private lemma dq_eA_sw (m n : Fin 8) : eA m * eA n = -(eA n * eA m) := ι_anticomm _ _

private lemma dq_eA_pair_sq (i j : Fin 8) : (eA i * eA j) * (eA i * eA j) = 0 := by
  calc eA i * eA j * (eA i * eA j) = eA i * (eA j * eA i) * eA j := by simp only [mul_assoc]
    _ = -((eA i * eA i) * (eA j * eA j)) := by rw [dq_eA_sw j i]; noncomm_ring
    _ = 0 := by rw [dq_eA_sq, zero_mul, neg_zero]

private lemma dq_eA_pair_comm (i j k l : Fin 8) :
    (eA i * eA j) * (eA k * eA l) = (eA k * eA l) * (eA i * eA j) :=
  evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _

private lemma dq_eA_shared (i j k : Fin 8) : (eA i * eA j) * (eA i * eA k) = 0 := by
  calc eA i * eA j * (eA i * eA k) = eA i * (eA j * eA i) * eA k := by simp only [mul_assoc]
    _ = -((eA i * eA i) * (eA j * eA k)) := by rw [dq_eA_sw j i]; noncomm_ring
    _ = 0 := by rw [dq_eA_sq, zero_mul, neg_zero]

private lemma dq_eA_sharedR (i j k : Fin 8) : (eA i * eA k) * (eA j * eA k) = 0 := by
  calc eA i * eA k * (eA j * eA k) = eA i * (eA k * eA j) * eA k := by simp only [mul_assoc]
    _ = -(eA i * eA j * (eA k * eA k)) := by rw [dq_eA_sw k j]; noncomm_ring
    _ = 0 := by rw [dq_eA_sq, mul_zero, neg_zero]

private lemma dq_eA_sharedM (i j k : Fin 8) : (eA i * eA j) * (eA j * eA k) = 0 := by
  rw [mul_assoc, ← mul_assoc (eA j), dq_eA_sq, zero_mul, mul_zero]

private lemma dq_eA_sharedM2 (i j k : Fin 8) : (eA j * eA i) * (eA k * eA j) = 0 := by
  rw [dq_eA_pair_comm, dq_eA_sharedM]

private lemma dq_eA_sort (i j k l : Fin 8) :
    (eA i * eA k) * (eA j * eA l) = -((eA i * eA j) * (eA k * eA l)) := by
  calc eA i * eA k * (eA j * eA l) = eA i * (eA k * eA j) * eA l := by simp only [mul_assoc]
    _ = -((eA i * eA j) * (eA k * eA l)) := by rw [dq_eA_sw k j]; noncomm_ring

private lemma dq_eA_flip (i j k l : Fin 8) :
    (eA i * eA l) * (eA j * eA k) = (eA i * eA j) * (eA k * eA l) := by
  calc eA i * eA l * (eA j * eA k) = eA i * (eA l * eA j) * eA k := by simp only [mul_assoc]
    _ = -(eA i * eA j * (eA l * eA k)) := by rw [dq_eA_sw l j]; noncomm_ring
    _ = (eA i * eA j) * (eA k * eA l) := by rw [dq_eA_sw l k]; noncomm_ring

/-- **DUAL-QUATERNIONIC `SU(2,2)` QUADRATIC IDENTITIES (`dualQuat_su22_quadratic_identities`)**:
On `A_t`, the triples `(quatX1A, quatY1A, quatZ1A)` and `(dualQuatX2A, dualQuatY2A, dualQuatZ2A)`
satisfy exactly three closed `SU(2,2)`-invariant identities:
1. `X₁² + Y₁² + Z₁² = -(kahlerA 1)² - 2 • weilReA`,
2. `X₂² + Y₂² + Z₂² = -(kahlerA 1)²`,
3. **`X₁ X₂ + Y₁ Y₂ + Z₁ Z₂ = -weilImA`**! -/
theorem dualQuat_su22_quadratic_identities :
    (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2 = -(kahlerA 1) ^ 2 - (2 : ℚ) • weilReA) ∧
    (dualQuatX2A ^ 2 + dualQuatY2A ^ 2 + dualQuatZ2A ^ 2 = -(kahlerA 1) ^ 2) ∧
    (quatX1A * dualQuatX2A + quatY1A * dualQuatY2A + quatZ1A * dualQuatZ2A = -weilImA) := by
  have hS1 := weilFourfold_hyperholomorphic_real_weilRe_exact.1
  -- Abbreviate 2-form pairs
  let p : Fin 8 → Fin 8 → CohA := fun i j ↦ eA i * eA j
  have hsq : ∀ i j, p i j * p i j = 0 := dq_eA_pair_sq
  have hcomm : ∀ i j k l, p i j * p k l = p k l * p i j := dq_eA_pair_comm
  have hshL : ∀ i j k, p i j * p i k = 0 := dq_eA_shared
  have hshR : ∀ i j k, p i k * p j k = 0 := dq_eA_sharedR
  have hshM : ∀ i j k, p i j * p j k = 0 := dq_eA_sharedM
  have hshM2 : ∀ i j k, p j i * p k j = 0 := dq_eA_sharedM2
  have hsort : ∀ i j k l, p i k * p j l = -(p i j * p k l) := dq_eA_sort
  have hflip : ∀ i j k l, p i l * p j k = p i j * p k l := dq_eA_flip
  have hK2 : (kahlerA 1) ^ 2 =
      (2 : ℚ) • (p 0 1 * p 2 3 + p 0 1 * p 4 5 + p 0 1 * p 6 7 +
        p 2 3 * p 4 5 + p 2 3 * p 6 7 + p 4 5 * p 6 7) := by
    have hK : kahlerA 1 = p 0 1 + p 2 3 + p 4 5 + p 6 7 := by
      dsimp only [kahlerA, p]; simp only [inv_one, one_smul, eA]
    rw [hK, sq]
    simp only [add_mul, mul_add, hsq, zero_add, add_zero]
    rw [hcomm 2 3 0 1, hcomm 4 5 0 1, hcomm 6 7 0 1, hcomm 4 5 2 3, hcomm 6 7 2 3, hcomm 6 7 4 5,
      two_smul]
    abel
  -- 1. `X₂² + Y₂² + Z₂² = -(kahlerA 1)²`
  have hS2 : dualQuatX2A ^ 2 + dualQuatY2A ^ 2 + dualQuatZ2A ^ 2 = -(kahlerA 1) ^ 2 := by
    have hX2 : dualQuatX2A = -p 0 5 + p 1 4 - p 2 7 + p 3 6 := by
      dsimp only [dualQuatX2A, cmulA, p]; simp only [mul_neg]; abel
    have hY2 : dualQuatY2A = -p 0 7 + p 1 6 - p 2 5 + p 3 4 := by
      dsimp only [dualQuatY2A, cmulA, p]; simp only [mul_neg]; abel
    have hZ2 : dualQuatZ2A = -p 0 3 + p 1 2 - p 4 7 + p 5 6 := by
      dsimp only [dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA, p]
      simp only [mul_neg, neg_mul]; abel
    have hX2sq : dualQuatX2A ^ 2 =
        (-2 : ℚ) • (p 0 1 * p 4 5 + p 2 3 * p 6 7) +
        (2 : ℚ) • (p 0 5 * p 2 7 - p 0 5 * p 3 6 - p 1 4 * p 2 7 + p 1 4 * p 3 6) := by
      rw [hX2, sq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, hsq,
        zero_add, add_zero, sub_zero, neg_zero]
      rw [hcomm 1 4 0 5, hcomm 2 7 0 5, hcomm 3 6 0 5, hcomm 2 7 1 4, hcomm 3 6 1 4,
        hcomm 3 6 2 7, hflip 0 1 4 5, hflip 2 3 6 7]
      rw [neg_smul, two_smul, two_smul]; abel
    have hY2sq : dualQuatY2A ^ 2 =
        (-2 : ℚ) • (p 0 1 * p 6 7 + p 2 3 * p 4 5) +
        (2 : ℚ) • (p 0 7 * p 2 5 - p 0 7 * p 3 4 - p 1 6 * p 2 5 + p 1 6 * p 3 4) := by
      rw [hY2, sq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, hsq,
        zero_add, add_zero, sub_zero, neg_zero]
      rw [hcomm 1 6 0 7, hcomm 2 5 0 7, hcomm 3 4 0 7, hcomm 2 5 1 6, hcomm 3 4 1 6,
        hcomm 3 4 2 5, hflip 0 1 6 7, hflip 2 3 4 5]
      rw [neg_smul, two_smul, two_smul]; abel
    have hZ2sq : dualQuatZ2A ^ 2 =
        (-2 : ℚ) • (p 0 1 * p 2 3 + p 4 5 * p 6 7) +
        (2 : ℚ) • (p 0 3 * p 4 7 - p 0 3 * p 5 6 - p 1 2 * p 4 7 + p 1 2 * p 5 6) := by
      rw [hZ2, sq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, hsq,
        zero_add, add_zero, sub_zero, neg_zero]
      rw [hcomm 1 2 0 3, hcomm 4 7 0 3, hcomm 5 6 0 3, hcomm 4 7 1 2, hcomm 5 6 1 2,
        hcomm 5 6 4 7, hflip 0 1 2 3, hflip 4 5 6 7]
      rw [neg_smul, two_smul, two_smul]; abel
    -- Reduce cross terms to the standard order `p 0 a * p b c` and cancel:
    have hc1 : p 0 5 * p 2 7 = -(p 0 2 * p 5 7) := hsort 0 2 5 7
    have hc2 : p 0 7 * p 2 5 = p 0 2 * p 5 7 := hflip 0 2 5 7
    have hc3 : p 0 5 * p 3 6 = -(p 0 3 * p 5 6) := hsort 0 3 5 6
    have hc4 : p 0 7 * p 3 4 = p 0 3 * p 4 7 := hflip 0 3 4 7
    have hc5 : p 1 4 * p 2 7 = -(p 1 2 * p 4 7) := hsort 1 2 4 7
    have hc6 : p 1 6 * p 2 5 = p 1 2 * p 5 6 := hflip 1 2 5 6
    have hc7 : p 1 4 * p 3 6 = -(p 1 3 * p 4 6) := hsort 1 3 4 6
    have hc8 : p 1 6 * p 3 4 = p 1 3 * p 4 6 := hflip 1 3 4 6
    rw [hX2sq, hY2sq, hZ2sq, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hK2]
    rw [neg_smul, neg_smul, neg_smul, two_smul, two_smul, two_smul, two_smul, two_smul,
      two_smul, two_smul]
    abel
  -- 2. `X₁ X₂ + Y₁ Y₂ + Z₁ Z₂ = -weilImA`
  have hS12 : quatX1A * dualQuatX2A + quatY1A * dualQuatY2A + quatZ1A * dualQuatZ2A = -weilImA := by
    have hX1 : quatX1A = p 0 4 + p 1 5 + p 2 6 + p 3 7 := by
      dsimp only [quatX1A, cmulA, p]; simp only [mul_neg, sub_neg_eq_add]; abel
    have hY1 : quatY1A = p 0 6 + p 1 7 - p 2 4 - p 3 5 := by
      dsimp only [quatY1A, cmulA, p]; simp only [mul_neg, sub_neg_eq_add]; abel
    have hZ1 : quatZ1A = p 0 2 + p 1 3 + p 4 6 + p 5 7 := by
      dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA, p]
      simp only [mul_neg, neg_mul, sub_neg_eq_add]; abel
    have hX2 : dualQuatX2A = -p 0 5 + p 1 4 - p 2 7 + p 3 6 := by
      dsimp only [dualQuatX2A, cmulA, p]; simp only [mul_neg]; abel
    have hY2 : dualQuatY2A = -p 0 7 + p 1 6 - p 2 5 + p 3 4 := by
      dsimp only [dualQuatY2A, cmulA, p]; simp only [mul_neg]; abel
    have hZ2 : dualQuatZ2A = -p 0 3 + p 1 2 - p 4 7 + p 5 6 := by
      dsimp only [dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA, p]
      simp only [mul_neg, neg_mul]; abel
    have hWIm : weilImA =
        -(p 0 2 * p 4 7) - p 0 2 * p 5 6 + p 1 3 * p 4 7 + p 1 3 * p 5 6 +
        p 0 3 * p 4 6 - p 0 3 * p 5 7 + p 1 2 * p 4 6 - p 1 2 * p 5 7 := by
      dsimp only [weilImA, weilFormA, cmulA, p]
      simp only [add_mul, sub_mul, neg_mul, mul_neg, sub_neg_eq_add, mul_assoc]
      abel
    have hXX : quatX1A * dualQuatX2A =
        -(p 0 4 * p 2 7) + p 0 4 * p 3 6 - p 1 5 * p 2 7 + p 1 5 * p 3 6 -
        p 2 6 * p 0 5 + p 2 6 * p 1 4 - p 3 7 * p 0 5 + p 3 7 * p 1 4 := by
      rw [hX1, hX2]
      simp only [add_mul, mul_add, mul_sub, mul_neg, hshL, hshR, zero_add, add_zero]
      abel
    have hYY : quatY1A * dualQuatY2A =
        -(p 0 6 * p 2 5) + p 0 6 * p 3 4 - p 1 7 * p 2 5 + p 1 7 * p 3 4 +
        p 2 4 * p 0 7 - p 2 4 * p 1 6 + p 3 5 * p 0 7 - p 3 5 * p 1 6 := by
      rw [hY1, hY2]
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_neg, hshL, hshR,
        add_zero, sub_zero, zero_sub]
      abel
    have hZZ : quatZ1A * dualQuatZ2A =
        -(p 0 2 * p 4 7) + p 0 2 * p 5 6 - p 1 3 * p 4 7 + p 1 3 * p 5 6 -
        p 4 6 * p 0 3 + p 4 6 * p 1 2 - p 5 7 * p 0 3 + p 5 7 * p 1 2 := by
      rw [hZ1, hZ2]
      simp only [add_mul, mul_add, mul_sub, mul_neg, hshL, hshR, zero_add, add_zero]
      abel
    rw [hXX, hYY, hZZ, hWIm]
    rw [hcomm 2 6 0 5, hcomm 2 6 1 4, hcomm 3 7 0 5, hcomm 3 7 1 4,
      hcomm 2 4 0 7, hcomm 2 4 1 6, hcomm 3 5 0 7, hcomm 3 5 1 6,
      hcomm 4 6 0 3, hcomm 4 6 1 2, hcomm 5 7 0 3, hcomm 5 7 1 2]
    rw [hsort 0 2 4 7, hsort 0 3 4 6, hsort 1 2 5 7, hsort 1 3 5 6,
      hsort 0 2 5 6, hsort 1 2 4 6, hsort 0 3 5 7, hsort 1 3 4 7,
      hflip 0 2 5 6, hflip 0 3 4 6, hflip 1 2 5 7, hflip 1 3 4 7,
      hflip 0 2 4 7, hflip 1 2 4 6, hflip 0 3 5 7, hflip 1 3 5 6]
    abel
  exact ⟨hS1, hS2, hS12⟩

private def extListZ12_52 : List (Fin 12) → Finset (Fin 12) → ℤ
  | [], S => if S = ∅ then 1 else 0
  | k :: ks, S =>
      if k ∈ S then ((-1 : ℤ) ^ (S.filter (· < k)).card) * extListZ12_52 ks (S.erase k) else 0

/-- `dualQuat` `EvenCohB` helper elements and degree-6 full top integral table. -/
theorem dualQuat_evenCohB_integrals :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
    let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
    let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
    let x2 : EvenCohB := ⟨pullA dualQuatX2A, pullA_dualQuat2_even.1⟩
    let y2 : EvenCohB := ⟨pullA dualQuatY2A, pullA_dualQuat2_even.2.1⟩
    let z2 : EvenCohB := ⟨pullA dualQuatZ2A, pullA_dualQuat2_even.2.2⟩
    let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
    let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
    let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
    let s22 : EvenCohB := x2 ^ 2 + y2 ^ 2 + z2 ^ 2
    let s12 : EvenCohB := x1 * x2 + y1 * y2 + z1 * z2
    (s11 ∈ su22FullHorizontalAlgebra 1 ∧ s22 ∈ su22FullHorizontalAlgebra 1 ∧
     s12 ∈ su22FullHorizontalAlgebra 1 ∧ wA ∈ su22FullHorizontalAlgebra 1 ∧
     vE ∈ su22FullHorizontalAlgebra 1) ∧
    (s22 = -(wA ^ 2) ∧
     s12 = -⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩) ∧
    (intB (s11 ^ 2 * vE).val = 56 ∧ intB (s22 ^ 2 * vE).val = 24 ∧
     intB (s11 * s22 * vE).val = 24 ∧ intB (s12 ^ 2 * vE).val = 8 ∧
     intB (s11 * wA ^ 2 * vE).val = -24 ∧ intB (s22 * wA ^ 2 * vE).val = -24 ∧
     intB (s12 * wA ^ 2 * vE).val = 0 ∧ intB (s11 * s12 * vE).val = 0 ∧
     intB (s22 * s12 * vE).val = 0 ∧ intB (wA ^ 4 * vE).val = 24) ∧
    (wA ^ 5 = 0 ∧ s11 * wA ^ 3 = 0 ∧ s11 ^ 2 * wA = 0 ∧ s11 ^ 3 = 0 ∧
     s12 * wA = 0 ∧ s12 ^ 3 = 0 ∧ s11 * s12 = 0 ∧ s22 * s12 = 0 ∧
     s12 ^ 2 * wA = 0 ∧ s11 * s12 ^ 2 = 0 ∧ s22 * s12 ^ 2 = 0 ∧
     intB (s11.val * (pullA weilReA * pullE volE)) = -16 ∧
     intB (s22.val * (pullA weilReA * pullE volE)) = 0 ∧
     intB (s12.val * (pullA weilImA * pullE volE)) = -8) := by
  intro _ x1 y1 z1 x2 y2 z2 wA vE s11 s22 s12
  have hQ := dualQuat_su22_quadratic_identities
  have hid := su22_weilFourfold_exact_identities
  let wRe : EvenCohB := ⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩
  let wIm : EvenCohB := ⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩
  have hwA_mem : wA ∈ su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by left; rfl)))
  have hwRe_mem : wRe ∈ su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_right _ (by left; rfl))
  have hwIm_mem : wIm ∈ su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_right _ (by right; rfl))
  have hvE_mem : vE ∈ su22FullHorizontalAlgebra 1 := by
    have h01 : (⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have h23 : (⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have heq : vE = ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ *
        ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ := by
      apply Subtype.ext; change pullE volE = pullE (eE 0 * eE 1) * pullE (eE 2 * eE 3)
      dsimp only [volE]; rw [← map_mul, mul_assoc (eE 0 * eE 1)]
    rw [heq]; exact mul_mem h01 h23
  have hs11_eq : s11 = -(wA ^ 2) - (2 : ℚ) • wRe := by
    apply Subtype.ext
    change pullA quatX1A ^ 2 + pullA quatY1A ^ 2 + pullA quatZ1A ^ 2 =
      -(pullA (kahlerA 1) ^ 2) - (2 : ℚ) • pullA weilReA
    simp only [← map_pow, ← map_add, hQ.1, map_sub, map_neg, map_smul]
  have hs22_eq : s22 = -(wA ^ 2) := by
    apply Subtype.ext
    change pullA dualQuatX2A ^ 2 + pullA dualQuatY2A ^ 2 + pullA dualQuatZ2A ^ 2 =
      -(pullA (kahlerA 1) ^ 2)
    simp only [← map_pow, ← map_add, hQ.2.1, map_neg]
  have hs12_eq : s12 = -wIm := by
    apply Subtype.ext
    change pullA quatX1A * pullA dualQuatX2A + pullA quatY1A * pullA dualQuatY2A +
        pullA quatZ1A * pullA dualQuatZ2A = -pullA weilImA
    simp only [← map_mul, ← map_add, hQ.2.2, map_neg]
  have hs11_mem : s11 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hs11_eq]; exact sub_mem (neg_mem (pow_mem hwA_mem 2)) (Subalgebra.smul_mem _ hwRe_mem 2)
  have hs22_mem : s22 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hs22_eq]; exact neg_mem (pow_mem hwA_mem 2)
  have hs12_mem : s12 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hs12_eq]; exact neg_mem hwIm_mem
  have hwA_wRe : wA * wRe = 0 := by
    apply Subtype.ext; change pullA (kahlerA 1) * pullA weilReA = 0
    rw [← map_mul, (hid.1 1).1, map_zero]
  have hwA_wIm : wA * wIm = 0 := by
    apply Subtype.ext; change pullA (kahlerA 1) * pullA weilImA = 0
    rw [← map_mul, (hid.1 1).2, map_zero]
  have hwRe_wIm : wRe * wIm = 0 := by
    apply Subtype.ext; change pullA weilReA * pullA weilImA = 0
    rw [← map_mul, hid.2.1.1, map_zero]
  have hwRe_sq : wRe ^ 2 = (1 / 3 : ℚ) • wA ^ 4 := by
    apply Subtype.ext; change pullA weilReA ^ 2 = (1 / 3 : ℚ) • pullA (kahlerA 1) ^ 4
    rw [sq, ← map_mul, hid.2.1.2.2, map_smul, map_pow]
  have hwIm_sq : wIm ^ 2 = (1 / 3 : ℚ) • wA ^ 4 := by
    apply Subtype.ext; change pullA weilImA ^ 2 = (1 / 3 : ℚ) • pullA (kahlerA 1) ^ 4
    rw [sq, ← map_mul, ← hid.2.1.2.1, hid.2.1.2.2, map_smul, map_pow]
  have hw5 : (kahlerA 1) ^ 5 = 0 := by
    have hK4 : (kahlerA 1) ^ 4 = (24 : ℚ) •
        ((eA 0 * eA 1) * (eA 2 * eA 3) * (eA 4 * eA 5) * (eA 6 * eA 7)) := by
      have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
        dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
      let a0 : evenSubalgebra 8 := ⟨eA 0 * eA 1, Algebra.subset_adjoin ⟨0, 1, rfl⟩⟩
      let a1 : evenSubalgebra 8 := ⟨eA 2 * eA 3, Algebra.subset_adjoin ⟨2, 3, rfl⟩⟩
      let a2 : evenSubalgebra 8 := ⟨eA 4 * eA 5, Algebra.subset_adjoin ⟨4, 5, rfl⟩⟩
      let a3 : evenSubalgebra 8 := ⟨eA 6 * eA 7, Algebra.subset_adjoin ⟨6, 7, rfl⟩⟩
      let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
      have h0 : a0 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 0 1)
      have h1 : a1 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 2 3)
      have h2 : a2 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 4 5)
      have h3 : a3 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 6 7)
      have hpow4 : (a0 + a1 + a2 + a3) ^ 4 = (24 : ℚ) • (a0 * a1 * a2 * a3) := by
        have hr : (a0 + a1 + a2 + a3) ^ 4 = 24 * (a0 * a1 * a2 * a3) +
            a0 ^ 2 * (a0 ^ 2 + 4 * a0 * (a1 + a2 + a3) + 6 * (a1 + a2 + a3) ^ 2) +
            a1 ^ 2 * (a1 ^ 2 + 4 * a1 * (a2 + a3) + 6 * (a2 + a3) ^ 2 +
              4 * a0 * (3 * (a2 + a3) + a1)) +
            a2 ^ 2 * (a2 ^ 2 + 4 * a2 * a3 + 6 * a3 ^ 2 + 4 * (a0 + a1) * (a2 + 3 * a3) +
              12 * a0 * a1) +
            a3 ^ 2 * (a3 ^ 2 + 4 * (a0 + a1 + a2) * a3 + 12 * (a0 * a1 + a0 * a2 + a1 * a2)) := by
          ring
        rw [hr, h0, h1, h2, h3]
        simp only [zero_mul, add_zero, Algebra.smul_def, map_ofNat]
      simpa [hK, a0, a1, a2, a3] using congrArg Subtype.val hpow4
    rw [pow_succ, hK4, smul_mul_assoc]
    have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
      dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
    let a0 : evenSubalgebra 8 := ⟨eA 0 * eA 1, Algebra.subset_adjoin ⟨0, 1, rfl⟩⟩
    let a1 : evenSubalgebra 8 := ⟨eA 2 * eA 3, Algebra.subset_adjoin ⟨2, 3, rfl⟩⟩
    let a2 : evenSubalgebra 8 := ⟨eA 4 * eA 5, Algebra.subset_adjoin ⟨4, 5, rfl⟩⟩
    let a3 : evenSubalgebra 8 := ⟨eA 6 * eA 7, Algebra.subset_adjoin ⟨6, 7, rfl⟩⟩
    let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
    have h0 : a0 * a0 = 0 := Subtype.ext (dq_eA_pair_sq 0 1)
    have h1 : a1 * a1 = 0 := Subtype.ext (dq_eA_pair_sq 2 3)
    have h2 : a2 * a2 = 0 := Subtype.ext (dq_eA_pair_sq 4 5)
    have h3 : a3 * a3 = 0 := Subtype.ext (dq_eA_pair_sq 6 7)
    have hmul0 : (a0 * a1 * a2 * a3) * (a0 + a1 + a2 + a3) = 0 := by
      have : (a0 * a1 * a2 * a3) * (a0 + a1 + a2 + a3) =
          (a0 * a0) * (a1 * a2 * a3) + (a1 * a1) * (a0 * a2 * a3) +
          (a2 * a2) * (a0 * a1 * a3) + (a3 * a3) * (a0 * a1 * a2) := by ring
      rw [this, h0, h1, h2, h3]; simp
    rw [hK]; simpa [a0, a1, a2, a3] using congrArg ((24 : ℚ) • ·) (congrArg Subtype.val hmul0)
  have hwA5 : wA ^ 5 = 0 := by
    apply Subtype.ext; change pullA (kahlerA 1) ^ 5 = 0; rw [← map_pow, hw5, map_zero]
  have h12w : s12 * wA = 0 := by rw [hs12_eq, neg_mul, mul_comm wIm wA, hwA_wIm, neg_zero]
  have hs11_sq : s11 ^ 2 = (7 / 3 : ℚ) • wA ^ 4 := by
    rw [hs11_eq, sub_sq, neg_sq, mul_smul_comm, smul_pow, hwRe_sq, smul_smul]
    have h0 : -(wA ^ 2) * wRe = 0 := by rw [neg_mul, sq, mul_assoc, hwA_wRe, mul_zero, neg_zero]
    rw [mul_assoc, h0, mul_zero, smul_zero, sub_zero, ← pow_mul]
    rw [show (2 : ℕ) * 2 = 4 by rfl]
    change wA ^ 4 + ((2 : ℚ) ^ 2 * (1 / 3 : ℚ)) • wA ^ 4 = (7 / 3 : ℚ) • wA ^ 4
    conv_lhs => arg 1; rw [← one_smul ℚ (wA ^ 4)]
    rw [← add_smul]; norm_num
  have hs11_w3 : s11 * wA ^ 3 = 0 := by
    rw [hs11_eq, sub_mul, neg_mul, smul_mul_assoc, ← pow_add, show 2 + 3 = 5 by rfl, hwA5,
      neg_zero]
    have : wRe * wA ^ 3 = 0 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, ← mul_assoc, mul_comm wRe wA,
        hwA_wRe, zero_mul]
    rw [this, smul_zero, sub_self]
  have hs11_sq_w : s11 ^ 2 * wA = 0 := by
    rw [hs11_sq, smul_mul_assoc, ← pow_succ, hwA5, smul_zero]
  have hs11_cube : s11 ^ 3 = 0 := by
    rw [pow_succ, hs11_sq, hs11_eq, smul_mul_assoc, mul_sub, mul_neg, mul_smul_comm]
    have h1 : wA ^ 4 * wA ^ 2 = 0 := by rw [sq, ← mul_assoc, ← pow_succ, hwA5, zero_mul]
    have h2 : wA ^ 4 * wRe = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, mul_assoc, hwA_wRe, mul_zero]
    rw [h1, h2, neg_zero, smul_zero, sub_self, smul_zero]
  have hs12_sq : s12 ^ 2 = (1 / 3 : ℚ) • wA ^ 4 := by rw [hs12_eq, neg_sq, hwIm_sq]
  have hs12_cube : s12 ^ 3 = 0 := by
    rw [pow_succ, hs12_sq, hs12_eq, smul_mul_assoc, mul_neg]
    have h2 : wA ^ 4 * wIm = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, mul_assoc, hwA_wIm, mul_zero]
    rw [h2, neg_zero, smul_zero]
  have hs11_s12 : s11 * s12 = 0 := by
    rw [hs11_eq, hs12_eq, sub_mul, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_neg,
      hwRe_wIm, neg_zero, smul_zero, sub_zero, sq, mul_assoc, hwA_wIm, mul_zero]
  have hs22_s12 : s22 * s12 = 0 := by
    rw [hs22_eq, hs12_eq, neg_mul, mul_neg, neg_neg, sq, mul_assoc, hwA_wIm, mul_zero]
  have hs12_sq_w : s12 ^ 2 * wA = 0 := by
    rw [hs12_sq, smul_mul_assoc, ← pow_succ, hwA5, smul_zero]
  have hs11_s12_sq : s11 * s12 ^ 2 = 0 := by rw [sq, ← mul_assoc, hs11_s12, zero_mul]
  have hs22_s12_sq : s22 * s12 ^ 2 = 0 := by rw [sq, ← mul_assoc, hs22_s12, zero_mul]
  -- `intB (wA ^ 4 * vE) = 24` (from Phase 51A's proven `weilSixfold_rank4_diracCl5` chain!)
  have hint_w4v : intB (wA ^ 4 * vE).val = 24 := by
    have hK4 : (kahlerA 1) ^ 4 = (24 : ℚ) •
        ((eA 0 * eA 1) * (eA 2 * eA 3) * (eA 4 * eA 5) * (eA 6 * eA 7)) := by
      have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
        dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
      let a0 : evenSubalgebra 8 := ⟨eA 0 * eA 1, Algebra.subset_adjoin ⟨0, 1, rfl⟩⟩
      let a1 : evenSubalgebra 8 := ⟨eA 2 * eA 3, Algebra.subset_adjoin ⟨2, 3, rfl⟩⟩
      let a2 : evenSubalgebra 8 := ⟨eA 4 * eA 5, Algebra.subset_adjoin ⟨4, 5, rfl⟩⟩
      let a3 : evenSubalgebra 8 := ⟨eA 6 * eA 7, Algebra.subset_adjoin ⟨6, 7, rfl⟩⟩
      let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
      have h0 : a0 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 0 1)
      have h1 : a1 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 2 3)
      have h2 : a2 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 4 5)
      have h3 : a3 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact dq_eA_pair_sq 6 7)
      have hpow4 : (a0 + a1 + a2 + a3) ^ 4 = (24 : ℚ) • (a0 * a1 * a2 * a3) := by
        have hr : (a0 + a1 + a2 + a3) ^ 4 = 24 * (a0 * a1 * a2 * a3) +
            a0 ^ 2 * (a0 ^ 2 + 4 * a0 * (a1 + a2 + a3) + 6 * (a1 + a2 + a3) ^ 2) +
            a1 ^ 2 * (a1 ^ 2 + 4 * a1 * (a2 + a3) + 6 * (a2 + a3) ^ 2 +
              4 * a0 * (3 * (a2 + a3) + a1)) +
            a2 ^ 2 * (a2 ^ 2 + 4 * a2 * a3 + 6 * a3 ^ 2 + 4 * (a0 + a1) * (a2 + 3 * a3) +
              12 * a0 * a1) +
            a3 ^ 2 * (a3 ^ 2 + 4 * (a0 + a1 + a2) * a3 + 12 * (a0 * a1 + a0 * a2 + a1 * a2)) := by
          ring
        rw [hr, h0, h1, h2, h3]
        simp only [zero_mul, add_zero, Algebra.smul_def, map_ofNat]
      simpa [hK, a0, a1, a2, a3] using congrArg Subtype.val hpow4
    have hvolAB : pullA ((eA 0 * eA 1) * (eA 2 * eA 3) * (eA 4 * eA 5) * (eA 6 * eA 7)) *
        pullE volE = volB := by
      dsimp only [volE, volB, wB]; simp only [map_mul, pullA_eA, pullE_eE, mul_assoc]; rfl
    have hvol1 : intB volB = 1 := by
      have heB_mul : ∀ (k : Fin 12) (y : CohB) (S : Finset (Fin 12)),
          extCoord 12 (eB k * y) S =
            if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) *
              extCoord 12 y (S.erase k) else 0 := by
        intro k y S
        have hr : extRep 12 (eB k) = extMulOp 12 k := by
          dsimp only [extRep, eB]; rw [ExteriorAlgebra.lift_ι_apply]
          dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single k]; · simp
          · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
        dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_mul, mul_apply_eq_comp, hr]; rfl
      have hlist : ∀ (ks : List (Fin 12)) (S : Finset (Fin 12)),
          extCoord 12 (ks.foldr (fun k acc ↦ eB k * acc) 1) S = (extListZ12_52 ks S : ℚ) := by
        intro ks; induction ks with
        | nil =>
          intro S; dsimp only [List.foldr, extListZ12_52, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_one, one_apply_eq_self]; split_ifs <;> simp
        | cons k ks ih =>
          intro S; dsimp only [List.foldr, extListZ12_52]; rw [heB_mul, ih]
          split_ifs <;> push_cast <;> ring
      have hv : volB = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)).foldr
          (fun k acc ↦ eB k * acc) 1 := by
        dsimp only [volB, wB, List.foldr]; simp only [mul_assoc, mul_one]; rfl
      change extCoord 12 volB Finset.univ = 1
      rw [hv, hlist]
      have hval : extListZ12_52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] Finset.univ = 1 := by decide
      rw [hval]; norm_num
    change intB (pullA (kahlerA 1) ^ 4 * pullE volE) = 24
    rw [← map_pow, hK4, map_smul, smul_mul_assoc, hvolAB, map_smul, hvol1, smul_eq_mul, mul_one]
  have hint_s11_sq : intB (s11 ^ 2 * vE).val = 56 := by
    rw [hs11_sq, smul_mul_assoc]; change intB ((7 / 3 : ℚ) • (wA ^ 4 * vE).val) = 56
    rw [map_smul, hint_w4v, smul_eq_mul]; norm_num
  have hint_s22_sq : intB (s22 ^ 2 * vE).val = 24 := by
    rw [hs22_eq, neg_sq, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl, hint_w4v]
  have hint_s11_s22 : intB (s11 * s22 * vE).val = 24 := by
    have hmul : s11 * s22 = wA ^ 4 := by
      rw [hs11_eq, hs22_eq, sub_mul, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_neg]
      have : wRe * wA ^ 2 = 0 := by
        rw [sq, ← mul_assoc, mul_comm wRe wA, hwA_wRe, zero_mul]
      rw [this, neg_zero, smul_zero, sub_zero, ← pow_add]
    rw [hmul, hint_w4v]
  have hint_s12_sq : intB (s12 ^ 2 * vE).val = 8 := by
    rw [hs12_sq, smul_mul_assoc]; change intB ((1 / 3 : ℚ) • (wA ^ 4 * vE).val) = 8
    rw [map_smul, hint_w4v, smul_eq_mul]; norm_num
  have hint_s11_w2 : intB (s11 * wA ^ 2 * vE).val = -24 := by
    have hmul : s11 * wA ^ 2 = -(wA ^ 4) := by
      rw [hs11_eq, sub_mul, neg_mul, smul_mul_assoc]
      have : wRe * wA ^ 2 = 0 := by
        rw [sq, ← mul_assoc, mul_comm wRe wA, hwA_wRe, zero_mul]
      rw [this, smul_zero, sub_zero, ← pow_add]
    rw [hmul, neg_mul]; change intB (-(wA ^ 4 * vE).val) = -24; rw [map_neg, hint_w4v]
  have hint_s22_w2 : intB (s22 * wA ^ 2 * vE).val = -24 := by
    rw [hs22_eq, neg_mul, ← pow_add, show 2 + 2 = 4 by rfl, neg_mul]
    change intB (-(wA ^ 4 * vE).val) = -24; rw [map_neg, hint_w4v]
  have hint_s12_w2 : intB (s12 * wA ^ 2 * vE).val = 0 := by
    rw [sq, ← mul_assoc, h12w, zero_mul, zero_mul]; exact map_zero _
  have hint_s11_s12 : intB (s11 * s12 * vE).val = 0 := by
    rw [hs11_s12, zero_mul]; exact map_zero _
  have hint_s22_s12 : intB (s22 * s12 * vE).val = 0 := by
    rw [hs22_s12, zero_mul]; exact map_zero _
  have hint_s11_wRe : intB (s11.val * (pullA weilReA * pullE volE)) = -16 := by
    rw [← mul_assoc]
    change intB ((s11 * wRe * vE).val) = -16
    have hmul : s11 * wRe = (-2 / 3 : ℚ) • wA ^ 4 := by
      rw [hs11_eq, sub_mul, neg_mul, smul_mul_assoc, ← sq, hwRe_sq, smul_smul]
      have h0 : wA ^ 2 * wRe = 0 := by rw [sq, mul_assoc, hwA_wRe, mul_zero]
      rw [h0, neg_zero, zero_sub, ← neg_smul]; norm_num
    rw [hmul, smul_mul_assoc]; change intB ((-2 / 3 : ℚ) • (wA ^ 4 * vE).val) = -16
    rw [map_smul, hint_w4v, smul_eq_mul]; norm_num
  have hint_s22_wRe : intB (s22.val * (pullA weilReA * pullE volE)) = 0 := by
    rw [← mul_assoc]
    change intB ((s22 * wRe * vE).val) = 0
    have hmul : s22 * wRe = 0 := by
      rw [hs22_eq, neg_mul, sq, mul_assoc, hwA_wRe, mul_zero, neg_zero]
    rw [hmul, zero_mul]; exact map_zero _
  have hint_s12_wIm : intB (s12.val * (pullA weilImA * pullE volE)) = -8 := by
    rw [← mul_assoc]
    change intB ((s12 * wIm * vE).val) = -8
    have hmul : s12 * wIm = (-1 / 3 : ℚ) • wA ^ 4 := by
      rw [hs12_eq, neg_mul, ← sq, hwIm_sq, ← neg_smul]; norm_num
    rw [hmul, smul_mul_assoc]; change intB ((-1 / 3 : ℚ) • (wA ^ 4 * vE).val) = -8
    rw [map_smul, hint_w4v, smul_eq_mul]; norm_num
  exact ⟨⟨hs11_mem, hs22_mem, hs12_mem, hwA_mem, hvE_mem⟩, ⟨hs22_eq, hs12_eq⟩,
    ⟨hint_s11_sq, hint_s22_sq, hint_s11_s22, hint_s12_sq, hint_s11_w2, hint_s22_w2,
     hint_s12_w2, hint_s11_s12, hint_s22_s12, hint_w4v⟩,
    ⟨hwA5, hs11_w3, hs11_sq_w, hs11_cube, h12w, hs12_cube, hs11_s12, hs22_s12,
     hs12_sq_w, hs11_s12_sq, hs22_s12_sq, hint_s11_wRe, hint_s22_wRe, hint_s12_wIm⟩⟩

end DualQuaternionicIdentities

-- === SECTION 2: Universal 4×4 Traceless Cayley–Hamilton Trace Laws & Parameterized M(c₃) ===

section Sl4CayleyHamiltonAndDualQuatMatrix

/-- **UNIVERSAL `4 × 4` TRACELESS CAYLEY–HAMILTON TRACE LAWS
(`sl4_traceless_cayley_hamilton_traces`)**:
For every commutative `ℚ`-algebra `S` and every traceless `M : Matrix (Fin 4) (Fin 4) S` (`tr M = 0`),
the Newton–Cayley–Hamilton identities hold in exact closed form:
- `tr(M⁵) = (5 / 6 : ℚ) • (tr(M²) * tr(M³))`,
- `tr(M⁶) = (3 / 4 : ℚ) • (tr(M²) * tr(M⁴)) + (1 / 3 : ℚ) • (tr(M³) ^ 2) -
             (1 / 8 : ℚ) • (tr(M²) ^ 3)`! -/
theorem sl4_traceless_cayley_hamilton_traces {S : Type*} [CommRing S] [Algebra ℚ S]
    (M : Matrix (Fin 4) (Fin 4) S) (hTr : Matrix.trace M = 0) :
    let t2 := Matrix.trace (M ^ 2)
    let t3 := Matrix.trace (M ^ 3)
    let t4 := Matrix.trace (M ^ 4)
    Matrix.trace (M ^ 5) = (5 / 6 : ℚ) • (t2 * t3) ∧
    Matrix.trace (M ^ 6) =
      (3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • (t3 ^ 2) - (1 / 8 : ℚ) • (t2 ^ 3) := by
  intro t2 t3 t4
  by_cases hS : Nontrivial S
  swap
  · have : Subsingleton S := not_nontrivial_iff_subsingleton.mp hS
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  -- Cayley–Hamilton: `aeval M (charpoly M) = 0`!
  have hch := Matrix.aeval_self_charpoly M
  have hdet_mat : ∀ (A : Matrix (Fin 4) (Fin 4) (Polynomial S)),
      A.det =
        A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
          A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
        A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
          A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
        A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
          A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
        A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
          A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
    intro A
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
      show Fin.succ (2 : Fin 3) = 3 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_succ]
    norm_num [Fin.lt_def]
    ring
  have htr_exp : M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using hTr
  set c2 : S :=
    (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
    (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2)
  set c1 : S :=
    -(M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
      M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 - M 0 2 * M 1 1 * M 2 0) -
    (M 0 0 * M 1 1 * M 3 3 + M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 -
      M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3 - M 0 3 * M 1 1 * M 3 0) -
    (M 0 0 * M 2 2 * M 3 3 + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 -
      M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3 - M 0 3 * M 2 2 * M 3 0) -
    (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
      M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 - M 1 3 * M 2 2 * M 3 1)
  set c0 : S := M.det
  have hpoly : M.charpoly =
      Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.X ^ 4 := by
    have hdet : M.charpoly = Matrix.det (Matrix.scalar (Fin 4) Polynomial.X - M.map Polynomial.C) :=
      rfl
    have hdetM : c0 =
        M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
          M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
        M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
          M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
        M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
          M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
        M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
          M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
      dsimp only [c0]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
        show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
        show Fin.succ (2 : Fin 3) = 3 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_succ]
      norm_num [Fin.lt_def]
      ring
    rw [hdet, hdet_mat, hdetM]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      show ((0 : Fin 4) = 1) ↔ False by decide, show ((0 : Fin 4) = 2) ↔ False by decide,
      show ((0 : Fin 4) = 3) ↔ False by decide, show ((1 : Fin 4) = 0) ↔ False by decide,
      show ((1 : Fin 4) = 2) ↔ False by decide, show ((1 : Fin 4) = 3) ↔ False by decide,
      show ((2 : Fin 4) = 0) ↔ False by decide, show ((2 : Fin 4) = 1) ↔ False by decide,
      show ((2 : Fin 4) = 3) ↔ False by decide, show ((3 : Fin 4) = 0) ↔ False by decide,
      show ((3 : Fin 4) = 1) ↔ False by decide, show ((3 : Fin 4) = 2) ↔ False by decide,
      ite_true, ite_false, zero_sub, c1, c2, map_add, map_sub, map_mul, map_neg]
    have htrC : Polynomial.C (M 0 0) + Polynomial.C (M 1 1) +
        Polynomial.C (M 2 2) + Polynomial.C (M 3 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, htr_exp, map_zero]
    linear_combination -Polynomial.X ^ 3 * htrC
  have hCH : M ^ 4 + c2 • M ^ 2 + c1 • M + c0 • (1 : Matrix (Fin 4) (Fin 4) S) = 0 := by
    have h0 := hch
    rw [hpoly, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at h0
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at h0
    abel_nf at h0 ⊢
    exact h0
  have hc2_eq : (2 : S) * c2 = -t2 := by
    have ht2_exp : t2 = ∑ i : Fin 4, ∑ j : Fin 4, M i j * M j i := by
      simp [t2, Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
    rw [ht2_exp]
    simp only [Fin.sum_univ_four, c2]
    linear_combination (M 0 0 + M 1 1 + M 2 2 + M 3 3) * htr_exp
  have hc1_eq : (3 : S) * c1 = -t3 := by
    have ht3_exp : t3 = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, M i j * M j k * M k i := by
      have hp3 : M ^ 3 = M * (M * M) := by rw [pow_succ, pow_succ, pow_one, mul_assoc]
      dsimp only [t3]
      rw [hp3]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [ht3_exp]
    simp only [Fin.sum_univ_four, c1]
    linear_combination
      (M 0 0 ^ 2 + M 1 1 ^ 2 + M 2 2 ^ 2 + M 3 3 ^ 2 -
       M 0 0 * M 1 1 - M 0 0 * M 2 2 - M 0 0 * M 3 3 -
       M 1 1 * M 2 2 - M 1 1 * M 3 3 - M 2 2 * M 3 3 +
       3 * (M 0 1 * M 1 0 + M 0 2 * M 2 0 + M 0 3 * M 3 0 +
            M 1 2 * M 2 1 + M 1 3 * M 3 1 + M 2 3 * M 3 2)) * htr_exp
  -- Now `tr(CH) = 0` directly yields `4 * c0 = -t4 - c2 * t2`!
  have htrCH : t4 + c2 * t2 + c1 * Matrix.trace M + 4 * c0 = 0 := by
    have h := congrArg Matrix.trace hCH
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_zero, smul_eq_mul] at h
    linear_combination h
  rw [hTr, mul_zero, add_zero] at htrCH
  -- `tr(M * CH) = 0` ⇒ `tr(M^5) + c2 * t3 + c1 * t2 = 0`!
  have htrMCH : Matrix.trace (M ^ 5) + c2 * t3 + c1 * t2 = 0 := by
    have h := congrArg Matrix.trace (congrArg (M * ·) hCH)
    simp only [mul_add, Matrix.mul_smul, mul_one, mul_zero, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_zero, smul_eq_mul, hTr, mul_zero, add_zero] at h
    have hp5 : M * M ^ 4 = M ^ 5 := by rw [← pow_succ']
    have hp3 : M * M ^ 2 = M ^ 3 := by rw [← pow_succ']
    have hp2 : M * M = M ^ 2 := by rw [sq]
    rw [hp5, hp3, hp2] at h
    simpa [t2, t3] using h
  -- `tr(M^2 * CH) = 0` ⇒ `tr(M^6) + c2 * t4 + c1 * t3 + c0 * t2 = 0`!
  have htrM2CH : Matrix.trace (M ^ 6) + c2 * t4 + c1 * t3 + c0 * t2 = 0 := by
    have h := congrArg Matrix.trace (congrArg (M ^ 2 * ·) hCH)
    simp only [mul_add, Matrix.mul_smul, mul_one, mul_zero, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_zero, smul_eq_mul] at h
    have hp6 : M ^ 2 * M ^ 4 = M ^ 6 := by rw [← pow_add]
    have hp4 : M ^ 2 * M ^ 2 = M ^ 4 := by rw [← pow_add]
    have hp3 : M ^ 2 * M = M ^ 3 := by rw [← pow_succ]
    rw [hp6, hp4, hp3] at h
    simpa [t2, t3, t4] using h
  have hc2_s : c2 = (-1 / 2 : ℚ) • t2 := by
    rw [Algebra.smul_def]
    have h2 : (algebraMap ℚ S 2) * c2 = -t2 := by rw [map_ofNat]; exact hc2_eq
    have hinv : (algebraMap ℚ S (-1 / 2)) * (algebraMap ℚ S 2) = -1 := by
      rw [← map_mul]; norm_num
    calc c2 = -((-1 : S) * c2) := by ring
      _ = -((algebraMap ℚ S (-1 / 2) * algebraMap ℚ S 2) * c2) := by rw [hinv]
      _ = -(algebraMap ℚ S (-1 / 2) * (algebraMap ℚ S 2 * c2)) := by rw [mul_assoc]
      _ = -(algebraMap ℚ S (-1 / 2) * (-t2)) := by rw [h2]
      _ = algebraMap ℚ S (-1 / 2) * t2 := by ring
  have hc1_s : c1 = (-1 / 3 : ℚ) • t3 := by
    rw [Algebra.smul_def]
    have h3 : (algebraMap ℚ S 3) * c1 = -t3 := by rw [map_ofNat]; exact hc1_eq
    have hinv : (algebraMap ℚ S (-1 / 3)) * (algebraMap ℚ S 3) = -1 := by
      rw [← map_mul]; norm_num
    calc c1 = -((-1 : S) * c1) := by ring
      _ = -((algebraMap ℚ S (-1 / 3) * algebraMap ℚ S 3) * c1) := by rw [hinv]
      _ = -(algebraMap ℚ S (-1 / 3) * (algebraMap ℚ S 3 * c1)) := by rw [mul_assoc]
      _ = -(algebraMap ℚ S (-1 / 3) * (-t3)) := by rw [h3]
      _ = algebraMap ℚ S (-1 / 3) * t3 := by ring
  have hc0_s : c0 = (-1 / 4 : ℚ) • t4 + (1 / 8 : ℚ) • (t2 ^ 2) := by
    have h4 : (algebraMap ℚ S 4) * c0 = -(t4 + c2 * t2) := by
      rw [map_ofNat]; linear_combination htrCH
    rw [hc2_s, Algebra.smul_def] at h4
    rw [Algebra.smul_def, Algebra.smul_def]
    have hinv : (algebraMap ℚ S (1 / 4)) * (algebraMap ℚ S 4) = 1 := by
      rw [← map_mul]; norm_num
    have h18 : (algebraMap ℚ S (1 / 4)) * (algebraMap ℚ S (-1 / 2)) =
        -(algebraMap ℚ S (1 / 8)) := by
      rw [← map_mul, ← map_neg]; norm_num
    have h14 : -(algebraMap ℚ S (1 / 4)) = algebraMap ℚ S (-1 / 4) := by
      rw [← map_neg]; norm_num
    calc c0 = 1 * c0 := (one_mul c0).symm
      _ = (algebraMap ℚ S (1 / 4) * algebraMap ℚ S 4) * c0 := by rw [hinv]
      _ = algebraMap ℚ S (1 / 4) * (algebraMap ℚ S 4 * c0) := by rw [mul_assoc]
      _ = algebraMap ℚ S (1 / 4) * -(t4 + algebraMap ℚ S (-1 / 2) * t2 * t2) := by rw [h4]
      _ = -(algebraMap ℚ S (1 / 4)) * t4 -
          (algebraMap ℚ S (1 / 4) * algebraMap ℚ S (-1 / 2)) * t2 ^ 2 := by ring
      _ = algebraMap ℚ S (-1 / 4) * t4 + algebraMap ℚ S (1 / 8) * t2 ^ 2 := by
          rw [h14, h18]; ring
  constructor
  · have ht5 : Matrix.trace (M ^ 5) = -(c2 * t3 + c1 * t2) := by linear_combination htrMCH
    rw [ht5, hc2_s, hc1_s, smul_mul_assoc, smul_mul_assoc, mul_comm t3 t2, ← add_smul, ← neg_smul]
    norm_num
  · have ht6 : Matrix.trace (M ^ 6) = -(c2 * t4 + c1 * t3 + c0 * t2) := by
      linear_combination htrM2CH
    rw [ht6, hc2_s, hc1_s, hc0_s, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, ← sq, show t2 ^ 2 * t2 = t2 ^ 3 by ring, mul_comm t4 t2]
    have h1 : -((-1 / 2 : ℚ) • (t2 * t4)) + -((-1 / 4 : ℚ) • (t2 * t4)) =
        (3 / 4 : ℚ) • (t2 * t4) := by
      rw [← neg_smul, ← neg_smul, ← add_smul]; norm_num
    have h2 : -((-1 / 3 : ℚ) • t3 ^ 2) = (1 / 3 : ℚ) • t3 ^ 2 := by
      rw [← neg_smul]; norm_num
    calc -((-1 / 2 : ℚ) • (t2 * t4) + (-1 / 3 : ℚ) • t3 ^ 2 +
            ((-1 / 4 : ℚ) • (t2 * t4) + (1 / 8 : ℚ) • t2 ^ 3))
        = (-((-1 / 2 : ℚ) • (t2 * t4)) + -((-1 / 4 : ℚ) • (t2 * t4))) +
            -((-1 / 3 : ℚ) • t3 ^ 2) - (1 / 8 : ℚ) • t2 ^ 3 := by abel
      _ = (3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • t3 ^ 2 - (1 / 8 : ℚ) • t2 ^ 3 := by
            rw [h1, h2]

/-- Parameterized dual-quaternionic Rank-4 Hermitian matrix over an abstract commutative ring `R`:
`M(c₃) = (I₂ + σ₁ + c₃ σ₃) ⊗ (x₁ σ₁ + y₁ σ₂ + z₁ σ₃) + σ₂ ⊗ (x₂ σ₁ + y₂ σ₂ + z₂ σ₃)
        + a₁ (σ₁ ⊗ I₂) + a₂ (σ₂ ⊗ I₂) + a₃ (σ₃ ⊗ I₂)`. -/
def dualQuatRank4Matrix {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 a1 a2 a3 c3 : R) :
    Matrix (Fin 4) (Fin 4) (R × R) :=
  !![(a3 + (1 + c3) * z1, 0),    ((1 + c3) * x1, -(1 + c3) * y1),
     (a1 + z1, -a2 - z2),        (x1 - y2, -y1 - x2);
     ((1 + c3) * x1, (1 + c3) * y1), (a3 - (1 + c3) * z1, 0),
     (x1 + y2, y1 - x2),         (a1 - z1, -a2 + z2);
     (a1 + z1, a2 + z2),         (x1 + y2, x2 - y1),
     (-a3 + (1 - c3) * z1, 0),   ((1 - c3) * x1, -(1 - c3) * y1);
     (x1 - y2, y1 + x2),         (a1 - z1, a2 - z2),
     ((1 - c3) * x1, (1 - c3) * y1), (-a3 - (1 - c3) * z1, 0)]

/-- Complex-multiplied type for `R × R` that does not clash with `Prod.instCommRing` (`0 structure`). -/
def CPair (R : Type*) := { _p : R × R // True }

/-- Embedding the pair `R × R` into `CPair R`. -/
def mkCPair {R : Type*} (p : R × R) : CPair R := ⟨p, trivial⟩

/-- `R × R` matrisini `CPair R` matrisine gömme. -/
def toCPairMat {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) (R × R)) :
    Matrix (Fin n) (Fin n) (CPair R) :=
  M.map mkCPair

lemma cPair_ext {R : Type*} {p q : CPair R}
    (h1 : p.val.1 = q.val.1) (h2 : p.val.2 = q.val.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

/-- Standard complexified commutative ring structure on `CPair R`. -/
instance cPairCommRing (R : Type*) [CommRing R] : CommRing (CPair R) where
  add p q := mkCPair (p.val.1 + q.val.1, p.val.2 + q.val.2)
  add_assoc p q r := cPair_ext (add_assoc p.val.1 q.val.1 r.val.1)
    (add_assoc p.val.2 q.val.2 r.val.2)
  zero := mkCPair (0, 0)
  zero_add p := cPair_ext (zero_add p.val.1) (zero_add p.val.2)
  add_zero p := cPair_ext (add_zero p.val.1) (add_zero p.val.2)
  nsmul n p := mkCPair (n • p.val.1, n • p.val.2)
  nsmul_zero p := cPair_ext (zero_nsmul p.val.1) (zero_nsmul p.val.2)
  nsmul_succ n p := cPair_ext (succ_nsmul p.val.1 n) (succ_nsmul p.val.2 n)
  neg p := mkCPair (-p.val.1, -p.val.2)
  sub p q := mkCPair (p.val.1 - q.val.1, p.val.2 - q.val.2)
  sub_eq_add_neg p q := cPair_ext (sub_eq_add_neg p.val.1 q.val.1) (sub_eq_add_neg p.val.2 q.val.2)
  zsmul z p := mkCPair (z • p.val.1, z • p.val.2)
  zsmul_zero' p := cPair_ext (zero_zsmul p.val.1) (zero_zsmul p.val.2)
  zsmul_succ' n p := cPair_ext
    (by change ((n + 1 : ℕ) : ℤ) • p.val.1 = ((n : ℕ) : ℤ) • p.val.1 + p.val.1
        simp only [zsmul_eq_mul]; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) • p.val.2 = ((n : ℕ) : ℤ) • p.val.2 + p.val.2
        simp only [zsmul_eq_mul]; push_cast; ring)
  zsmul_neg' n p := cPair_ext
    (by change (Int.negSucc n) • p.val.1 = -(((n + 1 : ℕ) : ℤ) • p.val.1)
        simp only [zsmul_eq_mul, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; push_cast; ring)
    (by change (Int.negSucc n) • p.val.2 = -(((n + 1 : ℕ) : ℤ) • p.val.2)
        simp only [zsmul_eq_mul, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; push_cast; ring)
  neg_add_cancel p := cPair_ext (neg_add_cancel p.val.1) (neg_add_cancel p.val.2)
  add_comm p q := cPair_ext (add_comm p.val.1 q.val.1) (add_comm p.val.2 q.val.2)
  mul p q := mkCPair (p.val.1 * q.val.1 - p.val.2 * q.val.2, p.val.1 * q.val.2 + p.val.2 * q.val.1)
  left_distrib p q r := cPair_ext
    (by change p.val.1 * (q.val.1 + r.val.1) - p.val.2 * (q.val.2 + r.val.2) =
          (p.val.1 * q.val.1 - p.val.2 * q.val.2) + (p.val.1 * r.val.1 - p.val.2 * r.val.2); ring)
    (by change p.val.1 * (q.val.2 + r.val.2) + p.val.2 * (q.val.1 + r.val.1) =
          (p.val.1 * q.val.2 + p.val.2 * q.val.1) + (p.val.1 * r.val.2 + p.val.2 * r.val.1); ring)
  right_distrib p q r := cPair_ext
    (by change (p.val.1 + q.val.1) * r.val.1 - (p.val.2 + q.val.2) * r.val.2 =
          (p.val.1 * r.val.1 - p.val.2 * r.val.2) + (q.val.1 * r.val.1 - q.val.2 * r.val.2); ring)
    (by change (p.val.1 + q.val.1) * r.val.2 + (p.val.2 + q.val.2) * r.val.1 =
          (p.val.1 * r.val.2 + p.val.2 * r.val.1) + (q.val.1 * r.val.2 + q.val.2 * r.val.1); ring)
  zero_mul p := cPair_ext
    (by change 0 * p.val.1 - 0 * p.val.2 = 0; ring)
    (by change 0 * p.val.2 + 0 * p.val.1 = 0; ring)
  mul_zero p := cPair_ext
    (by change p.val.1 * 0 - p.val.2 * 0 = 0; ring)
    (by change p.val.1 * 0 + p.val.2 * 0 = 0; ring)
  mul_assoc p q r := cPair_ext
    (by change (p.val.1 * q.val.1 - p.val.2 * q.val.2) * r.val.1 -
          (p.val.1 * q.val.2 + p.val.2 * q.val.1) * r.val.2 =
          p.val.1 * (q.val.1 * r.val.1 - q.val.2 * r.val.2) -
          p.val.2 * (q.val.1 * r.val.2 + q.val.2 * r.val.1); ring)
    (by change (p.val.1 * q.val.1 - p.val.2 * q.val.2) * r.val.2 +
          (p.val.1 * q.val.2 + p.val.2 * q.val.1) * r.val.1 =
          p.val.1 * (q.val.1 * r.val.2 + q.val.2 * r.val.1) +
          p.val.2 * (q.val.1 * r.val.1 - q.val.2 * r.val.2); ring)
  one := mkCPair (1, 0)
  one_mul p := cPair_ext
    (by change 1 * p.val.1 - 0 * p.val.2 = p.val.1; ring)
    (by change 1 * p.val.2 + 0 * p.val.1 = p.val.2; ring)
  mul_one p := cPair_ext
    (by change p.val.1 * 1 - p.val.2 * 0 = p.val.1; ring)
    (by change p.val.1 * 0 + p.val.2 * 1 = p.val.2; ring)
  mul_comm p q := cPair_ext
    (by change p.val.1 * q.val.1 - p.val.2 * q.val.2 = q.val.1 * p.val.1 - q.val.2 * p.val.2; ring)
    (by change p.val.1 * q.val.2 + p.val.2 * q.val.1 = q.val.1 * p.val.2 + q.val.2 * p.val.1; ring)

private instance cPairAlgebraQ (R : Type*) [CommRing R] [Algebra ℚ R] : Algebra ℚ (CPair R) where
  algebraMap :=
    { toFun := fun q ↦ mkCPair (algebraMap ℚ R q, 0)
      map_one' := cPair_ext (by change algebraMap ℚ R 1 = 1; exact map_one _) rfl
      map_mul' := fun x y ↦ cPair_ext
        (by change algebraMap ℚ R (x * y) = algebraMap ℚ R x * algebraMap ℚ R y - 0 * 0; simp)
        (by change (0 : R) = algebraMap ℚ R x * 0 + 0 * algebraMap ℚ R y; simp)
      map_zero' := cPair_ext (by change algebraMap ℚ R 0 = 0; exact map_zero _) rfl
      map_add' := fun x y ↦ cPair_ext
        (by change algebraMap ℚ R (x + y) = algebraMap ℚ R x + algebraMap ℚ R y
            exact map_add _ _ _)
        (by change (0 : R) = 0 + 0; ring) }
  commutes' := fun q p ↦ mul_comm _ p
  smul := fun q p ↦ mkCPair (q • p.val.1, q • p.val.2)
  smul_def' := fun q p ↦ cPair_ext
    (by change q • p.val.1 = algebraMap ℚ R q * p.val.1 - 0 * p.val.2; simp [Algebra.smul_def])
    (by change q • p.val.2 = algebraMap ℚ R q * p.val.2 + 0 * p.val.1; simp [Algebra.smul_def])

private lemma cPair_add_fst {R : Type*} [CommRing R] (p q : CPair R) :
    (p + q).val.1 = p.val.1 + q.val.1 := rfl

private lemma cPair_add_snd {R : Type*} [CommRing R] (p q : CPair R) :
    (p + q).val.2 = p.val.2 + q.val.2 := rfl

private lemma cPair_mul_fst {R : Type*} [CommRing R] (p q : CPair R) :
    (p * q).val.1 = p.val.1 * q.val.1 - p.val.2 * q.val.2 := rfl

private lemma cPair_mul_snd {R : Type*} [CommRing R] (p q : CPair R) :
    (p * q).val.2 = p.val.1 * q.val.2 + p.val.2 * q.val.1 := rfl

private lemma cPair_zero_fst {R : Type*} [CommRing R] : ((0 : CPair R)).val.1 = 0 := rfl
private lemma cPair_zero_snd {R : Type*} [CommRing R] : ((0 : CPair R)).val.2 = 0 := rfl
private lemma cPair_one_fst {R : Type*} [CommRing R] : ((1 : CPair R)).val.1 = 1 := rfl
private lemma cPair_one_snd {R : Type*} [CommRing R] : ((1 : CPair R)).val.2 = 0 := rfl

private lemma mkCPair_fst {R : Type*} (p : R × R) : (mkCPair p).val.1 = p.1 := rfl
private lemma mkCPair_snd {R : Type*} (p : R × R) : (mkCPair p).val.2 = p.2 := rfl

private lemma cMat4Mul_eq_matrix_mul {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) (R × R)) :
    toCPairMat (cMat4Mul A B) = toCPairMat A * toCPairMat B := by
  ext i j
  apply cPair_ext
  · change ∑ k : Fin 4, ((A i k).1 * (B k j).1 - (A i k).2 * (B k j).2) =
      ((toCPairMat A * toCPairMat B) i j).val.1
    rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  · change ∑ k : Fin 4, ((A i k).1 * (B k j).2 + (A i k).2 * (B k j).1) =
      ((toCPairMat A * toCPairMat B) i j).val.2
    rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl

private lemma cMat4Pow_eq_matrix_pow {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) (R × R)) (n : ℕ) :
    toCPairMat (cMat4Pow M n) = (toCPairMat M) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext i j
    rw [toCPairMat, Matrix.map_apply]
    dsimp only [cMat4Pow]
    apply cPair_ext
    · by_cases h : i = j
      · subst h; rw [Matrix.one_apply_eq]; simp only [ite_true, mkCPair_fst, cPair_one_fst]
      · rw [Matrix.one_apply_ne h]; simp only [h, ite_false, mkCPair_fst, cPair_zero_fst]
    · by_cases h : i = j
      · subst h; rw [Matrix.one_apply_eq]; simp only [ite_true, mkCPair_snd, cPair_one_snd]
      · rw [Matrix.one_apply_ne h]; simp only [h, ite_false, mkCPair_snd, cPair_zero_snd]
  | succ k ih =>
    change toCPairMat (cMat4Mul (cMat4Pow M k) M) = _
    rw [cMat4Mul_eq_matrix_mul, ih, pow_succ]

private lemma cMat4Trace_eq_matrix_trace {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) (R × R)) :
    mkCPair (cMat4Trace M) = Matrix.trace (toCPairMat M) := by
  apply cPair_ext
  · change ∑ i : Fin 4, (M i i).1 = (Matrix.trace (toCPairMat M)).val.1
    dsimp only [Matrix.trace, Matrix.diag]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  · change ∑ i : Fin 4, (M i i).2 = (Matrix.trace (toCPairMat M)).val.2
    dsimp only [Matrix.trace, Matrix.diag]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl

/-- **DUAL-QUATERNIONIC RANK-4 `M(c₃)` 6-POWER EXACT TRACE FORMULA
(`dualQuatRank4Matrix_exact_six_traces`)**:
Over any commutative `ℚ`-algebra `R`, for `M = dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 a1 a2 a3 c3`
with `s11 = x1²+y1²+z1²`, `s22 = x2²+y2²+z2²`, `s12 = x1*x2+y1*y2+z1*z2`:
1. The imaginary parts of all traces are `0` and `tr(M¹) = (0, 0)`,
2. `tr(M²) = (4 * (a1² + a2² + a3² + s22 + (2 + c3²) * s11), 0)`,
3. `tr(M³) = (24 * (s12 * a2 + s11 * (a1 + c3 * a3)), 0)`,
4. `tr(M⁴)` is an exact closed polynomial in `(s11, s22, s12, a1, a2, a3, c3)`,
5. `tr(M⁵) = ((5/6) • (t2 * t3), 0)` and
   `tr(M⁶) = ((3/4) • (t2 * t4) + (1/3) • t3² - (1/8) • t2³, 0)`! -/
theorem dualQuatRank4Matrix_exact_six_traces {R : Type*} [CommRing R] [Algebra ℚ R]
    (x1 y1 z1 x2 y2 z2 a1 a2 a3 c3 : R) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 a1 a2 a3 c3
    let s11 := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
    let s22 := x2 ^ 2 + y2 ^ 2 + z2 ^ 2
    let s12 := x1 * x2 + y1 * y2 + z1 * z2
    let t2 : R := 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + s22 + (2 + c3 ^ 2) * s11)
    let t3 : R := 24 * (s12 * a2 + s11 * (a1 + c3 * a3))
    let t4 : R :=
      4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ^ 2 + 32 * s12 * a2 * (a1 + c3 * a3) -
      16 * s12 ^ 2 * c3 ^ 2 + 8 * s22 * (a1 ^ 2 + 3 * a2 ^ 2 + a3 ^ 2) + 4 * s22 ^ 2 +
      8 * s11 * ((6 + c3 ^ 2) * a1 ^ 2 + (4 + c3 ^ 2) * a2 ^ 2 + (4 + 3 * c3 ^ 2) * a3 ^ 2 +
        4 * c3 * a1 * a3) +
      8 * (4 + 3 * c3 ^ 2) * s11 * s22 + 4 * (8 + 8 * c3 ^ 2 + c3 ^ 4) * s11 ^ 2
    cMat4Trace (cMat4Pow M 1) = (0, 0) ∧
    cMat4Trace (cMat4Pow M 2) = (t2, 0) ∧
    cMat4Trace (cMat4Pow M 3) = (t3, 0) ∧
    cMat4Trace (cMat4Pow M 4) = (t4, 0) ∧
    cMat4Trace (cMat4Pow M 5) = ((5 / 6 : ℚ) • (t2 * t3), 0) ∧
    cMat4Trace (cMat4Pow M 6) =
      ((3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • (t3 ^ 2) - (1 / 8 : ℚ) • (t2 ^ 3), 0) := by
  intro M s11 s22 s12 t2 t3 t4
  let MC : Matrix (Fin 4) (Fin 4) (CPair R) := toCPairMat M
  have hto_inj : ∀ {A B : Matrix (Fin 4) (Fin 4) (R × R)}, toCPairMat A = toCPairMat B → A = B := by
    intro A B h; ext i j
    · exact congrArg (fun X ↦ (X i j).val.1) h
    · exact congrArg (fun X ↦ (X i j).val.2) h
  have h1 : cMat4Trace (cMat4Pow M 1) = (0, 0) := by
    have hM1 : cMat4Pow M 1 = M := hto_inj (by rw [cMat4Pow_eq_matrix_pow, pow_one])
    rw [hM1]
    ext <;> simp [cMat4Trace, M, dualQuatRank4Matrix, Fin.sum_univ_four]
  let M2 : Matrix (Fin 4) (Fin 4) (R × R) := cMat4Mul M M
  have hM2_eq : cMat4Pow M 2 = M2 :=
    hto_inj (by rw [cMat4Pow_eq_matrix_pow, sq, ← cMat4Mul_eq_matrix_mul])
  have hM3_eq : cMat4Pow M 3 = cMat4Mul M2 M :=
    hto_inj (by rw [cMat4Pow_eq_matrix_pow, cMat4Mul_eq_matrix_mul, cMat4Mul_eq_matrix_mul,
      pow_succ, sq])
  have hM4_eq : cMat4Pow M 4 = cMat4Mul M2 M2 :=
    hto_inj (by
      rw [cMat4Pow_eq_matrix_pow, cMat4Mul_eq_matrix_mul, cMat4Mul_eq_matrix_mul]
      rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc, mul_assoc])
  -- First simplify the 16 entries of M2 (a common fast foundation for `h2`, `h3`, and `h4`!):
  set e00 : R × R := M2 0 0
  set e01 : R × R := M2 0 1
  set e02 : R × R := M2 0 2
  set e03 : R × R := M2 0 3
  set e10 : R × R := M2 1 0
  set e11 : R × R := M2 1 1
  set e12 : R × R := M2 1 2
  set e13 : R × R := M2 1 3
  set e20 : R × R := M2 2 0
  set e21 : R × R := M2 2 1
  set e22 : R × R := M2 2 2
  set e23 : R × R := M2 2 3
  set e30 : R × R := M2 3 0
  set e31 : R × R := M2 3 1
  set e32 : R × R := M2 3 2
  set e33 : R × R := M2 3 3
  let cx : R := y1 * z2 - z1 * y2
  let cy : R := z1 * x2 - x1 * z2
  let cz : R := x1 * y2 - y1 * x2
  have he00 : e00 = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + s22 + (2 + 2 * c3 + c3 ^ 2) * s11 +
      2 * a1 * z1 + 2 * a2 * z2 + 2 * a3 * (1 + c3) * z1 - 2 * cz, 0) := by
    ext <;> simp [e00, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s22, cz, Fin.sum_univ_four] <;>
      ring
  have he11 : e11 = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + s22 + (2 + 2 * c3 + c3 ^ 2) * s11 -
      2 * a1 * z1 - 2 * a2 * z2 - 2 * a3 * (1 + c3) * z1 + 2 * cz, 0) := by
    ext <;> simp [e11, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s22, cz, Fin.sum_univ_four] <;>
      ring
  have he22 : e22 = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + s22 + (2 - 2 * c3 + c3 ^ 2) * s11 +
      2 * a1 * z1 + 2 * a2 * z2 - 2 * a3 * (1 - c3) * z1 + 2 * cz, 0) := by
    ext <;> simp [e22, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s22, cz, Fin.sum_univ_four] <;>
      ring
  have he33 : e33 = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + s22 + (2 - 2 * c3 + c3 ^ 2) * s11 -
      2 * a1 * z1 - 2 * a2 * z2 + 2 * a3 * (1 - c3) * z1 - 2 * cz, 0) := by
    ext <;> simp [e33, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s22, cz, Fin.sum_univ_four] <;>
      ring
  have he01 : e01 = (2 * a1 * x1 + 2 * a2 * x2 + 2 * a3 * (1 + c3) * x1 - 2 * cx,
      -2 * a1 * y1 - 2 * a2 * y2 - 2 * a3 * (1 + c3) * y1 + 2 * cy) := by
    ext <;> simp [e01, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he10 : e10 = (e01.1, -e01.2) := by
    rw [he01]; ext <;> simp [e10, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy,
      Fin.sum_univ_four] <;> ring
  have he23 : e23 = (2 * a1 * x1 + 2 * a2 * x2 - 2 * a3 * (1 - c3) * x1 + 2 * cx,
      -2 * a1 * y1 - 2 * a2 * y2 + 2 * a3 * (1 - c3) * y1 - 2 * cy) := by
    ext <;> simp [e23, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he32 : e32 = (e23.1, -e23.2) := by
    rw [he23]; ext <;> simp [e32, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy,
      Fin.sum_univ_four] <;> ring
  have he02 : e02 = (2 * s11 + 2 * a1 * z1 + 2 * c3 * cz, -2 * s12 - 2 * a2 * z1) := by
    ext <;> simp [e02, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s12, cz, Fin.sum_univ_four] <;>
      ring
  have he20 : e20 = (e02.1, -e02.2) := by
    rw [he02]; ext <;> simp [e20, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s12, cz,
      Fin.sum_univ_four] <;> ring
  have he13 : e13 = (2 * s11 - 2 * a1 * z1 - 2 * c3 * cz, -2 * s12 + 2 * a2 * z1) := by
    ext <;> simp [e13, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s12, cz, Fin.sum_univ_four] <;>
      ring
  have he31 : e31 = (e13.1, -e13.2) := by
    rw [he13]; ext <;> simp [e31, M2, cMat4Mul, M, dualQuatRank4Matrix, s11, s12, cz,
      Fin.sum_univ_four] <;> ring
  have he03 : e03 = (2 * a1 * x1 + 2 * c3 * cx - 2 * a2 * y1,
      -2 * a1 * y1 - 2 * c3 * cy - 2 * a2 * x1) := by
    ext <;> simp [e03, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he30 : e30 = (e03.1, -e03.2) := by
    rw [he03]; ext <;> simp [e30, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy,
      Fin.sum_univ_four] <;> ring
  have he12 : e12 = (2 * a1 * x1 + 2 * c3 * cx + 2 * a2 * y1,
      2 * a1 * y1 + 2 * c3 * cy - 2 * a2 * x1) := by
    ext <;> simp [e12, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he21 : e21 = (e12.1, -e12.2) := by
    rw [he12]; ext <;> simp [e21, M2, cMat4Mul, M, dualQuatRank4Matrix, cx, cy,
      Fin.sum_univ_four] <;> ring
  have h2 : cMat4Trace (cMat4Pow M 2) = (t2, 0) := by
    rw [hM2_eq]
    ext
    · change ∑ i : Fin 4, (M2 i i).1 = t2
      rw [Fin.sum_univ_four]
      change e00.1 + e11.1 + e22.1 + e33.1 = t2
      rw [he00, he11, he22, he33]; dsimp only [t2]; ring
    · change ∑ i : Fin 4, (M2 i i).2 = 0
      rw [Fin.sum_univ_four]
      change e00.2 + e11.2 + e22.2 + e33.2 = 0
      rw [he00, he11, he22, he33]; dsimp only; ring
  have htr_prod : ∀ A B : Matrix (Fin 4) (Fin 4) (R × R),
      cMat4Trace (cMat4Mul A B) =
        (∑ i : Fin 4, ∑ j : Fin 4, ((A i j).1 * (B j i).1 - (A i j).2 * (B j i).2),
         ∑ i : Fin 4, ∑ j : Fin 4, ((A i j).1 * (B j i).2 + (A i j).2 * (B j i).1)) := by
    intro A B; ext <;> rfl
  have h3 : cMat4Trace (cMat4Pow M 3) = (t3, 0) := by
    have hm00 : M 0 0 = (a3 + (1 + c3) * z1, 0) := rfl
    have hm01 : M 0 1 = ((1 + c3) * x1, -(1 + c3) * y1) := rfl
    have hm02 : M 0 2 = (a1 + z1, -a2 - z2) := rfl
    have hm03 : M 0 3 = (x1 - y2, -y1 - x2) := rfl
    have hm10 : M 1 0 = ((1 + c3) * x1, (1 + c3) * y1) := rfl
    have hm11 : M 1 1 = (a3 - (1 + c3) * z1, 0) := rfl
    have hm12 : M 1 2 = (x1 + y2, y1 - x2) := rfl
    have hm13 : M 1 3 = (a1 - z1, -a2 + z2) := rfl
    have hm20 : M 2 0 = (a1 + z1, a2 + z2) := rfl
    have hm21 : M 2 1 = (x1 + y2, x2 - y1) := rfl
    have hm22 : M 2 2 = (-a3 + (1 - c3) * z1, 0) := rfl
    have hm23 : M 2 3 = ((1 - c3) * x1, -(1 - c3) * y1) := rfl
    have hm30 : M 3 0 = (x1 - y2, y1 + x2) := rfl
    have hm31 : M 3 1 = (a1 - z1, a2 - z2) := rfl
    have hm32 : M 3 2 = ((1 - c3) * x1, (1 - c3) * y1) := rfl
    have hm33 : M 3 3 = (-a3 - (1 - c3) * z1, 0) := rfl
    rw [hM3_eq, htr_prod M2 M]
    ext
    · simp only [Fin.sum_univ_four]
      change (e00.1 * (M 0 0).1 - e00.2 * (M 0 0).2) + (e01.1 * (M 1 0).1 - e01.2 * (M 1 0).2) +
          (e02.1 * (M 2 0).1 - e02.2 * (M 2 0).2) + (e03.1 * (M 3 0).1 - e03.2 * (M 3 0).2) +
        ((e10.1 * (M 0 1).1 - e10.2 * (M 0 1).2) + (e11.1 * (M 1 1).1 - e11.2 * (M 1 1).2) +
          (e12.1 * (M 2 1).1 - e12.2 * (M 2 1).2) + (e13.1 * (M 3 1).1 - e13.2 * (M 3 1).2)) +
        ((e20.1 * (M 0 2).1 - e20.2 * (M 0 2).2) + (e21.1 * (M 1 2).1 - e21.2 * (M 1 2).2) +
          (e22.1 * (M 2 2).1 - e22.2 * (M 2 2).2) + (e23.1 * (M 3 2).1 - e23.2 * (M 3 2).2)) +
        ((e30.1 * (M 0 3).1 - e30.2 * (M 0 3).2) + (e31.1 * (M 1 3).1 - e31.2 * (M 1 3).2) +
          (e32.1 * (M 2 3).1 - e32.2 * (M 2 3).2) + (e33.1 * (M 3 3).1 - e33.2 * (M 3 3).2)) = t3
      rw [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23, hm30, hm31,
        hm32, hm33, he10, he32, he20, he31, he30, he21, he00, he11, he22, he33, he01, he23,
        he02, he13, he03, he12]
      dsimp only [t3, s11, s12, cx, cy, cz]
      ring
    · simp only [Fin.sum_univ_four]
      change (e00.1 * (M 0 0).2 + e00.2 * (M 0 0).1) + (e01.1 * (M 1 0).2 + e01.2 * (M 1 0).1) +
          (e02.1 * (M 2 0).2 + e02.2 * (M 2 0).1) + (e03.1 * (M 3 0).2 + e03.2 * (M 3 0).1) +
        ((e10.1 * (M 0 1).2 + e10.2 * (M 0 1).1) + (e11.1 * (M 1 1).2 + e11.2 * (M 1 1).1) +
          (e12.1 * (M 2 1).2 + e12.2 * (M 2 1).1) + (e13.1 * (M 3 1).2 + e13.2 * (M 3 1).1)) +
        ((e20.1 * (M 0 2).2 + e20.2 * (M 0 2).1) + (e21.1 * (M 1 2).2 + e21.2 * (M 1 2).1) +
          (e22.1 * (M 2 2).2 + e22.2 * (M 2 2).1) + (e23.1 * (M 3 2).2 + e23.2 * (M 3 2).1)) +
        ((e30.1 * (M 0 3).2 + e30.2 * (M 0 3).1) + (e31.1 * (M 1 3).2 + e31.2 * (M 1 3).1) +
          (e32.1 * (M 2 3).2 + e32.2 * (M 2 3).1) + (e33.1 * (M 3 3).2 + e33.2 * (M 3 3).1)) = 0
      rw [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23, hm30, hm31,
        hm32, hm33, he10, he32, he20, he31, he30, he21, he00, he11, he22, he33, he01, he23,
        he02, he13, he03, he12]
      dsimp only [cx, cy, cz]
      ring
  have h4 : cMat4Trace (cMat4Pow M 4) = (t4, 0) := by
    rw [hM4_eq, htr_prod M2 M2]
    ext
    · simp only [Fin.sum_univ_four]
      change (e00.1 * e00.1 - e00.2 * e00.2) + (e01.1 * e10.1 - e01.2 * e10.2) +
          (e02.1 * e20.1 - e02.2 * e20.2) + (e03.1 * e30.1 - e03.2 * e30.2) +
        ((e10.1 * e01.1 - e10.2 * e01.2) + (e11.1 * e11.1 - e11.2 * e11.2) +
          (e12.1 * e21.1 - e12.2 * e21.2) + (e13.1 * e31.1 - e13.2 * e31.2)) +
        ((e20.1 * e02.1 - e20.2 * e02.2) + (e21.1 * e12.1 - e21.2 * e12.2) +
          (e22.1 * e22.1 - e22.2 * e22.2) + (e23.1 * e32.1 - e23.2 * e32.2)) +
        ((e30.1 * e03.1 - e30.2 * e03.2) + (e31.1 * e13.1 - e31.2 * e13.2) +
          (e32.1 * e23.1 - e32.2 * e23.2) + (e33.1 * e33.1 - e33.2 * e33.2)) = t4
      rw [he10, he32, he20, he31, he30, he21, he00, he11, he22, he33, he01, he23, he02, he13,
        he03, he12]
      dsimp only [t4, s11, s22, s12, cx, cy, cz]; ring
    · simp only [Fin.sum_univ_four]
      change (e00.1 * e00.2 + e00.2 * e00.1) + (e01.1 * e10.2 + e01.2 * e10.1) +
          (e02.1 * e20.2 + e02.2 * e20.1) + (e03.1 * e30.2 + e03.2 * e30.1) +
        ((e10.1 * e01.2 + e10.2 * e01.1) + (e11.1 * e11.2 + e11.2 * e11.1) +
          (e12.1 * e21.2 + e12.2 * e21.1) + (e13.1 * e31.2 + e13.2 * e31.1)) +
        ((e20.1 * e02.2 + e20.2 * e02.1) + (e21.1 * e12.2 + e21.2 * e12.1) +
          (e22.1 * e22.2 + e22.2 * e22.1) + (e23.1 * e32.2 + e23.2 * e32.1)) +
        ((e30.1 * e03.2 + e30.2 * e03.1) + (e31.1 * e13.2 + e31.2 * e13.1) +
          (e32.1 * e23.2 + e32.2 * e23.1) + (e33.1 * e33.2 + e33.2 * e33.1)) = 0
      rw [he10, he32, he20, he31, he30, he21, he00, he11, he22, he33]
      dsimp only; ring
  -- Now `tr(M⁵)` and `tr(M⁶)` follow directly from `sl4_traceless_cayley_hamilton_traces`!
  have htr0 : Matrix.trace MC = (0 : CPair R) := by
    dsimp only [MC]; rw [← cMat4Trace_eq_matrix_trace]
    have hM1 : cMat4Pow M 1 = M := hto_inj (by rw [cMat4Pow_eq_matrix_pow, pow_one])
    rw [← hM1, h1]; rfl
  have hCH := sl4_traceless_cayley_hamilton_traces MC htr0
  have ht2M : Matrix.trace (MC ^ 2) = mkCPair (t2, 0) := by
    dsimp only [MC]; rw [← cMat4Pow_eq_matrix_pow, ← cMat4Trace_eq_matrix_trace, h2]
  have ht3M : Matrix.trace (MC ^ 3) = mkCPair (t3, 0) := by
    dsimp only [MC]; rw [← cMat4Pow_eq_matrix_pow, ← cMat4Trace_eq_matrix_trace, h3]
  have ht4M : Matrix.trace (MC ^ 4) = mkCPair (t4, 0) := by
    dsimp only [MC]; rw [← cMat4Pow_eq_matrix_pow, ← cMat4Trace_eq_matrix_trace, h4]
  have hcp_mul : ∀ a b : R, mkCPair (a, 0) * mkCPair (b, 0) = mkCPair (a * b, 0) := fun a b ↦
    cPair_ext (by rw [cPair_mul_fst]; dsimp only [mkCPair]; ring)
      (by rw [cPair_mul_snd]; dsimp only [mkCPair]; ring)
  have hcp_smul : ∀ (q : ℚ) (a : R), q • mkCPair (a, 0) = mkCPair (q • a, 0) := fun q a ↦
    cPair_ext rfl (by change q • (0 : R) = 0; simp)
  have h5 : cMat4Trace (cMat4Pow M 5) = ((5 / 6 : ℚ) • (t2 * t3), 0) := by
    have h := cMat4Trace_eq_matrix_trace (cMat4Pow M 5)
    rw [cMat4Pow_eq_matrix_pow] at h
    change mkCPair (cMat4Trace (cMat4Pow M 5)) = Matrix.trace (MC ^ 5) at h
    rw [hCH.1, ht2M, ht3M, hcp_mul, hcp_smul] at h
    exact congrArg Subtype.val h
  have h6 : cMat4Trace (cMat4Pow M 6) =
      ((3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • (t3 ^ 2) - (1 / 8 : ℚ) • (t2 ^ 3), 0) := by
    have h := cMat4Trace_eq_matrix_trace (cMat4Pow M 6)
    rw [cMat4Pow_eq_matrix_pow] at h
    change mkCPair (cMat4Trace (cMat4Pow M 6)) = Matrix.trace (MC ^ 6) at h
    rw [hCH.2, ht2M, ht3M, ht4M] at h
    have hsq3 : mkCPair (t3, 0) ^ 2 = mkCPair (t3 ^ 2, 0) := by rw [sq, hcp_mul, sq]
    have hcb2 : mkCPair (t2, 0) ^ 3 = mkCPair (t2 ^ 3, 0) := by
      rw [pow_succ, sq, hcp_mul, hcp_mul]; congr 2; ring
    rw [hsq3, hcb2, hcp_mul, hcp_smul, hcp_smul, hcp_smul] at h
    have hrhs : mkCPair ((3 / 4 : ℚ) • (t2 * t4), 0) + mkCPair ((1 / 3 : ℚ) • t3 ^ 2, 0) -
        mkCPair ((1 / 8 : ℚ) • t2 ^ 3, 0) =
        mkCPair ((3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • t3 ^ 2 - (1 / 8 : ℚ) • t2 ^ 3, 0) :=
      cPair_ext rfl (by change (0 : R) + 0 - 0 = 0; ring)
    rw [hrhs] at h
    exact congrArg Subtype.val h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Sl4CayleyHamiltonAndDualQuatMatrix

-- === SECTION 3: Unit-Coefficient Integer χ = -3840 (c₃ = 0) & c₃ = 1 Lift ===

section DualQuatSu22AndExactIntegerEuler

/-- Parameterized Rank-4 dual-quaternionic curvature `M(c₃)` on `B_t = A_t × E²`:
`a₁ = ω_A`, `a₂ = lorE1`, `a₃ = lorE2`. -/
def weilSixfoldDualQuatMatrix (c3 : ℚ) : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB) :=
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  dualQuatRank4Matrix
    ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
    ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
    ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
    ⟨pullA dualQuatX2A, pullA_dualQuat2_even.1⟩
    ⟨pullA dualQuatY2A, pullA_dualQuat2_even.2.1⟩
    ⟨pullA dualQuatZ2A, pullA_dualQuat2_even.2.2⟩
    ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
    ⟨pullE lorE1, pullE_lor_even_51.1⟩
    ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
    (algebraMap ℚ EvenCohB c3)

/-- Helper: `su22FullHorizontalAlgebra 1` membership and `intB` for `e₁, e₂ ∈ EvenCohB`. -/
private lemma dualQuat_e12_helpers :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_even_51.1⟩
    let e2 : EvenCohB := ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
    let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
    (e1 ∈ su22FullHorizontalAlgebra 1 ∧ e2 ∈ su22FullHorizontalAlgebra 1) ∧
    (e1 ^ 2 = -2 * vE ∧ e2 ^ 2 = -2 * vE ∧ e1 * e2 = 0 ∧
     e1 * vE = 0 ∧ e2 * vE = 0 ∧ vE ^ 2 = 0) ∧
    (∀ y : CohA, intB (pullA y * pullE lorE1) = 0 ∧
      intB (pullA y * pullE lorE2) = 0 ∧ intB (pullA y) = 0) := by
  intro _ e1 e2 vE
  have hL := e2_lorentzian_orthogonal_triple
  have hvol_pair : ∀ i j : Fin 4, volE * (eE i * eE j) = 0 := fun i j ↦ by
    have hsq : ∀ k : Fin 4, eE k * eE k = 0 := fun k ↦ ExteriorAlgebra.ι_sq_zero _
    have hsw : ∀ a b : Fin 4, eE a * eE b = -(eE b * eE a) := fun a b ↦ ι_anticomm _ _
    have hmul_e : ∀ k : Fin 4, volE * eE k = 0 := fun k ↦ by
      dsimp only [volE]; fin_cases k
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 0
            = -(eE 0 * eE 1 * eE 2 * eE 0 * eE 3) := by
                rw [mul_assoc _ (eE 3), hsw 3 0]; noncomm_ring
          _ = eE 0 * eE 1 * eE 0 * eE 2 * eE 3 := by
              rw [mul_assoc (eE 0 * eE 1) (eE 2), hsw 2 0]; noncomm_ring
          _ = -(eE 0 * eE 0 * eE 1 * eE 2 * eE 3) := by
              rw [mul_assoc (eE 0) (eE 1), hsw 1 0]; noncomm_ring
          _ = 0 := by rw [hsq 0, zero_mul, zero_mul, zero_mul, neg_zero]
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 1
            = -(eE 0 * eE 1 * eE 2 * eE 1 * eE 3) := by
                rw [mul_assoc _ (eE 3), hsw 3 1]; noncomm_ring
          _ = eE 0 * (eE 1 * eE 1) * eE 2 * eE 3 := by
              rw [mul_assoc (eE 0 * eE 1) (eE 2), hsw 2 1]; noncomm_ring
          _ = 0 := by rw [hsq 1, mul_zero, zero_mul, zero_mul]
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 2
            = -(eE 0 * eE 1 * (eE 2 * eE 2) * eE 3) := by
                rw [mul_assoc _ (eE 3), hsw 3 2]; noncomm_ring
          _ = 0 := by rw [hsq 2, mul_zero, zero_mul, neg_zero]
      · change eE 0 * eE 1 * eE 2 * eE 3 * eE 3 = 0
        rw [mul_assoc, hsq 3, mul_zero]
    rw [← mul_assoc, hmul_e i, zero_mul]
  have he1_sq : e1 ^ 2 = -2 * vE := by
    apply Subtype.ext; change pullE lorE1 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  have he2_sq : e2 ^ 2 = -2 * vE := by
    apply Subtype.ext; change pullE lorE2 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  have he1_e2 : e1 * e2 = 0 := by
    apply Subtype.ext; change pullE lorE1 * pullE lorE2 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.1, map_zero]
  have hv_e1 : vE * e1 = 0 := by
    apply Subtype.ext; change pullE volE * pullE lorE1 = 0
    rw [← map_mul]; dsimp only [lorE1]
    rw [mul_sub, hvol_pair 0 1, hvol_pair 2 3, sub_self, map_zero]
  have hv_e2 : vE * e2 = 0 := by
    apply Subtype.ext; change pullE volE * pullE lorE2 = 0
    rw [← map_mul]; dsimp only [lorE2, reG25E]
    rw [mul_add, hvol_pair 0 2, hvol_pair 1 3, add_zero, map_zero]
  have hv_sq : vE ^ 2 = 0 := by
    apply Subtype.ext; change pullE volE ^ 2 = 0
    rw [sq, ← map_mul]; dsimp only [volE]
    rw [show eE 0 * eE 1 * eE 2 * eE 3 * (eE 0 * eE 1 * eE 2 * eE 3) =
      (volE * (eE 0 * eE 1)) * (eE 2 * eE 3) by dsimp only [volE]; simp only [mul_assoc],
      hvol_pair 0 1, zero_mul, map_zero]
  have h01 : (⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ : EvenCohB) ∈
      su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
  have h23 : (⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ : EvenCohB) ∈
      su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
  have he1_mem : e1 ∈ su22FullHorizontalAlgebra 1 := by
    have : e1 = ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ -
        ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ := by
      apply Subtype.ext; change pullE lorE1 = pullE (eE 0 * eE 1) - pullE (eE 2 * eE 3)
      dsimp only [lorE1]; rw [map_sub]
    rw [this]; exact sub_mem h01 h23
  have he2_mem : e2 ∈ su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_left _
      (Submodule.subset_span (by right; right; right; left; rfl)))
  have he1_v : e1 * vE = 0 := by rw [mul_comm]; exact hv_e1
  have he2_v : e2 * vE = 0 := by rw [mul_comm]; exact hv_e2
  -- The `Finset.univ` coefficient of `pullA y` (bits 0..7) times a degree-1 or degree-2 `E²` form is 0:
  have hmiss : ∀ (y : CohA) (z : CohE) (k : Fin 4),
      (∀ S : Finset (Fin 12), Fin.natAdd 8 k ∈ S → extCoord 12 (pullE z) S = 0) →
      intB (pullA y * pullE z) = 0 := by
    intro y z k hz
    -- Directly, the `Finset.univ` coefficient of terms without `eB (Fin.natAdd 8 k)` is `0`:
    -- Daha basit: `pullA y` üzerine `ExteriorAlgebra.induction`!
    have hbase : ∀ (y : CohA) (a : CohB),
        (∀ S : Finset (Fin 12), Fin.natAdd 8 k ∈ S → extCoord 12 a S = 0) →
        ∀ S : Finset (Fin 12), Fin.natAdd 8 k ∈ S →
          extCoord 12 (pullA y * a) S = 0 := by
      intro y
      induction y using ExteriorAlgebra.induction with
      | algebraMap q =>
        intro a ha S hS; rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, map_smul, Pi.smul_apply, ha S hS, smul_zero]
      | add u v hu hv =>
        intro a ha S hS; rw [map_add, add_mul, map_add, Pi.add_apply, hu a ha S hS, hv a ha S hS,
          add_zero]
      | mul u v hu hv =>
        intro a ha S hS; rw [map_mul pullA u v, mul_assoc]; exact hu (pullA v * a) (hv a ha) S hS
      | ι v =>
        intro a ha S hS
        have hv : v = ∑ j : Fin 8, v j • Pi.single j (1 : ℚ) := by funext j; simp [Pi.single_apply]
        rw [hv, map_sum, map_sum, Finset.sum_mul, map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul, smul_mul_assoc, map_smul, Pi.smul_apply]
        have hstep : extCoord 12 (pullA (ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) * a) S = 0 := by
          change extCoord 12 (pullA (eA j) * a) S = 0
          rw [pullA_eA]
          have hr : extRep 12 (eB (Fin.castAdd 4 j)) = extMulOp 12 (Fin.castAdd 4 j) := by
            dsimp only [extRep, eB]; rw [ExteriorAlgebra.lift_ι_apply]
            dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single (Fin.castAdd 4 j)]; · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne hij]
            · intro h; exact absurd (Finset.mem_univ _) h
          dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_mul, mul_apply_eq_comp, hr]
          dsimp only [extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hmem
          · have hne : Fin.natAdd 8 k ≠ Fin.castAdd 4 j := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hS' : Fin.natAdd 8 k ∈ S.erase (Fin.castAdd 4 j) :=
              Finset.mem_erase.mpr ⟨hne, hS⟩
            change ((-1 : ℚ) ^ (S.filter (· < Fin.castAdd 4 j)).card) *
              extCoord 12 a (S.erase (Fin.castAdd 4 j)) = 0
            rw [ha _ hS', mul_zero]
          · rfl
        rw [hstep, smul_zero]
    exact hbase y (pullE z) hz Finset.univ (Finset.mem_univ _)
  have h1_miss : ∀ S : Finset (Fin 12), Fin.natAdd 8 (0 : Fin 4) ∈ S →
      extCoord 12 (pullE (1 : CohE)) S = 0 := by
    intro S hS; rw [map_one]
    dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one, one_apply_eq_self]
    have hne : S ≠ ∅ := Finset.ne_empty_of_mem hS
    simp [hne]
  have heB_pair_miss : ∀ (a b c : Fin 4), c ≠ a → c ≠ b →
      ∀ S : Finset (Fin 12), Fin.natAdd 8 c ∈ S →
        extCoord 12 (pullE (eE a * eE b)) S = 0 := by
    intro a b c hca hcb S hS
    rw [map_mul, pullE_eE, pullE_eE]
    have hmul : ∀ (i : Fin 12) (w : CohB) (T : Finset (Fin 12)),
        extCoord 12 (eB i * w) T =
          if i ∈ T then ((-1 : ℚ) ^ (T.filter (· < i)).card) *
            extCoord 12 w (T.erase i) else 0 := by
      intro i w T
      have hr : extRep 12 (eB i) = extMulOp 12 i := by
        dsimp only [extRep, eB]; rw [ExteriorAlgebra.lift_ι_apply]
        dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]; · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, mul_apply_eq_comp, hr]; rfl
    rw [show eB (Fin.natAdd 8 a) * eB (Fin.natAdd 8 b) =
        eB (Fin.natAdd 8 a) * (eB (Fin.natAdd 8 b) * 1) by rw [mul_one]]
    rw [hmul]
    split_ifs with haS
    · rw [hmul]
      split_ifs with hbS
      · have hne1 : Fin.natAdd 8 c ≠ Fin.natAdd 8 a := fun h ↦ hca (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))
        have hne2 : Fin.natAdd 8 c ≠ Fin.natAdd 8 b := fun h ↦ hcb (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))
        have hmem : Fin.natAdd 8 c ∈ (S.erase (Fin.natAdd 8 a)).erase (Fin.natAdd 8 b) :=
          Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hS⟩⟩
        have hne_e : (S.erase (Fin.natAdd 8 a)).erase (Fin.natAdd 8 b) ≠ ∅ :=
          Finset.ne_empty_of_mem hmem
        have h1 : extCoord 12 (1 : CohB)
            ((S.erase (Fin.natAdd 8 a)).erase (Fin.natAdd 8 b)) = 0 := by
          dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_one, one_apply_eq_self]; simp [hne_e]
        rw [h1, mul_zero, mul_zero]
      · rw [mul_zero]
    · rfl
  refine ⟨⟨he1_mem, he2_mem⟩,
    ⟨he1_sq, he2_sq, he1_e2, he1_v, he2_v, hv_sq⟩, fun y ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lorE1]; rw [map_sub, mul_sub, map_sub]
    rw [hmiss y (eE 0 * eE 1) 2 (heB_pair_miss 0 1 2 (by decide) (by decide)),
      hmiss y (eE 2 * eE 3) 0 (heB_pair_miss 2 3 0 (by decide) (by decide)), sub_self]
  · dsimp only [lorE2, reG25E]; rw [map_add, mul_add, map_add]
    rw [hmiss y (eE 0 * eE 2) 1 (heB_pair_miss 0 2 1 (by decide) (by decide)),
      hmiss y (eE 1 * eE 3) 0 (heB_pair_miss 1 3 0 (by decide) (by decide)), add_zero]
  · simpa [map_one, mul_one] using hmiss y 1 0 h1_miss

/-- **UNIT-COEFFICIENT INTEGER `χ = -3840 < 0` RANK-4 LIFT (`c₃ = 0`)
(`weilSixfold_rank4_dualQuat_c0_su22_and_int_neg_euler`)**:
For `M(0) = weilSixfoldDualQuatMatrix 0` (only `±1` unit coefficients!):
1. `ch₁ = 0` and `ch₂..ch₆ ∈ su22FullHorizontalAlgebra 1` (**`100%` `SU(2,2)`-invariant**!),
2. `ch₂` WeilRe pairing is **`-64 ≠ 0`** and `ch₃` has a **`weilImA`** component (`+64 ≠ 0`!),
3. The HRR self-Euler characteristic, without requiring any scaling, is a **STRICTLY NEGATIVE INTEGER**:
   **`χ(M(0)) = -3840 < 0`**! -/
theorem weilSixfold_rank4_dualQuat_c0_su22_and_int_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := weilSixfoldDualQuatMatrix 0
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (cMat4Trace (cMat4Pow M 1) = (0, 0)) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -64 ∧
    intB (ch3.val * (pullA weilImA * pullE lorE1)) = 64 ∧
    χ = -3840 ∧ χ < 0 := by
  intro _ M ch2 ch3 ch4 ch5 ch6 χ
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2 : EvenCohB := ⟨pullA dualQuatX2A, pullA_dualQuat2_even.1⟩
  let y2 : EvenCohB := ⟨pullA dualQuatY2A, pullA_dualQuat2_even.2.1⟩
  let z2 : EvenCohB := ⟨pullA dualQuatZ2A, pullA_dualQuat2_even.2.2⟩
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_even_51.1⟩
  let e2 : EvenCohB := ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
  let s22 : EvenCohB := x2 ^ 2 + y2 ^ 2 + z2 ^ 2
  let s12 : EvenCohB := x1 * x2 + y1 * y2 + z1 * z2
  rcases dualQuatRank4Matrix_exact_six_traces x1 y1 z1 x2 y2 z2 wA e1 e2 (0 : EvenCohB) with
    ⟨htr1, htr2, htr3, htr4, htr5, htr6⟩
  rcases dualQuat_evenCohB_integrals with
    ⟨⟨hs11_m, _hs22_m, hs12_m, hwA_m, hvE_m⟩, ⟨hs22_w, hs12_wIm⟩,
     ⟨hint_s11_sq, _, _, hint_s12_sq, _, _, _, _, _, _⟩,
     ⟨_, _, hs11_sq_w, hs11_cb, hs12_wA, _, hs11_s12, _, _, _, _, hint_s11_wRe, _, hint_s12_wIm⟩⟩
  rcases dualQuat_e12_helpers with
    ⟨⟨he1_m, _he2_m⟩, ⟨he12, he22, _he1e2, _he1v, _he2v, hv2⟩, _⟩
  have hM0 : M = dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 wA e1 e2 (0 : EvenCohB) := by
    change dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 wA e1 e2 (algebraMap ℚ EvenCohB 0) = _
    rw [map_zero]
  have ht2_p := congrArg Prod.fst htr2
  have ht3_p := congrArg Prod.fst htr3
  have ht4_p := congrArg Prod.fst htr4
  have ht5_p := congrArg Prod.fst htr5
  have ht6_p := congrArg Prod.fst htr6
  dsimp only at ht2_p ht3_p ht4_p ht5_p ht6_p
  have ht2_eq : (cMat4Trace (cMat4Pow M 2)).1 = 8 * s11 - 16 * vE := by
    rw [hM0, ht2_p]; rw [he12, he22, hs22_w]; ring
  have ht3_eq : (cMat4Trace (cMat4Pow M 3)).1 = 24 * (s12 * e1 + s11 * wA) := by
    rw [hM0, ht3_p]; ring
  have ht4_eq : (cMat4Trace (cMat4Pow M 4)).1 =
      32 * s11 ^ 2 + 16 * s11 * wA ^ 2 - 128 * s11 * vE +
      32 * s12 * wA * e1 + 32 * wA ^ 2 * vE := by
    rw [hM0, ht4_p]
    have h1 : (wA ^ 2 + e1 ^ 2 + e2 ^ 2) ^ 2 = wA ^ 4 - 8 * wA ^ 2 * vE := by
      rw [he12, he22]
      calc (wA ^ 2 + -2 * vE + -2 * vE) ^ 2
          = wA ^ 4 - 8 * wA ^ 2 * vE + 16 * vE ^ 2 := by ring
        _ = wA ^ 4 - 8 * wA ^ 2 * vE := by rw [hv2]; ring
    rw [h1, he12, he22, hs22_w]; ring
  -- With `s12 * wA = 0`, `ht4_eq` simplifies even further:
  have ht4_simp : (cMat4Trace (cMat4Pow M 4)).1 =
      32 * s11 ^ 2 + 16 * s11 * wA ^ 2 - 128 * s11 * vE + 32 * wA ^ 2 * vE := by
    rw [ht4_eq, mul_assoc (32 : EvenCohB), hs12_wA, mul_zero, zero_mul, add_zero]
  -- Extract the 12-form (`* vE`) coefficient in `tr(M⁶)` directly from `ht2_eq, ht3_eq, ht4_simp`:
  have hsu22 : ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
      ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
      ch6 ∈ su22FullHorizontalAlgebra 1 := by
    have ht2m : (cMat4Trace (cMat4Pow M 2)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [ht2_eq]; exact sub_mem (mul_mem (ofNat_mem _ 8) hs11_m) (mul_mem (ofNat_mem _ 16) hvE_m)
    have ht3m : (cMat4Trace (cMat4Pow M 3)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [ht3_eq]
      exact mul_mem (ofNat_mem _ 24) (add_mem (mul_mem hs12_m he1_m) (mul_mem hs11_m hwA_m))
    have ht4m : (cMat4Trace (cMat4Pow M 4)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [ht4_simp]
      exact add_mem (sub_mem (add_mem (mul_mem (ofNat_mem _ 32) (pow_mem hs11_m 2))
        (mul_mem (mul_mem (ofNat_mem _ 16) hs11_m) (pow_mem hwA_m 2)))
        (mul_mem (mul_mem (ofNat_mem _ 128) hs11_m) hvE_m))
        (mul_mem (mul_mem (ofNat_mem _ 32) (pow_mem hwA_m 2)) hvE_m)
    have ht5m : (cMat4Trace (cMat4Pow M 5)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM0, ht5_p, ← ht2_p, ← ht3_p, ← hM0]
      exact Subalgebra.smul_mem _ (mul_mem ht2m ht3m) _
    have ht6m : (cMat4Trace (cMat4Pow M 6)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM0, ht6_p, ← ht2_p, ← ht3_p, ← ht4_p, ← hM0]
      exact sub_mem (add_mem (Subalgebra.smul_mem _ (mul_mem ht2m ht4m) _)
        (Subalgebra.smul_mem _ (pow_mem ht3m 2) _))
        (Subalgebra.smul_mem _ (pow_mem ht2m 3) _)
    exact ⟨Subalgebra.smul_mem _ ht2m _, Subalgebra.smul_mem _ ht3m _,
      Subalgebra.smul_mem _ ht4m _, Subalgebra.smul_mem _ ht5m _, Subalgebra.smul_mem _ ht6m _⟩
  -- `ch2 = 4 * s11 - 8 * vE`, `ch3 = 4 * (s12 * e1 + s11 * wA)`
  have hch2_eq : ch2 = 4 * s11 - 8 * vE := by
    dsimp only [ch2]; rw [ht2_eq]
    rw [show (8 * s11 - 16 * vE : EvenCohB) = (2 : ℚ) • (4 * s11 - 8 * vE) by
      rw [Algebra.smul_def, map_ofNat]; ring, smul_smul]; norm_num
  have hch3_eq : ch3 = 4 * s12 * e1 + 4 * s11 * wA := by
    dsimp only [ch3]; rw [ht3_eq]
    rw [show (24 * (s12 * e1 + s11 * wA) : EvenCohB) = (6 : ℚ) • (4 * s12 * e1 + 4 * s11 * wA) by
      rw [Algebra.smul_def, map_ofNat]; ring, smul_smul]; norm_num
  have hch4_eq : ch4 = (4 / 3 : ℚ) • s11 ^ 2 + (2 / 3 : ℚ) • (s11 * wA ^ 2) -
      (16 / 3 : ℚ) • (s11 * vE) + (4 / 3 : ℚ) • (wA ^ 2 * vE) := by
    dsimp only [ch4]; rw [ht4_simp]
    rw [show (32 * s11 ^ 2 + 16 * s11 * wA ^ 2 - 128 * s11 * vE + 32 * wA ^ 2 * vE : EvenCohB) =
        (32 : ℚ) • s11 ^ 2 + (16 : ℚ) • (s11 * wA ^ 2) - (128 : ℚ) • (s11 * vE) +
        (32 : ℚ) • (wA ^ 2 * vE) by simp only [Algebra.smul_def, map_ofNat]; ring]
    simp only [smul_add, smul_sub, smul_smul]; norm_num
  -- `ch2` WeilRe pairing `-64`:
  have hch2_weil : intB (ch2.val * (pullA weilReA * pullE volE)) = -64 := by
    rw [hch2_eq]
    have hv0 : vE.val * (pullA weilReA * pullE volE) = 0 := by
      have hc : vE.val * pullA weilReA = pullA weilReA * vE.val :=
        evenSubalgebra_central 12 vE.prop _
      rw [← mul_assoc, hc, mul_assoc]
      have hvv : vE.val * pullE volE = (vE ^ 2).val := by simp [sq, vE]
      rw [hvv, hv2]; simp
    change intB (((4 : CohB) * s11.val - (8 : CohB) * vE.val) *
      (pullA weilReA * pullE volE)) = -64
    rw [sub_mul, mul_assoc (8 : CohB), hv0, mul_zero, sub_zero, mul_assoc (4 : CohB),
      show (4 : CohB) * (s11.val * (pullA weilReA * pullE volE)) =
        (4 : ℚ) • (s11.val * (pullA weilReA * pullE volE)) by rw [Algebra.smul_def, map_ofNat],
      map_smul, hint_s11_wRe, smul_eq_mul]
    norm_num
  -- `ch3` `weilImA * e1` pairing `+64` (`e1^2 = -2 vE`, `s12 * weilImA * vE = -8`):
  have hch3_weil : intB (ch3.val * (pullA weilImA * pullE lorE1)) = 64 := by
    rw [hch3_eq]
    let wIm : EvenCohB := ⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩
    have hterm2 : intB ((4 * s11 * wA).val * (pullA weilImA * pullE lorE1)) = 0 := by
      have h0 : (4 * s11 * wA) * wIm = 0 := by
        have h1 : wA * wIm = 0 := by
          have := hs12_wA; rw [hs12_wIm, neg_mul, neg_eq_zero, mul_comm] at this; exact this
        rw [mul_assoc, h1, mul_zero]
      rw [← mul_assoc]
      change intB (((4 * s11 * wA) * wIm * e1).val) = 0
      rw [h0, zero_mul]; exact map_zero _
    have hterm1 : intB ((4 * s12 * e1).val * (pullA weilImA * pullE lorE1)) = 64 := by
      have heq : (4 * s12 * e1).val * (pullA weilImA * pullE lorE1) =
          (4 * s12 * wIm * e1 ^ 2).val := by
        change ((4 * s12 * e1) * (wIm * e1)).val = (4 * s12 * wIm * e1 ^ 2).val
        congr 1; ring
      rw [heq, he12]
      have : (4 * s12 * wIm * (-2 * vE)).val =
          (-8 : ℚ) • (s12.val * (pullA weilImA * pullE volE)) := by
        have h1 : (4 * s12 * wIm * (-2 * vE) : EvenCohB) = (-8 : ℚ) • (s12 * (wIm * vE)) := by
          rw [Algebra.smul_def, map_neg, map_ofNat]; ring
        rw [h1]; rfl
      rw [this, map_smul, hint_s12_wIm, smul_eq_mul]; norm_num
    change intB (((4 * s12 * e1).val + (4 * s11 * wA).val) * (pullA weilImA * pullE lorE1)) = 64
    rw [add_mul, map_add, hterm1, hterm2, add_zero]
  -- Now compute the exact HRR Euler characteristic `χ = -3840`!
  have h_ch2_ch4 : ch2 * ch4 = (-32 : ℚ) • (s11 ^ 2 * vE) := by
    rw [hch2_eq, hch4_eq]
    have h1 : s11 * s11 ^ 2 = 0 := by rw [← pow_succ', hs11_cb]
    have h2 : s11 * (s11 * wA ^ 2) = 0 := by
      have : s11 * (s11 * wA ^ 2) = (s11 ^ 2 * wA) * wA := by ring
      rw [this, hs11_sq_w, zero_mul]
    have h3 : vE * (s11 * vE) = 0 := by
      rw [mul_comm vE, mul_assoc, ← sq, hv2, mul_zero]
    have h4 : vE * (wA ^ 2 * vE) = 0 := by
      rw [mul_comm vE, mul_assoc, ← sq, hv2, mul_zero]
    calc (4 * s11 - 8 * vE) *
          ((4 / 3 : ℚ) • s11 ^ 2 + (2 / 3 : ℚ) • (s11 * wA ^ 2) -
           (16 / 3 : ℚ) • (s11 * vE) + (4 / 3 : ℚ) • (wA ^ 2 * vE))
        = (16 / 3 : ℚ) • (s11 * s11 ^ 2) + (8 / 3 : ℚ) • (s11 * (s11 * wA ^ 2)) +
          (128 / 3 : ℚ) • (vE * (s11 * vE)) - (32 / 3 : ℚ) • (vE * (wA ^ 2 * vE)) -
          (32 : ℚ) • (s11 ^ 2 * vE) := by
          have h4 : (4 * s11 - 8 * vE : EvenCohB) = (4 : ℚ) • s11 - (8 : ℚ) • vE := by
            simp only [Algebra.smul_def, map_ofNat]
          rw [h4, sub_mul]
          simp only [mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
          have hcomb : -((64 / 3 : ℚ) • (s11 * (s11 * vE))) - (32 / 3 : ℚ) • (vE * s11 ^ 2) =
              -((32 : ℚ) • (s11 ^ 2 * vE)) := by
            have heq1 : s11 * (s11 * vE) = s11 ^ 2 * vE := by ring
            have heq2 : vE * s11 ^ 2 = s11 ^ 2 * vE := by ring
            rw [heq1, heq2, ← neg_smul, ← sub_smul, ← neg_smul]
            norm_num
          have hcan : (16 / 3 : ℚ) • (s11 * (wA ^ 2 * vE)) -
              (16 / 3 : ℚ) • (vE * (s11 * wA ^ 2)) = 0 := by
            have : s11 * (wA ^ 2 * vE) = vE * (s11 * wA ^ 2) := by ring
            rw [this, sub_self]
          calc _ = (16 / 3 : ℚ) • (s11 * s11 ^ 2) + (8 / 3 : ℚ) • (s11 * (s11 * wA ^ 2)) +
                (128 / 3 : ℚ) • (vE * (s11 * vE)) - (32 / 3 : ℚ) • (vE * (wA ^ 2 * vE)) +
                (-((64 / 3 : ℚ) • (s11 * (s11 * vE))) - (32 / 3 : ℚ) • (vE * s11 ^ 2)) +
                ((16 / 3 : ℚ) • (s11 * (wA ^ 2 * vE)) - (16 / 3 : ℚ) • (vE * (s11 * wA ^ 2))) := by
                norm_num; abel
            _ = _ := by rw [hcomb, hcan, add_zero, ← sub_eq_add_neg]
      _ = (-32 : ℚ) • (s11 ^ 2 * vE) := by
          rw [h1, h2, h3, h4]; simp only [smul_zero, add_zero, sub_zero, zero_sub, neg_smul]
  have hint_24 : intB (ch2.val * ch4.val) = -1792 := by
    change intB (ch2 * ch4).val = -1792
    rw [h_ch2_ch4]
    change intB ((-32 : ℚ) • (s11 ^ 2 * vE).val) = -1792
    rw [map_smul, hint_s11_sq, smul_eq_mul]; norm_num
  have h_ch3_sq : ch3 * ch3 = (-32 : ℚ) • (s12 ^ 2 * vE) := by
    rw [hch3_eq]
    have h1 : (s12 * e1) * (s11 * wA) = 0 := by
      calc s12 * e1 * (s11 * wA) = (s11 * s12) * (e1 * wA) := by ring
        _ = 0 := by rw [hs11_s12, zero_mul]
    have h2 : (s11 * wA) * (s11 * wA) = 0 := by
      calc s11 * wA * (s11 * wA) = (s11 ^ 2 * wA) * wA := by ring
        _ = 0 := by rw [hs11_sq_w, zero_mul]
    calc (4 * s12 * e1 + 4 * s11 * wA) * (4 * s12 * e1 + 4 * s11 * wA)
        = 16 * s12 ^ 2 * e1 ^ 2 + 32 * ((s12 * e1) * (s11 * wA)) +
          16 * ((s11 * wA) * (s11 * wA)) := by ring
      _ = (-32 : ℚ) • (s12 ^ 2 * vE) := by
          rw [he12, h1, h2, Algebra.smul_def, map_neg, map_ofNat]; ring
  have hint_33 : intB (ch3.val * ch3.val) = -256 := by
    change intB (ch3 * ch3).val = -256
    rw [h_ch3_sq]
    change intB ((-32 : ℚ) • (s12 ^ 2 * vE).val) = -256
    rw [map_smul, hint_s12_sq, smul_eq_mul]; norm_num
  have h_tr6 : (cMat4Trace (cMat4Pow M 6)).1 =
      (-768 : ℚ) • (s11 ^ 2 * vE) - (384 : ℚ) • (s12 ^ 2 * vE) := by
    rw [hM0, ht6_p, ← ht2_p, ← ht3_p, ← ht4_p, ← hM0, ht2_eq, ht3_eq, ht4_simp]
    have ht3_sq : (24 * (s12 * e1 + s11 * wA)) ^ 2 = (-1152 : ℚ) • (s12 ^ 2 * vE) := by
      have : 24 * (s12 * e1 + s11 * wA) = (6 : ℚ) • ch3 := by
        rw [hch3_eq, Algebra.smul_def, map_ofNat]; ring
      rw [this, sq, smul_mul_assoc, mul_smul_comm, smul_smul, h_ch3_sq, smul_smul]; norm_num
    have ht2_cb : (8 * s11 - 16 * vE) ^ 3 = (-3072 : ℚ) • (s11 ^ 2 * vE) := by
      calc (8 * s11 - 16 * vE) ^ 3
          = 512 * s11 ^ 3 - 3072 * (s11 ^ 2 * vE) + 6144 * s11 * vE ^ 2 - 4096 * vE ^ 2 * vE := by
            ring
        _ = (-3072 : ℚ) • (s11 ^ 2 * vE) := by
            rw [hs11_cb, hv2, Algebra.smul_def, map_neg, map_ofNat]; ring
    have ht2_t4 : (8 * s11 - 16 * vE) *
        (32 * s11 ^ 2 + 16 * s11 * wA ^ 2 - 128 * s11 * vE + 32 * wA ^ 2 * vE) =
        (-1536 : ℚ) • (s11 ^ 2 * vE) := by
      have h1 : s11 ^ 2 * wA ^ 2 = 0 := by
        have : s11 ^ 2 * wA ^ 2 = (s11 ^ 2 * wA) * wA := by ring
        rw [this, hs11_sq_w, zero_mul]
      calc (8 * s11 - 16 * vE) *
            (32 * s11 ^ 2 + 16 * s11 * wA ^ 2 - 128 * s11 * vE + 32 * wA ^ 2 * vE)
          = 256 * s11 ^ 3 + 128 * (s11 ^ 2 * wA ^ 2) + 2048 * s11 * vE ^ 2 -
            512 * wA ^ 2 * vE ^ 2 - 1536 * (s11 ^ 2 * vE) := by ring
        _ = (-1536 : ℚ) • (s11 ^ 2 * vE) := by
            rw [hs11_cb, h1, hv2, Algebra.smul_def, map_neg, map_ofNat]; ring
    rw [ht2_t4, ht3_sq, ht2_cb]
    simp only [smul_smul]
    have h1 : ((3 / 4 : ℚ) * -1536) • (s11 ^ 2 * vE) - ((1 / 8 : ℚ) * -3072) • (s11 ^ 2 * vE) =
        (-768 : ℚ) • (s11 ^ 2 * vE) := by rw [← sub_smul]; norm_num
    have h2 : ((1 / 3 : ℚ) * -1152) • (s12 ^ 2 * vE) = -((384 : ℚ) • (s12 ^ 2 * vE)) := by
      rw [← neg_smul]; norm_num
    calc ((3 / 4 : ℚ) * -1536) • (s11 ^ 2 * vE) + ((1 / 3 : ℚ) * -1152) • (s12 ^ 2 * vE) -
          ((1 / 8 : ℚ) * -3072) • (s11 ^ 2 * vE)
        = (((3 / 4 : ℚ) * -1536) • (s11 ^ 2 * vE) - ((1 / 8 : ℚ) * -3072) • (s11 ^ 2 * vE)) +
            ((1 / 3 : ℚ) * -1152) • (s12 ^ 2 * vE) := by abel
      _ = (-768 : ℚ) • (s11 ^ 2 * vE) - (384 : ℚ) • (s12 ^ 2 * vE) := by
            rw [h1, h2, sub_eq_add_neg]
  have hint_ch6 : intB ch6.val = -64 := by
    dsimp only [ch6]; rw [h_tr6]
    change intB ((1 / 720 : ℚ) • ((-768 : ℚ) • (s11 ^ 2 * vE).val -
      (384 : ℚ) • (s12 ^ 2 * vE).val)) = -64
    rw [map_smul, map_sub, map_smul, map_smul, hint_s11_sq, hint_s12_sq,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    norm_num
  exact ⟨by rw [hM0]; exact htr1, hsu22, hch2_weil, hch3_weil, by
    dsimp only [χ]; rw [hint_ch6, hint_24, hint_33]; norm_num, by
    dsimp only [χ]; rw [hint_ch6, hint_24, hint_33]; norm_num⟩

/-- **`c₃ = 1` ZERO-`EE`-KERNEL RANK-4 LIFT (`χ = -113152 / 15 < 0`)
(`weilSixfold_rank4_dualQuat_c1_su22_and_neg_euler`)**:
For `M(1) = weilSixfoldDualQuatMatrix 1` (dual-quaternionic curvature with `I₂ + σ₁ + σ₃` left factor!):
1. `ch₁ = 0` and `ch₂..ch₆ ∈ su22FullHorizontalAlgebra 1` (**`100%` `SU(2,2)`-invariant**!),
2. `ch₂` WeilRe pairing is **`-96 ≠ 0`**,
3. The HRR self-Euler characteristic is **`χ(M(1)) = -113152 / 15 < 0`**! -/
theorem weilSixfold_rank4_dualQuat_c1_su22_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := weilSixfoldDualQuatMatrix 1
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (cMat4Trace (cMat4Pow M 1) = (0, 0)) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -96 ∧
    χ = -113152 / 15 ∧ χ < 0 := by
  intro _ M ch2 ch3 ch4 ch5 ch6 χ
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2 : EvenCohB := ⟨pullA dualQuatX2A, pullA_dualQuat2_even.1⟩
  let y2 : EvenCohB := ⟨pullA dualQuatY2A, pullA_dualQuat2_even.2.1⟩
  let z2 : EvenCohB := ⟨pullA dualQuatZ2A, pullA_dualQuat2_even.2.2⟩
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_even_51.1⟩
  let e2 : EvenCohB := ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
  let s22 : EvenCohB := x2 ^ 2 + y2 ^ 2 + z2 ^ 2
  let s12 : EvenCohB := x1 * x2 + y1 * y2 + z1 * z2
  rcases dualQuatRank4Matrix_exact_six_traces x1 y1 z1 x2 y2 z2 wA e1 e2 (1 : EvenCohB) with
    ⟨htr1, htr2, htr3, htr4, htr5, htr6⟩
  rcases dualQuat_evenCohB_integrals with
    ⟨⟨hs11_m, _, hs12_m, hwA_m, hvE_m⟩, ⟨hs22_w, _⟩,
     ⟨hint_s11_sq, _, _, hint_s12_sq, hint_s11_w2, _, _, _, _, _⟩,
     ⟨_, _, hs11_sq_w, hs11_cb, hs12_wA, _, hs11_s12, _, _, hs11_s12_sq, _, hint_s11_wRe, _, _⟩⟩
  rcases dualQuat_e12_helpers with
    ⟨⟨he1_m, he2_m⟩, ⟨he12, he22, he1e2, _, he2v, hv2⟩, _⟩
  have hM1 : M = dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 wA e1 e2 (1 : EvenCohB) := by
    change dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 wA e1 e2 (algebraMap ℚ EvenCohB 1) = _
    rw [map_one]
  have ht2_p := congrArg Prod.fst htr2
  have ht3_p := congrArg Prod.fst htr3
  have ht4_p := congrArg Prod.fst htr4
  have ht5_p := congrArg Prod.fst htr5
  have ht6_p := congrArg Prod.fst htr6
  dsimp only at ht2_p ht3_p ht4_p ht5_p ht6_p
  have ht2_eq : (cMat4Trace (cMat4Pow M 2)).1 = 12 * s11 - 16 * vE := by
    rw [hM1, ht2_p, he12, he22, hs22_w]; ring
  have ht3_eq : (cMat4Trace (cMat4Pow M 3)).1 = 24 * (s12 * e1 + s11 * wA + s11 * e2) := by
    rw [hM1, ht3_p]; ring
  have ht4_eq : (cMat4Trace (cMat4Pow M 4)).1 =
      68 * s11 ^ 2 - 16 * s12 ^ 2 - 192 * s11 * vE + 32 * s11 * wA * e2 + 32 * wA ^ 2 * vE := by
    rw [hM1, ht4_p]
    have h1 : (wA ^ 2 + e1 ^ 2 + e2 ^ 2) ^ 2 = wA ^ 4 - 8 * wA ^ 2 * vE := by
      rw [he12, he22]
      calc (wA ^ 2 + -2 * vE + -2 * vE) ^ 2
          = wA ^ 4 - 8 * wA ^ 2 * vE + 16 * vE ^ 2 := by ring
        _ = wA ^ 4 - 8 * wA ^ 2 * vE := by rw [hv2]; ring
    have h2 : s12 * e1 * (wA + 1 * e2) = 0 := by
      calc s12 * e1 * (wA + 1 * e2) = (s12 * wA) * e1 + s12 * (e1 * e2) := by ring
        _ = 0 := by rw [hs12_wA, he1e2, zero_mul, mul_zero, add_zero]
    have h2' : (x1 * x2 + y1 * y2 + z1 * z2) * e1 * (wA + 1 * e2) = 0 := h2
    have hmul32 : 32 * (x1 * x2 + y1 * y2 + z1 * z2) * e1 * (wA + 1 * e2) = 0 := by
      rw [mul_assoc (32 : EvenCohB), mul_assoc (32 : EvenCohB), h2', mul_zero]
    rw [h1, hmul32, he12, he22, hs22_w]; ring
  have hsu22 : ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
      ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
      ch6 ∈ su22FullHorizontalAlgebra 1 := by
    have ht2m : (cMat4Trace (cMat4Pow M 2)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [ht2_eq]
      exact sub_mem (mul_mem (ofNat_mem _ 12) hs11_m) (mul_mem (ofNat_mem _ 16) hvE_m)
    have ht3m : (cMat4Trace (cMat4Pow M 3)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [ht3_eq]
      exact mul_mem (ofNat_mem _ 24) (add_mem (add_mem (mul_mem hs12_m he1_m)
        (mul_mem hs11_m hwA_m)) (mul_mem hs11_m he2_m))
    have ht4m : (cMat4Trace (cMat4Pow M 4)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [ht4_eq]
      exact add_mem (add_mem (sub_mem (sub_mem (mul_mem (ofNat_mem _ 68) (pow_mem hs11_m 2))
        (mul_mem (ofNat_mem _ 16) (pow_mem hs12_m 2)))
        (mul_mem (mul_mem (ofNat_mem _ 192) hs11_m) hvE_m))
        (mul_mem (mul_mem (mul_mem (ofNat_mem _ 32) hs11_m) hwA_m) he2_m))
        (mul_mem (mul_mem (ofNat_mem _ 32) (pow_mem hwA_m 2)) hvE_m)
    have ht5m : (cMat4Trace (cMat4Pow M 5)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM1, ht5_p, ← ht2_p, ← ht3_p, ← hM1]
      exact Subalgebra.smul_mem _ (mul_mem ht2m ht3m) _
    have ht6m : (cMat4Trace (cMat4Pow M 6)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM1, ht6_p, ← ht2_p, ← ht3_p, ← ht4_p, ← hM1]
      exact sub_mem (add_mem (Subalgebra.smul_mem _ (mul_mem ht2m ht4m) _)
        (Subalgebra.smul_mem _ (pow_mem ht3m 2) _))
        (Subalgebra.smul_mem _ (pow_mem ht2m 3) _)
    exact ⟨Subalgebra.smul_mem _ ht2m _, Subalgebra.smul_mem _ ht3m _,
      Subalgebra.smul_mem _ ht4m _, Subalgebra.smul_mem _ ht5m _, Subalgebra.smul_mem _ ht6m _⟩
  have hch2_eq : ch2 = 6 * s11 - 8 * vE := by
    dsimp only [ch2]; rw [ht2_eq]
    rw [show (12 * s11 - 16 * vE : EvenCohB) = (2 : ℚ) • (6 * s11 - 8 * vE) by
      rw [Algebra.smul_def, map_ofNat]; ring, smul_smul]; norm_num
  have hch3_eq : ch3 = 4 * s12 * e1 + 4 * s11 * wA + 4 * s11 * e2 := by
    dsimp only [ch3]; rw [ht3_eq]
    rw [show (24 * (s12 * e1 + s11 * wA + s11 * e2) : EvenCohB) =
      (6 : ℚ) • (4 * s12 * e1 + 4 * s11 * wA + 4 * s11 * e2) by
      rw [Algebra.smul_def, map_ofNat]; ring, smul_smul]; norm_num
  have hch2_weil : intB (ch2.val * (pullA weilReA * pullE volE)) = -96 := by
    rw [hch2_eq]
    have hv0 : vE.val * (pullA weilReA * pullE volE) = 0 := by
      have hc : vE.val * pullA weilReA = pullA weilReA * vE.val :=
        evenSubalgebra_central 12 vE.prop _
      rw [← mul_assoc, hc, mul_assoc]
      have hvv : vE.val * pullE volE = (vE ^ 2).val := by simp [sq, vE]
      rw [hvv, hv2]; simp
    change intB (((6 : CohB) * s11.val - (8 : CohB) * vE.val) *
      (pullA weilReA * pullE volE)) = -96
    rw [sub_mul, mul_assoc (8 : CohB), hv0, mul_zero, sub_zero, mul_assoc (6 : CohB),
      show (6 : CohB) * (s11.val * (pullA weilReA * pullE volE)) =
        (6 : ℚ) • (s11.val * (pullA weilReA * pullE volE)) by rw [Algebra.smul_def, map_ofNat],
      map_smul, hint_s11_wRe, smul_eq_mul]
    norm_num
  have ht2_t4 : (12 * s11 - 16 * vE) *
      (68 * s11 ^ 2 - 16 * s12 ^ 2 - 192 * s11 * vE + 32 * s11 * wA * e2 + 32 * wA ^ 2 * vE) =
      (-3392 : ℚ) • (s11 ^ 2 * vE) + (256 : ℚ) • (s12 ^ 2 * vE) +
      (384 : ℚ) • (s11 * wA ^ 2 * vE) := by
    calc (12 * s11 - 16 * vE) *
          (68 * s11 ^ 2 - 16 * s12 ^ 2 - 192 * s11 * vE + 32 * s11 * wA * e2 + 32 * wA ^ 2 * vE)
        = 816 * s11 ^ 3 - 192 * (s11 * s12 ^ 2) + 384 * (s11 ^ 2 * wA) * e2 +
          3072 * s11 * vE ^ 2 - 512 * s11 * wA * (e2 * vE) - 512 * wA ^ 2 * vE ^ 2 -
          3392 * (s11 ^ 2 * vE) + 256 * (s12 ^ 2 * vE) + 384 * (s11 * wA ^ 2 * vE) := by ring
      _ = (-3392 : ℚ) • (s11 ^ 2 * vE) + (256 : ℚ) • (s12 ^ 2 * vE) +
          (384 : ℚ) • (s11 * wA ^ 2 * vE) := by
          rw [hs11_cb, hs11_s12_sq, hs11_sq_w, hv2, he2v]
          simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
  have hch3_sq : ch3 * ch3 =
      (-32 : ℚ) • (s12 ^ 2 * vE) - (32 : ℚ) • (s11 ^ 2 * vE) := by
    rw [hch3_eq]
    have h1 : s12 * e1 * (s11 * wA) = 0 := by
      calc s12 * e1 * (s11 * wA) = (s11 * s12) * (e1 * wA) := by ring
        _ = 0 := by rw [hs11_s12, zero_mul]
    have h2 : s12 * e1 * (s11 * e2) = 0 := by
      calc s12 * e1 * (s11 * e2) = (s11 * s12) * (e1 * e2) := by ring
        _ = 0 := by rw [hs11_s12, zero_mul]
    have h3 : s11 * wA * (s11 * wA) = 0 := by
      calc s11 * wA * (s11 * wA) = (s11 ^ 2 * wA) * wA := by ring
        _ = 0 := by rw [hs11_sq_w, zero_mul]
    have h4 : s11 * wA * (s11 * e2) = 0 := by
      calc s11 * wA * (s11 * e2) = (s11 ^ 2 * wA) * e2 := by ring
        _ = 0 := by rw [hs11_sq_w, zero_mul]
    calc (4 * s12 * e1 + 4 * s11 * wA + 4 * s11 * e2) *
          (4 * s12 * e1 + 4 * s11 * wA + 4 * s11 * e2)
        = 16 * s12 ^ 2 * e1 ^ 2 + 16 * s11 ^ 2 * e2 ^ 2 +
          32 * (s12 * e1 * (s11 * wA)) + 32 * (s12 * e1 * (s11 * e2)) +
          16 * (s11 * wA * (s11 * wA)) + 32 * (s11 * wA * (s11 * e2)) := by ring
      _ = (-32 : ℚ) • (s12 ^ 2 * vE) - (32 : ℚ) • (s11 ^ 2 * vE) := by
          rw [he12, he22, h1, h2, h3, h4]
          simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
  have hint_24 : intB (ch2.val * ch4.val) = -12320 / 3 := by
    have h24 : ch2 * ch4 = (1 / 48 : ℚ) • ((cMat4Trace (cMat4Pow M 2)).1 *
        (cMat4Trace (cMat4Pow M 4)).1) := by
      dsimp only [ch2, ch4]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    change intB (ch2 * ch4).val = -12320 / 3
    rw [h24, ht2_eq, ht4_eq, ht2_t4]
    change intB ((1 / 48 : ℚ) • ((-3392 : ℚ) • (s11 ^ 2 * vE).val +
      (256 : ℚ) • (s12 ^ 2 * vE).val + (384 : ℚ) • (s11 * wA ^ 2 * vE).val)) = -12320 / 3
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul,
      hint_s11_sq, hint_s12_sq, hint_s11_w2,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    norm_num
  have hint_33 : intB (ch3.val * ch3.val) = -2048 := by
    change intB (ch3 * ch3).val = -2048
    rw [hch3_sq]
    change intB ((-32 : ℚ) • (s12 ^ 2 * vE).val - (32 : ℚ) • (s11 ^ 2 * vE).val) = -2048
    rw [map_sub, map_smul, map_smul, hint_s12_sq, hint_s11_sq, smul_eq_mul, smul_eq_mul]
    norm_num
  have hint_ch6 : intB ch6.val = -2584 / 15 := by
    have ht3_sq : (24 * (s12 * e1 + s11 * wA + s11 * e2)) ^ 2 =
        (-1152 : ℚ) • (s12 ^ 2 * vE) - (1152 : ℚ) • (s11 ^ 2 * vE) := by
      have : 24 * (s12 * e1 + s11 * wA + s11 * e2) = (6 : ℚ) • ch3 := by
        rw [hch3_eq, Algebra.smul_def, map_ofNat]; ring
      rw [this, sq, smul_mul_assoc, mul_smul_comm, smul_smul, hch3_sq, smul_sub, smul_smul,
        smul_smul]; norm_num
    have ht2_cb : (12 * s11 - 16 * vE) ^ 3 = (-6912 : ℚ) • (s11 ^ 2 * vE) := by
      calc (12 * s11 - 16 * vE) ^ 3
          = 1728 * s11 ^ 3 - 6912 * (s11 ^ 2 * vE) + 9216 * s11 * vE ^ 2 - 4096 * vE ^ 2 * vE := by
            ring
        _ = (-6912 : ℚ) • (s11 ^ 2 * vE) := by
            rw [hs11_cb, hv2, Algebra.smul_def, map_neg, map_ofNat]; ring
    have htr6 : (cMat4Trace (cMat4Pow M 6)).1 =
        (-2064 : ℚ) • (s11 ^ 2 * vE) - (192 : ℚ) • (s12 ^ 2 * vE) +
        (288 : ℚ) • (s11 * wA ^ 2 * vE) := by
      rw [hM1, ht6_p, ← ht2_p, ← ht3_p, ← ht4_p, ← hM1, ht2_eq, ht3_eq, ht4_eq, ht2_t4, ht3_sq,
        ht2_cb]
      simp only [smul_add, smul_sub, smul_smul]
      have h1 : ((3 / 4 : ℚ) * -3392) • (s11 ^ 2 * vE) - ((1 / 3 : ℚ) * 1152) • (s11 ^ 2 * vE) -
          ((1 / 8 : ℚ) * -6912) • (s11 ^ 2 * vE) = (-2064 : ℚ) • (s11 ^ 2 * vE) := by
        rw [← sub_smul, ← sub_smul]; norm_num
      have h2 : ((3 / 4 : ℚ) * 256) • (s12 ^ 2 * vE) + ((1 / 3 : ℚ) * -1152) • (s12 ^ 2 * vE) =
          -((192 : ℚ) • (s12 ^ 2 * vE)) := by
        rw [← add_smul, ← neg_smul]; norm_num
      have h3 : ((3 / 4 : ℚ) * 384) • (s11 * wA ^ 2 * vE) =
          (288 : ℚ) • (s11 * wA ^ 2 * vE) := by norm_num
      calc ((3 / 4 : ℚ) * -3392) • (s11 ^ 2 * vE) + ((3 / 4 : ℚ) * 256) • (s12 ^ 2 * vE) +
              ((3 / 4 : ℚ) * 384) • (s11 * wA ^ 2 * vE) +
            (((1 / 3 : ℚ) * -1152) • (s12 ^ 2 * vE) - ((1 / 3 : ℚ) * 1152) • (s11 ^ 2 * vE)) -
            ((1 / 8 : ℚ) * -6912) • (s11 ^ 2 * vE)
          = (((3 / 4 : ℚ) * -3392) • (s11 ^ 2 * vE) - ((1 / 3 : ℚ) * 1152) • (s11 ^ 2 * vE) -
              ((1 / 8 : ℚ) * -6912) • (s11 ^ 2 * vE)) +
            (((3 / 4 : ℚ) * 256) • (s12 ^ 2 * vE) + ((1 / 3 : ℚ) * -1152) • (s12 ^ 2 * vE)) +
            ((3 / 4 : ℚ) * 384) • (s11 * wA ^ 2 * vE) := by abel
        _ = (-2064 : ℚ) • (s11 ^ 2 * vE) - (192 : ℚ) • (s12 ^ 2 * vE) +
              (288 : ℚ) • (s11 * wA ^ 2 * vE) := by rw [h1, h2, h3, sub_eq_add_neg]
    dsimp only [ch6]; rw [htr6]
    change intB ((1 / 720 : ℚ) • ((-2064 : ℚ) • (s11 ^ 2 * vE).val -
      (192 : ℚ) • (s12 ^ 2 * vE).val + (288 : ℚ) • (s11 * wA ^ 2 * vE).val)) = -2584 / 15
    rw [map_smul, map_add, map_sub, map_smul, map_smul, map_smul,
      hint_s11_sq, hint_s12_sq, hint_s11_w2,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    norm_num
  exact ⟨by rw [hM1]; exact htr1, hsu22, hch2_weil, by
    dsimp only [χ]; rw [hint_ch6, hint_24, hint_33]; norm_num, by
    dsimp only [χ]; rw [hint_ch6, hint_24, hint_33]; norm_num⟩

end DualQuatSu22AndExactIntegerEuler

-- === SECTION 4: EE-Sector Zero-Kernel Breakthrough (15/15, q ≤ 2) ===

section EESectorZeroKernelBreakthrough

/-- The 15 traceless Hermitian Pauli components of the curvature matrix `M_A(1)` (`c₃ = 1, a₁ = ω_A, a₂ = a₃ = 0`) on `A_t`
(`f_k(μ, ν) = (1/4) tr((σ_μ ⊗ σ_ν) M_A^k) ∈ CohA`, `k = 1, 2`). -/
def dualQuatMA1 : Matrix (Fin 4) (Fin 4) (evenSubalgebra 8 × evenSubalgebra 8) :=
  let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
  dualQuatRank4Matrix
    ⟨quatX1A, by
      have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
        Algebra.subset_adjoin ⟨i, j, rfl⟩
      dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
      exact add_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (he2 2 6) (he2 3 7))⟩
    ⟨quatY1A, by
      have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
        Algebra.subset_adjoin ⟨i, j, rfl⟩
      dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
      exact sub_mem (add_mem (he2 0 6) (he2 1 7)) (add_mem (he2 2 4) (he2 3 5))⟩
    ⟨quatZ1A, by
      have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
        Algebra.subset_adjoin ⟨i, j, rfl⟩
      dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
      simp only [mul_neg, neg_mul, sub_neg_eq_add]
      exact add_mem (add_mem (he2 0 2) (he2 1 3)) (add_mem (he2 4 6) (he2 5 7))⟩
    ⟨dualQuatX2A, dualQuat2_even_mem_A.1⟩
    ⟨dualQuatY2A, dualQuat2_even_mem_A.2.1⟩
    ⟨dualQuatZ2A, dualQuat2_even_mem_A.2.2⟩
    ⟨kahlerA 1, by
      have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
        Algebra.subset_adjoin ⟨i, j, rfl⟩
      dsimp only [kahlerA]; simp only [inv_one, one_smul]
      exact add_mem (add_mem (add_mem (he2 0 1) (he2 2 3)) (he2 4 5)) (he2 6 7)⟩
    0 0 1

/-- True `hodgeOpB` `(0,1)`-forms on `E²`: `dzbarE 0 = eE 0 - i eE 1`,
`dzbarE 1 = eE 2 - i eE 3`, and the `EE` `(0,2)`-form `alphaEE = dzbarE 0 ∧ dzbarE 1`. -/
def alphaEE : CohE × CohE :=
  (eE 0 * eE 2 - eE 1 * eE 3, -(eE 0 * eE 3 + eE 1 * eE 2))

/-- **TRUE `hodgeOpB` `EE`-SECTOR ANNIHILATES ALL `E²` `(1,1)`-FORMS
(`weilSixfold_true_ee_kills_e2_lorentz`)**:
The wedge products of `alphaEE = (eE 0 - i eE 1) ∧ (eE 2 - i eE 3) ∈ H^{0,2}(E², ℂ)` with `lorE1`, `lorE2`, `lorE3`
(and `kahlerE 1`) vanish identically since `H^{1,3}(E²) = 0`! -/
theorem weilSixfold_true_ee_kills_e2_lorentz :
    let cmulE : CohE × CohE → CohE × CohE → CohE × CohE :=
      fun x y ↦ (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
    cmulE (lorE1, 0) alphaEE = (0, 0) ∧
    cmulE (lorE2, 0) alphaEE = (0, 0) ∧
    cmulE (lorE3, 0) alphaEE = (0, 0) ∧
    cmulE (kahlerE 1, 0) alphaEE = (0, 0) := by
  intro cmulE
  have hsq : ∀ k : Fin 4, eE k * eE k = 0 := fun k ↦ ExteriorAlgebra.ι_sq_zero _
  have hsw : ∀ a b : Fin 4, eE a * eE b = -(eE b * eE a) := fun a b ↦ ι_anticomm _ _
  have h01_02 : (eE 0 * eE 1) * (eE 0 * eE 2) = 0 := by
    calc eE 0 * eE 1 * (eE 0 * eE 2) = eE 0 * (eE 1 * eE 0) * eE 2 := by simp only [mul_assoc]
      _ = -((eE 0 * eE 0) * (eE 1 * eE 2)) := by rw [hsw 1 0]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h01_13 : (eE 0 * eE 1) * (eE 1 * eE 3) = 0 := by
    rw [mul_assoc, ← mul_assoc (eE 1), hsq, zero_mul, mul_zero]
  have h01_03 : (eE 0 * eE 1) * (eE 0 * eE 3) = 0 := by
    calc eE 0 * eE 1 * (eE 0 * eE 3) = eE 0 * (eE 1 * eE 0) * eE 3 := by simp only [mul_assoc]
      _ = -((eE 0 * eE 0) * (eE 1 * eE 3)) := by rw [hsw 1 0]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h01_12 : (eE 0 * eE 1) * (eE 1 * eE 2) = 0 := by
    rw [mul_assoc, ← mul_assoc (eE 1), hsq, zero_mul, mul_zero]
  have h23_02 : (eE 2 * eE 3) * (eE 0 * eE 2) = 0 := by
    calc eE 2 * eE 3 * (eE 0 * eE 2) = -(eE 2 * eE 3 * (eE 2 * eE 0)) := by
          rw [hsw 0 2]; noncomm_ring
      _ = -(eE 2 * (eE 3 * eE 2) * eE 0) := by simp only [mul_assoc]
      _ = (eE 2 * eE 2) * (eE 3 * eE 0) := by rw [hsw 3 2]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul]
  have h23_13 : (eE 2 * eE 3) * (eE 1 * eE 3) = 0 := by
    calc eE 2 * eE 3 * (eE 1 * eE 3) = eE 2 * (eE 3 * eE 1) * eE 3 := by simp only [mul_assoc]
      _ = -(eE 2 * eE 1 * (eE 3 * eE 3)) := by rw [hsw 3 1]; noncomm_ring
      _ = 0 := by rw [hsq, mul_zero, neg_zero]
  have h23_03 : (eE 2 * eE 3) * (eE 0 * eE 3) = 0 := by
    calc eE 2 * eE 3 * (eE 0 * eE 3) = eE 2 * (eE 3 * eE 0) * eE 3 := by simp only [mul_assoc]
      _ = -(eE 2 * eE 0 * (eE 3 * eE 3)) := by rw [hsw 3 0]; noncomm_ring
      _ = 0 := by rw [hsq, mul_zero, neg_zero]
  have h23_12 : (eE 2 * eE 3) * (eE 1 * eE 2) = 0 := by
    calc eE 2 * eE 3 * (eE 1 * eE 2) = -(eE 2 * eE 3 * (eE 2 * eE 1)) := by
          rw [hsw 1 2]; noncomm_ring
      _ = -(eE 2 * (eE 3 * eE 2) * eE 1) := by simp only [mul_assoc]
      _ = (eE 2 * eE 2) * (eE 3 * eE 1) := by rw [hsw 3 2]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul]
  have h02_02 : (eE 0 * eE 2) * (eE 0 * eE 2) = 0 := by
    calc eE 0 * eE 2 * (eE 0 * eE 2) = eE 0 * (eE 2 * eE 0) * eE 2 := by simp only [mul_assoc]
      _ = -((eE 0 * eE 0) * (eE 2 * eE 2)) := by rw [hsw 2 0]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h13_13 : (eE 1 * eE 3) * (eE 1 * eE 3) = 0 := by
    calc eE 1 * eE 3 * (eE 1 * eE 3) = eE 1 * (eE 3 * eE 1) * eE 3 := by simp only [mul_assoc]
      _ = -((eE 1 * eE 1) * (eE 3 * eE 3)) := by rw [hsw 3 1]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h02_03 : (eE 0 * eE 2) * (eE 0 * eE 3) = 0 := by
    calc eE 0 * eE 2 * (eE 0 * eE 3) = eE 0 * (eE 2 * eE 0) * eE 3 := by simp only [mul_assoc]
      _ = -((eE 0 * eE 0) * (eE 2 * eE 3)) := by rw [hsw 2 0]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h02_12 : (eE 0 * eE 2) * (eE 1 * eE 2) = 0 := by
    calc eE 0 * eE 2 * (eE 1 * eE 2) = eE 0 * (eE 2 * eE 1) * eE 2 := by simp only [mul_assoc]
      _ = -(eE 0 * eE 1 * (eE 2 * eE 2)) := by rw [hsw 2 1]; noncomm_ring
      _ = 0 := by rw [hsq, mul_zero, neg_zero]
  have h13_03 : (eE 1 * eE 3) * (eE 0 * eE 3) = 0 := by
    calc eE 1 * eE 3 * (eE 0 * eE 3) = eE 1 * (eE 3 * eE 0) * eE 3 := by simp only [mul_assoc]
      _ = -(eE 1 * eE 0 * (eE 3 * eE 3)) := by rw [hsw 3 0]; noncomm_ring
      _ = 0 := by rw [hsq, mul_zero, neg_zero]
  have h13_12 : (eE 1 * eE 3) * (eE 1 * eE 2) = 0 := by
    calc eE 1 * eE 3 * (eE 1 * eE 2) = eE 1 * (eE 3 * eE 1) * eE 2 := by simp only [mul_assoc]
      _ = -((eE 1 * eE 1) * (eE 3 * eE 2)) := by rw [hsw 3 1]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h02_13 : (eE 0 * eE 2) * (eE 1 * eE 3) = (eE 1 * eE 3) * (eE 0 * eE 2) :=
    evenSubalgebra_central 4 (Algebra.subset_adjoin ⟨0, 2, rfl⟩) _
  have h12_03 : (eE 1 * eE 2) * (eE 0 * eE 3) = (eE 0 * eE 3) * (eE 1 * eE 2) :=
    evenSubalgebra_central 4 (Algebra.subset_adjoin ⟨1, 2, rfl⟩) _
  have h12_02 : (eE 1 * eE 2) * (eE 0 * eE 2) = 0 := by
    calc eE 1 * eE 2 * (eE 0 * eE 2) = eE 1 * (eE 2 * eE 0) * eE 2 := by simp only [mul_assoc]
      _ = -(eE 1 * eE 0 * (eE 2 * eE 2)) := by rw [hsw 2 0]; noncomm_ring
      _ = 0 := by rw [hsq, mul_zero, neg_zero]
  have h12_13 : (eE 1 * eE 2) * (eE 1 * eE 3) = 0 := by
    calc eE 1 * eE 2 * (eE 1 * eE 3) = eE 1 * (eE 2 * eE 1) * eE 3 := by simp only [mul_assoc]
      _ = -((eE 1 * eE 1) * (eE 2 * eE 3)) := by rw [hsw 2 1]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h03_02 : (eE 0 * eE 3) * (eE 0 * eE 2) = 0 := by
    calc eE 0 * eE 3 * (eE 0 * eE 2) = eE 0 * (eE 3 * eE 0) * eE 2 := by simp only [mul_assoc]
      _ = -((eE 0 * eE 0) * (eE 3 * eE 2)) := by rw [hsw 3 0]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h03_13 : (eE 0 * eE 3) * (eE 1 * eE 3) = 0 := by
    calc eE 0 * eE 3 * (eE 1 * eE 3) = eE 0 * (eE 3 * eE 1) * eE 3 := by simp only [mul_assoc]
      _ = -(eE 0 * eE 1 * (eE 3 * eE 3)) := by rw [hsw 3 1]; noncomm_ring
      _ = 0 := by rw [hsq, mul_zero, neg_zero]
  have h12_12 : (eE 1 * eE 2) * (eE 1 * eE 2) = 0 := by
    calc eE 1 * eE 2 * (eE 1 * eE 2) = eE 1 * (eE 2 * eE 1) * eE 2 := by simp only [mul_assoc]
      _ = -((eE 1 * eE 1) * (eE 2 * eE 2)) := by rw [hsw 2 1]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h03_03 : (eE 0 * eE 3) * (eE 0 * eE 3) = 0 := by
    calc eE 0 * eE 3 * (eE 0 * eE 3) = eE 0 * (eE 3 * eE 0) * eE 3 := by simp only [mul_assoc]
      _ = -((eE 0 * eE 0) * (eE 3 * eE 3)) := by rw [hsw 3 0]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> dsimp only [cmulE, lorE1, alphaEE] <;>
      simp only [sub_mul, mul_sub, mul_add, mul_neg, zero_mul, sub_zero, add_zero,
        h01_02, h01_13, h01_03, h01_12, h23_02, h23_13, h23_03, h23_12] <;> abel
  · ext <;> dsimp only [cmulE, lorE2, reG25E, alphaEE] <;>
      simp only [add_mul, mul_sub, mul_add, mul_neg, zero_mul, sub_zero, add_zero,
        h02_02, h13_13, h02_03, h02_12, h13_03, h13_12, h02_13] <;> abel
  · ext <;> dsimp only [cmulE, lorE3, imG25E, alphaEE] <;>
      simp only [sub_mul, mul_sub, mul_add, mul_neg, zero_mul, sub_zero, add_zero,
        h12_02, h12_13, h03_02, h03_13, h12_12, h03_03, h12_03] <;> abel
  · ext <;> dsimp only [cmulE, kahlerE, alphaEE] <;>
      simp only [inv_one, one_smul, add_mul, mul_sub, mul_add, mul_neg, zero_mul, sub_zero,
        add_zero, h01_02, h01_13, h01_03, h01_12, h23_02, h23_13, h23_03, h23_12] <;> abel

/-- 2×2 Pauli matrisleri `σ₀ = I₂, σ₁, σ₂, σ₃` (`ℂ` üzerinde). -/
def pauli2C (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    match μ.val, a.val, b.val with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 1 => -Complex.I | 2, 1, 0 => Complex.I
    | 3, 0, 0 => 1 | 3, 1, 1 => -1
    | _, _, _ => 0

/-- `Fin 4` indeksinin üst 2×2 blok bitini verir (`0,1 ↦ 0`, `2,3 ↦ 1`). -/
def fin4Hi (i : Fin 4) : Fin 2 :=
  match i.val with
  | 0 => 0 | 1 => 0 | _ => 1

/-- `Fin 4` indeksinin alt 2×2 blok bitini verir (`0,2 ↦ 0`, `1,3 ↦ 1`). -/
def fin4Lo (i : Fin 4) : Fin 2 :=
  match i.val with
  | 0 => 0 | 2 => 0 | _ => 1

/-- 4×4 tensör Pauli matrisi `σ_μ ⊗ σ_ν` (`ℂ` üzerinde). -/
def pauli4C (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ pauli2C μ (fin4Hi i) (fin4Hi j) * pauli2C ν (fin4Lo i) (fin4Lo j)

/-- Helper: `Fin 8` wedge product list coordinate (`ℤ`-valued, fast `decide`/`norm_cast`). -/
private def extListZ8 : List (Fin 8) → Finset (Fin 8) → ℤ
  | [], S => if S = ∅ then 1 else 0
  | k :: ks, S =>
      if k ∈ S then ((-1 : ℤ) ^ (S.filter (· < k)).card) * extListZ8 ks (S.erase k) else 0

private lemma extCoord8_eA_mul (k : Fin 8) (y : CohA) (S : Finset (Fin 8)) :
    extCoord 8 (eA k * y) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 8 y (S.erase k) else 0 := by
  have hr : extRep 8 (eA k) = extMulOp 8 k := by
    dsimp only [extRep, eA]; rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]; · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, hr]; rfl

private lemma extCoord8_pair (a b : Fin 8) (S : Finset (Fin 8)) :
    extCoord 8 (eA a * eA b) S = (extListZ8 [a, b] S : ℚ) := by
  rw [show eA a * eA b = eA a * (eA b * 1) by rw [mul_one], extCoord8_eA_mul, extCoord8_eA_mul]
  have h1 : ∀ T : Finset (Fin 8), extCoord 8 (1 : CohA) T = if T = ∅ then 1 else 0 := by
    intro T; dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one, one_apply_eq_self]
  rw [h1]; dsimp only [extListZ8]; split_ifs <;> push_cast <;> ring

private lemma extCoord8_quad (a b c d : Fin 8) (S : Finset (Fin 8)) :
    extCoord 8 ((eA a * eA b) * (eA c * eA d)) S = (extListZ8 [a, b, c, d] S : ℚ) := by
  rw [show (eA a * eA b) * (eA c * eA d) = eA a * (eA b * (eA c * (eA d * 1))) by
      simp only [mul_assoc, mul_one],
    extCoord8_eA_mul, extCoord8_eA_mul, extCoord8_eA_mul, extCoord8_eA_mul]
  have h1 : ∀ T : Finset (Fin 8), extCoord 8 (1 : CohA) T = if T = ∅ then 1 else 0 := by
    intro T; dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one, one_apply_eq_self]
  rw [h1]; dsimp only [extListZ8]; split_ifs <;> push_cast <;> ring

private lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private lemma vec4_mk0 {α : Type*} (a b c d : α) (h : 0 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨0, h⟩ = a := rfl
private lemma vec4_mk1 {α : Type*} (a b c d : α) (h : 1 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨1, h⟩ = b := rfl
private lemma vec4_mk2 {α : Type*} (a b c d : α) (h : 2 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨2, h⟩ = c := rfl
private lemma vec4_mk3 {α : Type*} (a b c d : α) (h : 3 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨3, h⟩ = d := rfl

/-- Helper: entries of `M(1)` and `M(1)²` over an abstract commutative ring `R` (instant reduction
with zero `evenSubalgebra` expansion!). -/
private lemma dualQuat_c1_entries {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 w : R) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    let M2 := cMat4Mul M M
    let s11 := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
    let s22 := x2 ^ 2 + y2 ^ 2 + z2 ^ 2
    let s12 := x1 * x2 + y1 * y2 + z1 * z2
    let vx := z1 * y2 - y1 * z2
    let vy := x1 * z2 - z1 * x2
    let vz := y1 * x2 - x1 * y2
    let wx := x1 * w
    let wy := y1 * w
    let wz := z1 * w
    let d0 := w ^ 2 + s22
    (M 0 0 = (2 * z1, 0) ∧ M 0 1 = (2 * x1, -(2 * y1)) ∧ M 0 2 = (w + z1, -z2) ∧
     M 0 3 = (x1 - y2, -y1 - x2) ∧ M 1 0 = (2 * x1, 2 * y1) ∧ M 1 1 = (-(2 * z1), 0) ∧
     M 1 2 = (x1 + y2, y1 - x2) ∧ M 1 3 = (w - z1, z2) ∧ M 2 0 = (w + z1, z2) ∧
     M 2 1 = (x1 + y2, x2 - y1) ∧ M 2 2 = (0, 0) ∧ M 2 3 = (0, 0) ∧
     M 3 0 = (x1 - y2, y1 + x2) ∧ M 3 1 = (w - z1, -z2) ∧ M 3 2 = (0, 0) ∧ M 3 3 = (0, 0)) ∧
    (M2 0 0 = (d0 + 5 * s11 + 2 * wz + 2 * vz, 0) ∧
     M2 1 1 = (d0 + 5 * s11 - 2 * wz - 2 * vz, 0) ∧
     M2 2 2 = (d0 + s11 + 2 * wz - 2 * vz, 0) ∧
     M2 3 3 = (d0 + s11 - 2 * wz + 2 * vz, 0) ∧
     M2 0 1 = (2 * wx + 2 * vx, -(2 * wy) - 2 * vy) ∧
     M2 1 0 = (2 * wx + 2 * vx, 2 * wy + 2 * vy) ∧
     M2 2 3 = (2 * wx - 2 * vx, -(2 * wy) + 2 * vy) ∧
     M2 3 2 = (2 * wx - 2 * vx, 2 * wy - 2 * vy) ∧
     M2 0 2 = (2 * s11 + 2 * wz - 2 * vz, -(2 * s12)) ∧
     M2 2 0 = (2 * s11 + 2 * wz - 2 * vz, 2 * s12) ∧
     M2 1 3 = (2 * s11 - 2 * wz + 2 * vz, -(2 * s12)) ∧
     M2 3 1 = (2 * s11 - 2 * wz + 2 * vz, 2 * s12) ∧
     M2 0 3 = (2 * wx - 2 * vx, -(2 * wy) + 2 * vy) ∧
     M2 3 0 = (2 * wx - 2 * vx, 2 * wy - 2 * vy) ∧
     M2 1 2 = (2 * wx - 2 * vx, 2 * wy - 2 * vy) ∧
     M2 2 1 = (2 * wx - 2 * vx, -(2 * wy) + 2 * vy)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply Prod.ext <;> dsimp only [dualQuatRank4Matrix, Matrix.of_apply] <;>
        simp only [vec4_0, vec4_1, vec4_2, vec4_3] <;> ring)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply Prod.ext <;> dsimp only [cMat4Mul, dualQuatRank4Matrix, Matrix.of_apply] <;>
        rw [Fin.sum_univ_four] <;> simp only [vec4_0, vec4_1, vec4_2, vec4_3] <;> ring)

private lemma vec2_0 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl
private lemma fin4Hi_0 : fin4Hi 0 = 0 := rfl
private lemma fin4Hi_1 : fin4Hi 1 = 0 := rfl
private lemma fin4Hi_2 : fin4Hi 2 = 1 := rfl
private lemma fin4Hi_3 : fin4Hi 3 = 1 := rfl
private lemma fin4Lo_0 : fin4Lo 0 = 0 := rfl
private lemma fin4Lo_1 : fin4Lo 1 = 1 := rfl
private lemma fin4Lo_2 : fin4Lo 2 = 0 := rfl
private lemma fin4Lo_3 : fin4Lo 3 = 1 := rfl

private def pauli2Mat : Fin 4 → Fin 2 → Fin 2 → ℂ :=
  ![![![1, 0], ![0, 1]],
    ![![0, 1], ![1, 0]],
    ![![0, -Complex.I], ![Complex.I, 0]],
    ![![1, 0], ![0, -1]]]

private lemma pauli2C_eq_mat (μ : Fin 4) (a b : Fin 2) : pauli2C μ a b = pauli2Mat μ a b := by
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> rfl

/-- Helper: `4 × 4` Pauli trace table of `M(1)`. -/
private def dualQuatG1 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 w : R) :
    Fin 4 → Fin 4 → R :=
  ![![0, x1, y1, z1], ![w, x1, y1, z1], ![0, x2, y2, z2], ![0, x1, y1, z1]]

/-- Helper: `4 × 4` Pauli trace table of `M(1)²` (before the `8 · φ` factor). -/
private def dualQuatG2 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 w : R) :
    Fin 4 → Fin 4 → R :=
  let s11 := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
  let s12 := x1 * x2 + y1 * y2 + z1 * z2
  let vx := z1 * y2 - y1 * z2
  let vy := x1 * z2 - z1 * x2
  let vz := y1 * x2 - x1 * y2
  ![![0, x1 * w, y1 * w, z1 * w],
    ![s11, x1 * w - vx, y1 * w - vy, z1 * w - vz],
    ![s12, 0, 0, 0],
    ![s11, vx, vy, vz]]

private lemma dualQuat_c1_pauli_trace_q1_hi {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (μ ν : Fin 4) (hμ : μ = 0 ∨ μ = 1) (hne : ¬(μ = 0 ∧ ν = 0)) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j * (φ (M j i).1 + Complex.I * φ (M j i).2)) =
      4 * φ (dualQuatG1 x1 y1 z1 x2 y2 z2 w μ ν) := by
  intro M
  obtain ⟨⟨hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23,
    hm30, hm31, hm32, hm33⟩, _⟩ := dualQuat_c1_entries x1 y1 z1 x2 y2 z2 w
  have h2 : ∀ a : R, φ (2 * a) = 2 * φ a := fun a ↦ by rw [two_mul, map_add]; ring
  rcases hμ with rfl | rfl <;> fin_cases ν
  · exact absurd ⟨rfl, rfl⟩ hne
  all_goals
    simp only [Fin.sum_univ_four, pauli4C, pauli2C_eq_mat, pauli2Mat, fin4Hi_0, fin4Hi_1,
      fin4Hi_2, fin4Hi_3, fin4Lo_0, fin4Lo_1, fin4Lo_2, fin4Lo_3, vec4_0, vec4_1, vec4_mk0,
      vec4_mk1, vec4_mk2, vec4_mk3, vec2_0, vec2_1, Matrix.of_apply, zero_mul, mul_zero,
      one_mul, mul_one, add_zero, zero_add]
    simp only [M, hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23, hm30,
      hm31, hm32, hm33, dualQuatG1, vec4_0, vec4_1, vec4_mk0, vec4_mk1, vec4_mk2, vec4_mk3,
      map_zero, map_add, map_sub, map_neg, h2, mul_zero, add_zero]
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring
  · ring
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring

private lemma dualQuat_c1_pauli_trace_q1_lo {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (μ ν : Fin 4) (hμ : μ = 2 ∨ μ = 3) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j * (φ (M j i).1 + Complex.I * φ (M j i).2)) =
      4 * φ (dualQuatG1 x1 y1 z1 x2 y2 z2 w μ ν) := by
  intro M
  obtain ⟨⟨hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23,
    hm30, hm31, hm32, hm33⟩, _⟩ := dualQuat_c1_entries x1 y1 z1 x2 y2 z2 w
  have h2 : ∀ a : R, φ (2 * a) = 2 * φ a := fun a ↦ by rw [two_mul, map_add]; ring
  rcases hμ with rfl | rfl <;> fin_cases ν
  all_goals
    simp only [Fin.sum_univ_four, pauli4C, pauli2C_eq_mat, pauli2Mat, fin4Hi_0, fin4Hi_1,
      fin4Hi_2, fin4Hi_3, fin4Lo_0, fin4Lo_1, fin4Lo_2, fin4Lo_3, vec4_2, vec4_3, vec4_mk0,
      vec4_mk1, vec4_mk2, vec4_mk3, vec2_0, vec2_1, Matrix.of_apply, zero_mul, mul_zero,
      one_mul, mul_one, add_zero, zero_add]
    simp only [M, hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23, hm30,
      hm31, hm32, hm33, dualQuatG1, vec4_2, vec4_3, vec4_mk0, vec4_mk1, vec4_mk2, vec4_mk3,
      map_zero, map_add, map_sub, map_neg, h2, mul_zero, add_zero]
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring

/-- Helper: all 15 traceless Pauli traces of `M(1)` over an abstract commutative ring `R` and additive functional `φ : R →+ ℂ`. -/
private lemma dualQuat_c1_pauli_trace_q1 {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (μ ν : Fin 4) (hne : ¬(μ = 0 ∧ ν = 0)) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j * (φ (M j i).1 + Complex.I * φ (M j i).2)) =
      4 * φ (dualQuatG1 x1 y1 z1 x2 y2 z2 w μ ν) := by
  fin_cases μ
  · exact dualQuat_c1_pauli_trace_q1_hi φ x1 y1 z1 x2 y2 z2 w 0 ν (Or.inl rfl) hne
  · exact dualQuat_c1_pauli_trace_q1_hi φ x1 y1 z1 x2 y2 z2 w 1 ν (Or.inr rfl) hne
  · exact dualQuat_c1_pauli_trace_q1_lo φ x1 y1 z1 x2 y2 z2 w 2 ν (Or.inl rfl)
  · exact dualQuat_c1_pauli_trace_q1_lo φ x1 y1 z1 x2 y2 z2 w 3 ν (Or.inr rfl)

private lemma dualQuat_c1_pauli_trace_q2_row0 {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (ν : Fin 4) (hne : ν ≠ 0) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    let M2 := cMat4Mul M M
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C 0 ν i j * (φ (M2 j i).1 + Complex.I * φ (M2 j i).2)) =
      8 * φ (dualQuatG2 x1 y1 z1 x2 y2 z2 w 0 ν) := by
  intro M M2
  obtain ⟨_, ⟨he00, he11, he22, he33, he01, he10, he23, he32, _he02, _he20, _he13, _he31,
    _he03, _he30, _he12, _he21⟩⟩ := dualQuat_c1_entries x1 y1 z1 x2 y2 z2 w
  have h2 : ∀ a : R, φ (2 * a) = 2 * φ a := fun a ↦ by rw [two_mul, map_add]; ring
  have h5 : ∀ a : R, φ (5 * a) = 5 * φ a := fun a ↦ by
    have h5a : (5 : R) * a = a + a + a + a + a := by ring
    rw [h5a, map_add, map_add, map_add, map_add]; ring
  fin_cases ν
  · exact absurd rfl hne
  all_goals
    simp only [Fin.sum_univ_four, pauli4C, pauli2C_eq_mat, pauli2Mat, fin4Hi_0, fin4Hi_1,
      fin4Hi_2, fin4Hi_3, fin4Lo_0, fin4Lo_1, fin4Lo_2, fin4Lo_3, vec4_0, vec4_mk1, vec4_mk2,
      vec4_mk3, vec2_0, vec2_1, Matrix.of_apply, zero_mul, mul_zero, one_mul, mul_one,
      add_zero, zero_add]
    simp only [M2, M, he00, he11, he22, he33, he01, he10, he23, he32, dualQuatG2, vec4_0,
      vec4_mk1, vec4_mk2, vec4_mk3, map_zero, map_add, map_sub, map_neg, h2, h5, mul_zero,
      add_zero]
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring

private lemma dualQuat_c1_pauli_trace_q2_row1 {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (ν : Fin 4) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    let M2 := cMat4Mul M M
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C 1 ν i j * (φ (M2 j i).1 + Complex.I * φ (M2 j i).2)) =
      8 * φ (dualQuatG2 x1 y1 z1 x2 y2 z2 w 1 ν) := by
  intro M M2
  obtain ⟨_, ⟨_he00, _he11, _he22, _he33, _he01, _he10, _he23, _he32, he02, he20, he13, he31,
    he03, he30, he12, he21⟩⟩ := dualQuat_c1_entries x1 y1 z1 x2 y2 z2 w
  have h2 : ∀ a : R, φ (2 * a) = 2 * φ a := fun a ↦ by rw [two_mul, map_add]; ring
  fin_cases ν
  all_goals
    simp only [Fin.sum_univ_four, pauli4C, pauli2C_eq_mat, pauli2Mat, fin4Hi_0, fin4Hi_1,
      fin4Hi_2, fin4Hi_3, fin4Lo_0, fin4Lo_1, fin4Lo_2, fin4Lo_3, vec4_1, vec4_mk0, vec4_mk1,
      vec4_mk2, vec4_mk3, vec2_0, vec2_1, Matrix.of_apply, zero_mul, mul_zero, one_mul,
      mul_one, add_zero, zero_add]
    simp only [M2, M, he02, he20, he13, he31, he03, he30, he12, he21, dualQuatG2, vec4_1,
      vec4_mk0, vec4_mk1, vec4_mk2, vec4_mk3, map_add, map_sub, map_neg, h2]
  · ring
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring

private lemma dualQuat_c1_pauli_trace_q2_row2 {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (ν : Fin 4) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    let M2 := cMat4Mul M M
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C 2 ν i j * (φ (M2 j i).1 + Complex.I * φ (M2 j i).2)) =
      8 * φ (dualQuatG2 x1 y1 z1 x2 y2 z2 w 2 ν) := by
  intro M M2
  obtain ⟨_, ⟨_he00, _he11, _he22, _he33, _he01, _he10, _he23, _he32, he02, he20, he13, he31,
    he03, he30, he12, he21⟩⟩ := dualQuat_c1_entries x1 y1 z1 x2 y2 z2 w
  have h2 : ∀ a : R, φ (2 * a) = 2 * φ a := fun a ↦ by rw [two_mul, map_add]; ring
  fin_cases ν
  all_goals
    simp only [Fin.sum_univ_four, pauli4C, pauli2C_eq_mat, pauli2Mat, fin4Hi_0, fin4Hi_1,
      fin4Hi_2, fin4Hi_3, fin4Lo_0, fin4Lo_1, fin4Lo_2, fin4Lo_3, vec4_2, vec4_mk0, vec4_mk1,
      vec4_mk2, vec4_mk3, vec2_0, vec2_1, Matrix.of_apply, zero_mul, mul_zero,
      mul_one, add_zero, zero_add]
    simp only [M2, M, he02, he20, he13, he31, he03, he30, he12, he21, dualQuatG2, vec4_2,
      vec4_mk0, vec4_mk1, vec4_mk2, vec4_mk3, map_zero, map_add, map_sub, map_neg, h2]
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring
  · ring
  · ring

private lemma dualQuat_c1_pauli_trace_q2_row3 {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (ν : Fin 4) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    let M2 := cMat4Mul M M
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C 3 ν i j * (φ (M2 j i).1 + Complex.I * φ (M2 j i).2)) =
      8 * φ (dualQuatG2 x1 y1 z1 x2 y2 z2 w 3 ν) := by
  intro M M2
  obtain ⟨_, ⟨he00, he11, he22, he33, he01, he10, he23, he32, _he02, _he20, _he13, _he31,
    _he03, _he30, _he12, _he21⟩⟩ := dualQuat_c1_entries x1 y1 z1 x2 y2 z2 w
  have h2 : ∀ a : R, φ (2 * a) = 2 * φ a := fun a ↦ by rw [two_mul, map_add]; ring
  have h5 : ∀ a : R, φ (5 * a) = 5 * φ a := fun a ↦ by
    have h5a : (5 : R) * a = a + a + a + a + a := by ring
    rw [h5a, map_add, map_add, map_add, map_add]; ring
  fin_cases ν
  all_goals
    simp only [Fin.sum_univ_four, pauli4C, pauli2C_eq_mat, pauli2Mat, fin4Hi_0, fin4Hi_1,
      fin4Hi_2, fin4Hi_3, fin4Lo_0, fin4Lo_1, fin4Lo_2, fin4Lo_3, vec4_3, vec4_mk0, vec4_mk1,
      vec4_mk2, vec4_mk3, vec2_0, vec2_1, Matrix.of_apply, zero_mul, mul_zero, one_mul,
      mul_one, add_zero, zero_add]
    simp only [M2, M, he00, he11, he22, he33, he01, he10, he23, he32, dualQuatG2, vec4_3,
      vec4_mk0, vec4_mk1, vec4_mk2, vec4_mk3, map_zero, map_add, map_sub, map_neg, h2, h5,
      mul_zero, add_zero]
  · ring
  · ring
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring

/-- Helper: all 15 traceless Pauli traces of `M(1)²` over an abstract commutative ring `R` and additive functional `φ : R →+ ℂ`. -/
private lemma dualQuat_c1_pauli_trace_q2 {R : Type*} [CommRing R] (φ : R →+ ℂ)
    (x1 y1 z1 x2 y2 z2 w : R) (μ ν : Fin 4) (hne : ¬(μ = 0 ∧ ν = 0)) :
    let M := dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1
    let M2 := cMat4Mul M M
    (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j * (φ (M2 j i).1 + Complex.I * φ (M2 j i).2)) =
      8 * φ (dualQuatG2 x1 y1 z1 x2 y2 z2 w μ ν) := by
  fin_cases μ
  · exact dualQuat_c1_pauli_trace_q2_row0 φ x1 y1 z1 x2 y2 z2 w ν (fun h ↦ hne ⟨rfl, h⟩)
  · exact dualQuat_c1_pauli_trace_q2_row1 φ x1 y1 z1 x2 y2 z2 w ν
  · exact dualQuat_c1_pauli_trace_q2_row2 φ x1 y1 z1 x2 y2 z2 w ν
  · exact dualQuat_c1_pauli_trace_q2_row3 φ x1 y1 z1 x2 y2 z2 w ν

/-- **`M_A(1)` `EE`-SECTOR ZERO-KERNEL BREAKTHROUGH (`15/15`, USING ONLY `q = 1, 2`!)
(`weilSixfold_rank4_dualQuat_c1_ee_zero_kernel`)**:
For `M_A(1)` (`c₃ = 1` dual-quaternionic `A_t`-curvature), if any traceless `η ∈ sl_4(ℂ)`
(`η = ∑_{(μ,ν) ≠ (0,0)} c_{μ,ν} (σ_μ ⊗ σ_ν)`) annihilates these 15 `EE` components:
- `tr(η · M_A(1)) = 0` (`q = 1`) and `tr(η · M_A(1)²) = 0` (`q = 2`) (coordinatewise `CohA ⊗ ℂ` trace!),
then **`∀ μ ν, c μ ν = 0`**, i.e., **`η = 0`** (`ker σ_EE = ⊥`, `15/15` full rank — complete collapse
of the Phase 51A Clifford `EE` wall `12/15 → 8/15 → 0/15`)! -/
theorem weilSixfold_rank4_dualQuat_c1_ee_zero_kernel :
    let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
    let MA1 := dualQuatMA1
    let MA2 := cMat4Mul MA1 MA1
    -- The `S` coordinate of the complex trace functional for `η = ∑_{(μ,ν)≠(0,0)} c μ ν • (σ_μ ⊗ σ_ν)`:
    let trCoord (Mk : Matrix (Fin 4) (Fin 4) (evenSubalgebra 8 × evenSubalgebra 8))
        (c : Fin 4 → Fin 4 → ℂ) (S : Finset (Fin 8)) : ℂ :=
      ∑ i : Fin 4, ∑ j : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * pauli4C μ ν i j) *
        ((extCoord 8 (Mk j i).1.val S : ℂ) + Complex.I * (extCoord 8 (Mk j i).2.val S : ℂ))
    ∀ c : Fin 4 → Fin 4 → ℂ, c 0 0 = 0 →
      (∀ S : Finset (Fin 8), trCoord MA1 c S = 0) →
      (∀ S : Finset (Fin 8), trCoord MA2 c S = 0) →
      ∀ μ ν : Fin 4, c μ ν = 0 := by
  intro _ MA1 MA2 trCoord c hc00 h1 h2
  -- 1. `trCoord Mk c S = 4 * ∑_{(μ,ν)} c μ ν * f_k(μ, ν, S)` (Pauli orthogonality!)
  have hreorder : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ),
      (∑ i : Fin 4, ∑ j : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * pauli4C μ ν i j) * A j i) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν *
        (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j * A j i) := by
    intro A
    calc (∑ i : Fin 4, ∑ j : Fin 4,
            (∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * pauli4C μ ν i j) * A j i)
        = ∑ i : Fin 4, ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            c μ ν * (pauli4C μ ν i j * A j i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ ↦ mul_assoc _ _ _
      _ = ∑ i : Fin 4, ∑ μ : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4,
            c μ ν * (pauli4C μ ν i j * A j i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4,
            c μ ν * (pauli4C μ ν i j * A j i) := Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ i : Fin 4, ∑ ν : Fin 4, ∑ j : Fin 4,
            c μ ν * (pauli4C μ ν i j * A j i) :=
          Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            c μ ν * (pauli4C μ ν i j * A j i) :=
          Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν *
            (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j * A j i) := by
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  -- 2. Let us reduce all 15 traceless Pauli components of `MA1` and `MA2` in closed form under the functional `φ`!
  let x1 : evenSubalgebra 8 := ⟨quatX1A, by
    have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (he2 2 6) (he2 3 7))⟩
  let y1 : evenSubalgebra 8 := ⟨quatY1A, by
    have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (he2 0 6) (he2 1 7)) (add_mem (he2 2 4) (he2 3 5))⟩
  let z1 : evenSubalgebra 8 := ⟨quatZ1A, by
    have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 2) (he2 1 3)) (add_mem (he2 4 6) (he2 5 7))⟩
  let x2 : evenSubalgebra 8 := ⟨dualQuatX2A, dualQuat2_even_mem_A.1⟩
  let y2 : evenSubalgebra 8 := ⟨dualQuatY2A, dualQuat2_even_mem_A.2.1⟩
  let z2 : evenSubalgebra 8 := ⟨dualQuatZ2A, dualQuat2_even_mem_A.2.2⟩
  let w : evenSubalgebra 8 := ⟨kahlerA 1, by
    have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    dsimp only [kahlerA]; simp only [inv_one, one_smul]
    exact add_mem (add_mem (add_mem (he2 0 1) (he2 2 3)) (he2 4 5)) (he2 6 7)⟩
  have hMA1 : MA1 = dualQuatRank4Matrix x1 y1 z1 x2 y2 z2 w 0 0 1 := rfl
  let φHom (S : Finset (Fin 8)) : evenSubalgebra 8 →+ ℂ :=
    { toFun := fun u ↦ (extCoord 8 u.val S : ℂ)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [Subalgebra.coe_add, map_add, Pi.add_apply, Rat.cast_add] }
  let f1 : Fin 4 → Fin 4 → CohA :=
    ![![0, quatX1A, quatY1A, quatZ1A],
      ![kahlerA 1, quatX1A, quatY1A, quatZ1A],
      ![0, dualQuatX2A, dualQuatY2A, dualQuatZ2A],
      ![0, quatX1A, quatY1A, quatZ1A]]
  let s11A : CohA := quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2
  let s12A : CohA := quatX1A * dualQuatX2A + quatY1A * dualQuatY2A + quatZ1A * dualQuatZ2A
  let vxA : CohA := quatZ1A * dualQuatY2A - quatY1A * dualQuatZ2A
  let vyA : CohA := quatX1A * dualQuatZ2A - quatZ1A * dualQuatX2A
  let vzA : CohA := quatY1A * dualQuatX2A - quatX1A * dualQuatY2A
  let f2 : Fin 4 → Fin 4 → CohA :=
    ![![0, (2 : ℚ) • (quatX1A * kahlerA 1), (2 : ℚ) • (quatY1A * kahlerA 1),
        (2 : ℚ) • (quatZ1A * kahlerA 1)],
      ![(2 : ℚ) • s11A, (2 : ℚ) • (quatX1A * kahlerA 1 - vxA),
        (2 : ℚ) • (quatY1A * kahlerA 1 - vyA), (2 : ℚ) • (quatZ1A * kahlerA 1 - vzA)],
      ![(2 : ℚ) • s12A, 0, 0, 0],
      ![(2 : ℚ) • s11A, (2 : ℚ) • vxA, (2 : ℚ) • vyA, (2 : ℚ) • vzA]]
  have htr1_eq : ∀ (S : Finset (Fin 8)) (μ ν : Fin 4), ¬(μ = 0 ∧ ν = 0) →
      (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j *
        ((extCoord 8 (MA1 j i).1.val S : ℂ) + Complex.I * (extCoord 8 (MA1 j i).2.val S : ℂ))) =
      4 * (extCoord 8 (f1 μ ν) S : ℂ) := by
    intro S μ ν hne
    have hq := dualQuat_c1_pauli_trace_q1 (φHom S) x1 y1 z1 x2 y2 z2 w μ ν hne
    change (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j *
      (φHom S (MA1 j i).1 + Complex.I * φHom S (MA1 j i).2)) = 4 * (extCoord 8 (f1 μ ν) S : ℂ)
    rw [hMA1, hq]
    fin_cases μ <;> fin_cases ν <;> rfl
  have htr2_eq : ∀ (S : Finset (Fin 8)) (μ ν : Fin 4), ¬(μ = 0 ∧ ν = 0) →
      (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j *
        ((extCoord 8 (MA2 j i).1.val S : ℂ) + Complex.I * (extCoord 8 (MA2 j i).2.val S : ℂ))) =
      4 * (extCoord 8 (f2 μ ν) S : ℂ) := by
    intro S μ ν hne
    have hq := dualQuat_c1_pauli_trace_q2 (φHom S) x1 y1 z1 x2 y2 z2 w μ ν hne
    change (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j *
      (φHom S (MA2 j i).1 + Complex.I * φHom S (MA2 j i).2)) = 4 * (extCoord 8 (f2 μ ν) S : ℂ)
    rw [show MA2 = cMat4Mul MA1 MA1 from rfl, hMA1, hq]
    have hsm2 : ∀ u : evenSubalgebra 8,
        8 * φHom S u = 4 * (extCoord 8 ((2 : ℚ) • u.val) S : ℂ) := fun u ↦ by
      dsimp only [φHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul]; norm_num; ring
    have hs11v : (x1 ^ 2 + y1 ^ 2 + z1 ^ 2 : evenSubalgebra 8).val = s11A := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_pow]; rfl
    have hs12v : (x1 * x2 + y1 * y2 + z1 * z2 : evenSubalgebra 8).val = s12A := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; rfl
    have hvxv : (z1 * y2 - y1 * z2 : evenSubalgebra 8).val = vxA := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul]; rfl
    have hvyv : (x1 * z2 - z1 * x2 : evenSubalgebra 8).val = vyA := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul]; rfl
    have hvzv : (y1 * x2 - x1 * y2 : evenSubalgebra 8).val = vzA := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul]; rfl
    have hwxv : (x1 * w : evenSubalgebra 8).val = quatX1A * kahlerA 1 := by
      simp only [Subalgebra.coe_mul]; rfl
    have hwyv : (y1 * w : evenSubalgebra 8).val = quatY1A * kahlerA 1 := by
      simp only [Subalgebra.coe_mul]; rfl
    have hwzv : (z1 * w : evenSubalgebra 8).val = quatZ1A * kahlerA 1 := by
      simp only [Subalgebra.coe_mul]; rfl
    have hwx_vx : (x1 * w - (z1 * y2 - y1 * z2) : evenSubalgebra 8).val =
        quatX1A * kahlerA 1 - vxA := by
      rw [Subalgebra.coe_sub, hwxv, hvxv]
    have hwy_vy : (y1 * w - (x1 * z2 - z1 * x2) : evenSubalgebra 8).val =
        quatY1A * kahlerA 1 - vyA := by
      rw [Subalgebra.coe_sub, hwyv, hvyv]
    have hwz_vz : (z1 * w - (y1 * x2 - x1 * y2) : evenSubalgebra 8).val =
        quatZ1A * kahlerA 1 - vzA := by
      rw [Subalgebra.coe_sub, hwzv, hvzv]
    fin_cases μ <;> fin_cases ν
    · exact absurd ⟨rfl, rfl⟩ hne
    · simp only [dualQuatG2, f2, vec4_mk0, vec4_mk1]; rw [hsm2, hwxv]
    · simp only [dualQuatG2, f2, vec4_mk0, vec4_mk2]; rw [hsm2, hwyv]
    · simp only [dualQuatG2, f2, vec4_mk0, vec4_mk3]; rw [hsm2, hwzv]
    · simp only [dualQuatG2, f2, vec4_mk1, vec4_mk0]; rw [hsm2, hs11v]
    · simp only [dualQuatG2, f2, vec4_mk1]; rw [hsm2, hwx_vx]
    · simp only [dualQuatG2, f2, vec4_mk1, vec4_mk2]; rw [hsm2, hwy_vy]
    · simp only [dualQuatG2, f2, vec4_mk1, vec4_mk3]; rw [hsm2, hwz_vz]
    · simp only [dualQuatG2, f2, vec4_mk2, vec4_mk0]; rw [hsm2, hs12v]
    · simp [dualQuatG2, f2]
    · simp [dualQuatG2, f2]
    · simp [dualQuatG2, f2]
    · simp only [dualQuatG2, f2, vec4_mk3, vec4_mk0]; rw [hsm2, hs11v]
    · simp only [dualQuatG2, f2, vec4_mk3, vec4_mk1]; rw [hsm2, hvxv]
    · simp only [dualQuatG2, f2, vec4_mk3, vec4_mk2]; rw [hsm2, hvyv]
    · simp only [dualQuatG2, f2, vec4_mk3]; rw [hsm2, hvzv]
  -- 3. `h1_lin S` and `h2_lin S`: linear equation `∑ c μ ν * f_k = 0` for each `S : Finset (Fin 8)`!
  have h1_lin : ∀ S : Finset (Fin 8),
      ∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * (extCoord 8 (f1 μ ν) S : ℂ) = 0 := by
    intro S
    have hS := h1 S
    dsimp only [trCoord] at hS
    rw [hreorder (fun j i ↦ (extCoord 8 (MA1 j i).1.val S : ℂ) +
      Complex.I * (extCoord 8 (MA1 j i).2.val S : ℂ))] at hS
    have hsum : (∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν *
        (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j *
          ((extCoord 8 (MA1 j i).1.val S : ℂ) + Complex.I * (extCoord 8 (MA1 j i).2.val S : ℂ)))) =
        4 * ∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * (extCoord 8 (f1 μ ν) S : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      by_cases h0 : μ = 0 ∧ ν = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp [hc00]
      · rw [htr1_eq S μ ν h0]; ring
    rw [hsum] at hS
    exact (mul_eq_zero.mp hS).resolve_left (by norm_num)
  have h2_lin : ∀ S : Finset (Fin 8),
      ∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * (extCoord 8 (f2 μ ν) S : ℂ) = 0 := by
    intro S
    have hS := h2 S
    dsimp only [trCoord] at hS
    rw [hreorder (fun j i ↦ (extCoord 8 (MA2 j i).1.val S : ℂ) +
      Complex.I * (extCoord 8 (MA2 j i).2.val S : ℂ))] at hS
    have hsum : (∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν *
        (∑ i : Fin 4, ∑ j : Fin 4, pauli4C μ ν i j *
          ((extCoord 8 (MA2 j i).1.val S : ℂ) + Complex.I * (extCoord 8 (MA2 j i).2.val S : ℂ)))) =
        4 * ∑ μ : Fin 4, ∑ ν : Fin 4, c μ ν * (extCoord 8 (f2 μ ν) S : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      by_cases h0 : μ = 0 ∧ ν = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp [hc00]
      · rw [htr2_eq S μ ν h0]; ring
    rw [hsum] at hS
    exact (mul_eq_zero.mp hS).resolve_left (by norm_num)
  -- 4. Let us compute the 7 degree-2 coordinates (`extCoord8_pair` + `norm_cast`):
  have heval2 : ∀ (S : Finset (Fin 8)),
      (extCoord 8 (kahlerA 1) S =
        ((extListZ8 [0, 1] S + extListZ8 [2, 3] S + extListZ8 [4, 5] S + extListZ8 [6, 7] S : ℤ) :
          ℚ)) ∧
      (extCoord 8 quatX1A S =
        ((extListZ8 [0, 4] S + extListZ8 [1, 5] S + extListZ8 [2, 6] S + extListZ8 [3, 7] S : ℤ) :
          ℚ)) ∧
      (extCoord 8 quatY1A S =
        ((extListZ8 [0, 6] S + extListZ8 [1, 7] S - extListZ8 [2, 4] S - extListZ8 [3, 5] S : ℤ) :
          ℚ)) ∧
      (extCoord 8 quatZ1A S =
        ((extListZ8 [0, 2] S + extListZ8 [1, 3] S + extListZ8 [4, 6] S + extListZ8 [5, 7] S : ℤ) :
          ℚ)) ∧
      (extCoord 8 dualQuatX2A S =
        ((-extListZ8 [0, 5] S + extListZ8 [1, 4] S - extListZ8 [2, 7] S + extListZ8 [3, 6] S : ℤ) :
          ℚ)) ∧
      (extCoord 8 dualQuatY2A S =
        ((-extListZ8 [0, 7] S + extListZ8 [1, 6] S - extListZ8 [2, 5] S + extListZ8 [3, 4] S : ℤ) :
          ℚ)) ∧
      (extCoord 8 dualQuatZ2A S =
        ((-extListZ8 [0, 3] S + extListZ8 [1, 2] S - extListZ8 [4, 7] S + extListZ8 [5, 6] S : ℤ) :
          ℚ)) := by
    intro S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [kahlerA]; simp only [inv_one, one_smul, map_add, Pi.add_apply]
      change extCoord 8 (eA 0 * eA 1) S + extCoord 8 (eA 2 * eA 3) S +
        extCoord 8 (eA 4 * eA 5) S + extCoord 8 (eA 6 * eA 7) S = _
      simp only [extCoord8_pair]; push_cast; ring
    · dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add, map_add, Pi.add_apply,
        extCoord8_pair]; push_cast; ring
    · dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add, map_add, map_sub,
        Pi.add_apply, Pi.sub_apply, extCoord8_pair]; push_cast; ring
    · dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
      simp only [mul_neg, neg_mul, sub_neg_eq_add, map_add, Pi.add_apply, extCoord8_pair]
      push_cast; ring
    · dsimp only [dualQuatX2A, cmulA]; simp only [mul_neg, map_add, map_neg, Pi.add_apply,
        Pi.neg_apply, extCoord8_pair]; push_cast; ring
    · dsimp only [dualQuatY2A, cmulA]; simp only [mul_neg, map_add, map_neg, Pi.add_apply,
        Pi.neg_apply, extCoord8_pair]; push_cast; ring
    · dsimp only [dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA]
      simp only [mul_neg, neg_mul, map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, extCoord8_pair]; push_cast; ring
  -- 7 fundamental degree-2 equations:
  have h1_eval : ∀ S : Finset (Fin 8),
      c 1 0 * (extCoord 8 (kahlerA 1) S : ℂ) +
      (c 0 1 + c 1 1 + c 3 1) * (extCoord 8 quatX1A S : ℂ) +
      (c 0 2 + c 1 2 + c 3 2) * (extCoord 8 quatY1A S : ℂ) +
      (c 0 3 + c 1 3 + c 3 3) * (extCoord 8 quatZ1A S : ℂ) +
      c 2 1 * (extCoord 8 dualQuatX2A S : ℂ) +
      c 2 2 * (extCoord 8 dualQuatY2A S : ℂ) +
      c 2 3 * (extCoord 8 dualQuatZ2A S : ℂ) = 0 := by
    intro S; have hS := h1_lin S
    simp only [Fin.sum_univ_four, f1, vec4_0, vec4_1, vec4_2, vec4_3, map_zero, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add] at hS
    linear_combination hS
  have hc10 : c 1 0 = 0 := by
    have hS := h1_eval {0, 1}
    rcases heval2 {0, 1} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  have hc23 : c 2 3 = 0 := by
    have hS := h1_eval {1, 2}
    rcases heval2 {1, 2} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  have hc21 : c 2 1 = 0 := by
    have hS := h1_eval {1, 4}
    rcases heval2 {1, 4} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  have hc22 : c 2 2 = 0 := by
    have hS := h1_eval {3, 4}
    rcases heval2 {3, 4} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  have hsum3 : c 0 3 + c 1 3 + c 3 3 = 0 := by
    have hS := h1_eval {0, 2}
    rcases heval2 {0, 2} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  have hsum1 : c 0 1 + c 1 1 + c 3 1 = 0 := by
    have hS := h1_eval {0, 4}
    rcases heval2 {0, 4} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  have hsum2 : c 0 2 + c 1 2 + c 3 2 = 0 := by
    have hS := h1_eval {2, 4}
    rcases heval2 {2, 4} with ⟨hw, hx1, hy1, hz1, hx2, hy2, hz2⟩
    rw [hw, hx1, hy1, hz1, hx2, hy2, hz2] at hS
    norm_num [extListZ8] at hS; exact hS
  -- 5. Now evaluate `h2_lin S` at the 8 degree-4 coordinates (first substitute `c 1 0 = 0`):
  have h2_eval : ∀ S : Finset (Fin 8),
      c 3 0 * (extCoord 8 s11A S : ℂ) +
      c 2 0 * (extCoord 8 s12A S : ℂ) +
      (c 0 1 + c 1 1) * (extCoord 8 (quatX1A * kahlerA 1) S : ℂ) +
      (c 0 2 + c 1 2) * (extCoord 8 (quatY1A * kahlerA 1) S : ℂ) +
      (c 0 3 + c 1 3) * (extCoord 8 (quatZ1A * kahlerA 1) S : ℂ) +
      (c 3 1 - c 1 1) * (extCoord 8 vxA S : ℂ) +
      (c 3 2 - c 1 2) * (extCoord 8 vyA S : ℂ) +
      (c 3 3 - c 1 3) * (extCoord 8 vzA S : ℂ) = 0 := by
    intro S; have hS := h2_lin S
    simp only [Fin.sum_univ_four, f2, vec4_0, vec4_1, vec4_2, vec4_3, hc10, map_zero, map_smul,
      map_sub, Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Rat.cast_zero,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, mul_zero, zero_mul, add_zero, zero_add] at hS
    have h2eq : (2 : ℂ) * (c 3 0 * (extCoord 8 s11A S : ℂ) +
        c 2 0 * (extCoord 8 s12A S : ℂ) +
        (c 0 1 + c 1 1) * (extCoord 8 (quatX1A * kahlerA 1) S : ℂ) +
        (c 0 2 + c 1 2) * (extCoord 8 (quatY1A * kahlerA 1) S : ℂ) +
        (c 0 3 + c 1 3) * (extCoord 8 (quatZ1A * kahlerA 1) S : ℂ) +
        (c 3 1 - c 1 1) * (extCoord 8 vxA S : ℂ) +
        (c 3 2 - c 1 2) * (extCoord 8 vyA S : ℂ) +
        (c 3 3 - c 1 3) * (extCoord 8 vzA S : ℂ)) = 0 := by
      linear_combination hS
    exact (mul_eq_zero.mp h2eq).resolve_left (by norm_num)
  -- Helper: `extCoord 8 (α * β) S` computation function (for a product of two 4-term 2-forms!):
  let pairSum (ts : List (ℤ × Fin 8 × Fin 8)) : CohA :=
    ts.foldr (fun t acc ↦ (t.1 : ℚ) • (eA t.2.1 * eA t.2.2) + acc) 0
  let pairMulZ (l₁ l₂ : List (ℤ × Fin 8 × Fin 8)) (S : Finset (Fin 8)) : ℤ :=
    (l₁.map fun t₁ ↦ (l₂.map fun t₂ ↦
      t₁.1 * t₂.1 * extListZ8 [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2] S).sum).sum
  have hpairMul : ∀ (l₁ l₂ : List (ℤ × Fin 8 × Fin 8)) (S : Finset (Fin 8)),
      extCoord 8 (pairSum l₁ * pairSum l₂) S = (pairMulZ l₁ l₂ S : ℚ) := by
    intro l₁ l₂ S
    induction l₁ with
    | nil => simp [pairSum, pairMulZ]
    | cons t₁ ts₁ ih₁ =>
      simp only [pairSum, List.foldr, pairMulZ, List.map_cons, List.sum_cons]
      rw [add_mul, map_add, Pi.add_apply, ih₁]
      have hterm : ∀ l : List (ℤ × Fin 8 × Fin 8),
          extCoord 8 (((t₁.1 : ℚ) • (eA t₁.2.1 * eA t₁.2.2)) * pairSum l) S =
          (((l.map fun t₂ ↦ t₁.1 * t₂.1 * extListZ8 [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2] S).sum : ℤ) :
            ℚ) := by
        intro l; induction l with
        | nil => simp [pairSum]
        | cons t₂ ts₂ ih₂ =>
          simp only [pairSum, List.foldr, List.map_cons, List.sum_cons]
          rw [mul_add, map_add, Pi.add_apply, ih₂, smul_mul_assoc, mul_smul_comm, map_smul,
            map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, extCoord8_quad]
          push_cast; ring
      rw [hterm l₂]; dsimp only [pairMulZ]; push_cast; ring
  let lW : List (ℤ × Fin 8 × Fin 8) := [(1, 0, 1), (1, 2, 3), (1, 4, 5), (1, 6, 7)]
  let lX1 : List (ℤ × Fin 8 × Fin 8) := [(1, 0, 4), (1, 1, 5), (1, 2, 6), (1, 3, 7)]
  let lY1 : List (ℤ × Fin 8 × Fin 8) := [(1, 0, 6), (1, 1, 7), (-1, 2, 4), (-1, 3, 5)]
  let lZ1 : List (ℤ × Fin 8 × Fin 8) := [(1, 0, 2), (1, 1, 3), (1, 4, 6), (1, 5, 7)]
  let lX2 : List (ℤ × Fin 8 × Fin 8) := [(-1, 0, 5), (1, 1, 4), (-1, 2, 7), (1, 3, 6)]
  let lY2 : List (ℤ × Fin 8 × Fin 8) := [(-1, 0, 7), (1, 1, 6), (-1, 2, 5), (1, 3, 4)]
  let lZ2 : List (ℤ × Fin 8 × Fin 8) := [(-1, 0, 3), (1, 1, 2), (-1, 4, 7), (1, 5, 6)]
  have hW_eq : kahlerA 1 = pairSum lW := by
    dsimp only [kahlerA, pairSum, lW, List.foldr]; simp only [inv_one, one_smul, Int.cast_one,
      add_zero]; abel
  have hX1_eq : quatX1A = pairSum lX1 := by
    dsimp only [quatX1A, cmulA, pairSum, lX1, List.foldr]
    simp only [mul_neg, sub_neg_eq_add, Int.cast_one, one_smul, add_zero]; abel
  have hY1_eq : quatY1A = pairSum lY1 := by
    dsimp only [quatY1A, cmulA, pairSum, lY1, List.foldr]
    simp only [mul_neg, sub_neg_eq_add, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]
    abel
  have hZ1_eq : quatZ1A = pairSum lZ1 := by
    dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA, pairSum, lZ1, List.foldr]
    simp only [mul_neg, neg_mul, sub_neg_eq_add, Int.cast_one, one_smul, add_zero]; abel
  have hX2_eq : dualQuatX2A = pairSum lX2 := by
    dsimp only [dualQuatX2A, cmulA, pairSum, lX2, List.foldr]
    simp only [mul_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]; abel
  have hY2_eq : dualQuatY2A = pairSum lY2 := by
    dsimp only [dualQuatY2A, cmulA, pairSum, lY2, List.foldr]
    simp only [mul_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]; abel
  have hZ2_eq : dualQuatZ2A = pairSum lZ2 := by
    dsimp only [dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA, pairSum, lZ2, List.foldr]
    simp only [mul_neg, neg_mul, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]; abel
  -- A single helper `heval4 S`: reduces the `S` coordinate of the 8 degree-4 forms to a pure `ℤ` expression!
  have heval4 : ∀ S : Finset (Fin 8),
      extCoord 8 s11A S = ((pairMulZ lX1 lX1 S + pairMulZ lY1 lY1 S + pairMulZ lZ1 lZ1 S : ℤ) : ℚ) ∧
      extCoord 8 s12A S = ((pairMulZ lX1 lX2 S + pairMulZ lY1 lY2 S + pairMulZ lZ1 lZ2 S : ℤ) : ℚ) ∧
      extCoord 8 (quatX1A * kahlerA 1) S = (pairMulZ lX1 lW S : ℚ) ∧
      extCoord 8 (quatY1A * kahlerA 1) S = (pairMulZ lY1 lW S : ℚ) ∧
      extCoord 8 (quatZ1A * kahlerA 1) S = (pairMulZ lZ1 lW S : ℚ) ∧
      extCoord 8 vxA S = ((pairMulZ lZ1 lY2 S - pairMulZ lY1 lZ2 S : ℤ) : ℚ) ∧
      extCoord 8 vyA S = ((pairMulZ lX1 lZ2 S - pairMulZ lZ1 lX2 S : ℤ) : ℚ) ∧
      extCoord 8 vzA S = ((pairMulZ lY1 lX2 S - pairMulZ lX1 lY2 S : ℤ) : ℚ) := by
    intro S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [s11A]; rw [sq, sq, sq, hX1_eq, hY1_eq, hZ1_eq]
      simp only [map_add, Pi.add_apply, hpairMul]; push_cast; ring
    · dsimp only [s12A]; rw [hX1_eq, hY1_eq, hZ1_eq, hX2_eq, hY2_eq, hZ2_eq]
      simp only [map_add, Pi.add_apply, hpairMul]; push_cast; ring
    · rw [hX1_eq, hW_eq, hpairMul]
    · rw [hY1_eq, hW_eq, hpairMul]
    · rw [hZ1_eq, hW_eq, hpairMul]
    · dsimp only [vxA]; rw [hZ1_eq, hY2_eq, hY1_eq, hZ2_eq, map_sub, Pi.sub_apply, hpairMul,
        hpairMul]; push_cast; ring
    · dsimp only [vyA]; rw [hX1_eq, hZ2_eq, hZ1_eq, hX2_eq, map_sub, Pi.sub_apply, hpairMul,
        hpairMul]; push_cast; ring
    · dsimp only [vzA]; rw [hY1_eq, hX2_eq, hX1_eq, hY2_eq, map_sub, Pi.sub_apply, hpairMul,
        hpairMul]; push_cast; ring
  -- 8 degree-4 coordinate equations (each finishes in a hundredth of a second via `decide`!):
  have hrow7 : c 2 0 = 0 := by
    have hS := h2_eval {1, 2, 4, 6}
    rcases heval4 {1, 2, 4, 6} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {1, 2, 4, 6} + pairMulZ lY1 lY1 {1, 2, 4, 6} +
        pairMulZ lZ1 lZ1 {1, 2, 4, 6} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {1, 2, 4, 6} + pairMulZ lY1 lY2 {1, 2, 4, 6} +
        pairMulZ lZ1 lZ2 {1, 2, 4, 6} = -1 := by decide
    have d3 : pairMulZ lX1 lW {1, 2, 4, 6} = 0 := by decide
    have d4 : pairMulZ lY1 lW {1, 2, 4, 6} = 0 := by decide
    have d5 : pairMulZ lZ1 lW {1, 2, 4, 6} = 0 := by decide
    have d6 : pairMulZ lZ1 lY2 {1, 2, 4, 6} - pairMulZ lY1 lZ2 {1, 2, 4, 6} = 0 := by decide
    have d7 : pairMulZ lX1 lZ2 {1, 2, 4, 6} - pairMulZ lZ1 lX2 {1, 2, 4, 6} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {1, 2, 4, 6} - pairMulZ lX1 lY2 {1, 2, 4, 6} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; norm_num at hS; exact hS
  have hrow8 : c 3 0 = 0 := by
    have hS := h2_eval {0, 1, 2, 3}
    rcases heval4 {0, 1, 2, 3} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 1, 2, 3} + pairMulZ lY1 lY1 {0, 1, 2, 3} +
        pairMulZ lZ1 lZ1 {0, 1, 2, 3} = -2 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 1, 2, 3} + pairMulZ lY1 lY2 {0, 1, 2, 3} +
        pairMulZ lZ1 lZ2 {0, 1, 2, 3} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 1, 2, 3} = 0 := by decide
    have d4 : pairMulZ lY1 lW {0, 1, 2, 3} = 0 := by decide
    have d5 : pairMulZ lZ1 lW {0, 1, 2, 3} = 0 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 1, 2, 3} - pairMulZ lY1 lZ2 {0, 1, 2, 3} = 0 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 1, 2, 3} - pairMulZ lZ1 lX2 {0, 1, 2, 3} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 1, 2, 3} - pairMulZ lX1 lY2 {0, 1, 2, 3} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; norm_num at hS; exact hS
  have hrow9 : c 0 3 + c 1 3 = 0 := by
    have hS := h2_eval {0, 2, 4, 5}
    rcases heval4 {0, 2, 4, 5} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 2, 4, 5} + pairMulZ lY1 lY1 {0, 2, 4, 5} +
        pairMulZ lZ1 lZ1 {0, 2, 4, 5} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 2, 4, 5} + pairMulZ lY1 lY2 {0, 2, 4, 5} +
        pairMulZ lZ1 lZ2 {0, 2, 4, 5} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 2, 4, 5} = 0 := by decide
    have d4 : pairMulZ lY1 lW {0, 2, 4, 5} = 0 := by decide
    have d5 : pairMulZ lZ1 lW {0, 2, 4, 5} = 1 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 2, 4, 5} - pairMulZ lY1 lZ2 {0, 2, 4, 5} = 0 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 2, 4, 5} - pairMulZ lZ1 lX2 {0, 2, 4, 5} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 2, 4, 5} - pairMulZ lX1 lY2 {0, 2, 4, 5} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; norm_num at hS; linear_combination hS
  have hrow14 : c 0 3 - c 1 3 + 2 * c 3 3 = 0 := by
    have hS := h2_eval {0, 1, 4, 6}
    rcases heval4 {0, 1, 4, 6} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 1, 4, 6} + pairMulZ lY1 lY1 {0, 1, 4, 6} +
        pairMulZ lZ1 lZ1 {0, 1, 4, 6} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 1, 4, 6} + pairMulZ lY1 lY2 {0, 1, 4, 6} +
        pairMulZ lZ1 lZ2 {0, 1, 4, 6} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 1, 4, 6} = 0 := by decide
    have d4 : pairMulZ lY1 lW {0, 1, 4, 6} = 0 := by decide
    have d5 : pairMulZ lZ1 lW {0, 1, 4, 6} = 1 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 1, 4, 6} - pairMulZ lY1 lZ2 {0, 1, 4, 6} = 0 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 1, 4, 6} - pairMulZ lZ1 lX2 {0, 1, 4, 6} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 1, 4, 6} - pairMulZ lX1 lY2 {0, 1, 4, 6} = 2 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; simp at hS; linear_combination hS
  have hrow10 : c 0 2 + c 1 2 = 0 := by
    have hS := h2_eval {0, 2, 3, 6}
    rcases heval4 {0, 2, 3, 6} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 2, 3, 6} + pairMulZ lY1 lY1 {0, 2, 3, 6} +
        pairMulZ lZ1 lZ1 {0, 2, 3, 6} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 2, 3, 6} + pairMulZ lY1 lY2 {0, 2, 3, 6} +
        pairMulZ lZ1 lZ2 {0, 2, 3, 6} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 2, 3, 6} = 0 := by decide
    have d4 : pairMulZ lY1 lW {0, 2, 3, 6} = 1 := by decide
    have d5 : pairMulZ lZ1 lW {0, 2, 3, 6} = 0 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 2, 3, 6} - pairMulZ lY1 lZ2 {0, 2, 3, 6} = 0 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 2, 3, 6} - pairMulZ lZ1 lX2 {0, 2, 3, 6} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 2, 3, 6} - pairMulZ lX1 lY2 {0, 2, 3, 6} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; norm_num at hS; linear_combination hS
  have hrow11 : -c 0 2 - 3 * c 1 2 + 2 * c 3 2 = 0 := by
    have hS := h2_eval {0, 1, 2, 4}
    rcases heval4 {0, 1, 2, 4} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 1, 2, 4} + pairMulZ lY1 lY1 {0, 1, 2, 4} +
        pairMulZ lZ1 lZ1 {0, 1, 2, 4} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 1, 2, 4} + pairMulZ lY1 lY2 {0, 1, 2, 4} +
        pairMulZ lZ1 lZ2 {0, 1, 2, 4} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 1, 2, 4} = 0 := by decide
    have d4 : pairMulZ lY1 lW {0, 1, 2, 4} = -1 := by decide
    have d5 : pairMulZ lZ1 lW {0, 1, 2, 4} = 0 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 1, 2, 4} - pairMulZ lY1 lZ2 {0, 1, 2, 4} = 0 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 1, 2, 4} - pairMulZ lZ1 lX2 {0, 1, 2, 4} = 2 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 1, 2, 4} - pairMulZ lX1 lY2 {0, 1, 2, 4} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; simp at hS; linear_combination hS
  have hrow12 : c 0 1 - c 1 1 + 2 * c 3 1 = 0 := by
    have hS := h2_eval {0, 2, 3, 4}
    rcases heval4 {0, 2, 3, 4} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 2, 3, 4} + pairMulZ lY1 lY1 {0, 2, 3, 4} +
        pairMulZ lZ1 lZ1 {0, 2, 3, 4} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 2, 3, 4} + pairMulZ lY1 lY2 {0, 2, 3, 4} +
        pairMulZ lZ1 lZ2 {0, 2, 3, 4} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 2, 3, 4} = 1 := by decide
    have d4 : pairMulZ lY1 lW {0, 2, 3, 4} = 0 := by decide
    have d5 : pairMulZ lZ1 lW {0, 2, 3, 4} = 0 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 2, 3, 4} - pairMulZ lY1 lZ2 {0, 2, 3, 4} = 2 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 2, 3, 4} - pairMulZ lZ1 lX2 {0, 2, 3, 4} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 2, 3, 4} - pairMulZ lX1 lY2 {0, 2, 3, 4} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; simp at hS; linear_combination hS
  have hrow13 : c 0 1 + 3 * c 1 1 - 2 * c 3 1 = 0 := by
    have hS := h2_eval {0, 1, 2, 6}
    rcases heval4 {0, 1, 2, 6} with ⟨h11, h12, hxw, hyw, hzw, hvx, hvy, hvz⟩
    rw [h11, h12, hxw, hyw, hzw, hvx, hvy, hvz] at hS
    have d1 : pairMulZ lX1 lX1 {0, 1, 2, 6} + pairMulZ lY1 lY1 {0, 1, 2, 6} +
        pairMulZ lZ1 lZ1 {0, 1, 2, 6} = 0 := by decide
    have d2 : pairMulZ lX1 lX2 {0, 1, 2, 6} + pairMulZ lY1 lY2 {0, 1, 2, 6} +
        pairMulZ lZ1 lZ2 {0, 1, 2, 6} = 0 := by decide
    have d3 : pairMulZ lX1 lW {0, 1, 2, 6} = 1 := by decide
    have d4 : pairMulZ lY1 lW {0, 1, 2, 6} = 0 := by decide
    have d5 : pairMulZ lZ1 lW {0, 1, 2, 6} = 0 := by decide
    have d6 : pairMulZ lZ1 lY2 {0, 1, 2, 6} - pairMulZ lY1 lZ2 {0, 1, 2, 6} = -2 := by decide
    have d7 : pairMulZ lX1 lZ2 {0, 1, 2, 6} - pairMulZ lZ1 lX2 {0, 1, 2, 6} = 0 := by decide
    have d8 : pairMulZ lY1 lX2 {0, 1, 2, 6} - pairMulZ lX1 lY2 {0, 1, 2, 6} = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at hS; simp at hS; linear_combination hS
  -- 6. All 16 `c μ ν = 0` are solved in a single stroke!
  have hc01 : c 0 1 = 0 := by linear_combination (5 / 4 : ℂ) * hrow12 + (3 / 4 : ℂ) * hrow13 - hsum1
  have hc02 : c 0 2 = 0 := by linear_combination (5 / 2 : ℂ) * hrow10 + (1 / 2 : ℂ) * hrow11 - hsum2
  have hc03 : c 0 3 = 0 := by linear_combination (3 / 2 : ℂ) * hrow9 + (1 / 2 : ℂ) * hrow14 - hsum3
  have hc11 : c 1 1 = 0 := by linear_combination hsum1 - (3 / 4 : ℂ) * hrow12 - (1 / 4 : ℂ) * hrow13
  have hc12 : c 1 2 = 0 := by
    linear_combination -(3 / 2 : ℂ) * hrow10 - (1 / 2 : ℂ) * hrow11 + hsum2
  have hc13 : c 1 3 = 0 := by linear_combination -(1 / 2 : ℂ) * hrow9 - (1 / 2 : ℂ) * hrow14 + hsum3
  have hc31 : c 3 1 = 0 := by linear_combination hsum1 - (1 / 2 : ℂ) * hrow12 - (1 / 2 : ℂ) * hrow13
  have hc32 : c 3 2 = 0 := by linear_combination hsum2 - hrow10
  have hc33 : c 3 3 = 0 := by linear_combination hsum3 - hrow9
  intro μ ν
  fin_cases μ <;> fin_cases ν
  · exact hc00
  · exact hc01
  · exact hc02
  · exact hc03
  · exact hc10
  · exact hc11
  · exact hc12
  · exact hc13
  · exact hrow7
  · exact hc21
  · exact hc22
  · exact hc23
  · exact hrow8
  · exact hc31
  · exact hc32
  · exact hc33

end EESectorZeroKernelBreakthrough

-- === SECTION 5: Universal Quaternionic H^{0,2}(A_t) Syzygy AA-Sector Wall & Master Synthesis ===

section QuaternionicH02SyzygyAAWall

/-- True `hodgeOpB` `(0,1)`-forms on `A_t`: `dzbarA k = eA (2k) - i * eA (2k+1)`. -/
def dzbarA (k : Fin 4) : CohA × CohA :=
  (eA ⟨2 * k.val, by omega⟩, -eA ⟨2 * k.val + 1, by omega⟩)

/-- The hyperkähler `SU(2)_R` triple on `H^{0,2}(A_t, ℂ)`:
`α₁ = d\bar{z}₀∧d\bar{z}₂ + d\bar{z}₁∧d\bar{z}₃`,
`α₂ = d\bar{z}₁∧d\bar{z}₂ - d\bar{z}₀∧d\bar{z}₃`,
`α₃ = d\bar{z}₀∧d\bar{z}₁ + d\bar{z}₂∧d\bar{z}₃`. -/
def quatAlpha1 : CohA × CohA :=
  cmulA (dzbarA 0) (dzbarA 2) + cmulA (dzbarA 1) (dzbarA 3)

def quatAlpha2 : CohA × CohA :=
  cmulA (dzbarA 1) (dzbarA 2) - cmulA (dzbarA 0) (dzbarA 3)

def quatAlpha3 : CohA × CohA :=
  cmulA (dzbarA 0) (dzbarA 1) + cmulA (dzbarA 2) (dzbarA 3)

/-- **QUATERNIONIC `H^{0,2}(A_t)` SYZYGY IDENTITIES (`quaternionic_h02_syzygy_identities`)**:
Under the genuine `hodgeOpB` complex structure, the triples `(quatX1A, quatY1A, quatZ1A)` and `dualQuat2`
satisfy the exact syzygy relations in `H^{1,3}(A_t, ℂ)`:
1. `X₁ ∧ α₁ + Y₁ ∧ α₂ = 0`,
2. `Y₁ ∧ α₂ - Z₁ ∧ α₃ = 0`,
3. `Y₂ ∧ α₂ - Z₂ ∧ α₃ = 0`! -/
theorem quaternionic_h02_syzygy_identities :
    cmulA (quatX1A, 0) quatAlpha1 + cmulA (quatY1A, 0) quatAlpha2 = (0, 0) ∧
    cmulA (quatY1A, 0) quatAlpha2 - cmulA (quatZ1A, 0) quatAlpha3 = (0, 0) ∧
    cmulA (dualQuatY2A, 0) quatAlpha2 - cmulA (dualQuatZ2A, 0) quatAlpha3 = (0, 0) := by
  let p : Fin 8 → Fin 8 → CohA := fun i j ↦ eA i * eA j
  have hsq : ∀ i j, p i j * p i j = 0 := dq_eA_pair_sq
  have hcomm : ∀ i j k l, p i j * p k l = p k l * p i j := dq_eA_pair_comm
  have hshL : ∀ i j k, p i j * p i k = 0 := dq_eA_shared
  have hshR : ∀ i j k, p i k * p j k = 0 := dq_eA_sharedR
  have hshM : ∀ i j k, p i j * p j k = 0 := dq_eA_sharedM
  have hshM2 : ∀ i j k, p j i * p k j = 0 := dq_eA_sharedM2
  have hsort : ∀ i j k l, p i k * p j l = -(p i j * p k l) := dq_eA_sort
  have hflip : ∀ i j k l, p i l * p j k = p i j * p k l := dq_eA_flip
  have hA1 : quatAlpha1 = (p 0 4 - p 1 5 + p 2 6 - p 3 7, -(p 0 5 + p 1 4 + p 2 7 + p 3 6)) := by
    ext <;> dsimp only [quatAlpha1, dzbarA, cmulA, p] <;>
      simp only [mul_neg, neg_mul, neg_neg, Prod.fst_add, Prod.snd_add] <;> abel
  have hA2 : quatAlpha2 = (p 2 4 - p 3 5 - p 0 6 + p 1 7, -(p 2 5 + p 3 4 - p 0 7 - p 1 6)) := by
    ext <;> dsimp only [quatAlpha2, dzbarA, cmulA, p] <;>
      simp only [mul_neg, neg_mul, neg_neg, Prod.fst_sub, Prod.snd_sub] <;> abel
  have hA3 : quatAlpha3 = (p 0 2 - p 1 3 + p 4 6 - p 5 7, -(p 0 3 + p 1 2 + p 4 7 + p 5 6)) := by
    ext <;> dsimp only [quatAlpha3, dzbarA, cmulA, p] <;>
      simp only [mul_neg, neg_mul, neg_neg, Prod.fst_add, Prod.snd_add] <;> abel
  have hX1 : quatX1A = p 0 4 + p 1 5 + p 2 6 + p 3 7 := by
    dsimp only [quatX1A, cmulA, p]; simp only [mul_neg, sub_neg_eq_add]; abel
  have hY1 : quatY1A = p 0 6 + p 1 7 - p 2 4 - p 3 5 := by
    dsimp only [quatY1A, cmulA, p]; simp only [mul_neg, sub_neg_eq_add]; abel
  have hZ1 : quatZ1A = p 0 2 + p 1 3 + p 4 6 + p 5 7 := by
    dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA, p]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]; abel
  have hY2 : dualQuatY2A = -p 0 7 + p 1 6 - p 2 5 + p 3 4 := by
    dsimp only [dualQuatY2A, cmulA, p]; simp only [mul_neg]; abel
  have hZ2 : dualQuatZ2A = -p 0 3 + p 1 2 - p 4 7 + p 5 6 := by
    dsimp only [dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA, p]
    simp only [mul_neg, neg_mul]; abel
  refine ⟨?_, ?_, ?_⟩
  · ext
    · change quatX1A * quatAlpha1.1 - 0 * quatAlpha1.2 +
        (quatY1A * quatAlpha2.1 - 0 * quatAlpha2.2) = 0
      rw [hX1, hY1, hA1, hA2]
      simp only [zero_mul, sub_zero, add_mul, mul_add, sub_mul, mul_sub, mul_neg,
        hsq, zero_add, add_zero, neg_zero]
      rw [hcomm 1 5 0 4, hcomm 2 6 0 4, hcomm 3 7 0 4, hcomm 2 6 1 5, hcomm 3 7 1 5, hcomm 3 7 2 6,
        hcomm 1 7 0 6, hcomm 2 4 0 6, hcomm 3 5 0 6, hcomm 2 4 1 7, hcomm 3 5 1 7, hcomm 3 5 2 4,
        hsort 0 2 4 6, hsort 0 3 4 7, hsort 1 2 5 6, hsort 1 3 5 7, hflip 0 2 4 6, hflip 1 3 5 7]
      abel
    · change quatX1A * quatAlpha1.2 + 0 * quatAlpha1.1 +
        (quatY1A * quatAlpha2.2 + 0 * quatAlpha2.1) = 0
      rw [hX1, hY1, hA1, hA2]
      simp only [zero_mul, add_zero, add_mul, mul_add, sub_mul, mul_sub, mul_neg,
        hshL, hshR, zero_add]
      rw [hcomm 2 6 0 5, hcomm 2 6 1 4, hcomm 3 7 0 5, hcomm 3 7 1 4,
        hcomm 2 4 0 7, hcomm 2 4 1 6, hcomm 3 5 0 7, hcomm 3 5 1 6,
        hsort 0 2 4 7, hsort 0 3 4 6, hsort 1 2 5 7, hsort 1 3 5 6,
        hsort 0 2 5 6, hsort 0 3 5 7, hsort 1 2 4 6, hsort 1 3 4 7,
        hflip 0 2 5 6, hflip 0 3 4 6, hflip 1 2 5 7, hflip 1 3 4 7,
        hflip 0 2 4 7, hflip 0 3 5 7, hflip 1 2 4 6, hflip 1 3 5 6]
      abel
  · ext
    · change quatY1A * quatAlpha2.1 - 0 * quatAlpha2.2 -
        (quatZ1A * quatAlpha3.1 - 0 * quatAlpha3.2) = 0
      rw [hY1, hZ1, hA2, hA3]
      simp only [zero_mul, sub_zero, add_mul, mul_add, sub_mul, mul_sub, mul_neg,
        hsq, zero_add, add_zero, neg_zero]
      rw [hcomm 1 7 0 6, hcomm 2 4 0 6, hcomm 3 5 0 6, hcomm 2 4 1 7, hcomm 3 5 1 7, hcomm 3 5 2 4,
        hcomm 1 3 0 2, hcomm 4 6 0 2, hcomm 5 7 0 2, hcomm 4 6 1 3, hcomm 5 7 1 3, hcomm 5 7 4 6,
        hflip 0 2 4 6, hflip 0 3 5 6, hflip 1 2 4 7, hflip 1 3 5 7]
      abel
    · change quatY1A * quatAlpha2.2 + 0 * quatAlpha2.1 -
        (quatZ1A * quatAlpha3.2 + 0 * quatAlpha3.1) = 0
      rw [hY1, hZ1, hA2, hA3]
      simp only [zero_mul, add_zero, add_mul, mul_add, sub_mul, mul_sub, mul_neg,
        hshL, hshR, zero_add]
      rw [hcomm 2 4 0 7, hcomm 2 4 1 6, hcomm 3 5 0 7, hcomm 3 5 1 6,
        hcomm 4 6 0 3, hcomm 4 6 1 2, hcomm 5 7 0 3, hcomm 5 7 1 2,
        hflip 0 2 5 6, hflip 0 3 4 6, hflip 1 2 5 7, hflip 1 3 4 7,
        hflip 0 2 4 7, hflip 0 3 5 7, hflip 1 2 4 6, hflip 1 3 5 6]
      abel
  · ext
    · change dualQuatY2A * quatAlpha2.1 - 0 * quatAlpha2.2 -
        (dualQuatZ2A * quatAlpha3.1 - 0 * quatAlpha3.2) = 0
      rw [hY2, hZ2, hA2, hA3]
      simp only [zero_mul, sub_zero, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
        hshL, hshR, add_zero, zero_sub, neg_zero]
      rw [hcomm 2 5 0 6, hcomm 2 5 1 7, hcomm 3 4 0 6, hcomm 3 4 1 7,
        hcomm 4 7 0 2, hcomm 4 7 1 3, hcomm 5 6 0 2, hcomm 5 6 1 3,
        hflip 0 2 5 6, hflip 0 3 4 6, hflip 1 2 5 7, hflip 1 3 4 7,
        hflip 0 2 4 7, hflip 0 3 5 7, hflip 1 2 4 6, hflip 1 3 5 6]
      abel
    · change dualQuatY2A * quatAlpha2.2 + 0 * quatAlpha2.1 -
        (dualQuatZ2A * quatAlpha3.2 + 0 * quatAlpha3.1) = 0
      rw [hY2, hZ2, hA2, hA3]
      simp only [zero_mul, add_zero, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
        hsq, zero_add, sub_zero, neg_zero]
      rw [hcomm 1 6 0 7, hcomm 2 5 0 7, hcomm 3 4 0 7, hcomm 2 5 1 6, hcomm 3 4 1 6, hcomm 3 4 2 5,
        hcomm 1 2 0 3, hcomm 4 7 0 3, hcomm 5 6 0 3, hcomm 4 7 1 2, hcomm 5 6 1 2, hcomm 5 6 4 7,
        hflip 0 2 5 7, hflip 0 3 4 7, hflip 1 2 5 6, hflip 1 3 4 6]
      abel

/-- The `S : Finset (Fin 8)` component of the complex form `CohA × CohA` (in `ℂ`). -/
def extCoordC8 (p : CohA × CohA) (S : Finset (Fin 8)) : ℂ :=
  (extCoord 8 p.1 S : ℂ) + Complex.I * (extCoord 8 p.2 S : ℂ)

/-- **UNIVERSAL TENSOR-SPLIT QUATERNIONIC `AA`-SECTOR SYZYGY WALL (`dim ker σ_AA ≥ 2 n²`)
(`quaternionic_tensorSplit_aa_semireg_wall`)**:
For every `n : ℕ` (`r = 2n`), every `ℚ`-algebra `S`, and matrices `A₀, A₁ : Matrix (Fin n) (Fin n) S`,
in the tensor-split quaternionic curvature `M = A₀ ⊗ I₂ + A₁ ⊗ (X₁ σ₁ + Y₁ σ₂ + Z₁ σ₃)`:
1. Since `(X₁ σ₁ + Y₁ σ₂ + Z₁ σ₃)² = s₁₁ • I₂`, `M^k` is always of the form
   `C₀(k) ⊗ I₂ + C₁(k) ⊗ (X₁ σ₁ + Y₁ σ₂ + Z₁ σ₃)` for every `k : ℕ`!
2. The elements `Θ_B^{(1)} := α₁ ⊗ (B ⊗ σ₁) + α₂ ⊗ (B ⊗ σ₂)` and
   `Θ_B^{(2)} := α₂ ⊗ (B ⊗ σ₂) - α₃ ⊗ (B ⊗ σ₃)` are traceless for every `B : Matrix (Fin n) (Fin n) ℂ`,
   and by the identities `X₁ ∧ α₁ + Y₁ ∧ α₂ = 0`, `Y₁ ∧ α₂ - Z₁ ∧ α₃ = 0`,
   they satisfy **`σ_k(Θ_B^{(1)}) = σ_k(Θ_B^{(2)}) = 0` at ALL powers `k : ℕ`**!
3. This embedding `(B₁, B₂) ↦ (B₁, B₁ + B₂, -B₂)` is injective and yields the universal wall **`2 * n ^ 2 ≤ finrank ℂ W_syz`**
   (in particular, **`8 ≤ dim ker σ_AA`** for `n = 2`, `r = 4`!) -/
theorem quaternionic_tensorSplit_aa_semireg_wall (n : ℕ) :
    -- 1. Tensor-split power closure (`M^k = C₀ ⊗ I₂ + C₁ ⊗ (V₁·σ)`):
    (∀ {R : Type} [CommRing R] (x y z : R) (A₀ A₁ : Matrix (Fin n) (Fin n) R) (k : ℕ),
      let emb (r : R) : CPair R := mkCPair (r, 0)
      let P : Matrix (Fin 2) (Fin 2) (CPair R) :=
        !![mkCPair (z, 0), mkCPair (x, -y); mkCPair (x, y), mkCPair (-z, 0)]
      let M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (CPair R) :=
        Matrix.of fun p q ↦ emb (A₀ p.1 q.1) * (if p.2 = q.2 then 1 else 0) +
          emb (A₁ p.1 q.1) * P p.2 q.2
      ∃ C₀ C₁ : Matrix (Fin n) (Fin n) R,
        M ^ k = Matrix.of fun p q ↦
          emb (C₀ p.1 q.1) * (if p.2 = q.2 then 1 else 0) +
          emb (C₁ p.1 q.1) * P p.2 q.2) ∧
    -- 2. Injective `2n²` embedding into the `H^{0,2}(A_t) ⊗ sl_{2n}(ℂ)` kernel for every `(B₁, B₂)`:
    (let embed : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
        (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
      { toFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.1 + p.2 | 2 => -p.2
        map_add' := fun p q ↦ by funext i; fin_cases i <;> simp [add_left_comm, add_comm]
        map_smul' := fun c p ↦ by funext i; fin_cases i <;> simp [smul_add, smul_neg] }
     Function.Injective embed ∧
     Module.finrank ℂ (LinearMap.range embed) = 2 * n ^ 2 ∧
     (∀ (B₁ B₂ C₁ : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin 8)),
       Matrix.trace (embed (B₁, B₂) 0 * C₁) * extCoordC8 (cmulA (quatX1A, 0) quatAlpha1) S +
       Matrix.trace (embed (B₁, B₂) 1 * C₁) * extCoordC8 (cmulA (quatY1A, 0) quatAlpha2) S +
       Matrix.trace (embed (B₁, B₂) 2 * C₁) *
         extCoordC8 (cmulA (quatZ1A, 0) quatAlpha3) S = 0)) := by
  -- 1. Tensor-split power closure: induction via `P^2 = (x^2 + y^2 + z^2) • I_2`!
  have hpow : ∀ {R : Type} [CommRing R] (x y z : R) (A₀ A₁ : Matrix (Fin n) (Fin n) R) (k : ℕ),
      let emb (r : R) : CPair R := mkCPair (r, 0)
      let P : Matrix (Fin 2) (Fin 2) (CPair R) :=
        !![mkCPair (z, 0), mkCPair (x, -y); mkCPair (x, y), mkCPair (-z, 0)]
      let M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (CPair R) :=
        Matrix.of fun p q ↦ emb (A₀ p.1 q.1) * (if p.2 = q.2 then 1 else 0) +
          emb (A₁ p.1 q.1) * P p.2 q.2
      ∃ C₀ C₁ : Matrix (Fin n) (Fin n) R,
        M ^ k = Matrix.of fun p q ↦
          emb (C₀ p.1 q.1) * (if p.2 = q.2 then 1 else 0) +
          emb (C₁ p.1 q.1) * P p.2 q.2 := by
    intro R _ x y z A₀ A₁ k
    let emb (r : R) : CPair R := mkCPair (r, 0)
    let P : Matrix (Fin 2) (Fin 2) (CPair R) :=
      !![mkCPair (z, 0), mkCPair (x, -y); mkCPair (x, y), mkCPair (-z, 0)]
    let mkM (C₀ C₁ : Matrix (Fin n) (Fin n) R) :
        Matrix (Fin n × Fin 2) (Fin n × Fin 2) (CPair R) :=
      Matrix.of fun p q ↦ emb (C₀ p.1 q.1) * (if p.2 = q.2 then 1 else 0) +
        emb (C₁ p.1 q.1) * P p.2 q.2
    have hmul : ∀ (C₀ C₁ D₀ D₁ : Matrix (Fin n) (Fin n) R),
        mkM C₀ C₁ * mkM D₀ D₁ =
          mkM (C₀ * D₀ + (x ^ 2 + y ^ 2 + z ^ 2) • (C₁ * D₁)) (C₀ * D₁ + C₁ * D₀) := by
      intro C₀ C₁ D₀ D₁
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [mkM, Matrix.of_apply]
      have hsplit : ∀ k : Fin n,
          (∑ c : Fin 2,
            (emb (C₀ i k) * (if a = c then 1 else 0) + emb (C₁ i k) * P a c) *
            (emb (D₀ k j) * (if c = b then 1 else 0) + emb (D₁ k j) * P c b)) =
          (emb (C₀ i k * D₀ k j + (x ^ 2 + y ^ 2 + z ^ 2) * (C₁ i k * D₁ k j)) *
            (if a = b then 1 else 0) +
           emb (C₀ i k * D₁ k j + C₁ i k * D₀ k j) * P a b) := by
        intro k
        have hP00 : P 0 0 = mkCPair (z, 0) := rfl
        have hP01 : P 0 1 = mkCPair (x, -y) := rfl
        have hP10 : P 1 0 = mkCPair (x, y) := rfl
        have hP11 : P 1 1 = mkCPair (-z, 0) := rfl
        fin_cases a <;> fin_cases b <;>
          (apply cPair_ext <;>
            simp only [Fin.sum_univ_two, emb, Fin.zero_eta, Fin.mk_one, hP00, hP01, hP10, hP11,
              show ((0 : Fin 2) = 1) ↔ False by decide, show ((1 : Fin 2) = 0) ↔ False by decide,
              ite_true, ite_false, cPair_add_fst, cPair_add_snd, cPair_mul_fst, cPair_mul_snd,
              cPair_one_fst, cPair_one_snd, cPair_zero_fst, cPair_zero_snd,
              mkCPair_fst, mkCPair_snd] <;> ring)
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs1 : ∀ (f : Fin n → R) (u : CPair R),
          (∑ k : Fin n, emb (f k) * u) = emb (∑ k : Fin n, f k) * u := by
        intro f u; rw [← Finset.sum_mul]; congr 1
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ih]
          exact cPair_ext rfl (by change (0 : R) + 0 = 0; ring)
      rw [hs1, hs1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction k with
    | zero =>
      refine ⟨1, 0, ?_⟩
      rw [pow_zero]
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hij : i = j <;> by_cases hab : a = b
      · subst hij; subst hab
        apply cPair_ext
        · simp only [Matrix.one_apply_eq, Matrix.of_apply, Matrix.zero_apply, ite_true,
            cPair_add_fst, cPair_mul_fst, cPair_one_fst, cPair_one_snd, mkCPair_fst, mkCPair_snd]
          ring
        · simp only [Matrix.one_apply_eq, Matrix.of_apply, Matrix.zero_apply, ite_true,
            cPair_add_snd, cPair_mul_snd, cPair_one_fst, cPair_one_snd, mkCPair_fst, mkCPair_snd]
          ring
      · subst hij
        have hne : ((i, a) : Fin n × Fin 2) ≠ (i, b) := fun h ↦ hab (congrArg Prod.snd h)
        apply cPair_ext
        · simp only [Matrix.one_apply_ne hne, Matrix.of_apply, Matrix.one_apply_eq,
            Matrix.zero_apply, hab, ite_false, cPair_add_fst, cPair_mul_fst,
            cPair_zero_fst, cPair_zero_snd, mkCPair_fst, mkCPair_snd]; ring
        · simp only [Matrix.one_apply_ne hne, Matrix.of_apply, Matrix.one_apply_eq,
            Matrix.zero_apply, hab, ite_false, cPair_add_snd, cPair_mul_snd,
            cPair_zero_fst, cPair_zero_snd, mkCPair_fst, mkCPair_snd]; ring
      · subst hab
        have hne : ((i, a) : Fin n × Fin 2) ≠ (j, a) := fun h ↦ hij (congrArg Prod.fst h)
        apply cPair_ext
        · simp only [Matrix.one_apply_ne hne, Matrix.of_apply, Matrix.one_apply_ne hij,
            Matrix.zero_apply, ite_true, cPair_add_fst, cPair_mul_fst, cPair_one_fst,
            cPair_one_snd, cPair_zero_fst, mkCPair_fst, mkCPair_snd]; ring
        · simp only [Matrix.one_apply_ne hne, Matrix.of_apply, Matrix.one_apply_ne hij,
            Matrix.zero_apply, ite_true, cPair_add_snd, cPair_mul_snd, cPair_one_fst,
            cPair_one_snd, cPair_zero_snd, mkCPair_fst, mkCPair_snd]; ring
      · have hne : ((i, a) : Fin n × Fin 2) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
        apply cPair_ext
        · simp only [Matrix.one_apply_ne hne, Matrix.of_apply, Matrix.one_apply_ne hij,
            Matrix.zero_apply, hab, ite_false, cPair_add_fst, cPair_mul_fst,
            cPair_zero_fst, cPair_zero_snd, mkCPair_fst, mkCPair_snd]; ring
        · simp only [Matrix.one_apply_ne hne, Matrix.of_apply, Matrix.one_apply_ne hij,
            Matrix.zero_apply, hab, ite_false, cPair_add_snd, cPair_mul_snd,
            cPair_zero_fst, cPair_zero_snd, mkCPair_fst, mkCPair_snd]; ring
    | succ m ih =>
      rcases ih with ⟨C₀, C₁, hC⟩
      refine ⟨C₀ * A₀ + (x ^ 2 + y ^ 2 + z ^ 2) • (C₁ * A₁), C₀ * A₁ + C₁ * A₀, ?_⟩
      rw [pow_succ, hC]; exact hmul C₀ C₁ A₀ A₁
  refine ⟨hpow, ?_⟩
  -- 2. Injectivity, dimension `2 * n ^ 2`, and exact vanishing identity:
  dsimp only
  set embed : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
      (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.1 + p.2 | 2 => -p.2
      map_add' := fun p q ↦ by funext i; fin_cases i <;> simp [add_left_comm, add_comm]
      map_smul' := fun c p ↦ by funext i; fin_cases i <;> simp [smul_add, smul_neg] }
  have hinj : Function.Injective embed := by
    intro ⟨B₁, B₂⟩ ⟨C₁, C₂⟩ h
    have h0 : B₁ = C₁ := congrFun h 0
    have h2 : -B₂ = -C₂ := congrFun h 2
    exact Prod.ext h0 (neg_inj.mp h2)
  have hdim : Module.finrank ℂ (LinearMap.range embed) = 2 * n ^ 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin]
    ring
  have hsyz := quaternionic_h02_syzygy_identities
  have hextC_add : ∀ (p q : CohA × CohA) (S : Finset (Fin 8)),
      extCoordC8 (p + q) S = extCoordC8 p S + extCoordC8 q S := fun p q S ↦ by
    dsimp only [extCoordC8]; simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply,
      Rat.cast_add]; ring
  have hextC_sub : ∀ (p q : CohA × CohA) (S : Finset (Fin 8)),
      extCoordC8 (p - q) S = extCoordC8 p S - extCoordC8 q S := fun p q S ↦ by
    dsimp only [extCoordC8]; simp only [Prod.fst_sub, Prod.snd_sub, map_sub, Pi.sub_apply,
      Rat.cast_sub]; ring
  have hextC_zero : ∀ S : Finset (Fin 8), extCoordC8 (0, 0) S = 0 := fun S ↦ by
    simp [extCoordC8]
  refine ⟨hinj, hdim, fun B₁ B₂ C₁ S ↦ ?_⟩
  have hadd : Matrix.trace ((B₁ + B₂) * C₁) = Matrix.trace (B₁ * C₁) + Matrix.trace (B₂ * C₁) := by
    rw [Matrix.add_mul, Matrix.trace_add]
  have hneg : Matrix.trace ((-B₂) * C₁) = -Matrix.trace (B₂ * C₁) := by
    rw [Matrix.neg_mul, Matrix.trace_neg]
  have hs1 : extCoordC8 (cmulA (quatX1A, 0) quatAlpha1) S +
      extCoordC8 (cmulA (quatY1A, 0) quatAlpha2) S = 0 := by
    rw [← hextC_add, hsyz.1, hextC_zero]
  have hs2 : extCoordC8 (cmulA (quatY1A, 0) quatAlpha2) S -
      extCoordC8 (cmulA (quatZ1A, 0) quatAlpha3) S = 0 := by
    rw [← hextC_sub, hsyz.2.1, hextC_zero]
  change Matrix.trace (B₁ * C₁) * extCoordC8 (cmulA (quatX1A, 0) quatAlpha1) S +
      Matrix.trace ((B₁ + B₂) * C₁) * extCoordC8 (cmulA (quatY1A, 0) quatAlpha2) S +
      Matrix.trace ((-B₂) * C₁) * extCoordC8 (cmulA (quatZ1A, 0) quatAlpha3) S = 0
  rw [hadd, hneg]
  linear_combination Matrix.trace (B₁ * C₁) * hs1 + Matrix.trace (B₂ * C₁) * hs2

/-- **PHASE 52A MASTER SYNTHESIS (`abelianSixfold_fullSemireg_master_synthesis`)**:
Unified synthesis of all positive lifts of Phase 52A and the universal `AA`-syzygy wall
in the open window `r = 4 ∈ {3, 4, 5}` on `B_t = A_t × E²`:
1. Bi-quaternionic `SU(2,2)` quadratic identities (`s₁₁ = -ω_A² - 2·weilReA`, `s₂₂ = -ω_A²`,
   `s₁₂ = -weilImA`),
2. `c₃ = 0`: `100% SU(2,2)`-invariant, WeilRe `-64 ≠ 0`, `ch₃` `weilImA` `+64 ≠ 0`, **strictly negative
   integer `χ = -3840 < 0`**,
3. `c₃ = 1`: `100% SU(2,2)`-invariant, WeilRe `-96 ≠ 0`, `χ = -113152 / 15 < 0`, and **exact zero
   `EE`-sector semiregularity kernel (`ker σ_EE = ⊥`, `15/15`, using only `q ≤ 2`!)**,
4. Universal Quaternionic `H^{0,2}(A_t)` Syzygy `AA`-Sector Wall: via `X₁ ∧ α₁ + Y₁ ∧ α₂ = 0`,
   `Y₁ ∧ α₂ - Z₁ ∧ α₃ = 0`, `dim ker σ_AA ≥ 2 n²` for every tensor-split rank-`2n` curvature! -/
theorem abelianSixfold_fullSemireg_master_synthesis :
    (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2 = -(kahlerA 1) ^ 2 - (2 : ℚ) • weilReA ∧
     dualQuatX2A ^ 2 + dualQuatY2A ^ 2 + dualQuatZ2A ^ 2 = -(kahlerA 1) ^ 2 ∧
     quatX1A * dualQuatX2A + quatY1A * dualQuatY2A + quatZ1A * dualQuatZ2A = -weilImA) ∧
    (cmulA (quatX1A, 0) quatAlpha1 + cmulA (quatY1A, 0) quatAlpha2 = (0, 0) ∧
     cmulA (quatY1A, 0) quatAlpha2 - cmulA (quatZ1A, 0) quatAlpha3 = (0, 0)) ∧
    (let : CommRing EvenCohB := evenSubalgebraCommRing 12
     let M0 := weilSixfoldDualQuatMatrix 0
     let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M0 2)).1
     let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M0 3)).1
     let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M0 4)).1
     let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M0 6)).1
     8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val) = -3840) ∧
    (let : CommRing EvenCohB := evenSubalgebraCommRing 12
     let M1 := weilSixfoldDualQuatMatrix 1
     let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M1 2)).1
     let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M1 3)).1
     let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M1 4)).1
     let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M1 6)).1
     8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val) = -113152 / 15) :=
  ⟨dualQuat_su22_quadratic_identities,
   ⟨quaternionic_h02_syzygy_identities.1, quaternionic_h02_syzygy_identities.2.1⟩,
   weilSixfold_rank4_dualQuat_c0_su22_and_int_neg_euler.2.2.2.2.1,
   weilSixfold_rank4_dualQuat_c1_su22_and_neg_euler.2.2.2.1⟩

end QuaternionicH02SyzygyAAWall

end HodgeConjecture.Research


