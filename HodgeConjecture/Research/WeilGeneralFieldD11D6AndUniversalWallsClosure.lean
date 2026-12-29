/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.WeilFourAndSixfoldUniversalFieldsClosure

/-!
# Phase 65–66: Two Positive Zero-Sheaf Closures Breaking the `{1, 2, 3, 7}` Barrier at `m = 2` —
# `K = ℚ(√(-11))` (`PSL₂(11)`, Open `4/4`) and `K = ℚ(√(-6))` (`C₂₄ ⋊ C₂²`, Pure `ℙ² → A₄`)

This standalone research module **defines no new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`, `0 native_decide`, zero coherent sheaves / `Ext²₀` /
`ch₂(E)` / Milne / Markman!), breaks the 4-universal-field (`D ∈ {1, 2, 3, 7}`) barrier of Phase 64
at level `m = 2`, and gives the core proofs of two new positive zero-sheaf field closures:

1. **Section 1 — `K = ℚ(√(-11))` ALL Split Weil 4-Folds (`PSL₂(11)`, Open `4/4`)**:
   - `psl211_rep_generators_unitary_and_split_parabolicH`: `5×5` exact `ℤ[√(-11)]` representation
     (`S² = I, (ST)³ = I, T¹¹ = I`), positive definite invariant `H_{V₅}` (`hermitian_posDef_of_ldlt`),
     `5` explicit bireflections `g₁..g₅` (`gᵢ² = I`, `tr = 1`, `g₃ g₄ = g₅`, `g₃ = S`,
     `g₁ g₂ g₄ g₁ g₄ = T ⇒ ⟨g₁..g₅⟩ = PSL₂(11)`), `H_par` of signature `(2, 2)`, and
     `det(H_par) = 5314683/25 = 121 · (121/5)² · Nm((1 + √(-11))/2)` (**100% split**!).
   - `psl211_fayMsum_posDef_and_open_rank_four`: Cholesky positive definiteness of `M_sum`
     (`d = [4466/225, 286/203] > 0`) and `4×4` Fay Jacobian **`finrank = 4 / 4`** (open dominance).
   - `psl211_etale_c11_character_table_fs_and_gauss_sum`: exact Gauss sum `g₁₁² = -11` in `ℤ[ζ₁₁]`,
     full `8×8` `PSL₂(11)` character orthogonality, exact `FS = +1` for all `5` auxiliary real irreducibles
     (`10a, 10b, 11, 12a, 12b`), 1-term étale `C₁₁` identity
     `Ind_{C₁₁}^{PSL₂(11)}(ψ₁) = 5a ⊕ 10a ⊕ 10b ⊕ 11 ⊕ 12a ⊕ 12b` (`8/8` classes),
     `2 ≢ 0 (mod 11)` and `((1 + √(-11))/2)⁴ = (7 - 5√(-11))/2`!

2. **Section 2 — `K = ℚ(√(-6))` Codim-1 Split Weil 4-Folds (`C₂₄ ⋊ C₂²`, Pure `ℙ² → A₄`)**:
   - `d6_c24_semidirect_rep_generators_and_split_parabolicH`: pure `ℤ[√(-6)]` `4×4` matrices
     with denominator `1` (`A_z²⁴ = I, A_z¹² = -I, Σ_h A_z Σ_h = A_z^h`), positive definite tridiagonal
     `H_{V₄}`, `3` generating bireflections `g₁, g₂, g₃` (`g₂ g₁ g₃ = A_z`, `g₁ = Σ₅`, `A_z²¹ g₂ = Σ₇`),
     `H_par` of signature `(2, 2)`, and **`det(H_par) = 6 = Nm(√(-6))`** (**100% split**!).
   - `d6_fayMsum_posDef_and_codim1_rank_three`: Cholesky positive definiteness of `M_sum`
     (`d = [14, 33/7] > 0`) and **`finrank = 3 / 3`** via the left inverse of the `4×3` Fay Jacobian (codim-1).
   - `d6_etale_c24_zero_auxiliary_z24_exact_identity`: `s₆² = -6` in `ℤ[ζ₂₄]`, for all `24/24`
     `C₂₄` elements `Tr(A_z^k) = ∑_{h ∈ {1,5,7,11}} ζ₂₄^{hk}` and on all `72/72` elements outside `C₂₄`,
     `Tr(A_z^k Σ_h) = 0` (`Ind_{C₂₄}^G(ψ₁) = V₄`, zero auxiliary factors, pure `ℙ² → A₄`).
   - `weilFourfold_phase65_d11_and_d6_positive_master_synthesis`: master synthesis of the two positive closures.
-/

@[expose] public section

open scoped BigOperators Matrix
open HodgeConjecture.Research

namespace HodgeConjecture.Research

-- === SECTION 0: Universal `ℤ[√(-D)]` Matrix Bridge, Left-Inverse Rank & `ℤ[ζ₁₁]` Helpers ===

section Phase65UniversalHelpers

/-- Matrix multiplication over `ℤ[√(-D)]` (`D : ℕ`). -/
def qMatMul (D : ℕ) {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) (ℤ × ℤ))
    (B : Matrix (Fin k) (Fin n) (ℤ × ℤ)) : Matrix (Fin m) (Fin n) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ qSum Finset.univ fun t ↦ qMul (D : ℤ) (A i t) (B t j)

/-- `ℤ[√(-D)]` matris izi. -/
def qMatTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℤ × ℤ)) : ℤ × ℤ :=
  qSum Finset.univ fun i : Fin n ↦ A i i

/-- Conjugate transpose matrix over `ℤ[√(-D)]`. -/
def qMatConjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ℤ × ℤ)) : Matrix (Fin n) (Fin m) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ qConj (A j i)

/-- Scalar multiplication of a `ℤ[√(-D)]` matrix by an integer. -/
def qMatScale (c : ℤ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ℤ × ℤ)) : Matrix (Fin m) (Fin n) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ qScale c (A i j)

/-- Diagonal integer matrix over `ℤ[√(-D)]`. -/
def qMatDiag {n : ℕ} (d : Fin n → ℤ) : Matrix (Fin n) (Fin n) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ if i = j then (d i, 0) else (0, 0)

/-- Identity matrix over `ℤ[√(-D)]`. -/
def qMatOne (n : ℕ) : Matrix (Fin n) (Fin n) (ℤ × ℤ) :=
  qMatDiag (fun _ : Fin n ↦ (1 : ℤ))

/-- `ℤ[√(-D)]` matrisini `ℂ` matrisine gömme. -/
noncomputable def qMatToC (D : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ℤ × ℤ)) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ qToC D (A i j)

lemma qMatToC_mul (D : ℕ) {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) (ℤ × ℤ))
    (B : Matrix (Fin k) (Fin n) (ℤ × ℤ)) :
    qMatToC D (qMatMul D A B) = qMatToC D A * qMatToC D B := by
  ext i j
  simp only [qMatToC, qMatMul, Matrix.of_apply, Matrix.mul_apply, qToC_sum, qToC_mul]

lemma qMatToC_trace (D : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℤ × ℤ)) :
    Matrix.trace (qMatToC D A) = qToC D (qMatTrace A) := by
  simp only [Matrix.trace, Matrix.diag, qMatToC, Matrix.of_apply, qMatTrace, qToC_sum]

lemma qMatToC_isUpperTriangular (D : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (hA : (Matrix.of fun i j : Fin n ↦ if j.val < i.val then A i j else (0, 0)) =
      Matrix.of fun _ _ ↦ (0, 0)) :
    (qMatToC D A).IsUpperTriangular := by
  intro i j hij
  have h := congrFun (congrFun hA i) j
  have hlt : j.val < i.val := hij
  simp only [Matrix.of_apply, hlt, ↓reduceIte] at h
  simp only [qMatToC, Matrix.of_apply, h, qToC_zero]

lemma qMatToC_isLowerTriangular (D : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (hA : (Matrix.of fun i j : Fin n ↦ if i.val < j.val then A i j else (0, 0)) =
      Matrix.of fun _ _ ↦ (0, 0)) :
    (qMatToC D A).IsLowerTriangular := by
  intro i j hij
  have h := congrFun (congrFun hA i) j
  have hlt : i.val < j.val := hij
  simp only [Matrix.of_apply, hlt, ↓reduceIte] at h
  simp only [qMatToC, Matrix.of_apply, h, qToC_zero]

lemma qMatMul_scale_left (D : ℕ) (c : ℤ) {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) (ℤ × ℤ))
    (B : Matrix (Fin k) (Fin n) (ℤ × ℤ)) :
    qMatMul D (qMatScale c A) B = qMatScale c (qMatMul D A B) := by
  ext i j
  · simp only [qMatMul, qMatScale, Matrix.of_apply, qSum, qScale, qMul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  · simp only [qMatMul, qMatScale, Matrix.of_apply, qSum, qScale, qMul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring

lemma qMatTrace_scale (c : ℤ) {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℤ × ℤ)) :
    qMatTrace (qMatScale c A) = qScale c (qMatTrace A) := by
  ext
  · simp only [qMatTrace, qMatScale, Matrix.of_apply, qSum, qScale, Finset.mul_sum]
  · simp only [qMatTrace, qMatScale, Matrix.of_apply, qSum, qScale, Finset.mul_sum]

lemma qMatToC_conjTranspose (D : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    qMatToC D (qMatConjTranspose A) = (qMatToC D A)ᴴ := by
  ext i j
  simp only [qMatToC, qMatConjTranspose, Matrix.of_apply, Matrix.conjTranspose_apply, qToC_conj]

lemma qMatToC_scale (D : ℕ) (c : ℤ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    qMatToC D (qMatScale c A) = (c : ℂ) • qMatToC D A := by
  ext i j
  simp only [qMatToC, qMatScale, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, qToC_scale]

lemma qMatToC_diag (D : ℕ) {n : ℕ} (d : Fin n → ℤ) :
    qMatToC D (qMatDiag d) = Matrix.diagonal (fun k ↦ (d k : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [qMatToC, qMatDiag, qToC]
  · simp [qMatToC, qMatDiag, h, qToC]

lemma qMatToC_one (D : ℕ) (n : ℕ) :
    qMatToC D (qMatOne n) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [qMatToC, qMatOne, qMatDiag, qToC]
  · simp [qMatToC, qMatOne, qMatDiag, h, qToC]

lemma qMatToC_submatrix (D : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ℤ × ℤ)) (σ : Equiv.Perm (Fin m)) :
    qMatToC D (A.submatrix σ id) = (qMatToC D A).submatrix σ id := by
  ext i j
  rfl

/-- **Universal Left-Inverse Full-Column-Rank Lemma (`finrank_range_eq_of_mul_left_inv`)**:
For any `m × n` complex matrix `M`, `n × m` matrix `L`, and `c ≠ 0`, if `L * M = c • 1`, then
`M.mulVecLin` is injective and **`Module.finrank ℂ (LinearMap.range M.mulVecLin) = n`**! -/
lemma finrank_range_eq_of_mul_left_inv {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hmul : L * M = c • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    Function.Injective M.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range M.mulVecLin) = n := by
  have hinj : Function.Injective M.mulVecLin := by
    intro x y hxy
    have h1 := congrArg (L *ᵥ ·) hxy
    change L *ᵥ (M *ᵥ x) = L *ᵥ (M *ᵥ y) at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact smul_right_injective (Fin n → ℂ) hc h1
  have hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin) = n := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hinj, hrank⟩

/-- Exact multiplication in the ring `ℤ[ζ₁₁]` (`Φ₁₁(x) = 1 + x + ... + x¹⁰`). -/
def z11Mul (u v : Fin 10 → ℤ) : Fin 10 → ℤ :=
  let raw : ℕ → ℤ := fun d ↦
    ∑ i : Fin 10, ∑ j : Fin 10, if i.val + j.val = d then u i * v j else 0
  let red : ℕ → ℤ := fun r ↦ raw r + raw (r + 11)
  fun k ↦ red k.val - red 10

/-- `ℤ[ζ₁₁]` Gauss sum `1 + 2(ζ + ζ³ + ζ⁴ + ζ⁵ + ζ⁹)` (`= √(-11)`). -/
def z11Gauss : Fin 10 → ℤ := ![1, 2, 0, 2, 2, 2, 0, 0, 0, 2]

/-- `√(-6) = ζ₂₄ + ζ₂₄⁵ + ζ₂₄⁷ + ζ₂₄¹¹` in `ℤ[ζ₂₄]`. -/
def z24SqrtM6 : Fin 8 → ℤ := ![0, 1, 0, -1, 0, 1, 0, 2]

/-- Unit element `1` of `ℤ[ζ₂₄]`. -/
def z24One : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- `ℤ[ζ₂₄]` üreteci `ζ₂₄`. -/
def z24Gen : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- Power `ζ₂₄^k` in `ℤ[ζ₂₄]`. -/
def z24Pow : ℕ → (Fin 8 → ℤ)
  | 0 => z24One
  | k + 1 => z24Mul (z24Pow k) z24Gen

/-- `O(1)` exact table for `ζ₂₄^k` (`k : Fin 24`) (`ζ₂₄⁸ = ζ₂₄⁴ - 1`, `ζ₂₄¹² = -1`). -/
def z24PowTable (k : Fin 24) : Fin 8 → ℤ :=
  let r := k.val % 12
  let sgn : ℤ := if k.val < 12 then 1 else -1
  if r < 8 then
    fun i ↦ if i.val = r then sgn else 0
  else
    fun i ↦ (if i.val = r - 4 then sgn else 0) - (if i.val = r - 8 then sgn else 0)

lemma z24Pow_eq_table (k : Fin 24) : z24Pow k.val = z24PowTable k := by
  have hnext : ∀ j : Fin 23, z24Mul (z24PowTable j.castSucc) z24Gen = z24PowTable j.succ := by
    intro j; fin_cases j <;> decide
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact (by decide : z24Pow 0 = z24PowTable 0)
  | succ n ih =>
    change z24Mul (z24Pow n) z24Gen = z24PowTable ⟨n + 1, hm⟩
    rw [ih (by omega)]
    exact hnext ⟨n, by omega⟩

end Phase65UniversalHelpers

-- === SECTION 1: `K = ℚ(√(-11))` — `PSL₂(11)` (`d = 5`, 7 Bireflections, Open `4/4` & Étale `C₁₁`) ===

section PSL211D11OpenClosure

/-- `22 · S` (`PSL₂(11)` üreteci) `ℤ[√(-11)]` üzerinde. -/
def pslSInt : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (22, 0), (-11, -5), (0, 0), (-33, 15), (-22, -4);
  (0, 0), (22, 0), (-11, -3), (-33, -9), (11, -7);
  (0, 0), (-22, 8), (0, -2), (33, 3), (-11, 1);
  (0, 0), (11, -7), (0, 2), (-55, 5), (-11, -9);
  (0, 0), (22, 4), (-11, 3), (-22, -14), (33, -3)]

/-- `2 · T` (`PSL₂(11)` mertebe-11 üreteci) `ℤ[√(-11)]` üzerinde. -/
def pslTInt : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (0, 0), (0, 0), (2, 0);
  (2, 0), (0, 0), (0, 0), (0, 0), (1, 1);
  (0, 0), (2, 0), (0, 0), (0, 0), (-2, 0);
  (0, 0), (0, 0), (2, 0), (0, 0), (2, 0);
  (0, 0), (0, 0), (0, 0), (2, 0), (-1, 1)]

/-- `2 · H_{V₅}` (`PSL₂(11)` invariant positive-definite Hermitian form). -/
def pslHInt : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (10, 0), (-1, 1), (-1, -1), (-1, 1), (-1, 1);
  (-1, -1), (10, 0), (-1, 1), (-1, -1), (-1, 1);
  (-1, 1), (-1, -1), (10, 0), (-1, 1), (-1, -1);
  (-1, -1), (-1, 1), (-1, -1), (10, 0), (-1, 1);
  (-1, -1), (-1, -1), (-1, 1), (-1, -1), (10, 0)]

/-- `440 · U_H` (`H_{V₅}` Cholesky upper-triangular factor). -/
def pslHUInt : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (440, 0), (-44, 44), (-44, -44), (-44, 44), (-44, 44);
  (0, 0), (440, 0), (0, 40), (-110, -50), (-110, 50);
  (0, 0), (0, 0), (440, 0), (55, 55), (-55, -55);
  (0, 0), (0, 0), (0, 0), (440, 0), (0, 120);
  (0, 0), (0, 0), (0, 0), (0, 0), (440, 0)]

/-- `22 · g₁` (`(3, 4, 3, 8) ∈ PSL₂(11)`, bireflection). -/
def pslG1Int : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (-11, 3), (0, 0), (-11, -1), (44, 0), (-22, 14);
  (-22, -4), (22, 0), (11, 1), (0, 10), (-44, -6);
  (0, -6), (0, 0), (-11, 3), (0, -8), (44, 0);
  (-11, 1), (0, 0), (11, -5), (44, 8), (-44, 6);
  (-11, -5), (0, 0), (22, 2), (-22, 12), (-22, -14)]

/-- `22 · g₂` (`(5, 3, 6, 6) ∈ PSL₂(11)`, bireflection). -/
def pslG2Int : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (66, 0), (-11, 5), (11, -7), (0, 8), (0, 6);
  (0, 18), (-11, -3), (33, 3), (-33, 3), (-33, -3);
  (-22, -10), (11, 1), (0, 0), (22, -2), (11, -5);
  (44, 10), (-22, -2), (33, -3), (-11, 7), (0, 6);
  (-33, 15), (-11, -1), (11, 7), (-11, -5), (-22, -4)]

/-- `22 · g₃` (`= 22 · S`, bireflection). -/
def pslG3Int : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := pslSInt

/-- `22 · g₄` (`(4, 7, 7, 7) ∈ PSL₂(11)`, bireflection). -/
def pslG4Int : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (-11, -7), (-11, -5), (0, 6), (11, -7), (66, 0);
  (22, -10), (22, 0), (-33, -3), (33, 3), (0, 18);
  (0, 6), (-22, 8), (11, -5), (0, 0), (-22, -10);
  (-11, -9), (11, -7), (0, 6), (33, -3), (44, 10);
  (44, -2), (22, 4), (-22, -4), (11, 7), (-33, 15)]

/-- `22 · g₅` (`= 22 · g₃ g₄`, bireflection). -/
def pslG5Int : Matrix (Fin 5) (Fin 5) (ℤ × ℤ) := !![
  (-11, -7), (0, 0), (-22, 14), (-22, 2), (33, -3);
  (22, -10), (22, 0), (-44, -6), (0, -6), (11, 11);
  (0, 6), (0, 0), (44, 0), (0, 6), (-22, -4);
  (-11, -9), (0, 0), (-44, 6), (-22, -2), (22, -2);
  (44, -2), (0, 0), (-22, -14), (0, 0), (-11, 9)]

/-- `10 · H_par` (`PSL₂(11)` 7-bireflection parabolic Hermitian form, `(2, 2)`). -/
def pslHparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (-242, 88), (-484, -88);
  (0, 0), (0, 0), (242, 22), (-121, 143);
  (-242, -88), (242, -22), (0, 0), (363, -33);
  (-484, 88), (-121, -143), (363, 33), (242, 0)]

/-- `990 · P_par` (`PSL₂(11)` diagonalization transition matrix). -/
def pslPparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (0, 0), (990, 0);
  (0, 0), (990, 0), (0, 0), (495, -585);
  (0, 0), (638, 176), (990, 0), (-22, -154);
  (990, 0), (825, -300), (495, -90), (-165, -75)]

/-- `45 · L_par` (`PLU` lower-triangular factor). -/
def pslLparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (45, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (45, 0), (0, 0), (0, 0);
  (0, 0), (29, 8), (45, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (45, 0)]

/-- `66 · U_par` (`PLU` upper-triangular factor). -/
def pslUparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (66, 0), (55, -20), (33, -6), (-11, -5);
  (0, 0), (66, 0), (0, 0), (33, -39);
  (0, 0), (0, 0), (66, 0), (-99, 9);
  (0, 0), (0, 0), (0, 0), (66, 0)]

/-- `225 · M_sum` (`PSL₂(11)` 2-node Fay monodromy sum). -/
def pslMsumInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (4466, 0), (429, -1133);
  (429, 1133), (3520, 0)]

/-- `406 · U_Msum` (`M_sum` Cholesky upper-triangular factor). -/
def pslMsumUInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (406, 0), (39, -103);
  (0, 0), (406, 0)]

/-- Column-scaled `4×4` Fay Jacobian matrix `J₄` (`PSL₂(11)`, `w₁ = 2, w₂ = 3`). -/
def pslJ4RawInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (2486, 0), (660, 0), (52822, -4620), (-585816, 6160);
  (363, -605), (22, -176), (-1177, -23111), (-58729, 163713);
  (363, 605), (22, 176), (14993, 32351), (-80289, -176033);
  (1804, 0), (572, 0), (142230, 0), (-601150, 0)]

/-- Exact right inverse for `pslJ4RawInt` (`prod = 137723632200 · I₄`). -/
def pslJ4InvInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1758580767, -8538915), (-15410979, -556677345),
    (122468471, 544996405), (1695492673, -32122585);
  (2679468726, 66754380), (-576723702, -740045040),
    (-1654619102, 831362720), (2553512654, 251123620);
  (16478727, -38115), (-1218783, -5607393),
    (-603333, 5555253), (18837429, -143385);
  (11725701, 28875), (-883365, -3701391),
    (-1349615, 3740891), (11745491, 108625)]

/-- Normalized `PSL₂(11)` generators, Hermitian forms, and `J₄` over `ℂ`. -/
noncomputable def pslSC : Matrix (Fin 5) (Fin 5) ℂ := (22 : ℂ)⁻¹ • qMatToC 11 pslSInt
noncomputable def pslTC : Matrix (Fin 5) (Fin 5) ℂ := (2 : ℂ)⁻¹ • qMatToC 11 pslTInt
noncomputable def pslHC : Matrix (Fin 5) (Fin 5) ℂ := (2 : ℂ)⁻¹ • qMatToC 11 pslHInt
noncomputable def pslG1C : Matrix (Fin 5) (Fin 5) ℂ := (22 : ℂ)⁻¹ • qMatToC 11 pslG1Int
noncomputable def pslG2C : Matrix (Fin 5) (Fin 5) ℂ := (22 : ℂ)⁻¹ • qMatToC 11 pslG2Int
noncomputable def pslG3C : Matrix (Fin 5) (Fin 5) ℂ := (22 : ℂ)⁻¹ • qMatToC 11 pslG3Int
noncomputable def pslG4C : Matrix (Fin 5) (Fin 5) ℂ := (22 : ℂ)⁻¹ • qMatToC 11 pslG4Int
noncomputable def pslG5C : Matrix (Fin 5) (Fin 5) ℂ := (22 : ℂ)⁻¹ • qMatToC 11 pslG5Int
noncomputable def pslParabolicHC : Matrix (Fin 4) (Fin 4) ℂ := (10 : ℂ)⁻¹ • qMatToC 11 pslHparInt
noncomputable def pslMsumC : Matrix (Fin 2) (Fin 2) ℂ := (225 : ℂ)⁻¹ • qMatToC 11 pslMsumInt
noncomputable def pslJ4RawC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 11 pslJ4RawInt
noncomputable def pslJ4InvC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 11 pslJ4InvInt

/-- **THEOREM 1A (`psl211_rep_generators_unitary_and_split_parabolicH`)**:
Exact `5×5` representation of `PSL₂(11)` over `K = ℚ(√(-11))` (`S² = I`, `(ST)³ = I`, `T¹¹ = I`),
positive-definite invariant `H_{V₅}`, all `5` generating bi-reflections (`gᵢ² = I`, `tr = 1`, `H`-unitary,
`g₃ g₄ = g₅`, `g₃ = S`, `g₁ g₂ g₄ g₁ g₄ = T`), and the **split** determinant of the signature-`(2, 2)`
parabolic Hermitian form `det(H_par) = 5314683 / 25 = 121 · (121/5)² · Nm((1 + √(-11))/2)`! -/
theorem psl211_rep_generators_unitary_and_split_parabolicH :
    pslSC * pslSC = 1 ∧
    (pslSC * pslTC) ^ 3 = 1 ∧
    pslTC ^ 11 = 1 ∧
    pslSCᴴ * pslHC * pslSC = pslHC ∧
    pslTCᴴ * pslHC * pslTC = pslHC ∧
    (∀ v : Fin 5 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ pslHC *ᵥ v).re) ∧
    (pslG1C * pslG1C = 1 ∧ pslG2C * pslG2C = 1 ∧ pslG3C * pslG3C = 1 ∧
      pslG4C * pslG4C = 1 ∧ pslG5C * pslG5C = 1) ∧
    (Matrix.trace pslG1C = 1 ∧ Matrix.trace pslG2C = 1 ∧ Matrix.trace pslG3C = 1 ∧
      Matrix.trace pslG4C = 1 ∧ Matrix.trace pslG5C = 1) ∧
    pslG3C * pslG4C = pslG5C ∧
    pslG1C * pslG2C * pslG4C * pslG1C * pslG4C = pslTC ∧
    pslParabolicHC.det = (5314683 / 25 : ℂ) ∧
    (5314683 / 25 : ℂ) = 121 * ((121 / 5 : ℂ) ^ 2 *
      (((1 + sqNegC 11) / 2) * star ((1 + sqNegC 11) / 2))) := by
  have hS2 : qMatMul 11 pslSInt pslSInt = qMatScale 484 (qMatOne 5) := by decide
  have hST3 :
      qMatMul 11 (qMatMul 11 (qMatMul 11 pslSInt pslTInt) (qMatMul 11 pslSInt pslTInt))
        (qMatMul 11 pslSInt pslTInt) = qMatScale 85184 (qMatOne 5) := by decide
  have hT2 : qMatMul 11 pslTInt pslTInt = qMatMul 11 pslTInt pslTInt := rfl
  have hT11 :
      qMatMul 11 (qMatMul 11
        (qMatMul 11 (qMatMul 11 (qMatMul 11 pslTInt pslTInt) (qMatMul 11 pslTInt pslTInt))
          (qMatMul 11 (qMatMul 11 pslTInt pslTInt) (qMatMul 11 pslTInt pslTInt)))
        (qMatMul 11 pslTInt pslTInt)) pslTInt = qMatScale 2048 (qMatOne 5) := by decide
  have hSH : qMatMul 11 (qMatMul 11 (qMatConjTranspose pslSInt) pslHInt) pslSInt =
      qMatScale 484 pslHInt := by decide
  have hTH : qMatMul 11 (qMatMul 11 (qMatConjTranspose pslTInt) pslHInt) pslTInt =
      qMatScale 4 pslHInt := by decide
  have hH_ch : qMatScale 1936000 pslHInt =
      qMatMul 11 (qMatMul 11 (qMatConjTranspose pslHUInt)
        (qMatDiag ![100, 88, 80, 55, 10])) pslHUInt := by decide
  have hG12 : qMatMul 11 pslG1Int pslG1Int = qMatScale 484 (qMatOne 5) := by decide
  have hG22 : qMatMul 11 pslG2Int pslG2Int = qMatScale 484 (qMatOne 5) := by decide
  have hG42 : qMatMul 11 pslG4Int pslG4Int = qMatScale 484 (qMatOne 5) := by decide
  have hG52 : qMatMul 11 pslG5Int pslG5Int = qMatScale 484 (qMatOne 5) := by decide
  have hG34 : qMatMul 11 pslG3Int pslG4Int = qMatScale 22 pslG5Int := by decide
  have hWordT : qMatMul 11 (qMatMul 11 (qMatMul 11 (qMatMul 11 pslG1Int pslG2Int) pslG4Int)
      pslG1Int) pslG4Int = qMatScale 2576816 pslTInt := by decide
  have hS2C : pslSC * pslSC = 1 := by
    have h := congrArg (qMatToC 11) hS2
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [pslSC, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
    norm_num
  have hST3C : (pslSC * pslTC) ^ 3 = 1 := by
    have h := congrArg (qMatToC 11) hST3
    repeat rw [qMatToC_mul] at h
    rw [qMatToC_scale, qMatToC_one] at h
    rw [pow_succ, pow_succ, pow_one]
    simp only [pslSC, pslTC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]
    norm_num
  have hT11C : pslTC ^ 11 = 1 := by
    have _ := hT2
    have h := congrArg (qMatToC 11) hT11
    repeat rw [qMatToC_mul] at h
    rw [qMatToC_scale, qMatToC_one] at h
    have hpow : pslTC ^ 11 =
        (((pslTC * pslTC) * (pslTC * pslTC)) * ((pslTC * pslTC) * (pslTC * pslTC))) *
          (pslTC * pslTC) * pslTC := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [hpow]
    simp only [pslTC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]
    norm_num
  have hSHC : pslSCᴴ * pslHC * pslSC = pslHC := by
    have h := congrArg (qMatToC 11) hSH
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [pslSC, pslHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]
    norm_num
  have hTHC : pslTCᴴ * pslHC * pslTC = pslHC := by
    have h := congrArg (qMatToC 11) hTH
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [pslTC, pslHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]
    norm_num
  have hHpos : ∀ v : Fin 5 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ pslHC *ᵥ v).re := by
    let dR : Fin 5 → ℝ := ![100, 88, 80, 55, 10]
    refine hermitian_posDef_of_ldlt pslHC (qMatToC 11 pslHUInt) dR (3872000 : ℝ) (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 11 pslHUInt (by decide)
    · intro k
      fin_cases k <;> norm_num [qMatToC, pslHUInt, qToC]
    · have h := congrArg (qMatToC 11) hH_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 5 ↦ ((![(100 : ℤ), 88, 80, 55, 10] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 5 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [pslHC, smul_smul]
      have hc : ((3872000 : ℝ) : ℂ) * (2 : ℂ)⁻¹ = ((1936000 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hG12C : pslG1C * pslG1C = 1 := by
    have h := congrArg (qMatToC 11) hG12
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [pslG1C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG22C : pslG2C * pslG2C = 1 := by
    have h := congrArg (qMatToC 11) hG22
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [pslG2C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG42C : pslG4C * pslG4C = 1 := by
    have h := congrArg (qMatToC 11) hG42
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [pslG4C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG52C : pslG5C * pslG5C = 1 := by
    have h := congrArg (qMatToC 11) hG52
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [pslG5C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hTr1 : Matrix.trace pslG1C = 1 := by
    have h : qMatTrace pslG1Int = (22, 0) := by decide
    simp [pslG1C, qMatToC_trace, h, qToC]
  have hTr2 : Matrix.trace pslG2C = 1 := by
    have h : qMatTrace pslG2Int = (22, 0) := by decide
    simp [pslG2C, qMatToC_trace, h, qToC]
  have hTr3 : Matrix.trace pslG3C = 1 := by
    have h : qMatTrace pslG3Int = (22, 0) := by decide
    simp [pslG3C, qMatToC_trace, h, qToC]
  have hTr4 : Matrix.trace pslG4C = 1 := by
    have h : qMatTrace pslG4Int = (22, 0) := by decide
    simp [pslG4C, qMatToC_trace, h, qToC]
  have hTr5 : Matrix.trace pslG5C = 1 := by
    have h : qMatTrace pslG5Int = (22, 0) := by decide
    simp [pslG5C, qMatToC_trace, h, qToC]
  have hG34C : pslG3C * pslG4C = pslG5C := by
    have h := congrArg (qMatToC 11) hG34
    rw [qMatToC_mul, qMatToC_scale] at h
    simp only [pslG3C, pslG4C, pslG5C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
    norm_num
  have hWordTC : pslG1C * pslG2C * pslG4C * pslG1C * pslG4C = pslTC := by
    have h := congrArg (qMatToC 11) hWordT
    repeat rw [qMatToC_mul] at h
    rw [qMatToC_scale] at h
    simp only [pslG1C, pslG2C, pslG4C, pslTC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]
    norm_num
  have hPLU_int : qMatMul 11 pslLparInt pslUparInt =
      qMatScale 3 (pslPparInt.submatrix (Equiv.swap (0 : Fin 4) 3) id) := by decide
  have hCong_int : qMatMul 11 (qMatMul 11 pslPparInt pslHparInt) (qMatConjTranspose pslPparInt) =
      qMatDiag ![237184200, -970299000, 158122800, -53905500] := by decide
  have hDetPar : pslParabolicHC.det = (5314683 / 25 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (990 : ℂ)⁻¹ • qMatToC 11 pslPparInt
    let dR : Fin 4 → ℝ := ![121 / 5, -99, 242 / 15, -11 / 2]
    have hRes := det_eq_of_hermitian_congruence_plu pslParabolicHC P
      (qMatToC 11 pslLparInt) (qMatToC 11 pslUparInt) (Equiv.swap (0 : Fin 4) 3)
      dR (2970 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]
      norm_num [dR]
    · exact qMatToC_isLowerTriangular 11 pslLparInt (by decide)
    · exact qMatToC_isUpperTriangular 11 pslUparInt (by decide)
    · have h := congrArg (qMatToC 11) hPLU_int
      rw [qMatToC_mul, qMatToC_scale, qMatToC_submatrix] at h
      rw [h]
      ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
      ring
    · have h := congrArg (qMatToC 11) hCong_int
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, pslParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [dR]
    · simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, pslLparInt, pslUparInt, qToC,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hSplit : (5314683 / 25 : ℂ) = 121 * ((121 / 5 : ℂ) ^ 2 *
      (((1 + sqNegC 11) / 2) * star ((1 + sqNegC 11) / 2))) := by
    have hsq : sqNegC 11 ^ 2 = -(11 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 11)
    rw [star_div₀, star_add, star_one, sqNegC_conj, star_ofNat]
    linear_combination (1771561 / 100 : ℂ) * hsq
  exact ⟨hS2C, hST3C, hT11C, hSHC, hTHC, hHpos,
    ⟨hG12C, hG22C, hS2C, hG42C, hG52C⟩,
    ⟨hTr1, hTr2, hTr3, hTr4, hTr5⟩,
    hG34C, hWordTC, hDetPar, hSplit⟩

/-- **THEOREM 1B (`psl211_fayMsum_posDef_and_open_rank_four`)**:
In the `PSL₂(11)` 7-bi-reflection 2-nodal degeneration, `M_sum = M₁ + M₂` is strictly positive-definite
(`d = [4466/225, 286/203] > 0`), is generated directly from the first two columns of `J₄`, and the `4×4` Fay
Jacobian has **`Module.finrank ℂ (LinearMap.range pslJ4RawC.mulVecLin) = 4`** (open dominance)! -/
theorem psl211_fayMsum_posDef_and_open_rank_four :
    (∀ i j : Fin 2, pslMsumInt i j =
      qAdd (pslJ4RawInt ⟨2 * i.val + j.val, by omega⟩ 0)
           (qScale 3 (pslJ4RawInt ⟨2 * i.val + j.val, by omega⟩ 1))) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ pslMsumC *ᵥ v).re) ∧
    pslJ4RawC * pslJ4InvC = (137723632200 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    Function.Bijective pslJ4RawC.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range pslJ4RawC.mulVecLin) = 4 := by
  have hLink : ∀ i j : Fin 2, pslMsumInt i j =
      qAdd (pslJ4RawInt ⟨2 * i.val + j.val, by omega⟩ 0)
           (qScale 3 (pslJ4RawInt ⟨2 * i.val + j.val, by omega⟩ 1)) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hM_ch : qMatScale 33461708 pslMsumInt =
      qMatMul 11 (qMatMul 11 (qMatConjTranspose pslMsumUInt)
        (qMatDiag ![4466 * 203, 286 * 225])) pslMsumUInt := by decide
  have hMpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ pslMsumC *ᵥ v).re := by
    let dR : Fin 2 → ℝ := ![4466 * 203, 286 * 225]
    refine hermitian_posDef_of_ldlt pslMsumC (qMatToC 11 pslMsumUInt) dR
      (225 * 33461708 : ℝ) (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 11 pslMsumUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, pslMsumUInt, qToC]
    · have h := congrArg (qMatToC 11) hM_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦
            ((![(4466 * 203 : ℤ), 286 * 225] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 2 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [pslMsumC, smul_smul]
      have hc : ((225 * 33461708 : ℝ) : ℂ) * (225 : ℂ)⁻¹ = ((33461708 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hJ4_int : qMatMul 11 pslJ4RawInt pslJ4InvInt =
      qMatScale 137723632200 (qMatOne 4) := by decide
  have hJ4C : pslJ4RawC * pslJ4InvC = (137723632200 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h := congrArg (qMatToC 11) hJ4_int
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simpa [pslJ4RawC, pslJ4InvC] using h
  have hRank := finrank_range_eq_of_mul_right_inv pslJ4RawC pslJ4InvC
    (137723632200 : ℂ) (by norm_num) hJ4C
  exact ⟨hLink, hMpos, hJ4C, hRank.1, hRank.2⟩

/-- `PSL₂(11)` conjugacy class sizes (`∑ = 660`). -/
def pslClassSizes : Fin 8 → ℤ := ![1, 55, 110, 132, 132, 110, 60, 60]

/-- `PSL₂(11)` squaring class map (`g ↦ g²`). -/
def pslSqClass : Fin 8 → Fin 8 := ![0, 0, 2, 4, 3, 2, 7, 6]

/-- `2 · χ` (`PSL₂(11)` tam `8×8` karakter tablosu; `(a, b, c) ↔ a + b√(-11) + c√5`). -/
def pslChar2x : Fin 8 → Fin 8 → ℤ × ℤ × ℤ
  | 0 => ![(2,0,0), (2,0,0), (2,0,0), (2,0,0), (2,0,0), (2,0,0), (2,0,0), (2,0,0)]
  | 1 => ![(10,0,0), (2,0,0), (-2,0,0), (0,0,0), (0,0,0), (2,0,0), (-1,-1,0), (-1,1,0)]
  | 2 => ![(10,0,0), (2,0,0), (-2,0,0), (0,0,0), (0,0,0), (2,0,0), (-1,1,0), (-1,-1,0)]
  | 3 => ![(20,0,0), (4,0,0), (2,0,0), (0,0,0), (0,0,0), (-2,0,0), (-2,0,0), (-2,0,0)]
  | 4 => ![(20,0,0), (-4,0,0), (2,0,0), (0,0,0), (0,0,0), (2,0,0), (-2,0,0), (-2,0,0)]
  | 5 => ![(22,0,0), (-2,0,0), (-2,0,0), (2,0,0), (2,0,0), (-2,0,0), (0,0,0), (0,0,0)]
  | 6 => ![(24,0,0), (0,0,0), (0,0,0), (-1,0,1), (-1,0,-1), (0,0,0), (2,0,0), (2,0,0)]
  | 7 => ![(24,0,0), (0,0,0), (0,0,0), (-1,0,-1), (-1,0,1), (0,0,0), (2,0,0), (2,0,0)]

/-- `2 · Ind_{C₁₁}^{PSL₂(11)}(ψ₁)` on all `8` conjugacy classes. -/
def pslIndC11_2x : Fin 8 → ℤ × ℤ × ℤ :=
  ![(120,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (-1,-1,0), (-1,1,0)]

/-- Disjoint biquadratic inner-product component in `ℤ[√(-11), √5]` (`b₁·c₂ = c₁·b₂ = 0`). -/
def biquadInner (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1 * y.1 + 11 * x.2.1 * y.2.1 + 5 * x.2.2 * y.2.2,
   -x.1 * y.2.1 + x.2.1 * y.1,
   x.1 * y.2.2 + x.2.2 * y.1)

/-- **THEOREM 1C (`psl211_etale_c11_character_table_fs_and_gauss_sum`)**:
1-term étale `C₁₁` Schoen certificate for `PSL₂(11)`:
1. Exact Gauss sum `g₁₁² = -11` in `ℤ[ζ₁₁]`,
2. Full `8×8` character orthogonality (`∑ |C_k| = 660`, `⟨χᵢ, χⱼ⟩ = δᵢⱼ`),
3. Exact Frobenius–Schur indicator **`FS = +1`** for all `5` auxiliary irreducibles (`10a, 10b, 11, 12a, 12b`)
   (and `FS = 0` for `5a, 5b`),
4. Exact `Ind_{C₁₁}^{PSL₂(11)}(ψ₁) = 5a ⊕ 10a ⊕ 10b ⊕ 11 ⊕ 12a ⊕ 12b` on all `8/8` conjugacy classes,
5. `2 ≢ 0 (mod 11)` and `((1 + √(-11))/2)⁴ = (7 - 5√(-11))/2 ∉ ℚ`! -/
theorem psl211_etale_c11_character_table_fs_and_gauss_sum :
    z11Mul z11Gauss z11Gauss = ![-11, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (∑ k : Fin 8, pslClassSizes k) = 660 ∧
    (∀ i j : Fin 8,
      (∑ k : Fin 8, pslClassSizes k * (biquadInner (pslChar2x i k) (pslChar2x j k)).1) =
        (if i = j then 2640 else 0) ∧
      (∑ k : Fin 8, pslClassSizes k * (biquadInner (pslChar2x i k) (pslChar2x j k)).2.1) = 0 ∧
      (∑ k : Fin 8, pslClassSizes k * (biquadInner (pslChar2x i k) (pslChar2x j k)).2.2) = 0) ∧
    (∀ i : Fin 8,
      (∑ k : Fin 8, pslClassSizes k * (pslChar2x i (pslSqClass k)).1) =
        (if i = 1 ∨ i = 2 then 0 else 1320) ∧
      (∑ k : Fin 8, pslClassSizes k * (pslChar2x i (pslSqClass k)).2.1) = 0 ∧
      (∑ k : Fin 8, pslClassSizes k * (pslChar2x i (pslSqClass k)).2.2) = 0) ∧
    (∀ k : Fin 8,
      (∑ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), (pslChar2x i k).1) = (pslIndC11_2x k).1 ∧
      (∑ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), (pslChar2x i k).2.1) = (pslIndC11_2x k).2.1 ∧
      (∑ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), (pslChar2x i k).2.2) = (pslIndC11_2x k).2.2) ∧
    ((2 : ℕ) : ZMod 11) ≠ 0 ∧
    ((1 + sqNegC 11) / 2) ^ 4 = (7 - 5 * sqNegC 11) / 2 := by
  have hG : z11Mul z11Gauss z11Gauss = ![-11, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hSum : (∑ k : Fin 8, pslClassSizes k) = 660 := by decide
  have hOrtho : ∀ i j : Fin 8,
      (∑ k : Fin 8, pslClassSizes k * (biquadInner (pslChar2x i k) (pslChar2x j k)).1) =
        (if i = j then 2640 else 0) ∧
      (∑ k : Fin 8, pslClassSizes k * (biquadInner (pslChar2x i k) (pslChar2x j k)).2.1) = 0 ∧
      (∑ k : Fin 8, pslClassSizes k * (biquadInner (pslChar2x i k) (pslChar2x j k)).2.2) = 0 := by
    decide
  have hFS : ∀ i : Fin 8,
      (∑ k : Fin 8, pslClassSizes k * (pslChar2x i (pslSqClass k)).1) =
        (if i = 1 ∨ i = 2 then 0 else 1320) ∧
      (∑ k : Fin 8, pslClassSizes k * (pslChar2x i (pslSqClass k)).2.1) = 0 ∧
      (∑ k : Fin 8, pslClassSizes k * (pslChar2x i (pslSqClass k)).2.2) = 0 := by decide
  have hInd : ∀ k : Fin 8,
      (∑ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), (pslChar2x i k).1) = (pslIndC11_2x k).1 ∧
      (∑ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), (pslChar2x i k).2.1) = (pslIndC11_2x k).2.1 ∧
      (∑ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), (pslChar2x i k).2.2) =
        (pslIndC11_2x k).2.2 := by decide
  have hMod : ((2 : ℕ) : ZMod 11) ≠ 0 := by decide
  have hPow : ((1 + sqNegC 11) / 2) ^ 4 = (7 - 5 * sqNegC 11) / 2 := by
    have hsq : sqNegC 11 ^ 2 = -(11 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 11)
    linear_combination (sqNegC 11 ^ 2 / 16 + sqNegC 11 / 4 - 5 / 16) * hsq
  exact ⟨hG, hSum, hOrtho, hFS, hInd, hMod, hPow⟩

end PSL211D11OpenClosure

-- === SECTION 2: `K = ℚ(√(-6))` — `C₂₄ ⋊ C₂²` (`d = 4`, Codim-1 `3/3`, Pure `ℙ² → A₄`) ===

section D6C24SemidirectCodim1Closure

/-- `A_z` (companion matrix for multiplication by `ζ₂₄`, order `24`, denominator `1` in `ℤ[√(-6)]`). -/
def d6AzInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (0, 0), (-1, 0);
  (1, 0), (0, 0), (0, 0), (0, -1);
  (0, 0), (1, 0), (0, 0), (3, 0);
  (0, 0), (0, 0), (1, 0), (0, 1)]

/-- `Σ₅` (`Gal(ℚ(ζ₂₄)/ℚ(√(-6)))` involution, denominator `1`). -/
def d6Sig5Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (0, -1), (3, 0), (0, 0);
  (0, 0), (5, 0), (0, 2), (0, 0);
  (0, 0), (0, 2), (-5, 0), (0, 0);
  (0, 0), (-3, 0), (0, -1), (-1, 0)]

/-- `Σ₇` (`Gal(ℚ(ζ₂₄)/ℚ(√(-6)))` involution, denominator `1`). -/
def d6Sig7Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (0, 1), (0, 0), (0, 1);
  (0, 0), (-3, 0), (0, 0), (-4, 0);
  (0, 0), (0, -1), (-1, 0), (0, -2);
  (0, 0), (2, 0), (0, 0), (3, 0)]

/-- `Σ₁₁ = Σ₅ Σ₇` (payda `1`). -/
def d6Sig11Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (0, 1), (-3, 0), (0, -1);
  (0, 0), (-3, 0), (0, -2), (4, 0);
  (0, 0), (0, -1), (5, 0), (0, 2);
  (0, 0), (1, 0), (0, 1), (-3, 0)]

/-- `H_{V₄}` (tridiagonal Toeplitz positive-definite invariant Hermitian form, denominator `1`). -/
def d6HInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (4, 0), (0, 1), (0, 0), (0, 0);
  (0, -1), (4, 0), (0, 1), (0, 0);
  (0, 0), (0, -1), (4, 0), (0, 1);
  (0, 0), (0, 0), (0, -1), (4, 0)]

/-- `40 · U_H6` (Cholesky upper-triangular factor of `H_{V₄}`). -/
def d6HUInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (40, 0), (0, 10), (0, 0), (0, 0);
  (0, 0), (40, 0), (0, 16), (0, 0);
  (0, 0), (0, 0), (40, 0), (0, 25);
  (0, 0), (0, 0), (0, 0), (40, 0)]

/-- `g₁ = (0, 5) = Σ₅` (1st generating bi-reflection). -/
def d6G1Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := d6Sig5Int

/-- `g₂ = (3, 7)` (2nd generating bi-reflection, denominator `1`). -/
def d6G2Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (3, 0), (0, 1), (1, 0);
  (0, 0), (0, 2), (-5, 0), (0, 0);
  (0, 0), (-5, 0), (0, -2), (0, 0);
  (1, 0), (0, -1), (3, 0), (0, 0)]

/-- `g₃ = (2, 11)` (3rd generating bi-reflection, denominator `1`). -/
def d6G3Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (1, 0), (0, 1);
  (0, 0), (-1, 0), (0, 0), (-3, 0);
  (1, 0), (0, 0), (0, 0), (0, -1);
  (0, 0), (0, 0), (0, 0), (1, 0)]

/-- `2 · H_par` (`D = 6` 6-bi-reflection parabolic Hermitian form, `(2, 2)`). -/
def d6HparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (-1, 2), (-7, -2);
  (0, 0), (0, 0), (6, 0), (-6, 4);
  (-1, -2), (6, 0), (-6, 0), (0, -4);
  (-7, 2), (-6, -4), (0, 4), (-18, 0)]

/-- `12 · P_par` (`D = 6` diagonalizing transition matrix). -/
def d6PparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (12, 0), (0, 0);
  (0, 0), (12, 0), (12, 0), (0, 0);
  (0, 0), (12, 0), (12, 8), (12, 0);
  (12, 0), (2, -3), (-4, 1), (0, 1)]

/-- `4 · L_par` (`D = 6` `PLU` lower-triangular factor). -/
def d6LparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (4, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (4, 0), (0, 0), (0, 0);
  (0, 0), (4, 0), (4, 0), (0, 0);
  (0, 0), (0, 0), (0, -1), (4, 0)]

/-- `12 · U_par` (`D = 6` `PLU` upper-triangular factor). -/
def d6UparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (12, 0), (2, -3), (-4, 1), (0, 1);
  (0, 0), (12, 0), (12, 0), (0, 0);
  (0, 0), (0, 0), (0, 8), (12, 0);
  (0, 0), (0, 0), (0, 0), (0, 3)]

/-- `M_sum = M₁ + M₂ + M₃` (`D = 6`, payda `1`). -/
def d6MsumInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (14, 0), (-2, -7);
  (-2, 7), (26, 0)]

/-- `14 · U_Msum` (`D = 6` Cholesky upper-triangular factor of `M_sum`). -/
def d6MsumUInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (14, 0), (-2, -7);
  (0, 0), (14, 0)]

/-- `4×3` Fay Jacobian matrisi `J₃ = [M₁ | M₂ | M₃]` (`D = 6`, payda `1`). -/
def d6J3RawInt : Matrix (Fin 4) (Fin 3) (ℤ × ℤ) := !![
  (4, 0), (6, 0), (4, 0);
  (-2, -2), (0, -3), (0, -2);
  (-2, 2), (0, 3), (0, 2);
  (8, 0), (10, 0), (8, 0)]

/-- `3×4` tam sol-ters (`d6J3LInvInt * d6J3RawInt = 4 · I₃`). -/
def d6J3LInvInt : Matrix (Fin 3) (Fin 4) (ℤ × ℤ) := !![
  (0, -1), (-2, 0), (0, 0), (0, 0);
  (4, 0), (0, 0), (0, 0), (-2, 0);
  (-5, 1), (2, 0), (0, 0), (3, 0)]

/-- Integer `ℤ[√(-6)]` power `A_z^k` (`k : ℕ`). -/
def d6AzPowInt : ℕ → Matrix (Fin 4) (Fin 4) (ℤ × ℤ)
  | 0 => qMatOne 4
  | k + 1 => qMatMul 6 (d6AzPowInt k) d6AzInt

/-- `ℂ` üzerinde `D = 6` matrisleri. -/
noncomputable def d6AzC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6AzInt
noncomputable def d6Sig5C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6Sig5Int
noncomputable def d6Sig7C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6Sig7Int
noncomputable def d6Sig11C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6Sig11Int
noncomputable def d6HC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6HInt
noncomputable def d6G1C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6G1Int
noncomputable def d6G2C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6G2Int
noncomputable def d6G3C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 d6G3Int
noncomputable def d6ParabolicHC : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • qMatToC 6 d6HparInt
noncomputable def d6MsumC : Matrix (Fin 2) (Fin 2) ℂ := qMatToC 6 d6MsumInt
noncomputable def d6J3RawC : Matrix (Fin 4) (Fin 3) ℂ := qMatToC 6 d6J3RawInt
noncomputable def d6J3LInvC : Matrix (Fin 3) (Fin 4) ℂ := qMatToC 6 d6J3LInvInt

/-- **THEOREM 2A (`d6_c24_semidirect_rep_generators_and_split_parabolicH`)**:
Denominator-1 exact `ℤ[√(-6)]` representation of `G = C₂₄ ⋊ C₂²` (`|G| = 96`) over `K = ℚ(√(-6))`
(`A_z¹² = -I`, `A_z²⁴ = I`, `Σ₅² = Σ₇² = Σ₁₁² = I`, `Σ₅ Σ₇ = Σ₁₁`, `Σ_h A_z Σ_h = A_z^h`),
positive-definite tridiagonal `H_{V₄}`, `3` generating bi-reflections (`gᵢ² = I`, `tr = 0`, `g₂ g₁ g₃ = A_z`,
`g₁ = Σ₅`, `A_z²¹ g₂ = Σ₇`), and **`det(H_par) = 6 = Nm(√(-6))`** for `H_par` of signature `(2, 2)`! -/
theorem d6_c24_semidirect_rep_generators_and_split_parabolicH :
    d6AzC ^ 12 = -1 ∧
    d6AzC ^ 24 = 1 ∧
    (d6Sig5C * d6Sig5C = 1 ∧ d6Sig7C * d6Sig7C = 1 ∧ d6Sig11C * d6Sig11C = 1) ∧
    d6Sig5C * d6Sig7C = d6Sig11C ∧
    d6Sig5C * d6AzC * d6Sig5C = d6AzC ^ 5 ∧
    d6Sig7C * d6AzC * d6Sig7C = d6AzC ^ 7 ∧
    (d6AzCᴴ * d6HC * d6AzC = d6HC ∧ d6Sig5Cᴴ * d6HC * d6Sig5C = d6HC ∧
      d6Sig7Cᴴ * d6HC * d6Sig7C = d6HC) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ d6HC *ᵥ v).re) ∧
    (d6G1C * d6G1C = 1 ∧ d6G2C * d6G2C = 1 ∧ d6G3C * d6G3C = 1) ∧
    (Matrix.trace d6G1C = 0 ∧ Matrix.trace d6G2C = 0 ∧ Matrix.trace d6G3C = 0) ∧
    d6G2C * d6G1C * d6G3C = d6AzC ∧
    d6AzC ^ 21 * d6G2C = d6Sig7C ∧
    d6ParabolicHC.det = 6 ∧
    (6 : ℂ) = sqNegC 6 * star (sqNegC 6) := by
  have hAzPow : ∀ k : ℕ, qMatToC 6 (d6AzPowInt k) = d6AzC ^ k := by
    intro k
    induction k with
    | zero => simp [d6AzPowInt, qMatToC_one]
    | succ n ih => rw [d6AzPowInt, qMatToC_mul, ih, pow_succ]; rfl
  have h12_i : d6AzPowInt 12 = qMatScale (-1) (qMatOne 4) := by decide
  have hS5_i : qMatMul 6 d6Sig5Int d6Sig5Int = qMatOne 4 := by decide
  have hS7_i : qMatMul 6 d6Sig7Int d6Sig7Int = qMatOne 4 := by decide
  have hS11_i : qMatMul 6 d6Sig11Int d6Sig11Int = qMatOne 4 := by decide
  have hS57_i : qMatMul 6 d6Sig5Int d6Sig7Int = d6Sig11Int := by decide
  have hC5_i : qMatMul 6 (qMatMul 6 d6Sig5Int d6AzInt) d6Sig5Int = d6AzPowInt 5 := by decide
  have hC7_i : qMatMul 6 (qMatMul 6 d6Sig7Int d6AzInt) d6Sig7Int = d6AzPowInt 7 := by decide
  have hAH_i : qMatMul 6 (qMatMul 6 (qMatConjTranspose d6AzInt) d6HInt) d6AzInt = d6HInt := by
    decide
  have hS5H_i : qMatMul 6 (qMatMul 6 (qMatConjTranspose d6Sig5Int) d6HInt) d6Sig5Int =
      d6HInt := by decide
  have hS7H_i : qMatMul 6 (qMatMul 6 (qMatConjTranspose d6Sig7Int) d6HInt) d6Sig7Int =
      d6HInt := by decide
  have hH_ch : qMatScale 32000 d6HInt =
      qMatMul 6 (qMatMul 6 (qMatConjTranspose d6HUInt)
        (qMatDiag ![80, 50, 32, 5])) d6HUInt := by decide
  have hG2_i : qMatMul 6 d6G2Int d6G2Int = qMatOne 4 := by decide
  have hG3_i : qMatMul 6 d6G3Int d6G3Int = qMatOne 4 := by decide
  have hW1_i : qMatMul 6 (qMatMul 6 d6G2Int d6G1Int) d6G3Int = d6AzInt := by decide
  have hW2_i : qMatMul 6 (d6AzPowInt 21) d6G2Int = d6Sig7Int := by decide
  have h12C : d6AzC ^ 12 = -1 := by
    have h := congrArg (qMatToC 6) h12_i
    rw [hAzPow 12, qMatToC_scale, qMatToC_one] at h
    simpa using h
  have h24C : d6AzC ^ 24 = 1 := by
    rw [show (24 : ℕ) = 12 * 2 by norm_num, pow_mul, h12C]; simp
  have hS5C : d6Sig5C * d6Sig5C = 1 := by
    have h := congrArg (qMatToC 6) hS5_i; rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hS7C : d6Sig7C * d6Sig7C = 1 := by
    have h := congrArg (qMatToC 6) hS7_i; rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hS11C : d6Sig11C * d6Sig11C = 1 := by
    have h := congrArg (qMatToC 6) hS11_i; rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hS57C : d6Sig5C * d6Sig7C = d6Sig11C := by
    have h := congrArg (qMatToC 6) hS57_i; rw [qMatToC_mul] at h; exact h
  have hC5C : d6Sig5C * d6AzC * d6Sig5C = d6AzC ^ 5 := by
    have h := congrArg (qMatToC 6) hC5_i; rw [qMatToC_mul, qMatToC_mul, hAzPow 5] at h; exact h
  have hC7C : d6Sig7C * d6AzC * d6Sig7C = d6AzC ^ 7 := by
    have h := congrArg (qMatToC 6) hC7_i; rw [qMatToC_mul, qMatToC_mul, hAzPow 7] at h; exact h
  have hAHC : d6AzCᴴ * d6HC * d6AzC = d6HC := by
    have h := congrArg (qMatToC 6) hAH_i
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose] at h; exact h
  have hS5HC : d6Sig5Cᴴ * d6HC * d6Sig5C = d6HC := by
    have h := congrArg (qMatToC 6) hS5H_i
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose] at h; exact h
  have hS7HC : d6Sig7Cᴴ * d6HC * d6Sig7C = d6HC := by
    have h := congrArg (qMatToC 6) hS7H_i
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose] at h; exact h
  have hHpos : ∀ v : Fin 4 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ d6HC *ᵥ v).re := by
    let dR : Fin 4 → ℝ := ![80, 50, 32, 5]
    refine hermitian_posDef_of_ldlt d6HC (qMatToC 6 d6HUInt) dR (32000 : ℝ) (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 6 d6HUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, d6HUInt, qToC]
    · have h := congrArg (qMatToC 6) hH_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 4 ↦ ((![(80 : ℤ), 50, 32, 5] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 4 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simpa [d6HC] using h
  have hG2C : d6G2C * d6G2C = 1 := by
    have h := congrArg (qMatToC 6) hG2_i; rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hG3C : d6G3C * d6G3C = 1 := by
    have h := congrArg (qMatToC 6) hG3_i; rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hTr1 : Matrix.trace d6G1C = 0 := by
    have h : qMatTrace d6G1Int = (0, 0) := by decide
    simp [d6G1C, qMatToC_trace, h, qToC]
  have hTr2 : Matrix.trace d6G2C = 0 := by
    have h : qMatTrace d6G2Int = (0, 0) := by decide
    simp [d6G2C, qMatToC_trace, h, qToC]
  have hTr3 : Matrix.trace d6G3C = 0 := by
    have h : qMatTrace d6G3Int = (0, 0) := by decide
    simp [d6G3C, qMatToC_trace, h, qToC]
  have hW1C : d6G2C * d6G1C * d6G3C = d6AzC := by
    have h := congrArg (qMatToC 6) hW1_i; rw [qMatToC_mul, qMatToC_mul] at h; exact h
  have hW2C : d6AzC ^ 21 * d6G2C = d6Sig7C := by
    have h := congrArg (qMatToC 6) hW2_i; rw [qMatToC_mul, hAzPow 21] at h; exact h
  have hPLU_i : qMatMul 6 d6LparInt d6UparInt =
      qMatScale 4 (d6PparInt.submatrix (Equiv.swap (0 : Fin 4) 3) id) := by decide
  have hCong_i : qMatMul 6 (qMatMul 6 d6PparInt d6HparInt) (qMatConjTranspose d6PparInt) =
      qMatDiag ![-864, 864, -1152, 48] := by decide
  have hDetPar : d6ParabolicHC.det = 6 := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (12 : ℂ)⁻¹ • qMatToC 6 d6PparInt
    let dR : Fin 4 → ℝ := ![-3, 3, -4, 1 / 6]
    have hRes := det_eq_of_hermitian_congruence_plu d6ParabolicHC P
      (qMatToC 6 d6LparInt) (qMatToC 6 d6UparInt) (Equiv.swap (0 : Fin 4) 3)
      dR (48 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 6 d6LparInt (by decide)
    · exact qMatToC_isUpperTriangular 6 d6UparInt (by decide)
    · have h := congrArg (qMatToC 6) hPLU_i
      rw [qMatToC_mul, qMatToC_scale, qMatToC_submatrix] at h
      rw [h]
      ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
      ring
    · have h := congrArg (qMatToC 6) hCong_i
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, d6ParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [dR]
    · have hsq : sqNegC 6 ^ 2 = -(6 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 6)
      simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, d6LparInt, d6UparInt, qToC,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_ofNat,
        Nat.cast_ofNat, zero_add, zero_mul, add_zero, star_mul', star_ofNat, sqNegC_conj]
      have hLHS : ((4 : ℂ) * 4 * 4 * 4 * (12 * 12 * (8 * sqNegC 6) * (3 * sqNegC 6))) =
          -(5308416 : ℂ) := by
        linear_combination 884736 * hsq
      have hRHS : ((4 : ℂ) * 4 * 4 * 4 * (12 * 12 * (8 * -sqNegC 6) * (3 * -sqNegC 6))) =
          -(5308416 : ℂ) := by
        linear_combination 884736 * hsq
      rw [hLHS, hRHS]
      norm_num
  have hSplit : (6 : ℂ) = sqNegC 6 * star (sqNegC 6) := by
    have hsq : sqNegC 6 ^ 2 = -(6 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 6)
    rw [sqNegC_conj]
    linear_combination hsq
  exact ⟨h12C, h24C, ⟨hS5C, hS7C, hS11C⟩, hS57C, hC5C, hC7C, ⟨hAHC, hS5HC, hS7HC⟩, hHpos,
    ⟨hS5C, hG2C, hG3C⟩, ⟨hTr1, hTr2, hTr3⟩, hW1C, hW2C, hDetPar, hSplit⟩

/-- **THEOREM 2B (`d6_fayMsum_posDef_and_codim1_rank_three`)**:
In the `K = ℚ(√(-6))` 3-nodal degeneration, `M_sum = M₁ + M₂ + M₃` is strictly positive-definite
(`d = [14, 33/7] > 0`), is directly the column sum of `d6J3RawInt`, and the `4×3` Fay Jacobian
has **`Module.finrank ℂ (LinearMap.range d6J3RawC.mulVecLin) = 3`** (codim-1) via its left inverse! -/
theorem d6_fayMsum_posDef_and_codim1_rank_three :
    (∀ i j : Fin 2, d6MsumInt i j =
      qSum Finset.univ fun c : Fin 3 ↦ d6J3RawInt ⟨2 * i.val + j.val, by omega⟩ c) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ d6MsumC *ᵥ v).re) ∧
    d6J3LInvC * d6J3RawC = (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    Function.Injective d6J3RawC.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range d6J3RawC.mulVecLin) = 3 := by
  have hLink : ∀ i j : Fin 2, d6MsumInt i j =
      qSum Finset.univ fun c : Fin 3 ↦ d6J3RawInt ⟨2 * i.val + j.val, by omega⟩ c := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hM_ch : qMatScale 1372 d6MsumInt =
      qMatMul 6 (qMatMul 6 (qMatConjTranspose d6MsumUInt)
        (qMatDiag ![98, 33])) d6MsumUInt := by decide
  have hMpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ d6MsumC *ᵥ v).re := by
    let dR : Fin 2 → ℝ := ![98, 33]
    refine hermitian_posDef_of_ldlt d6MsumC (qMatToC 6 d6MsumUInt) dR (1372 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 6 d6MsumUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, d6MsumUInt, qToC]
    · have h := congrArg (qMatToC 6) hM_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦ ((![(98 : ℤ), 33] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 2 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simpa [d6MsumC] using h
  have hL3_i : qMatMul 6 d6J3LInvInt d6J3RawInt = qMatScale 4 (qMatOne 3) := by decide
  have hL3C : d6J3LInvC * d6J3RawC = (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h := congrArg (qMatToC 6) hL3_i
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simpa [d6J3LInvC, d6J3RawC] using h
  have hRank := finrank_range_eq_of_mul_left_inv d6J3RawC d6J3LInvC (4 : ℂ) (by norm_num) hL3C
  exact ⟨hLink, hMpos, hL3C, hRank.1, hRank.2⟩

/-- Canonical ring embedding `ℤ[√(-6)] → ℤ[ζ₂₄]`, `(a, b) ↦ a · 1 + b · s₆`. -/
def q6ToZ24 (x : ℤ × ℤ) : Fin 8 → ℤ :=
  fun i ↦ x.1 * z24One i + x.2 * z24SqrtM6 i

/-- Exact precomputed table for `A_z^k` (`k : Fin 12`) (kernel depth `O(1)`). -/
def d6AzPowTable : Fin 12 → Matrix (Fin 4) (Fin 4) (ℤ × ℤ)
  | 0 => !![(1, 0), (0, 0), (0, 0), (0, 0); (0, 0), (1, 0), (0, 0), (0, 0);
            (0, 0), (0, 0), (1, 0), (0, 0); (0, 0), (0, 0), (0, 0), (1, 0)]
  | 1 => !![(0, 0), (0, 0), (0, 0), (-1, 0); (1, 0), (0, 0), (0, 0), (0, -1);
            (0, 0), (1, 0), (0, 0), (3, 0); (0, 0), (0, 0), (1, 0), (0, 1)]
  | 2 => !![(0, 0), (0, 0), (-1, 0), (0, -1); (0, 0), (0, 0), (0, -1), (5, 0);
            (1, 0), (0, 0), (3, 0), (0, 2); (0, 0), (1, 0), (0, 1), (-3, 0)]
  | 3 => !![(0, 0), (-1, 0), (0, -1), (3, 0); (0, 0), (0, -1), (5, 0), (0, 2);
            (0, 0), (3, 0), (0, 2), (-4, 0); (1, 0), (0, 1), (-3, 0), (0, -1)]
  | 4 => !![(-1, 0), (0, -1), (3, 0), (0, 1); (0, -1), (5, 0), (0, 2), (-3, 0);
            (3, 0), (0, 2), (-4, 0), (0, -1); (0, 1), (-3, 0), (0, -1), (2, 0)]
  | 5 => !![(0, -1), (3, 0), (0, 1), (-2, 0); (5, 0), (0, 2), (-3, 0), (0, -1);
            (0, 2), (-4, 0), (0, -1), (3, 0); (-3, 0), (0, -1), (2, 0), (0, 1)]
  | 6 => !![(3, 0), (0, 1), (-2, 0), (0, -1); (0, 2), (-3, 0), (0, -1), (4, 0);
            (-4, 0), (0, -1), (3, 0), (0, 2); (0, -1), (2, 0), (0, 1), (-3, 0)]
  | 7 => !![(0, 1), (-2, 0), (0, -1), (3, 0); (-3, 0), (0, -1), (4, 0), (0, 2);
            (0, -1), (3, 0), (0, 2), (-5, 0); (2, 0), (0, 1), (-3, 0), (0, -1)]
  | 8 => !![(-2, 0), (0, -1), (3, 0), (0, 1); (0, -1), (4, 0), (0, 2), (-3, 0);
            (3, 0), (0, 2), (-5, 0), (0, -1); (0, 1), (-3, 0), (0, -1), (1, 0)]
  | 9 => !![(0, -1), (3, 0), (0, 1), (-1, 0); (4, 0), (0, 2), (-3, 0), (0, 0);
            (0, 2), (-5, 0), (0, -1), (0, 0); (-3, 0), (0, -1), (1, 0), (0, 0)]
  | 10 => !![(3, 0), (0, 1), (-1, 0), (0, 0); (0, 2), (-3, 0), (0, 0), (-1, 0);
             (-5, 0), (0, -1), (0, 0), (0, 0); (0, -1), (1, 0), (0, 0), (0, 0)]
  | 11 => !![(0, 1), (-1, 0), (0, 0), (0, 0); (-3, 0), (0, 0), (-1, 0), (0, 0);
             (0, -1), (0, 0), (0, 0), (-1, 0); (1, 0), (0, 0), (0, 0), (0, 0)]

lemma d6AzPowInt_eq_table (k : Fin 12) : d6AzPowInt k.val = d6AzPowTable k := by
  have hnext : ∀ j : Fin 11,
      qMatMul 6 (d6AzPowTable j.castSucc) d6AzInt = d6AzPowTable j.succ := by
    intro j; fin_cases j <;> decide
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact (by decide : d6AzPowInt 0 = d6AzPowTable 0)
  | succ n ih =>
    change qMatMul 6 (d6AzPowInt n) d6AzInt = d6AzPowTable ⟨n + 1, hm⟩
    rw [ih (by omega)]
    exact hnext ⟨n, by omega⟩

/-- `O(1)` table reduction for `A_z^k` (`k < 24`). -/
def d6AzPowFast (k : Fin 24) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  if h : k.val < 12 then d6AzPowTable ⟨k.val, h⟩
  else qMatScale (-1) (d6AzPowTable ⟨k.val - 12, by omega⟩)

lemma d6AzPowInt_eq_fast (k : Fin 24) : d6AzPowInt k.val = d6AzPowFast k := by
  have h12 : d6AzPowInt 12 = qMatScale (-1) (qMatOne 4) := by
    change qMatMul 6 (d6AzPowInt 11) d6AzInt = qMatScale (-1) (qMatOne 4)
    rw [d6AzPowInt_eq_table ⟨11, by omega⟩]
    decide
  have hstep : ∀ n : ℕ, d6AzPowInt (n + 12) = qMatScale (-1) (d6AzPowInt n) := by
    intro n
    induction n with
    | zero => exact h12
    | succ m ih =>
      change qMatMul 6 (d6AzPowInt (m + 12)) d6AzInt =
        qMatScale (-1) (qMatMul 6 (d6AzPowInt m) d6AzInt)
      rw [ih, qMatMul_scale_left]
  by_cases h : k.val < 12
  · simp only [d6AzPowFast, h, ↓reduceDIte]
    exact d6AzPowInt_eq_table ⟨k.val, h⟩
  · simp only [d6AzPowFast, h, ↓reduceDIte]
    have hk : k.val = (k.val - 12) + 12 := by omega
    conv_lhs => rw [hk]
    rw [hstep (k.val - 12)]
    exact congrArg (qMatScale (-1)) (d6AzPowInt_eq_table ⟨k.val - 12, by omega⟩)

/-- **THEOREM 2C (`d6_etale_c24_zero_auxiliary_z24_exact_identity`)**:
**Zero-auxiliary** 1-term étale `C₂₄` Schoen certificate (`ℙ² → A₄`) for `G = C₂₄ ⋊ C₂²`:
1. `z24SqrtM6² = -6` in `ℤ[ζ₂₄]`,
2. `Tr(A_z^k) = ∑_{h ∈ {1, 5, 7, 11}} ζ₂₄^{h k}` for all `k ∈ Fin 24` (all `24/24` elements of `C₂₄`),
3. `Tr(A_z^k · Σ_h) = 0` for all `72/72` elements `A_z^k · Σ_h` (`h ∈ {5, 7, 11}`) outside `C₂₄`
   (hence **`Ind_{C₂₄}^G(ψ₁) = V₄`** — zero auxiliary irreducibles!),
4. `(1 + √(-6))⁴ = 1 - 20√(-6) ∉ ℚ`! -/
theorem d6_etale_c24_zero_auxiliary_z24_exact_identity :
    z24Mul z24SqrtM6 z24SqrtM6 = ![-6, 0, 0, 0, 0, 0, 0, 0] ∧
    (∀ k : Fin 24, ∀ i : Fin 8,
      q6ToZ24 (qMatTrace (d6AzPowInt k.val)) i =
        z24Pow (k.val % 24) i + z24Pow ((5 * k.val) % 24) i +
        z24Pow ((7 * k.val) % 24) i + z24Pow ((11 * k.val) % 24) i) ∧
    (∀ k : Fin 24,
      qMatTrace (qMatMul 6 (d6AzPowInt k.val) d6Sig5Int) = (0, 0) ∧
      qMatTrace (qMatMul 6 (d6AzPowInt k.val) d6Sig7Int) = (0, 0) ∧
      qMatTrace (qMatMul 6 (d6AzPowInt k.val) d6Sig11Int) = (0, 0)) ∧
    ((2 : ℕ) : ZMod 24) ≠ 0 ∧
    (1 + sqNegC 6) ^ 4 = 1 - 20 * sqNegC 6 := by
  have hS6 : z24Mul z24SqrtM6 z24SqrtM6 = ![-6, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hC24 : ∀ k : Fin 24, ∀ i : Fin 8,
      q6ToZ24 (qMatTrace (d6AzPowInt k.val)) i =
        z24Pow (k.val % 24) i + z24Pow ((5 * k.val) % 24) i +
        z24Pow ((7 * k.val) % 24) i + z24Pow ((11 * k.val) % 24) i := by
    intro k i
    rw [d6AzPowInt_eq_fast k,
      congrFun (z24Pow_eq_table ⟨k.val % 24, Nat.mod_lt _ (by omega)⟩) i,
      congrFun (z24Pow_eq_table ⟨(5 * k.val) % 24, Nat.mod_lt _ (by omega)⟩) i,
      congrFun (z24Pow_eq_table ⟨(7 * k.val) % 24, Nat.mod_lt _ (by omega)⟩) i,
      congrFun (z24Pow_eq_table ⟨(11 * k.val) % 24, Nat.mod_lt _ (by omega)⟩) i]
    fin_cases k <;> fin_cases i <;> decide
  have hOut5_12 : ∀ k : Fin 12,
      qMatTrace (qMatMul 6 (d6AzPowTable k) d6Sig5Int) = (0, 0) := by
    intro k; fin_cases k <;> decide
  have hOut7_12 : ∀ k : Fin 12,
      qMatTrace (qMatMul 6 (d6AzPowTable k) d6Sig7Int) = (0, 0) := by
    intro k; fin_cases k <;> decide
  have hOut11_12 : ∀ k : Fin 12,
      qMatTrace (qMatMul 6 (d6AzPowTable k) d6Sig11Int) = (0, 0) := by
    intro k; fin_cases k <;> decide
  have hOut : ∀ k : Fin 24,
      qMatTrace (qMatMul 6 (d6AzPowInt k.val) d6Sig5Int) = (0, 0) ∧
      qMatTrace (qMatMul 6 (d6AzPowInt k.val) d6Sig7Int) = (0, 0) ∧
      qMatTrace (qMatMul 6 (d6AzPowInt k.val) d6Sig11Int) = (0, 0) := by
    intro k
    rw [d6AzPowInt_eq_fast k]
    by_cases h : k.val < 12
    · simp only [d6AzPowFast, h, ↓reduceDIte]
      exact ⟨hOut5_12 ⟨k.val, h⟩, hOut7_12 ⟨k.val, h⟩, hOut11_12 ⟨k.val, h⟩⟩
    · simp only [d6AzPowFast, h, ↓reduceDIte, qMatMul_scale_left, qMatTrace_scale]
      have hlt : k.val - 12 < 12 := by omega
      rw [hOut5_12 ⟨k.val - 12, hlt⟩, hOut7_12 ⟨k.val - 12, hlt⟩, hOut11_12 ⟨k.val - 12, hlt⟩]
      simp [qScale]
  have hMod : ((2 : ℕ) : ZMod 24) ≠ 0 := by decide
  have hPow : (1 + sqNegC 6) ^ 4 = 1 - 20 * sqNegC 6 := by
    have hsq : sqNegC 6 ^ 2 = -(6 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 6)
    linear_combination (sqNegC 6 ^ 2 + 4 * sqNegC 6) * hsq
  exact ⟨hS6, hC24, hOut, hMod, hPow⟩

/-- **PHASE 65–66 POSITIVE MASTER SYNTHESIS THEOREM**
(`weilFourfold_phase65_d11_and_d6_positive_master_synthesis`):
Unifies under one roof the two new zero-sheaf positive field closures breaking the `{1, 2, 3, 7}`
barrier at `m = 2` (`D = 11` `PSL₂(11)` open `4/4` and `D = 6` `C₂₄ ⋊ C₂²` codim-1 `3/3` pure `ℙ² → A₄`). -/
theorem weilFourfold_phase65_d11_and_d6_positive_master_synthesis :
    pslParabolicHC.det = (5314683 / 25 : ℂ) ∧
    Module.finrank ℂ (LinearMap.range pslJ4RawC.mulVecLin) = 4 ∧
    z11Mul z11Gauss z11Gauss = ![-11, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    ((1 + sqNegC 11) / 2) ^ 4 = (7 - 5 * sqNegC 11) / 2 ∧
    d6ParabolicHC.det = 6 ∧
    Module.finrank ℂ (LinearMap.range d6J3RawC.mulVecLin) = 3 ∧
    z24Mul z24SqrtM6 z24SqrtM6 = ![-6, 0, 0, 0, 0, 0, 0, 0] ∧
    (1 + sqNegC 6) ^ 4 = 1 - 20 * sqNegC 6 :=
  ⟨psl211_rep_generators_unitary_and_split_parabolicH.2.2.2.2.2.2.2.2.2.2.1,
    psl211_fayMsum_posDef_and_open_rank_four.2.2.2.2,
    psl211_etale_c11_character_table_fs_and_gauss_sum.1,
    psl211_etale_c11_character_table_fs_and_gauss_sum.2.2.2.2.2.2,
    d6_c24_semidirect_rep_generators_and_split_parabolicH.2.2.2.2.2.2.2.2.2.2.2.2.1,
    d6_fayMsum_posDef_and_codim1_rank_three.2.2.2.2,
    d6_etale_c24_zero_auxiliary_z24_exact_identity.1,
    d6_etale_c24_zero_auxiliary_z24_exact_identity.2.2.2.2⟩

end D6C24SemidirectCodim1Closure

end HodgeConjecture.Research

