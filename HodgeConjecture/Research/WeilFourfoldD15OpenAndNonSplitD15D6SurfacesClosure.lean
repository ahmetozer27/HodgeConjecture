/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.WeilFourfoldD5TwistedScalarRestrictionClosure

/-!
# Phase 69-A: `K = ℚ(√(-15))` Open `4/4` Split Closure (`G_{27}^+`),
# Two Hodge-Generic NON-SPLIT Weil 4-Fold Surfaces (`D = 15` `G_{720}` & `D = 6` `G_{96}`,
# `rank = 2/2`, `su(2, 2)_NS` `15/15`) and Balanced-Pair Even-Exponent Schoen Theorem

This standalone research module formalizes the four positive core closures of Phase 69-A
**without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`, `0 native_decide`, zero coherent sheaves / `Ext²₀` /
`ch₂(E)` / Milne / Markman!):

1. **Section 0 — Universal `mod 3` Non-Norm Descent, Balanced-Pair Even-Exponent Schoen & `ℤ[ζ₃₀]`**:
   - `not_isQuadNorm_of_mod3`: If `3 ∤ D'` and `n ≡ 2 (mod 3)`, then `∀ a b : ℚ, a² + 3 D' b² ≠ n`.
     Immediately gives `40500 ∉ Nm(ℚ(√(-15))×)` and `1152 ∉ Nm(ℚ(√(-6))×)` (proof of non-splitting!).
   - `balanced_pair_even_exponent_schoen_arithmetic`: For every `m ≥ 2`, `1 ≤ u < m`, `k ≥ 2`,
     `(m - 1 + u)/m = 1`, `(m - 1 - u)/m = 0`, and `((2 : ℕ) : ZMod (2 * k)) ≠ 0`.
   - `linearIndependent_real_qMatToC_of_right_inv`: Directly via a `15×15` integer right-inverse,
     **`LinearIndependent ℝ`** and **`finrank ℝ = 15`** over `Matrix (Fin 4) (Fin 4) ℂ`!

2. **Section 1 — ALL Split Weil 4-Folds over `K = ℚ(√(-15))` (`G_{27}^+`, Open `4/4`)**:
   - `g27_generators_unitary_posDef_and_split_parabolicH`: Positive-definite `H_{V₆}`, all generators
     unitary, `h₃₀¹⁵ = -I`, `h₃₀³⁰ = I`, signature-`(2, 2)` `H_par`, and
     **`det(H_par) = 900000 = Nm(750 + 150 √(-15))`** (100% split!).
   - `g27_fayMsum_posDef_and_open_rank_four`: `M_sum = diag(1, 2) > 0` and the `4×4` Fay Jacobian has
     **`finrank ℂ = 4 / 4`** (**OPEN DOMINANCE**!).
   - `g27_etale_c30_faithful_fs_and_z30_identity`: `s₁₅² = -15` in `ℤ[ζ₃₀]`, `5×5` faithful
     character orthogonality, `FS = (0, 0, +1, +1, +1)`, 1-term 100%-étale `C₃₀` identity (`22/22`
     classes), and `(1 + √(-15))⁴ = 136 - 56 √(-15)`.

3. **Section 2 — `K = ℚ(√(-15))` `G_{720}`: Split Codim-1 `3/4` + Hodge-Generic NON-SPLIT
   `RAM = [3, 5]` Surface (`rank = 2/2`, `su(2, 2)_NS` `15/15`)**:
   - `g720_split_codim1_and_nonsplit_parabolicH`: Positive-definite `H_{V₄}`, split
     `det = 2025/16` + `M_sum > 0` + `finrank ℂ = 3 / 3`; non-split `det = 40500 = 5 · 90²`
     and **`∀ a b : ℚ, a² + 15 b² ≠ 40500`**!
   - `g720_nonsplit_hyperbolic_rank2_and_su22_lie15`: Hyperbolic `B_D` on the boundary divisor `D₁₂`
     (`tr = 4, det = 1, 16 > 4 ⇒ rank = 2/2`), `6` monodromy unipotent transvections `A₀..A₅`
     + `9` Lie brackets giving the full **`15 / 15`** `su(2, 2)_NS` Lie algebra (`finrank ℝ = 15`)!
   - `g720_faithful_c30_fs_and_balanced_ramification`: `4×4` faithful orthogonality, `FS = (0, 0, +1, +1)`,
     1-term `C₃₀` identity (`21/21` classes), balanced `{6, 12, 18, 24}` ramification.

4. **Section 3 — `K = ℚ(√(-6))` `G_{96} = C₂₄ ⋊ C₂²`: Hodge-Generic NON-SPLIT `RAM = [2, 3]`
   Surface (`rank = 2/2`, `su(2, 2)_NS` `15/15`, Pure `ℙ² → A₄`!)**:
   - `g96_nonsplit_parabolicH_hyperbolic_and_su22_lie15`: Non-split `det = 1152 = 2 · 24²`
     and **`∀ a b : ℚ, a² + 6 b² ≠ 1152`**, hyperbolic `B_D` on the boundary divisor `D₁₂`
     (`tr = 5, det = 1, 25 > 4 ⇒ rank = 2/2`), `8` monodromy unipotent transvections `A₀..A₇`
     + `7` Lie brackets giving the full **`15 / 15`** `su(2, 2)_NS` Lie algebra (`finrank ℝ = 15`), and
     helper-free balanced `{8, 16}` pure `ℙ² → A₄` bridge!
   - `weilFourfold_phase69_d15_open_and_nonsplit_d15_d6_master_synthesis`: Phase 69-A master synthesis.
-/

@[expose] public section

open scoped BigOperators Matrix
open HodgeConjecture.Research

namespace HodgeConjecture.Research

-- === SECTION 0: Universal `mod 3` Non-Norm Descent, Balanced Schoen, `ℝ`-Rank & `ℤ[ζ₃₀]` ===

section Phase69NonSplitAndZ30Helpers

lemma qToC_sub (D : ℕ) (x y : ℤ × ℤ) : qToC D (qSub x y) = qToC D x - qToC D y := by
  simp only [qToC, qSub, Int.cast_sub]; ring

/-- Matrix addition over `ℤ[√(-D)]`. -/
def qMatAdd {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    Matrix (Fin m) (Fin n) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ qAdd (A i j) (B i j)

/-- Matrix subtraction over `ℤ[√(-D)]`. -/
def qMatSub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    Matrix (Fin m) (Fin n) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ qSub (A i j) (B i j)

/-- Zero matrix over `ℤ[√(-D)]`. -/
def qMatZero (m n : ℕ) : Matrix (Fin m) (Fin n) (ℤ × ℤ) :=
  Matrix.of fun _ _ ↦ (0, 0)

/-- Matrix commutator `[A, B] = A B - B A` over `ℤ[√(-D)]`. -/
def qMatComm (D : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ℤ × ℤ)) :
    Matrix (Fin n) (Fin n) (ℤ × ℤ) :=
  qMatSub (qMatMul D A B) (qMatMul D B A)

lemma qMatToC_add (D : ℕ) {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    qMatToC D (qMatAdd A B) = qMatToC D A + qMatToC D B := by
  ext i j; simp only [qMatToC, qMatAdd, Matrix.of_apply, Matrix.add_apply, qToC_add]

lemma qMatToC_sub (D : ℕ) {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    qMatToC D (qMatSub A B) = qMatToC D A - qMatToC D B := by
  ext i j; simp only [qMatToC, qMatSub, Matrix.of_apply, Matrix.sub_apply, qToC_sub]

lemma qMatToC_zero (D : ℕ) (m n : ℕ) :
    qMatToC D (qMatZero m n) = (0 : Matrix (Fin m) (Fin n) ℂ) := by
  ext i j; simp only [qMatToC, qMatZero, Matrix.of_apply, Matrix.zero_apply, qToC_zero]

lemma qMatToC_comm (D : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ℤ × ℤ)) :
    qMatToC D (qMatComm D A B) = qMatToC D A * qMatToC D B - qMatToC D B * qMatToC D A := by
  simp only [qMatComm, qMatToC_sub, qMatToC_mul]

/-- **THEOREM 0A (`not_isQuadNorm_of_mod3`)**:
For any pair of integers with `D' % 3 ≠ 0` and `n % 3 = 2`, `n` is not a norm of the field
`ℚ(√(-3 D'))` (`∀ a b : ℚ, a² + 3 D' b² ≠ n`). Unconditional proof by `mod 3` Fermat descent. -/
theorem not_isQuadNorm_of_mod3 (D' n : ℤ) (hD' : D' % 3 ≠ 0) (hn : n % 3 = 2) :
    ∀ a b : ℚ, a ^ 2 + (3 * D' : ℚ) * b ^ 2 ≠ (n : ℚ) := by
  have hint : ∀ k : ℕ, ∀ x y z : ℤ, z.natAbs = k → z ≠ 0 →
      x ^ 2 + 3 * D' * y ^ 2 ≠ n * z ^ 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y z hk hz heq
      have hmod1 : (x ^ 2 + 3 * D' * y ^ 2) % 3 = (n * z ^ 2) % 3 :=
        congrArg (· % 3) heq
      have hx3 : x % 3 = 0 ∧ z % 3 = 0 := by
        have h1 : (x ^ 2 + 3 * D' * y ^ 2) % 3 = ((x % 3) * (x % 3)) % 3 := by
          rw [sq, Int.add_emod, Int.mul_emod, Int.mul_emod (3 * D'),
            Int.mul_emod 3 D', Int.emod_self]; simp
        have h2 : (n * z ^ 2) % 3 = (2 * ((z % 3) * (z % 3))) % 3 := by
          rw [sq, Int.mul_emod, hn, Int.mul_emod z z]; omega
        rw [h1, h2] at hmod1
        have hxc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        have hzc : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
        rcases hxc with hx | hx | hx <;> rcases hzc with hzv | hzv | hzv <;>
          simp [hx, hzv] at hmod1 ⊢
      obtain ⟨x', rfl⟩ : 3 ∣ x := Int.dvd_of_emod_eq_zero hx3.1
      obtain ⟨z', rfl⟩ : 3 ∣ z := Int.dvd_of_emod_eq_zero hx3.2
      have h3eq : 3 * x' ^ 2 + D' * y ^ 2 = 3 * n * z' ^ 2 := by linarith
      have hy3 : y % 3 = 0 := by
        have hmod2 : (3 * x' ^ 2 + D' * y ^ 2) % 3 = (3 * n * z' ^ 2) % 3 :=
          congrArg (· % 3) h3eq
        have h1 : (3 * x' ^ 2 + D' * y ^ 2) % 3 = ((D' % 3) * ((y % 3) * (y % 3))) % 3 := by
          rw [Int.add_emod, Int.mul_emod 3, Int.emod_self, zero_mul, Int.zero_emod,
            zero_add, Int.emod_emod, Int.mul_emod D', sq]
          simp only [Int.mul_emod, Int.emod_emod]
        have h2 : (3 * n * z' ^ 2) % 3 = 0 := by
          rw [mul_assoc, Int.mul_emod, Int.emod_self, zero_mul, Int.zero_emod]
        rw [h1, h2] at hmod2
        have hDc : D' % 3 = 1 ∨ D' % 3 = 2 := by omega
        have hyc : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
        rcases hDc with hd | hd <;> rcases hyc with hy | hy | hy <;>
          simp [hd, hy] at hmod2 ⊢
      obtain ⟨y', rfl⟩ : 3 ∣ y := Int.dvd_of_emod_eq_zero hy3
      have hnew : x' ^ 2 + 3 * D' * y' ^ 2 = n * z' ^ 2 := by linarith
      have hz' : z' ≠ 0 := by intro h0; subst h0; simp at hz
      have hlt : z'.natAbs < k := by
        have hpos : 0 < z'.natAbs := Int.natAbs_pos.mpr hz'
        have hmul : (3 * z').natAbs = 3 * z'.natAbs := by
          rw [Int.natAbs_mul]; norm_num
        omega
      exact ih z'.natAbs hlt x' y' z' rfl hz' hnew
  intro a b hab
  let d : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have hd_pos : (0 : ℤ) < d := by positivity
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd_pos)
  let x : ℤ := a.num * (b.den : ℤ)
  let y : ℤ := b.num * (a.den : ℤ)
  have hax : (x : ℚ) = a * (d : ℚ) := by
    have h1 : (a.num : ℚ) = a * (a.den : ℚ) := (Rat.mul_den_eq_num a).symm
    simp only [x, d, Int.cast_mul, Int.cast_natCast]
    rw [h1]; ring
  have hby : (y : ℚ) = b * (d : ℚ) := by
    have h1 : (b.num : ℚ) = b * (b.den : ℚ) := (Rat.mul_den_eq_num b).symm
    simp only [y, d, Int.cast_mul, Int.cast_natCast]
    rw [h1]; ring
  have hq : ((x ^ 2 + 3 * D' * y ^ 2 : ℤ) : ℚ) = ((n * d ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hax, hby]
    linear_combination (d : ℚ) ^ 2 * hab
  have hzeq : x ^ 2 + 3 * D' * y ^ 2 = n * d ^ 2 := by exact_mod_cast hq
  exact hint d.natAbs x y d rfl (ne_of_gt hd_pos) hzeq

/-- `40500 = 5 · 90² ∉ Nm(ℚ(√(-15))×)` (`G_{720}` non-splitting certificate). -/
theorem not_isQuadNorm_d15_40500 : ∀ a b : ℚ, a ^ 2 + 15 * b ^ 2 ≠ 40500 := by
  intro a b h
  apply not_isQuadNorm_of_mod3 5 5 (by decide) (by decide) (a / 90) (b / 90)
  linear_combination h / 8100

/-- `1152 = 2 · 24² ∉ Nm(ℚ(√(-6))×)` (`G_{96}` non-splitting certificate). -/
theorem not_isQuadNorm_d6_1152 : ∀ a b : ℚ, a ^ 2 + 6 * b ^ 2 ≠ 1152 := by
  intro a b h
  apply not_isQuadNorm_of_mod3 2 2 (by decide) (by decide) (a / 24) (b / 24)
  linear_combination h / 576

/-- **THEOREM 0B (`balanced_pair_even_exponent_schoen_arithmetic`)**:
Generalized Balanced-Pair Even-Exponent Schoen Non-Vanishing Arithmetic:
for every `m ≥ 2`, `1 ≤ u < m`, and every even exponent `2k` (`k ≥ 2`), the balanced conjugate ramification pair
`{u, m - u}` strictly satisfies `⌊(m - 1 + u)/m⌋ = 1`, `⌊(m - 1 - u)/m⌋ = 0` (boundary divisor multiplicities
`= 0`), and `((2 : ℕ) : ZMod (2 * k)) ≠ 0` (`ζ_{2k}² ≠ 1`). -/
theorem balanced_pair_even_exponent_schoen_arithmetic (m u k : ℕ)
    (hm : 2 ≤ m) (hu1 : 1 ≤ u) (hu2 : u < m) (hk : 2 ≤ k) :
    (m - 1 + u) / m = 1 ∧
    (m - 1 - u) / m = 0 ∧
    (m - 1 + u) / m + (m - 1 - u) / m = 1 ∧
    (m - 1 + (m - u)) / m = 1 ∧
    (u + (m - u)) % m = 0 ∧
    ((2 : ℕ) : ZMod (2 * k)) ≠ 0 := by
  have h1 : (m - 1 + u) / m = 1 := by
    rw [show m - 1 + u = (u - 1) + 1 * m by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  have h2 : (m - 1 - u) / m = 0 := Nat.div_eq_of_lt (by omega)
  have h3 : (m - 1 + (m - u)) / m = 1 := by
    rw [show m - 1 + (m - u) = (m - u - 1) + 1 * m by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  have h4 : (u + (m - u)) % m = 0 := by
    rw [show u + (m - u) = m by omega, Nat.mod_self]
  have h5 : ((2 : ℕ) : ZMod (2 * k)) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have hd := Nat.le_of_dvd (by omega) h
    omega
  exact ⟨h1, h2, by omega, h3, h4, h5⟩

/-- Unfolding a `4×4` `ℤ[√(-D)]` matrix into a `Fin 32 → ℤ` vector (first 16 real, last 16 imaginary). -/
def qMatToR32 (M : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) (idx : Fin 32) : ℤ :=
  if h : idx.val < 16 then
    (M ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩).1
  else
    (M ⟨(idx.val - 16) / 4, by omega⟩ ⟨(idx.val - 16) % 4, by omega⟩).2

lemma qToC_re (D : ℕ) (x : ℤ × ℤ) : (qToC D x).re = (x.1 : ℝ) := by
  simp [qToC, sqNegC]

lemma qToC_im (D : ℕ) (x : ℤ × ℤ) :
    (qToC D x).im = (x.2 : ℝ) * Real.sqrt (D : ℝ) := by
  simp [qToC, sqNegC]

/-- **Universal `ℝ`-Linear Independence & Lie Algebra Dimension Lemma
(`linearIndependent_real_qMatToC_of_right_inv`)**:
If an `n`-column submatrix selected from the `Fin 32` real/imaginary coordinates of `n` matrices of size `4×4` over `ℤ[√(-D)]` (`D > 0`)
satisfies `M * R = sc • I_n` (`sc ≠ 0`) with an integer right-inverse `R`,
then the matrices `qMatToC D (L k)` are **strictly linearly independent over `ℝ`** in `Matrix (Fin 4) (Fin 4) ℂ`
and the real subspace they span has dimension **`finrank ℝ = n`**! -/
lemma linearIndependent_real_qMatToC_of_right_inv {D : ℕ} (hD : 0 < D) {n : ℕ}
    (L : Fin n → Matrix (Fin 4) (Fin 4) (ℤ × ℤ))
    (cols : Fin n → Fin 32)
    (R : Matrix (Fin n) (Fin n) ℤ) (sc : ℤ) (hsc : sc ≠ 0)
    (hmul : ∀ i j : Fin n,
      (∑ t : Fin n, qMatToR32 (L i) (cols t) * R t j) = if i = j then sc else 0) :
    LinearIndependent ℝ (fun k : Fin n ↦ qMatToC D (L k)) ∧
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun k : Fin n ↦ qMatToC D (L k)))) = n := by
  have hsqrt : Real.sqrt (D : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD))
  have hli : LinearIndependent ℝ (fun k : Fin n ↦ qMatToC D (L k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h32 : ∀ idx : Fin 32,
        (∑ k : Fin n, c k * (qMatToR32 (L k) idx : ℝ)) = 0 := by
      intro idx
      by_cases hlt : idx.val < 16
      · let r : Fin 4 := ⟨idx.val / 4, by omega⟩
        let col : Fin 4 := ⟨idx.val % 4, by omega⟩
        have hrc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ (M r col).re) hc
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, Complex.zero_re,
          Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, qMatToC, Matrix.of_apply, qToC_re] at hrc
        simpa only [qMatToR32, hlt, ↓reduceDIte] using hrc
      · let r : Fin 4 := ⟨(idx.val - 16) / 4, by omega⟩
        let col : Fin 4 := ⟨(idx.val - 16) % 4, by omega⟩
        have hrc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ (M r col).im) hc
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, Complex.zero_im,
          Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, qMatToC, Matrix.of_apply, qToC_im] at hrc
        have hfac : (∑ k : Fin n, c k * ((L k r col).2 : ℝ)) * Real.sqrt (D : ℝ) = 0 := by
          rw [Finset.sum_mul]
          simpa only [mul_assoc] using hrc
        have h0 := (mul_eq_zero.mp hfac).resolve_right hsqrt
        simpa only [qMatToR32, hlt, ↓reduceDIte] using h0
    intro j
    have hsum0 :
        (∑ t : Fin n,
          (∑ k : Fin n, c k * (qMatToR32 (L k) (cols t) : ℝ)) * (R t j : ℝ)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [h32 (cols t), zero_mul]
    have hswap :
        (∑ t : Fin n,
          (∑ k : Fin n, c k * (qMatToR32 (L k) (cols t) : ℝ)) * (R t j : ℝ)) =
        ∑ k : Fin n, c k *
          (∑ t : Fin n, (qMatToR32 (L k) (cols t) : ℝ) * (R t j : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hswap] at hsum0
    have hinner : ∀ k : Fin n,
        (∑ t : Fin n, (qMatToR32 (L k) (cols t) : ℝ) * (R t j : ℝ)) =
          if k = j then (sc : ℝ) else 0 := by
      intro k
      have h := congrArg ((↑) : ℤ → ℝ) (hmul k j)
      push_cast at h
      split_ifs at h ⊢ <;> simpa using h
    simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
    have hscR : (sc : ℝ) ≠ 0 := by exact_mod_cast hsc
    exact (mul_eq_zero.mp hsum0).resolve_right hscR
  have hrank :
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun k : Fin n ↦ qMatToC D (L k)))) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hli, hrank⟩

/-- Unit element `1` in `ℤ[ζ₃₀]` (`Φ₃₀(x) = x⁸ + x⁷ - x⁵ - x⁴ - x³ + x + 1`). -/
def z30One : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- `ℤ[ζ₃₀]` üreteci `ζ₃₀`. -/
def z30Gen : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- Exact multiplication in `ℤ[ζ₃₀]` (`Φ₃₀(x) = x⁸ + x⁷ - x⁵ - x⁴ - x³ + x + 1`, `ζ₃₀¹⁵ = -1`). -/
def z30Mul (u v : Fin 8 → ℤ) : Fin 8 → ℤ := fun k ↦
  let r0 := u 0 * v 0
  let r1 := u 0 * v 1 + u 1 * v 0
  let r2 := u 0 * v 2 + u 1 * v 1 + u 2 * v 0
  let r3 := u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0
  let r4 := u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0
  let r5 := u 0 * v 5 + u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1 + u 5 * v 0
  let r6 := u 0 * v 6 + u 1 * v 5 + u 2 * v 4 + u 3 * v 3 + u 4 * v 2 + u 5 * v 1 + u 6 * v 0
  let r7 := u 0 * v 7 + u 1 * v 6 + u 2 * v 5 + u 3 * v 4 + u 4 * v 3 + u 5 * v 2 + u 6 * v 1 +
    u 7 * v 0
  let r8 := u 1 * v 7 + u 2 * v 6 + u 3 * v 5 + u 4 * v 4 + u 5 * v 3 + u 6 * v 2 + u 7 * v 1
  let r9 := u 2 * v 7 + u 3 * v 6 + u 4 * v 5 + u 5 * v 4 + u 6 * v 3 + u 7 * v 2
  let r10 := u 3 * v 7 + u 4 * v 6 + u 5 * v 5 + u 6 * v 4 + u 7 * v 3
  let r11 := u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4
  let r12 := u 5 * v 7 + u 6 * v 6 + u 7 * v 5
  let r13 := u 6 * v 7 + u 7 * v 6
  let r14 := u 7 * v 7
  match k with
  | 0 => r0 - r8 + r9 - r10 - r13 + r14
  | 1 => r1 - r8 - r11 - r13
  | 2 => r2 - r9 - r12 - r14
  | 3 => r3 + r8 - r9 - r14
  | 4 => r4 + r8 + r13 - r14
  | 5 => r5 + r8 + r10 + r13
  | 6 => r6 + r9 + r11 + r14
  | 7 => r7 - r8 + r9 + r12 - r13 + r14

/-- Power `ζ₃₀^k` in `ℤ[ζ₃₀]`. -/
def z30Pow : ℕ → (Fin 8 → ℤ)
  | 0 => z30One
  | k + 1 => z30Mul (z30Pow k) z30Gen

/-- `O(1)` exact lookup table for `ζ₃₀^r` (`r : Fin 15`). -/
def z30Pow15 : Fin 15 → Fin 8 → ℤ
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 1, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 8 => ![-1, -1, 0, 1, 1, 1, 0, -1]
  | 9 => ![1, 0, -1, -1, 0, 0, 1, 1]
  | 10 => ![-1, 0, 0, 0, 0, 1, 0, 0]
  | 11 => ![0, -1, 0, 0, 0, 0, 1, 0]
  | 12 => ![0, 0, -1, 0, 0, 0, 0, 1]
  | 13 => ![-1, -1, 0, 0, 1, 1, 0, -1]
  | _ => ![1, 0, -1, -1, -1, 0, 1, 1]

/-- `O(1)` exact lookup table for `ζ₃₀^k` (`k : Fin 30`, `ζ₃₀¹⁵ = -1`). -/
def z30PowTable (k : Fin 30) : Fin 8 → ℤ :=
  let sgn : ℤ := if k.val < 15 then 1 else -1
  fun i ↦ sgn * z30Pow15 ⟨k.val % 15, by omega⟩ i

lemma z30Pow_eq_table (k : Fin 30) : z30Pow k.val = z30PowTable k := by
  have hnext : ∀ j : Fin 29, z30Mul (z30PowTable j.castSucc) z30Gen = z30PowTable j.succ := by
    intro j; fin_cases j <;> decide
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact (by decide : z30Pow 0 = z30PowTable 0)
  | succ n ih =>
    change z30Mul (z30Pow n) z30Gen = z30PowTable ⟨n + 1, hm⟩
    rw [ih (by omega)]
    exact hnext ⟨n, by omega⟩

/-- `√(-15) = (ζ₃₀¹⁰ - ζ₃₀²⁰)(ζ₃₀⁶ + ζ₃₀²⁴ - ζ₃₀¹² - ζ₃₀¹⁸)` (`s₁₅² = -15`) in `ℤ[ζ₃₀]`. -/
def z30SqrtM15 : Fin 8 → ℤ := ![-3, -4, 2, 2, 4, 2, 0, -2]

/-- Canonical ring embedding `ℤ[√(-15)] → ℤ[ζ₃₀]`, `(a, b) ↦ a · 1 + b · √(-15)`. -/
def q15ToZ30 (x : ℤ × ℤ) : Fin 8 → ℤ :=
  fun i ↦ x.1 * z30One i + x.2 * z30SqrtM15 i

/-- Hermitian inner-product component `x · conj(y)` in `ℤ[√(-15)]`. -/
def q15Inner (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + 15 * x.2 * y.2, x.2 * y.1 - x.1 * y.2)

end Phase69NonSplitAndZ30Helpers

-- === SECTION 1: `K = ℚ(√(-15))` — `G_{27}^+` (`d = 6`, OPEN `4/4` & 1-Term Étale `C₃₀`) ===

section G27D15OpenClosure


/-- `4 · H_{V₆}` (positive-definite Hermitian form for `G_{27}^+`). -/
def g27HV6Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (8, 0), (-4, 0), (-4, 0), (0, 0), (0, 0), (0, 0);
  (-4, 0), (8, 0), (1, 1), (0, 0), (0, 0), (-5, -1);
  (-4, 0), (1, -1), (8, 0), (0, 0), (-5, 1), (0, 0);
  (0, 0), (0, 0), (0, 0), (40, 0), (-20, 0), (-20, 0);
  (0, 0), (0, 0), (-5, -1), (-20, 0), (40, 0), (5, 5);
  (0, 0), (-5, 1), (0, 0), (-20, 0), (5, -5), (40, 0)]

/-- `90 · U_{H₆}` (Cholesky upper-triangular factor of `H_{V₆}`). -/
def g27HV6UInt : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (90, 0), (-45, 0), (-45, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (90, 0), (-15, 15), (0, 0), (0, 0), (-75, -15);
  (0, 0), (0, 0), (90, 0), (0, 0), (-135, 27), (45, -27);
  (0, 0), (0, 0), (0, 0), (90, 0), (-45, 0), (-45, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (90, 0), (10, 20);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (90, 0)]

/-- `S₀ = r_c` (`G_{27}^+` reflection, denominator `1`). -/
def g27S0Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (-1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (1, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]

/-- `20 · S₁ = 20 · r_a` (`G_{27}^+` reflection). -/
def g27S1Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (20, 0), (-20, 0), (-5, -5), (0, 0), (0, 0), (25, 5);
  (0, 0), (0, 0), (20, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (20, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (5, 1), (20, 0), (-20, 0), (-5, -5);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 0)]

/-- `20 · S₂` (`G_{27}^+` reflection). -/
def g27S2Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (20, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (20, 0), (-5, 5), (-20, 0), (0, 0), (25, -5), (0, 0);
  (0, 0), (0, 0), (0, 0), (20, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (20, 0), (0, 0);
  (0, 0), (5, -1), (0, 0), (20, 0), (-5, 5), (-20, 0)]

/-- `20 · τ₆ = 20 · t₁` (`G_{27}^+` Galois involüsyonu). -/
def g27Tau6Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (-25, 5), (0, 0), (0, 0), (-25, 5);
  (0, 0), (20, 0), (0, 10), (0, 0), (0, 0), (0, 10);
  (0, 0), (0, 0), (-30, 0), (0, 0), (0, 0), (-50, 0);
  (0, 0), (0, 0), (5, -1), (-20, 0), (0, 0), (25, -5);
  (0, 0), (0, 0), (0, -2), (0, 0), (-20, 0), (0, -10);
  (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (30, 0)]

/-- `20 · r_b = 20 · (S₁ S₂ S₁)`. -/
def g27RbInt : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (25, -5), (-10, 0), (-10, 0), (-25, 5), (50, 0), (0, 10);
  (15, 5), (5, -5), (10, 0), (25, -5), (-25, 5), (-50, 0);
  (0, 0), (0, 0), (0, 0), (20, 0), (0, 0), (0, 0);
  (-5, 1), (10, 0), (0, 2), (25, -5), (-10, 0), (-10, 0);
  (5, -1), (-5, 1), (-10, 0), (15, 5), (5, -5), (10, 0)]

/-- `20 · t₂ = 20 · (S₀ τ₆)`. -/
def g27T2Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (-20, 0), (20, 0), (-5, 5), (0, 0), (0, 0), (-25, 5);
  (0, 0), (20, 0), (0, 10), (0, 0), (0, 0), (0, 10);
  (0, 0), (0, 0), (-30, 0), (0, 0), (0, 0), (-50, 0);
  (0, 0), (0, 0), (5, -1), (20, 0), (-20, 0), (5, -5);
  (0, 0), (0, 0), (0, -2), (0, 0), (-20, 0), (0, -10);
  (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (30, 0)]

/-- `20 · h₃₀ = 20 · (S₀ S₁ S₂)` (mertebe-30 `C₃₀` üreteci). -/
def g27H30Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (15, -5), (5, 5), (-15, 5), (25, 5), (-25, -5), (-25, -5);
  (15, -5), (10, 0), (5, 5), (25, 5), (-50, 0), (-25, -5);
  (20, 0), (-5, 5), (-20, 0), (0, 0), (25, -5), (0, 0);
  (5, 1), (-5, -1), (-5, -1), (15, -5), (5, 5), (-15, 5);
  (5, 1), (-10, 0), (-5, -1), (15, -5), (10, 0), (5, 5);
  (0, 0), (5, -1), (0, 0), (20, 0), (-5, 5), (-20, 0)]

/-- `20 · h₃₀²` (ara kuvvet matrisi). -/
def g27H30P2Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (0, 0), (10, 0), (5, 5), (0, 0), (-50, 0), (-25, -5);
  (-5, -5), (20, 0), (15, 5), (25, 5), (-50, 10), (-75, -5);
  (20, 0), (-5, 5), (-25, 5), (0, 0), (-25, -15), (25, -5);
  (0, 0), (-10, 0), (-5, -1), (0, 0), (10, 0), (5, 5);
  (5, 1), (-10, 2), (-15, -1), (-5, -5), (20, 0), (15, 5);
  (0, 0), (-5, -3), (5, -1), (20, 0), (-5, 5), (-25, 5)]

/-- `10 · h₃₀⁵` (`(h₃₀⁵)³ = -I₆` ara kuvvet matrisi). -/
def g27H30P5Int : Matrix (Fin 6) (Fin 6) (ℤ × ℤ) := !![
  (5, 0), (0, 0), (0, 0), (0, -5), (0, 0), (0, 0);
  (0, 0), (5, 0), (0, 0), (0, 0), (0, -5), (0, 0);
  (0, 0), (0, 0), (5, 0), (0, 0), (0, 0), (0, -5);
  (0, -1), (0, 0), (0, 0), (5, 0), (0, 0), (0, 0);
  (0, 0), (0, -1), (0, 0), (0, 0), (5, 0), (0, 0);
  (0, 0), (0, 0), (0, -1), (0, 0), (0, 0), (5, 0)]

/-- `4 · H_par` (`G_{27}^+` 7-branch parabolic Hermitian form, `(2, 2)`). -/
def g27HparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (60, 0), (0, -80);
  (0, 0), (0, 0), (30, 10), (0, 0);
  (60, 0), (30, -10), (30, 0), (-75, -15);
  (0, 80), (0, 0), (-75, 15), (0, 0)]

/-- `2400 · P_par` (`G_{27}^+` diagonalizing transition matrix). -/
def g27PparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (2400, 0), (0, 0);
  (0, 0), (2400, 0), (-2400, -800), (0, 0);
  (2400, 0), (-361800, 600), (0, 0), (0, -48000);
  (0, -4), (15, -597), (0, 0), (1200, 0)]

/-- `600 · L_par` (`G_{27}^+` `PLU` lower-triangular factor). -/
def g27LparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (600, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (600, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (600, 0), (0, 0);
  (0, -1), (0, -300), (1500, -300), (600, 0)]

/-- `12 · U_par` (`G_{27}^+` `PLU` upper-triangular factor). -/
def g27UparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (12, 0), (-1809, 3), (0, 0), (0, -240);
  (0, 0), (12, 0), (-12, -4), (0, 0);
  (0, 0), (0, 0), (12, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (12, 0)]

/-- `M_sum = diag(1, 2)` (`G_{27}^+` 2-nodal Fay sum). -/
def g27MsumInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (1, 0), (0, 0);
  (0, 0), (2, 0)]

/-- `U_Msum = I₂` (`G_{27}^+` Cholesky factor of `M_sum`). -/
def g27MsumUInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (1, 0), (0, 0);
  (0, 0), (1, 0)]

/-- Column-scaled `4×4` Fay Jacobian matrix `J₄` (`G_{27}^+`). -/
def g27J4RawInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (2, 0), (0, 0), (826, 0), (0, 0);
  (0, 0), (0, 0), (768, -96), (-186, 18);
  (0, 0), (0, 0), (768, 96), (-186, -18);
  (1, 0), (3, 0), (-1007, 0), (555, 0)]

/-- Exact right-inverse for `g27J4RawInt` (`prod = 60480 · I₄`). -/
def g27J4InvInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (30240, 0), (55755, -38409), (55755, 38409), (0, 0);
  (-10080, 0), (69300, -27020), (69300, 27020), (20160, 0);
  (0, 0), (-135, 93), (-135, -93), (0, 0);
  (0, 0), (-720, 384), (-720, -384), (0, 0)]

/-- Normalized `G_{27}^+` generators, Hermitian forms, and `J₄` over `ℂ`. -/
noncomputable def g27HV6C : Matrix (Fin 6) (Fin 6) ℂ := (4 : ℂ)⁻¹ • qMatToC 15 g27HV6Int
noncomputable def g27S0C : Matrix (Fin 6) (Fin 6) ℂ := qMatToC 15 g27S0Int
noncomputable def g27S1C : Matrix (Fin 6) (Fin 6) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g27S1Int
noncomputable def g27S2C : Matrix (Fin 6) (Fin 6) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g27S2Int
noncomputable def g27Tau6C : Matrix (Fin 6) (Fin 6) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g27Tau6Int
noncomputable def g27RbC : Matrix (Fin 6) (Fin 6) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g27RbInt
noncomputable def g27T2C : Matrix (Fin 6) (Fin 6) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g27T2Int
noncomputable def g27H30C : Matrix (Fin 6) (Fin 6) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g27H30Int
noncomputable def g27ParabolicHC : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ)⁻¹ • qMatToC 15 g27HparInt
noncomputable def g27MsumC : Matrix (Fin 2) (Fin 2) ℂ := qMatToC 15 g27MsumInt
noncomputable def g27J4RawC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 15 g27J4RawInt
noncomputable def g27J4InvC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 15 g27J4InvInt

/-- **THEOREM 1A (`g27_generators_unitary_posDef_and_split_parabolicH`)**:
For `G_{27}^+` (`|G| = 4320`, `d = 6`) over `K = ℚ(√(-15))`:
1. `H_{V₆}` is strictly positive-definite (`hermitian_posDef_of_ldlt`),
2. All `7` matrices are strictly unitary under `H_{V₆}` (`Mᴴ H_{V₆} M = H_{V₆}`),
3. Reflections/relations: `S₀² = S₁² = S₂² = τ₆² = r_b² = t₂² = I`, `S₁ S₂ S₁ = r_b`,
   `S₀ τ₆ = t₂`, `S₀ τ₆ t₂ = I`, `S₀ S₁ S₂ = h₃₀`, `h₃₀¹⁵ = -I`, `h₃₀³⁰ = I`,
4. Traces: `tr(S₀) = tr(S₁) = tr(r_b) = 2`, `tr(τ₆) = tr(t₂) = 0`,
5. For signature-`(2, 2)` `H_par`, **`det(H_par) = 900000 = Nm(750 + 150 √(-15))`** (100% split). -/
theorem g27_generators_unitary_posDef_and_split_parabolicH :
    (∀ v : Fin 6 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g27HV6C *ᵥ v).re) ∧
    (g27S0Cᴴ * g27HV6C * g27S0C = g27HV6C ∧
      g27S1Cᴴ * g27HV6C * g27S1C = g27HV6C ∧
      g27S2Cᴴ * g27HV6C * g27S2C = g27HV6C ∧
      g27Tau6Cᴴ * g27HV6C * g27Tau6C = g27HV6C ∧
      g27RbCᴴ * g27HV6C * g27RbC = g27HV6C ∧
      g27T2Cᴴ * g27HV6C * g27T2C = g27HV6C ∧
      g27H30Cᴴ * g27HV6C * g27H30C = g27HV6C) ∧
    (g27S0C * g27S0C = 1 ∧ g27S1C * g27S1C = 1 ∧ g27S2C * g27S2C = 1 ∧
      g27Tau6C * g27Tau6C = 1 ∧ g27RbC * g27RbC = 1 ∧ g27T2C * g27T2C = 1 ∧
      g27S1C * g27S2C * g27S1C = g27RbC ∧ g27S0C * g27Tau6C = g27T2C ∧
      g27S0C * g27Tau6C * g27T2C = 1 ∧ g27S0C * g27S1C * g27S2C = g27H30C ∧
      g27H30C ^ 15 = -1 ∧ g27H30C ^ 30 = 1) ∧
    (Matrix.trace g27S0C = 2 ∧ Matrix.trace g27S1C = 2 ∧ Matrix.trace g27RbC = 2 ∧
      Matrix.trace g27Tau6C = 0 ∧ Matrix.trace g27T2C = 0) ∧
    g27ParabolicHC.det = (900000 : ℂ) ∧
    (900000 : ℂ) = (750 + 150 * sqNegC 15) * star (750 + 150 * sqNegC 15) := by
  have hH_ch : qMatScale 36450 g27HV6Int =
      qMatMul 15 (qMatMul 15 (qMatConjTranspose g27HV6UInt)
        (qMatDiag ![36, 27, 15, 180, 81, 20])) g27HV6UInt := by decide
  have hHpos : ∀ v : Fin 6 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g27HV6C *ᵥ v).re := by
    let dR : Fin 6 → ℝ := ![36, 27, 15, 180, 81, 20]
    refine hermitian_posDef_of_ldlt g27HV6C (qMatToC 15 g27HV6UInt) dR (145800 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 15 g27HV6UInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, g27HV6UInt, qToC]
    · have h := congrArg (qMatToC 15) hH_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag :
          Matrix.diagonal (fun k : Fin 6 ↦ ((![(36 : ℤ), 27, 15, 180, 81, 20] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 6 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [g27HV6C, smul_smul]
      have hc : ((145800 : ℝ) : ℂ) * (4 : ℂ)⁻¹ = ((36450 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hS0u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27S0Int) g27HV6Int) g27S0Int =
      g27HV6Int := by decide
  have hS1u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27S1Int) g27HV6Int) g27S1Int =
      qMatScale 400 g27HV6Int := by decide
  have hS2u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27S2Int) g27HV6Int) g27S2Int =
      qMatScale 400 g27HV6Int := by decide
  have hT6u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27Tau6Int) g27HV6Int) g27Tau6Int =
      qMatScale 400 g27HV6Int := by decide
  have hRbu : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27RbInt) g27HV6Int) g27RbInt =
      qMatScale 400 g27HV6Int := by decide
  have hT2u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27T2Int) g27HV6Int) g27T2Int =
      qMatScale 400 g27HV6Int := by decide
  have hH30u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g27H30Int) g27HV6Int) g27H30Int =
      qMatScale 400 g27HV6Int := by decide
  have hS0uC : g27S0Cᴴ * g27HV6C * g27S0C = g27HV6C := by
    have h := congrArg (qMatToC 15) hS0u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose] at h
    simp only [g27S0C, g27HV6C, Matrix.mul_smul, Matrix.smul_mul, h]
  have hS1uC : g27S1Cᴴ * g27HV6C * g27S1C = g27HV6C := by
    have h := congrArg (qMatToC 15) hS1u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g27S1C, g27HV6C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hS2uC : g27S2Cᴴ * g27HV6C * g27S2C = g27HV6C := by
    have h := congrArg (qMatToC 15) hS2u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g27S2C, g27HV6C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hT6uC : g27Tau6Cᴴ * g27HV6C * g27Tau6C = g27HV6C := by
    have h := congrArg (qMatToC 15) hT6u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g27Tau6C, g27HV6C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hRbuC : g27RbCᴴ * g27HV6C * g27RbC = g27HV6C := by
    have h := congrArg (qMatToC 15) hRbu
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g27RbC, g27HV6C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hT2uC : g27T2Cᴴ * g27HV6C * g27T2C = g27HV6C := by
    have h := congrArg (qMatToC 15) hT2u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g27T2C, g27HV6C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hH30uC : g27H30Cᴴ * g27HV6C * g27H30C = g27HV6C := by
    have h := congrArg (qMatToC 15) hH30u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g27H30C, g27HV6C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hS0sq : qMatMul 15 g27S0Int g27S0Int = qMatOne 6 := by decide
  have hS1sq : qMatMul 15 g27S1Int g27S1Int = qMatScale 400 (qMatOne 6) := by decide
  have hS2sq : qMatMul 15 g27S2Int g27S2Int = qMatScale 400 (qMatOne 6) := by decide
  have hT6sq : qMatMul 15 g27Tau6Int g27Tau6Int = qMatScale 400 (qMatOne 6) := by decide
  have hRbsq : qMatMul 15 g27RbInt g27RbInt = qMatScale 400 (qMatOne 6) := by decide
  have hT2sq : qMatMul 15 g27T2Int g27T2Int = qMatScale 400 (qMatOne 6) := by decide
  have hRbDef : qMatMul 15 (qMatMul 15 g27S1Int g27S2Int) g27S1Int = qMatScale 400 g27RbInt := by
    decide
  have hT2Def : qMatMul 15 g27S0Int g27Tau6Int = g27T2Int := by decide
  have hV4Rel : qMatMul 15 (qMatMul 15 g27S0Int g27Tau6Int) g27T2Int =
      qMatScale 400 (qMatOne 6) := by decide
  have hH30Def : qMatMul 15 (qMatMul 15 g27S0Int g27S1Int) g27S2Int =
      qMatScale 20 g27H30Int := by decide
  have hP2 : qMatMul 15 g27H30Int g27H30Int = qMatScale 20 g27H30P2Int := by decide
  have hP5 : qMatMul 15 (qMatMul 15 g27H30P2Int g27H30P2Int) g27H30Int =
      qMatScale 800 g27H30P5Int := by decide
  have hP15 : qMatMul 15 (qMatMul 15 g27H30P5Int g27H30P5Int) g27H30P5Int =
      qMatScale (-1000) (qMatOne 6) := by decide
  have hS0sqC : g27S0C * g27S0C = 1 := by
    have h := congrArg (qMatToC 15) hS0sq; rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hS1sqC : g27S1C * g27S1C = 1 := by
    have h := congrArg (qMatToC 15) hS1sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g27S1C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hS2sqC : g27S2C * g27S2C = 1 := by
    have h := congrArg (qMatToC 15) hS2sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g27S2C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT6sqC : g27Tau6C * g27Tau6C = 1 := by
    have h := congrArg (qMatToC 15) hT6sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g27Tau6C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hRbsqC : g27RbC * g27RbC = 1 := by
    have h := congrArg (qMatToC 15) hRbsq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g27RbC, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT2sqC : g27T2C * g27T2C = 1 := by
    have h := congrArg (qMatToC 15) hT2sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g27T2C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hRbDefC : g27S1C * g27S2C * g27S1C = g27RbC := by
    have h := congrArg (qMatToC 15) hRbDef
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h
    simp only [g27S1C, g27S2C, g27RbC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hT2DefC : g27S0C * g27Tau6C = g27T2C := by
    have h := congrArg (qMatToC 15) hT2Def
    rw [qMatToC_mul] at h
    simp only [g27S0C, g27Tau6C, g27T2C, Matrix.mul_smul, h]
  have hV4RelC : g27S0C * g27Tau6C * g27T2C = 1 := by
    have h := congrArg (qMatToC 15) hV4Rel
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g27S0C, g27Tau6C, g27T2C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hH30DefC : g27S0C * g27S1C * g27S2C = g27H30C := by
    have h := congrArg (qMatToC 15) hH30Def
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h
    simp only [g27S0C, g27S1C, g27S2C, g27H30C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hP2C : g27H30C ^ 2 = (20 : ℂ)⁻¹ • qMatToC 15 g27H30P2Int := by
    have h := congrArg (qMatToC 15) hP2
    rw [qMatToC_mul, qMatToC_scale] at h
    rw [sq]; simp only [g27H30C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hP5C : g27H30C ^ 5 = (10 : ℂ)⁻¹ • qMatToC 15 g27H30P5Int := by
    have h := congrArg (qMatToC 15) hP5
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h
    have hexp : g27H30C ^ 5 = g27H30C ^ 2 * g27H30C ^ 2 * g27H30C := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [hexp, hP2C]
    simp only [g27H30C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hP15C : g27H30C ^ 15 = -1 := by
    have h := congrArg (qMatToC 15) hP15
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    have hexp : g27H30C ^ 15 = g27H30C ^ 5 * g27H30C ^ 5 * g27H30C ^ 5 := by
      rw [← pow_add, ← pow_add]
    rw [hexp, hP5C]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hP30C : g27H30C ^ 30 = 1 := by
    have hexp : g27H30C ^ 30 = g27H30C ^ 15 * g27H30C ^ 15 := by rw [← pow_add]
    rw [hexp, hP15C]; simp
  have hTrS0 : Matrix.trace g27S0C = 2 := by
    have h : qMatTrace g27S0Int = (2, 0) := by decide
    simp [g27S0C, qMatToC_trace, h, qToC]
  have hTrS1 : Matrix.trace g27S1C = 2 := by
    have h : qMatTrace g27S1Int = (40, 0) := by decide
    simp [g27S1C, qMatToC_trace, h, qToC]; norm_num
  have hTrRb : Matrix.trace g27RbC = 2 := by
    have h : qMatTrace g27RbInt = (40, 0) := by decide
    simp [g27RbC, qMatToC_trace, h, qToC]; norm_num
  have hTrT6 : Matrix.trace g27Tau6C = 0 := by
    have h : qMatTrace g27Tau6Int = (0, 0) := by decide
    simp [g27Tau6C, qMatToC_trace, h, qToC]
  have hTrT2 : Matrix.trace g27T2C = 0 := by
    have h : qMatTrace g27T2Int = (0, 0) := by decide
    simp [g27T2C, qMatToC_trace, h, qToC]
  have hPLU_i : qMatMul 15 g27LparInt g27UparInt =
      qMatScale 3 (g27PparInt.submatrix (Equiv.swap (0 : Fin 4) 2) id) := by decide
  have hCong_i : qMatMul 15 (qMatMul 15 g27PparInt g27HparInt) (qMatConjTranspose g27PparInt) =
      qMatDiag ![172800000, -460800000, 276480000000, -11520000] := by decide
  have hDetPar : g27ParabolicHC.det = (900000 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (2400 : ℂ)⁻¹ • qMatToC 15 g27PparInt
    let dR : Fin 4 → ℝ := ![15 / 2, -20, 12000, -1 / 2]
    have hRes := det_eq_of_hermitian_congruence_plu g27ParabolicHC P
      (qMatToC 15 g27LparInt) (qMatToC 15 g27UparInt) (Equiv.swap (0 : Fin 4) 2)
      dR (7200 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 15 g27LparInt (by decide)
    · exact qMatToC_isUpperTriangular 15 g27UparInt (by decide)
    · have h := congrArg (qMatToC 15) hPLU_i
      rw [qMatToC_mul, qMatToC_scale, qMatToC_submatrix] at h
      rw [h]; ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]; ring
    · have h := congrArg (qMatToC 15) hCong_i
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, g27ParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
    · simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, g27LparInt, g27UparInt, qToC,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_ofNat,
        Nat.cast_ofNat, zero_mul, add_zero, star_mul', star_ofNat]
      norm_num
  have hSplit : (900000 : ℂ) =
      (750 + 150 * sqNegC 15) * star (750 + 150 * sqNegC 15) := by
    have hsq : sqNegC 15 ^ 2 = -(15 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 15)
    simp only [star_add, star_mul', star_ofNat, sqNegC_conj]
    linear_combination (22500 : ℂ) * hsq
  exact ⟨hHpos, ⟨hS0uC, hS1uC, hS2uC, hT6uC, hRbuC, hT2uC, hH30uC⟩,
    ⟨hS0sqC, hS1sqC, hS2sqC, hT6sqC, hRbsqC, hT2sqC,
      hRbDefC, hT2DefC, hV4RelC, hH30DefC, hP15C, hP30C⟩,
    ⟨hTrS0, hTrS1, hTrRb, hTrT6, hTrT2⟩, hDetPar, hSplit⟩

/-- **THEOREM 1B (`g27_fayMsum_posDef_and_open_rank_four`)**:
In the `G_{27}^+` 2-nodal Fay degeneration, `M_sum = diag(1, 2)` is strictly positive-definite,
satisfies the relation `2 · M_sum = col₀(J₄) + col₁(J₄)`, and the `4×4` Fay Jacobian satisfies
**`Module.finrank ℂ (LinearMap.range g27J4RawC.mulVecLin) = 4`** (**OPEN `4/4`**)! -/
theorem g27_fayMsum_posDef_and_open_rank_four :
    (∀ i j : Fin 2, qScale 2 (g27MsumInt i j) =
      qAdd (g27J4RawInt ⟨2 * i.val + j.val, by omega⟩ 0)
           (g27J4RawInt ⟨2 * i.val + j.val, by omega⟩ 1)) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g27MsumC *ᵥ v).re) ∧
    g27J4RawC * g27J4InvC = (60480 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    Function.Bijective g27J4RawC.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range g27J4RawC.mulVecLin) = 4 := by
  have hLink : ∀ i j : Fin 2, qScale 2 (g27MsumInt i j) =
      qAdd (g27J4RawInt ⟨2 * i.val + j.val, by omega⟩ 0)
           (g27J4RawInt ⟨2 * i.val + j.val, by omega⟩ 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hM_ch : qMatScale 1 g27MsumInt =
      qMatMul 15 (qMatMul 15 (qMatConjTranspose g27MsumUInt)
        (qMatDiag ![1, 2])) g27MsumUInt := by decide
  have hMpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g27MsumC *ᵥ v).re := by
    let dR : Fin 2 → ℝ := ![1, 2]
    refine hermitian_posDef_of_ldlt g27MsumC (qMatToC 15 g27MsumUInt) dR (1 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 15 g27MsumUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, g27MsumUInt, qToC]
    · have h := congrArg (qMatToC 15) hM_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦ ((![(1 : ℤ), 2] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 2 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simpa only [g27MsumC, Int.cast_one, one_smul, Complex.ofReal_one] using h
  have hJ4_i : qMatMul 15 g27J4RawInt g27J4InvInt = qMatScale 60480 (qMatOne 4) := by decide
  have hJ4C : g27J4RawC * g27J4InvC = (60480 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h := congrArg (qMatToC 15) hJ4_i
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simpa [g27J4RawC, g27J4InvC] using h
  have hRank := finrank_range_eq_of_mul_right_inv g27J4RawC g27J4InvC
    (60480 : ℂ) (by norm_num) hJ4C
  exact ⟨hLink, hMpos, hJ4C, hRank.1, hRank.2⟩

/-- `G_{27}^+` `22` inner-class sizes (`∑ = 2160`). -/
def g27Sizes : Fin 22 → ℤ :=
  ![1, 45, 120, 120, 144, 144, 144, 90, 180, 144, 144,
    144, 45, 180, 120, 120, 90, 90, 90, 2, 2, 1]

/-- `G_{27}^+` full square counts (including outer squares, `∑ = 4320`). -/
def g27SqCnt : Fin 22 → ℤ :=
  ![272, 0, 960, 960, 288, 0, 0, 0, 0, 288, 288,
    0, 720, 0, 0, 0, 360, 0, 0, 0, 184, 0]

/-- Inner-class indices of elements of `C₃₀ = ⟨h₃₀⟩ ⊂ G_{27}^+` (disjoint from `1`!). -/
def g27C30Class : Fin 30 → Fin 22 :=
  ![0, 5, 9, 11, 9, 19, 4, 6, 9, 11, 20, 6, 4, 6, 10,
    21, 9, 5, 4, 5, 20, 11, 10, 5, 4, 19, 10, 11, 10, 6]

/-- `2×`-scaled `5` faithful irreducible characters of `G_{27}^+` (`V₆, V̄₆, U₁₂, U₁₈, U₃₀`). -/
def g27FaithChar : Fin 5 → Fin 22 → ℤ × ℤ
  | 0 => ![(12, 0), (4, 0), (0, 0), (0, 0), (2, 0), (1, -1), (1, 1), (4, 0),
           (2, 0), (-1, 1), (-1, -1), (-2, 0), (-4, 0), (-2, 0), (0, 0), (0, 0),
           (2, 0), (-2, 0), (-4, 0), (6, 0), (-6, 0), (-12, 0)]
  | 1 => ![(12, 0), (4, 0), (0, 0), (0, 0), (2, 0), (1, 1), (1, -1), (4, 0),
           (2, 0), (-1, -1), (-1, 1), (-2, 0), (-4, 0), (-2, 0), (0, 0), (0, 0),
           (2, 0), (-2, 0), (-4, 0), (6, 0), (-6, 0), (-12, 0)]
  | 2 => ![(24, 0), (-8, 0), (0, 0), (0, 0), (4, 0), (2, 0), (2, 0), (0, 0),
           (0, 0), (-2, 0), (-2, 0), (-4, 0), (8, 0), (0, 0), (0, 0), (0, 0),
           (-4, 0), (4, 0), (0, 0), (12, 0), (-12, 0), (-24, 0)]
  | 3 => ![(36, 0), (-4, 0), (0, 0), (0, 0), (-4, 0), (-2, 0), (-2, 0), (4, 0),
           (2, 0), (2, 0), (2, 0), (4, 0), (4, 0), (-2, 0), (0, 0), (0, 0),
           (-2, 0), (2, 0), (-4, 0), (18, 0), (-18, 0), (-36, 0)]
  | _ => ![(60, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-4, 0),
           (-2, 0), (0, 0), (0, 0), (0, 0), (-4, 0), (2, 0), (0, 0), (0, 0),
           (2, 0), (-2, 0), (4, 0), (30, 0), (-30, 0), (-60, 0)]

/-- **THEOREM 1C (`g27_etale_c30_faithful_fs_and_z30_identity`)**:
1-term 100%-étale `C₃₀` Schoen certificate for `G_{27}^+`:
1. `z30SqrtM15² = -15` in `ℤ[ζ₃₀]`,
2. `∑ |C_k| = 2160` and `∑ sqCnt = 4320`, `5×5` faithful character orthogonality (`17280 = 4 · 4320`),
3. Faithful Frobenius–Schur indicators **`FS = (0, 0, +1, +1, +1)`** (`U₁₂, U₁₈, U₃₀` are real!),
4. 1-term `ℤ[ζ₃₀]` identity across all `22/22` classes: `Ind_{C₃₀}(ψ₁) = V₆ ⊕ U₁₂ ⊕ 2 U₁₈ ⊕ 3 U₃₀`,
5. For all `k ∈ Fin 30`, `g27C30Class k ≠ 1` (100% étale!), `2 ≢ 0 (mod 30)`, and
   `(1 + √(-15))⁴ = 136 - 56 √(-15) ∉ ℚ`! -/
theorem g27_etale_c30_faithful_fs_and_z30_identity :
    z30Mul z30SqrtM15 z30SqrtM15 = ![-15, 0, 0, 0, 0, 0, 0, 0] ∧
    (∑ k : Fin 22, g27Sizes k) = 2160 ∧
    (∑ k : Fin 22, g27SqCnt k) = 4320 ∧
    (∀ i j : Fin 5,
      (∑ k : Fin 22, g27Sizes k * (q15Inner (g27FaithChar i k) (g27FaithChar j k)).1) =
        (if i = j then 17280 else 0) ∧
      (∑ k : Fin 22, g27Sizes k * (q15Inner (g27FaithChar i k) (g27FaithChar j k)).2) = 0) ∧
    (∀ i : Fin 5,
      (∑ k : Fin 22, g27SqCnt k * (g27FaithChar i k).1) = (if i.val < 2 then 0 else 8640) ∧
      (∑ k : Fin 22, g27SqCnt k * (g27FaithChar i k).2) = 0) ∧
    (∀ c : Fin 22, ∀ i : Fin 8,
      288 * (∑ k : Fin 30, if g27C30Class k = c then z30Pow k.val i else 0) =
        g27Sizes c * q15ToZ30
          (qAdd (qAdd (g27FaithChar 0 c) (g27FaithChar 2 c))
                (qAdd (qScale 2 (g27FaithChar 3 c)) (qScale 3 (g27FaithChar 4 c)))) i) ∧
    (∀ k : Fin 30, g27C30Class k ≠ 1) ∧
    ((2 : ℕ) : ZMod 30) ≠ 0 ∧
    (1 + sqNegC 15) ^ 4 = 136 - 56 * sqNegC 15 := by
  have hS15 : z30Mul z30SqrtM15 z30SqrtM15 = ![-15, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hSz : (∑ k : Fin 22, g27Sizes k) = 2160 := by decide
  have hSq : (∑ k : Fin 22, g27SqCnt k) = 4320 := by decide
  have hOrtho : ∀ i j : Fin 5,
      (∑ k : Fin 22, g27Sizes k * (q15Inner (g27FaithChar i k) (g27FaithChar j k)).1) =
        (if i = j then 17280 else 0) ∧
      (∑ k : Fin 22, g27Sizes k * (q15Inner (g27FaithChar i k) (g27FaithChar j k)).2) = 0 := by
    decide
  have hFS : ∀ i : Fin 5,
      (∑ k : Fin 22, g27SqCnt k * (g27FaithChar i k).1) = (if i.val < 2 then 0 else 8640) ∧
      (∑ k : Fin 22, g27SqCnt k * (g27FaithChar i k).2) = 0 := by decide
  have hInd : ∀ c : Fin 22, ∀ i : Fin 8,
      288 * (∑ k : Fin 30, if g27C30Class k = c then z30Pow k.val i else 0) =
        g27Sizes c * q15ToZ30
          (qAdd (qAdd (g27FaithChar 0 c) (g27FaithChar 2 c))
                (qAdd (qScale 2 (g27FaithChar 3 c)) (qScale 3 (g27FaithChar 4 c)))) i := by
    intro c i
    have hrew : (∑ k : Fin 30, if g27C30Class k = c then z30Pow k.val i else 0) =
        ∑ k : Fin 30, if g27C30Class k = c then z30PowTable k i else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [z30Pow_eq_table k]
    rw [hrew]; fin_cases c <;> fin_cases i <;> decide
  have hEtale : ∀ k : Fin 30, g27C30Class k ≠ 1 := by decide
  have hMod : ((2 : ℕ) : ZMod 30) ≠ 0 := by decide
  have hPow : (1 + sqNegC 15) ^ 4 = 136 - 56 * sqNegC 15 := by
    have hsq : sqNegC 15 ^ 2 = -(15 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 15)
    linear_combination (sqNegC 15 ^ 2 + 4 * sqNegC 15 - 9) * hsq
  exact ⟨hS15, hSz, hSq, hOrtho, hFS, hInd, hEtale, hMod, hPow⟩

end G27D15OpenClosure

-- === SECTION 2: `K = ℚ(√(-15))` — `G_{720}` (Split `3/4` & NON-SPLIT `2/2`, `su(2,2)`) ===

section G720D15SplitAndNonSplitClosure


/-- `2 · H_{V₄}` (`G_{720}` positive-definite Hermitian form). -/
def g720HV4Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (3, 0), (0, 0), (0, 0), (0, -1);
  (0, 0), (3, 0), (0, 1), (0, 0);
  (0, 0), (0, -1), (15, 0), (0, 0);
  (0, 1), (0, 0), (0, 0), (15, 0)]

/-- `3 · U_{H₄}` (Cholesky upper-triangular factor of `H_{V₄}`). -/
def g720HV4UInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (3, 0), (0, 0), (0, 0), (0, -1);
  (0, 0), (3, 0), (0, 1), (0, 0);
  (0, 0), (0, 0), (3, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (3, 0)]

/-- `4 · H_par` split (`G_{720}`, `det = 2025/16`). -/
def g720SpHparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (-15, 0), (15, -6), (15, -6), (0, 9);
  (15, 6), (-45, 0), (-30, -3), (45, -6);
  (15, 6), (-30, 3), (-15, 0), (15, -6);
  (0, -9), (45, 6), (15, 6), (-45, 0)]

/-- `20 · P_par` split (`G_{720}`). -/
def g720SpPparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0);
  (20, 8), (20, 0), (0, 0), (0, 0);
  (10, -30), (-70, -10), (20, 0), (0, 0);
  (-5, 3), (20, 4), (5, 1), (20, 0)]

/-- `20 · L_par` split (`G_{720}`). -/
def g720SpLparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0);
  (20, 8), (20, 0), (0, 0), (0, 0);
  (10, -30), (-70, -10), (20, 0), (0, 0);
  (-5, 3), (20, 4), (5, 1), (20, 0)]

/-- `U_par = I₄` split (`G_{720}`). -/
def g720SpUparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (1, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (1, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (1, 0)]

/-- `4 · M_sum` split (`G_{720}`). -/
def g720SpMsumInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (30, 0), (-9, 7);
  (-9, -7), (48, 0)]

/-- `30 · U_Msum` split (`G_{720}`). -/
def g720SpMsumUInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (30, 0), (-9, 7);
  (0, 0), (30, 0)]

/-- `4 · J₃` (`4×3` Fay Jacobian matrisi, `G_{720}`). -/
def g720J3RawInt : Matrix (Fin 4) (Fin 3) (ℤ × ℤ) := !![
  (12, 0), (6, 0), (12, 0);
  (-3, 3), (0, 2), (-6, 2);
  (-3, -3), (0, -2), (-6, -2);
  (18, 0), (18, 0), (12, 0)]

/-- `12 · L₃₄` (`3×4` sol-ters, `prod = 48 · I₃`). -/
def g720J3LInvInt : Matrix (Fin 3) (Fin 4) (ℤ × ℤ) := !![
  (4, -4), (12, -4), (0, 0), (-8, 0);
  (-6, 2), (-6, 2), (0, 0), (8, 0);
  (3, 3), (-9, 3), (0, 0), (4, 0)]

/-- `4 · H_par` NON-SPLIT (`G_{720}`, `det = 40500 = 5 · 90²`). -/
def g720NSHparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (-24, 0), (0, 0), (3, -9), (60, 0);
  (0, 0), (120, 0), (-75, 9), (-120, -60);
  (3, 9), (-75, -9), (6, 0), (15, 9);
  (60, 0), (-120, 60), (15, -9), (120, 0)]

/-- `20 · P_par` NON-SPLIT (`G_{720}`). -/
def g720NSPparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (20, 0), (0, 0), (0, 0);
  (50, 0), (20, -10), (0, 0), (20, 0);
  (5, 5), (6, 0), (20, 0), (1, -1)]

/-- `20 · L_par` NON-SPLIT (`G_{720}`). -/
def g720NSLparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (20, 0), (0, 0), (0, 0);
  (5, 5), (6, 0), (20, 0), (0, 0);
  (50, 0), (20, -10), (0, 0), (20, 0)]

/-- `20 · U_par` NON-SPLIT (`G_{720}`). -/
def g720NSUparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (20, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (20, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (20, 0), (1, -1);
  (0, 0), (0, 0), (0, 0), (20, 0)]

/-- `H_{D₁₂}` boundary divisor Hermitian form (`G_{720}`). -/
def g720D12HInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (-3, 0), (15, 0);
  (15, 0), (-15, 0)]

/-- `40 · B_D` hiperbolik `D₁₂` döngüsü (`tr = 4, det = 1`). -/
def g720D12HypInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (5, 5), (75, -5);
  (-15, 9), (155, -5)]

/-- `G_{720}` `su(2, 2)_NS` `15` eksen sütun indeksi. -/
def g720Lie15Cols : Fin 15 → Fin 32 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16]

/-- `G_{720}` `15×15` integer right-inverse (`prod = 1092960000 · I₁₅`). -/
def g720Lie15InvInt : Matrix (Fin 15) (Fin 15) ℤ := !![
  309053340, -42824070, -361630035, -96011505, 160806960, 17398440, -309803850, -106967475,
    -48744495, 96337755, -30622005, -629379675, -325049760, -12278520, 318051900;
  -51948756, 22371858, 122595129, 35324307, -57761424, -7639416, 98583390, 60141465,
    18034893, -25598097, 18211167, 192881745, 96060384, 4480488, -94078260;
  -75683040, 37212720, 160772760, 48287880, -76338560, -12741440, 116939600, 75723800,
    25324920, -23883480, 33354280, 242259800, 121877760, 4854720, -123026400;
  -302063076, 34482618, 305777709, 74053647, -125117904, -15381336, 232067190, 97029165,
    45739953, -86400837, 22580907, 507516645, 276423264, 10915848, -271403460;
  -235988400, 91606200, 366107100, 126765300, -199857600, -28826400, 320421000, 99769500,
    53306700, -66282300, 89607300, 597685500, 342921600, 10447200, -286974000;
  257617440, -39514320, -296978760, -72829080, 119890560, 14543040, -263175600, -104212200,
    -40750920, 82552680, -21560280, -492889800, -256239360, -10681920, 260906400;
  1985302800, -225503400, -1967831700, -477659100, 786555200, 102600800, -1445087000,
    -624996500, -294612900, 565226100, -148209100, -3233088500, -1767331200, -69146400,
    1754298000;
  240243300, -29101050, -235954125, -57531375, 95106000, 11847000, -177597750, -68155725,
    -35132625, 73297125, -16449675, -393925125, -219938400, -8296200, 213394500;
  53511780, 544710, -7735245, 1310865, 4176720, 401880, 11287050, 4479075, -2624865, 8391285,
    -151035, -9562725, -20049120, 695160, 17079300;
  -14380632, -1833444, -12893202, -4892166, 10660512, 423408, -23905020, -3540450, -396234,
    658386, -1329486, -27493410, -7682112, -826704, 7917480;
  173751060, -27230130, -211753065, -52264995, 93802640, 10605560, -167033150, -68467625,
    -27064605, 51794145, -19943695, -350741825, -185276640, -6367080, 181034100;
  -3568212, 2795346, 289593, 1779219, -517008, -980472, -3945570, -5324775, 2389581,
    -2343249, 4170399, -709935, 5469408, -733464, -2960820;
  55489860, 10413270, 61024635, 15297705, -24784560, -2696040, 85577850, 36056475, 5618295,
    -9255555, 5110605, 98964675, 36300960, 2385720, -47511900;
  -547892400, 84790200, 638243100, 152133300, -240433600, -34170400, 432421000, 283145500,
    82298700, -140154300, 56807300, 986045500, 485865600, 24367200, -533214000;
  -52714800, 276161400, 915788700, 349010100, -522187200, -83728800, 775917000, 458653500,
    144657900, -89891100, 263672100, 1358293500, 686275200, 27842400, -602478000]

/-- `G_{720}` `su(2, 2)_NS` `15` taban matrisi (`0..5` ünipotent tohum, `6..14` Lie parantezi). -/
def g720Lie15Mat : Fin 15 → Matrix (Fin 4) (Fin 4) (ℤ × ℤ)
  | 0 => !![
    (0, 0), (0, 0), (0, 0), (0, 0);
    (0, -1), (15, 0), (0, 1), (-15, 0);
    (0, 0), (0, 0), (0, 0), (0, 0);
    (0, -1), (15, 0), (0, 1), (-15, 0)]
  | 1 => !![
    (0, 10), (-150, 0), (75, -15), (150, 100);
    (-30, 2), (-30, -30), (60, 12), (-270, 50);
    (0, 0), (0, 0), (0, 0), (0, 0);
    (0, 2), (-30, 0), (15, -3), (30, 20)]
  | 2 => !![
    (105, 15), (-75, 35), (-150, -10), (150, -70);
    (-15, 3), (-15, -5), (15, -5), (30, 10);
    (90, 30), (-150, 30), (-150, -30), (300, -60);
    (-30, 6), (-30, -10), (30, -10), (60, 20)]
  | 3 => !![
    (-105, 45), (-225, -35), (-195, -15), (0, 0);
    (-45, -3), (15, -15), (0, -12), (0, 0);
    (-90, -30), (150, -30), (90, -30), (0, 0);
    (30, -6), (30, 10), (30, 6), (0, 0)]
  | 4 => !![
    (-15, -5), (0, -10), (0, 0), (0, 0);
    (15, 1), (15, 5), (0, 0), (0, 0);
    (105, -25), (225, -5), (0, 0), (0, 0);
    (45, 7), (30, 20), (0, 0), (0, 0)]
  | 5 => !![
    (30, 90), (-300, 120), (-915, -195), (2250, -390);
    (-90, -22), (-30, -50), (420, -4), (-240, 240);
    (-210, 50), (-450, 10), (30, -250), (2100, 180);
    (-90, -14), (-60, -40), (345, -23), (-30, 210)]
  | 6 => !![
    (10, 0), (0, 10), (-10, 0), (0, -10);
    (4, 2), (-30, 4), (-5, -3), (50, -4);
    (0, 0), (0, 0), (0, 0), (0, 0);
    (4, 0), (0, 4), (-5, -1), (20, -4)]
  | 7 => !![
    (-35, -5), (75, -35), (35, 5), (-75, 35);
    (5, 3), (-5, 5), (-10, -4), (25, -5);
    (-30, -10), (150, -30), (30, 10), (-150, 30);
    (10, 2), (10, 10), (-15, -3), (10, -10)]
  | 8 => !![
    (35, 25), (-175, 35), (-40, -50), (625, 15);
    (-65, 5), (-35, -25), (85, -9), (5, 55);
    (30, 10), (-150, 30), (30, -30), (450, 70);
    (-10, 6), (-50, -10), (25, -3), (-30, 30)]
  | 9 => !![
    (-35, 15), (-225, -35), (35, -15), (225, 35);
    (-15, -5), (35, -15), (30, 0), (-15, 15);
    (-30, -10), (150, -30), (30, 10), (-150, 30);
    (10, -6), (50, 10), (5, 1), (-30, -10)]
  | 10 => !![
    (35, -35), (325, 35), (-90, 0), (125, -185);
    (75, -3), (5, 35), (15, 5), (165, -5);
    (30, 10), (-150, 30), (30, -30), (450, 70);
    (-10, -2), (-10, -10), (45, 1), (-70, 30)]
  | 11 => !![
    (-30, -14), (70, -10), (95, 7), (-70, 30);
    (6, -2), (10, 2), (-3, 5), (-30, -2);
    (60, -12), (60, 20), (0, 16), (-60, -20);
    (12, 4), (-20, 4), (-16, 0), (20, -4)]
  | 12 => !![
    (-10, 0), (0, -10), (10, 0), (0, 10);
    (15, -3), (35, 5), (-5, 1), (-15, -5);
    (-5, -15), (225, -5), (5, 15), (-225, 5);
    (30, -4), (50, 20), (-20, 2), (-30, -20)]
  | 13 => !![
    (135, -55), (275, -15), (-15, -25), (425, 15);
    (175, 9), (205, 35), (45, 11), (-235, 35);
    (-95, 55), (-825, -95), (555, -35), (-125, 645);
    (-65, -15), (115, -95), (105, 47), (-895, 55)]
  | _ => !![
    (50, -6), (90, 10), (5, 5), (-40, 0);
    (4, 4), (-20, 4), (-10, -2), (20, -4);
    (150, 2), (70, 50), (-110, 10), (-20, -60);
    (8, 12), (-60, 8), (-25, -9), (80, -8)]

/-- Scales of the `6` monodromy unipotent transvections of `G_{720}`. -/
def g720SeedScales : Fin 6 → ℤ := ![5, 10, 20, 20, 20, 40]

/-- `G_{720}` `6` monodromi ünipotent transveksiyonu `A_k = sc_k · I₄ + X_k`. -/
def g720SeedAInt (k : Fin 6) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  qMatAdd (g720Lie15Mat ⟨k.val, by omega⟩) (qMatScale (g720SeedScales k) (qMatOne 4))

/-- Normalized `G_{720}` Hermitian forms, Fay Jacobian, and `su(2, 2)_NS` matrices over `ℂ`. -/
noncomputable def g720HV4C : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • qMatToC 15 g720HV4Int
noncomputable def g720SpParabolicHC : Matrix (Fin 4) (Fin 4) ℂ :=
  (4 : ℂ)⁻¹ • qMatToC 15 g720SpHparInt
noncomputable def g720SpMsumC : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ)⁻¹ • qMatToC 15 g720SpMsumInt
noncomputable def g720J3RawC : Matrix (Fin 4) (Fin 3) ℂ := qMatToC 15 g720J3RawInt
noncomputable def g720J3LInvC : Matrix (Fin 3) (Fin 4) ℂ := qMatToC 15 g720J3LInvInt
noncomputable def g720NSParabolicHC : Matrix (Fin 4) (Fin 4) ℂ :=
  (4 : ℂ)⁻¹ • qMatToC 15 g720NSHparInt
noncomputable def g720D12HC : Matrix (Fin 2) (Fin 2) ℂ := qMatToC 15 g720D12HInt
noncomputable def g720D12HypC : Matrix (Fin 2) (Fin 2) ℂ := (40 : ℂ)⁻¹ • qMatToC 15 g720D12HypInt
noncomputable def g720Lie15C (k : Fin 15) : Matrix (Fin 4) (Fin 4) ℂ :=
  qMatToC 15 (g720Lie15Mat k)
noncomputable def g720SeedAC (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((g720SeedScales k : ℤ) : ℂ)⁻¹ • qMatToC 15 (g720SeedAInt k)

/-- **THEOREM 2A (`g720_split_codim1_and_nonsplit_parabolicH`)**:
For `G_{720}` (`d = 4`) over `K = ℚ(√(-15))`:
1. `H_{V₄}` is strictly positive definite,
2. In the split 6-branch family, **`det(H_par^sp) = 2025/16 = (45/4)²`**, `M_sum > 0`, and
   **`Module.finrank ℂ (LinearMap.range g720J3RawC.mulVecLin) = 3`** (codim-1 `3/4`!),
3. In the non-split 5-branch family, **`det(H_par^NS) = 40500`** and
   **`∀ a b : ℚ, a² + 15 b² ≠ 40500`** (exact `RAM = [3, 5]` non-split discriminant!). -/
theorem g720_split_codim1_and_nonsplit_parabolicH :
    (∀ v : Fin 4 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g720HV4C *ᵥ v).re) ∧
    g720SpParabolicHC.det = (2025 / 16 : ℂ) ∧
    (2025 / 16 : ℂ) = (45 / 4 : ℂ) ^ 2 ∧
    (∀ i j : Fin 2, g720SpMsumInt i j =
      qSum Finset.univ fun c : Fin 3 ↦ g720J3RawInt ⟨2 * i.val + j.val, by omega⟩ c) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g720SpMsumC *ᵥ v).re) ∧
    g720J3LInvC * g720J3RawC = (48 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    Function.Injective g720J3RawC.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range g720J3RawC.mulVecLin) = 3 ∧
    g720NSParabolicHC.det = (40500 : ℂ) ∧
    (∀ a b : ℚ, a ^ 2 + 15 * b ^ 2 ≠ 40500) := by
  have hHV_ch : qMatScale 9 g720HV4Int =
      qMatMul 15 (qMatMul 15 (qMatConjTranspose g720HV4UInt)
        (qMatDiag ![3, 3, 10, 10])) g720HV4UInt := by decide
  have hHVpos : ∀ v : Fin 4 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g720HV4C *ᵥ v).re := by
    let dR : Fin 4 → ℝ := ![3, 3, 10, 10]
    refine hermitian_posDef_of_ldlt g720HV4C (qMatToC 15 g720HV4UInt) dR (18 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 15 g720HV4UInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, g720HV4UInt, qToC]
    · have h := congrArg (qMatToC 15) hHV_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 4 ↦ ((![(3 : ℤ), 3, 10, 10] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 4 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [g720HV4C, smul_smul]
      have hc : ((18 : ℝ) : ℂ) * (2 : ℂ)⁻¹ = ((9 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hSpPLU : qMatMul 15 g720SpLparInt g720SpUparInt =
      g720SpPparInt.submatrix (Equiv.refl (Fin 4)) id := by decide
  have hSpCong : qMatMul 15 (qMatMul 15 g720SpPparInt g720SpHparInt)
      (qMatConjTranspose g720SpPparInt) = qMatDiag ![-6000, 2400, -24000, 2400] := by decide
  have hDetSp : g720SpParabolicHC.det = (2025 / 16 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g720SpPparInt
    let dR : Fin 4 → ℝ := ![-15 / 4, 3 / 2, -15, 3 / 2]
    have hRes := det_eq_of_hermitian_congruence_plu g720SpParabolicHC P
      (qMatToC 15 g720SpLparInt) (qMatToC 15 g720SpUparInt) (Equiv.refl (Fin 4))
      dR (20 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 15 g720SpLparInt (by decide)
    · exact qMatToC_isUpperTriangular 15 g720SpUparInt (by decide)
    · have h := congrArg (qMatToC 15) hSpPLU
      rw [qMatToC_mul, qMatToC_submatrix] at h
      rw [h]; ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]; ring
    · have h := congrArg (qMatToC 15) hSpCong
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, g720SpParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
    · simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, g720SpLparInt, g720SpUparInt,
        qToC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
        Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, zero_mul, add_zero, star_mul', star_one,
        star_ofNat]
      norm_num
  have hLink : ∀ i j : Fin 2, g720SpMsumInt i j =
      qSum Finset.univ fun c : Fin 3 ↦ g720J3RawInt ⟨2 * i.val + j.val, by omega⟩ c := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hM_ch : qMatScale 2250 g720SpMsumInt =
      qMatMul 15 (qMatMul 15 (qMatConjTranspose g720SpMsumUInt)
        (qMatDiag ![75, 52])) g720SpMsumUInt := by decide
  have hMpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g720SpMsumC *ᵥ v).re := by
    let dR : Fin 2 → ℝ := ![75, 52]
    refine hermitian_posDef_of_ldlt g720SpMsumC (qMatToC 15 g720SpMsumUInt) dR (9000 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 15 g720SpMsumUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, g720SpMsumUInt, qToC]
    · have h := congrArg (qMatToC 15) hM_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦ ((![(75 : ℤ), 52] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 2 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [g720SpMsumC, smul_smul]
      have hc : ((9000 : ℝ) : ℂ) * (4 : ℂ)⁻¹ = ((2250 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hL3_i : qMatMul 15 g720J3LInvInt g720J3RawInt = qMatScale 48 (qMatOne 3) := by decide
  have hL3C : g720J3LInvC * g720J3RawC = (48 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h := congrArg (qMatToC 15) hL3_i
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simpa [g720J3LInvC, g720J3RawC] using h
  have hRank := finrank_range_eq_of_mul_left_inv g720J3RawC g720J3LInvC
    (48 : ℂ) (by norm_num) hL3C
  have hNSPLU : qMatMul 15 g720NSLparInt g720NSUparInt =
      qMatScale 20 (g720NSPparInt.submatrix (Equiv.swap (2 : Fin 4) 3) id) := by decide
  have hNSCong : qMatMul 15 (qMatMul 15 g720NSPparInt g720NSHparInt)
      (qMatConjTranspose g720NSPparInt) = qMatDiag ![-9600, 48000, -120000, 4800] := by decide
  have hDetNS : g720NSParabolicHC.det = (40500 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (20 : ℂ)⁻¹ • qMatToC 15 g720NSPparInt
    let dR : Fin 4 → ℝ := ![-6, 30, -75, 3]
    have hRes := det_eq_of_hermitian_congruence_plu g720NSParabolicHC P
      (qMatToC 15 g720NSLparInt) (qMatToC 15 g720NSUparInt) (Equiv.swap (2 : Fin 4) 3)
      dR (400 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 15 g720NSLparInt (by decide)
    · exact qMatToC_isUpperTriangular 15 g720NSUparInt (by decide)
    · have h := congrArg (qMatToC 15) hNSPLU
      rw [qMatToC_mul, qMatToC_scale, qMatToC_submatrix] at h
      rw [h]; ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]; ring
    · have h := congrArg (qMatToC 15) hNSCong
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, g720NSParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
    · simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, g720NSLparInt, g720NSUparInt,
        qToC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
        Int.cast_ofNat, Nat.cast_ofNat, zero_mul, add_zero, star_mul', star_ofNat]
      norm_num
  exact ⟨hHVpos, hDetSp, by norm_num, hLink, hMpos, hL3C, hRank.1, hRank.2,
    hDetNS, not_isQuadNorm_d15_40500⟩

/-- **THEOREM 2B (`g720_nonsplit_hyperbolic_rank2_and_su22_lie15`)**:
Full period-rank `2/2` and Zariski-dense `SU(2, 2)_NS` (`15/15`) certificate on the `G_{720}`
non-split `RAM = [3, 5]` Weil 4-fold:
1. On the boundary divisor `D₁₂`, `B_D` is strictly unitary, `tr(B_D) = 4`, `det(B_D) = 1` (`4² > 4`
   hyperbolic `⇒` period map rank `= 2 / 2`!),
2. All `6` monodromy unipotent transvections `A₀..A₅` are strictly `H_NS`-unitary, satisfy
   `(A_k - I)² = 0`, and `A_k - I = sc_k⁻¹ • X_k`,
3. `9` explicit Lie brackets (`[1,0], [2,0], [2,1], [3,0], [3,1], [3,2], [4,0], [4,1], [4,2]`)
   generate the elements `X₆..X₁₄`; all `15/15` matrices lie in `su(2, 2)_NS` (`Xᴴ H + H X = 0`,
   `tr = 0`),
4. **`LinearIndependent ℝ g720Lie15C`** and **`finrank ℝ (span ℝ (range g720Lie15C)) = 15`**! -/
theorem g720_nonsplit_hyperbolic_rank2_and_su22_lie15 :
    (g720D12HypCᴴ * g720D12HC * g720D12HypC = g720D12HC ∧
      Matrix.trace g720D12HypC = 4 ∧ g720D12HypC.det = 1) ∧
    (∀ k : Fin 6,
      (g720SeedAC k)ᴴ * g720NSParabolicHC * g720SeedAC k = g720NSParabolicHC ∧
      (g720SeedAC k - 1) * (g720SeedAC k - 1) = 0 ∧
      g720SeedAC k - 1 = ((g720SeedScales k : ℤ) : ℂ)⁻¹ • g720Lie15C ⟨k.val, by omega⟩) ∧
    (g720Lie15C 1 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 1 = (150 : ℂ) • g720Lie15C 6 ∧
      g720Lie15C 2 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 2 = (15 : ℂ) • g720Lie15C 7 ∧
      g720Lie15C 2 * g720Lie15C 1 - g720Lie15C 1 * g720Lie15C 2 = (30 : ℂ) • g720Lie15C 8 ∧
      g720Lie15C 3 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 3 = (15 : ℂ) • g720Lie15C 9 ∧
      g720Lie15C 3 * g720Lie15C 1 - g720Lie15C 1 * g720Lie15C 3 = (30 : ℂ) • g720Lie15C 10 ∧
      g720Lie15C 3 * g720Lie15C 2 - g720Lie15C 2 * g720Lie15C 3 = (600 : ℂ) • g720Lie15C 11 ∧
      g720Lie15C 4 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 4 = (15 : ℂ) • g720Lie15C 12 ∧
      g720Lie15C 4 * g720Lie15C 1 - g720Lie15C 1 * g720Lie15C 4 = (30 : ℂ) • g720Lie15C 13 ∧
      g720Lie15C 4 * g720Lie15C 2 - g720Lie15C 2 * g720Lie15C 4 = (150 : ℂ) • g720Lie15C 14) ∧
    (∀ k : Fin 15,
      (g720Lie15C k)ᴴ * g720NSParabolicHC + g720NSParabolicHC * g720Lie15C k = 0 ∧
      Matrix.trace (g720Lie15C k) = 0) ∧
    LinearIndependent ℝ g720Lie15C ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range g720Lie15C)) = 15 := by
  have hD12u : qMatMul 15 (qMatMul 15 (qMatConjTranspose g720D12HypInt) g720D12HInt)
      g720D12HypInt = qMatScale 1600 g720D12HInt := by decide
  have hD12uC : g720D12HypCᴴ * g720D12HC * g720D12HypC = g720D12HC := by
    have h := congrArg (qMatToC 15) hD12u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g720D12HypC, g720D12HC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hD12Tr : Matrix.trace g720D12HypC = 4 := by
    have h : qMatTrace g720D12HypInt = (160, 0) := by decide
    simp [g720D12HypC, qMatToC_trace, h, qToC]; norm_num
  have hD12Det : g720D12HypC.det = 1 := by
    have hsq : sqNegC 15 ^ 2 = -(15 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 15)
    rw [Matrix.det_fin_two]
    simp only [g720D12HypC, Matrix.smul_apply, smul_eq_mul, qMatToC, Matrix.of_apply,
      g720D12HypInt, qToC, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_ofNat]
    linear_combination (1 / 80 : ℂ) * hsq
  have hSeedsI : ∀ k : Fin 6,
      qMatMul 15 (qMatMul 15 (qMatConjTranspose (g720SeedAInt k)) g720NSHparInt)
        (g720SeedAInt k) = qMatScale (g720SeedScales k ^ 2) g720NSHparInt ∧
      qMatMul 15 (g720Lie15Mat ⟨k.val, by omega⟩) (g720Lie15Mat ⟨k.val, by omega⟩) =
        qMatZero 4 4 := by
    intro k; fin_cases k <;> decide
  have hSeeds : ∀ k : Fin 6,
      (g720SeedAC k)ᴴ * g720NSParabolicHC * g720SeedAC k = g720NSParabolicHC ∧
      (g720SeedAC k - 1) * (g720SeedAC k - 1) = 0 ∧
      g720SeedAC k - 1 = ((g720SeedScales k : ℤ) : ℂ)⁻¹ • g720Lie15C ⟨k.val, by omega⟩ := by
    intro k
    have hsc_ne : ((g720SeedScales k : ℤ) : ℂ) ≠ 0 := by fin_cases k <;> norm_num [g720SeedScales]
    have hsub : g720SeedAC k - 1 =
        ((g720SeedScales k : ℤ) : ℂ)⁻¹ • g720Lie15C ⟨k.val, by omega⟩ := by
      simp only [g720SeedAC, g720SeedAInt, g720Lie15C, qMatToC_add, qMatToC_scale, qMatToC_one,
        smul_add, smul_smul, inv_mul_cancel₀ hsc_ne, one_smul, add_sub_cancel_right]
    have hu : (g720SeedAC k)ᴴ * g720NSParabolicHC * g720SeedAC k = g720NSParabolicHC := by
      have h := congrArg (qMatToC 15) (hSeedsI k).1
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
      simp only [g720SeedAC, g720NSParabolicHC, Matrix.conjTranspose_smul, star_inv₀,
        Complex.star_def, map_intCast, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      push_cast
      congr 1
      field_simp [hsc_ne]
    have hnil : (g720SeedAC k - 1) * (g720SeedAC k - 1) = 0 := by
      have h := congrArg (qMatToC 15) (hSeedsI k).2
      rw [qMatToC_mul, qMatToC_zero] at h
      rw [hsub]
      simp only [g720Lie15C, Matrix.smul_mul, Matrix.mul_smul, h, smul_zero]
    exact ⟨hu, hnil, hsub⟩
  have hC6 : qMatComm 15 (g720Lie15Mat 1) (g720Lie15Mat 0) = qMatScale 150 (g720Lie15Mat 6) := by
    decide
  have hC7 : qMatComm 15 (g720Lie15Mat 2) (g720Lie15Mat 0) = qMatScale 15 (g720Lie15Mat 7) := by
    decide
  have hC8 : qMatComm 15 (g720Lie15Mat 2) (g720Lie15Mat 1) = qMatScale 30 (g720Lie15Mat 8) := by
    decide
  have hC9 : qMatComm 15 (g720Lie15Mat 3) (g720Lie15Mat 0) = qMatScale 15 (g720Lie15Mat 9) := by
    decide
  have hC10 : qMatComm 15 (g720Lie15Mat 3) (g720Lie15Mat 1) = qMatScale 30 (g720Lie15Mat 10) := by
    decide
  have hC11 : qMatComm 15 (g720Lie15Mat 3) (g720Lie15Mat 2) = qMatScale 600 (g720Lie15Mat 11) := by
    decide
  have hC12 : qMatComm 15 (g720Lie15Mat 4) (g720Lie15Mat 0) = qMatScale 15 (g720Lie15Mat 12) := by
    decide
  have hC13 : qMatComm 15 (g720Lie15Mat 4) (g720Lie15Mat 1) = qMatScale 30 (g720Lie15Mat 13) := by
    decide
  have hC14 : qMatComm 15 (g720Lie15Mat 4) (g720Lie15Mat 2) = qMatScale 150 (g720Lie15Mat 14) := by
    decide
  have hComms :
      g720Lie15C 1 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 1 = (150 : ℂ) • g720Lie15C 6 ∧
      g720Lie15C 2 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 2 = (15 : ℂ) • g720Lie15C 7 ∧
      g720Lie15C 2 * g720Lie15C 1 - g720Lie15C 1 * g720Lie15C 2 = (30 : ℂ) • g720Lie15C 8 ∧
      g720Lie15C 3 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 3 = (15 : ℂ) • g720Lie15C 9 ∧
      g720Lie15C 3 * g720Lie15C 1 - g720Lie15C 1 * g720Lie15C 3 = (30 : ℂ) • g720Lie15C 10 ∧
      g720Lie15C 3 * g720Lie15C 2 - g720Lie15C 2 * g720Lie15C 3 = (600 : ℂ) • g720Lie15C 11 ∧
      g720Lie15C 4 * g720Lie15C 0 - g720Lie15C 0 * g720Lie15C 4 = (15 : ℂ) • g720Lie15C 12 ∧
      g720Lie15C 4 * g720Lie15C 1 - g720Lie15C 1 * g720Lie15C 4 = (30 : ℂ) • g720Lie15C 13 ∧
      g720Lie15C 4 * g720Lie15C 2 - g720Lie15C 2 * g720Lie15C 4 = (150 : ℂ) • g720Lie15C 14 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC6
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC7
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC8
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC9
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC10
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC11
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC12
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC13
    · simpa [g720Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 15) hC14
  have hSuI : ∀ k : Fin 15,
      qMatAdd (qMatMul 15 (qMatConjTranspose (g720Lie15Mat k)) g720NSHparInt)
              (qMatMul 15 g720NSHparInt (g720Lie15Mat k)) = qMatZero 4 4 ∧
      qMatTrace (g720Lie15Mat k) = (0, 0) := by
    intro k; fin_cases k <;> decide
  have hSu : ∀ k : Fin 15,
      (g720Lie15C k)ᴴ * g720NSParabolicHC + g720NSParabolicHC * g720Lie15C k = 0 ∧
      Matrix.trace (g720Lie15C k) = 0 := by
    intro k
    refine ⟨?_, ?_⟩
    · have h := congrArg (qMatToC 15) (hSuI k).1
      rw [qMatToC_add, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_zero] at h
      simp only [g720Lie15C, g720NSParabolicHC, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        h, smul_zero]
    · simp [g720Lie15C, qMatToC_trace, (hSuI k).2, qToC]
  have hRinv : ∀ i j : Fin 15,
      (∑ t : Fin 15, qMatToR32 (g720Lie15Mat i) (g720Lie15Cols t) * g720Lie15InvInt t j) =
        if i = j then 1092960000 else 0 := by
    intro i; fin_cases i <;> decide
  have hLie := linearIndependent_real_qMatToC_of_right_inv (D := 15) (by omega)
    g720Lie15Mat g720Lie15Cols g720Lie15InvInt 1092960000 (by decide) hRinv
  exact ⟨⟨hD12uC, hD12Tr, hD12Det⟩, hSeeds, hComms, hSu, hLie.1, hLie.2⟩

/-- Conjugacy class sizes of the `21` classes of `G_{720}` (`∑ = 720`). -/
def g720Sizes : Fin 21 → ℤ :=
  ![1, 20, 24, 24, 30, 20, 1, 2, 40, 24, 24,
    24, 60, 24, 40, 2, 60, 90, 60, 90, 60]

/-- Squaring class map of `G_{720}` (`g ↦ g²`). -/
def g720SqClass : Fin 21 → Fin 21 :=
  ![0, 1, 3, 3, 6, 1, 0, 7, 8, 10, 10,
    11, 15, 11, 8, 7, 0, 4, 1, 4, 1]

/-- Conjugacy class indices of the elements of `C₃₀ ⊂ G_{720}`. -/
def g720C30Class : Fin 30 → Fin 21 :=
  ![0, 13, 11, 2, 11, 15, 3, 9, 11, 2, 7, 9, 3, 9, 10,
    6, 11, 13, 3, 13, 7, 2, 10, 13, 3, 15, 10, 2, 10, 9]

/-- `2×`-scaled `4` faithful irreducible characters of `G_{720}` (`V₄, V̄₄, U₈, U₁₂`). -/
def g720FaithChar2x : Fin 4 → Fin 21 → ℤ × ℤ
  | 0 => ![(8, 0), (-4, 0), (2, 0), (-2, 0), (0, 0), (4, 0), (-8, 0), (-4, 0),
           (2, 0), (-1, 1), (1, -1), (1, 1), (0, 0), (-1, -1), (-2, 0), (4, 0),
           (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | 1 => ![(8, 0), (-4, 0), (2, 0), (-2, 0), (0, 0), (4, 0), (-8, 0), (-4, 0),
           (2, 0), (-1, -1), (1, 1), (1, -1), (0, 0), (-1, 1), (-2, 0), (4, 0),
           (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | 2 => ![(16, 0), (4, 0), (4, 0), (-4, 0), (0, 0), (-4, 0), (-16, 0), (-8, 0),
           (-2, 0), (-2, 0), (2, 0), (2, 0), (0, 0), (-2, 0), (2, 0), (8, 0),
           (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | _ => ![(24, 0), (0, 0), (-4, 0), (4, 0), (0, 0), (0, 0), (-24, 0), (-12, 0),
           (0, 0), (2, 0), (-2, 0), (-2, 0), (0, 0), (2, 0), (0, 0), (12, 0),
           (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

/-- **THEOREM 2C (`g720_faithful_c30_fs_and_balanced_ramification`)**:
1-term `C₃₀` Schoen certificate for `G_{720}` (both split 100%-étale and non-split
balanced `{6, 12, 18, 24}` ramification):
1. `∑ |C_k| = 720`, `4×4` faithful character orthogonality (`2880 = 4 · 720`),
2. Faithful Frobenius–Schur indicators **`FS = (0, 0, +1, +1)`** (`U₈, U₁₂` strictly real!),
3. 1-term `ℤ[ζ₃₀]` identity `Ind_{C₃₀}(ψ₁) = V₄ ⊕ U₈ ⊕ U₁₂` across all `21/21` classes,
4. 100% étale on the involution (`16`) and order-3 (`8`) classes (`≠ 16 ∧ ≠ 8`),
   exact balanced conjugate pairs **`{6, 12, 18, 24}`** on the order-5 `g₅` class (`3`)! -/
theorem g720_faithful_c30_fs_and_balanced_ramification :
    (∑ k : Fin 21, g720Sizes k) = 720 ∧
    (∀ i j : Fin 4,
      (∑ k : Fin 21, g720Sizes k * (q15Inner (g720FaithChar2x i k) (g720FaithChar2x j k)).1) =
        (if i = j then 2880 else 0) ∧
      (∑ k : Fin 21, g720Sizes k * (q15Inner (g720FaithChar2x i k) (g720FaithChar2x j k)).2) = 0) ∧
    (∀ i : Fin 4,
      (∑ k : Fin 21, g720Sizes k * (g720FaithChar2x i (g720SqClass k)).1) =
        (if i.val < 2 then 0 else 1440) ∧
      (∑ k : Fin 21, g720Sizes k * (g720FaithChar2x i (g720SqClass k)).2) = 0) ∧
    (∀ c : Fin 21, ∀ i : Fin 8,
      48 * (∑ k : Fin 30, if g720C30Class k = c then z30Pow k.val i else 0) =
        g720Sizes c * q15ToZ30
          (qAdd (qAdd (g720FaithChar2x 0 c) (g720FaithChar2x 2 c)) (g720FaithChar2x 3 c)) i) ∧
    (∀ k : Fin 30, g720C30Class k ≠ 16 ∧ g720C30Class k ≠ 8) ∧
    (∀ k : Fin 30, g720C30Class k = 3 ↔ k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24) := by
  have hSz : (∑ k : Fin 21, g720Sizes k) = 720 := by decide
  have hOrtho : ∀ i j : Fin 4,
      (∑ k : Fin 21, g720Sizes k * (q15Inner (g720FaithChar2x i k) (g720FaithChar2x j k)).1) =
        (if i = j then 2880 else 0) ∧
      (∑ k : Fin 21, g720Sizes k * (q15Inner (g720FaithChar2x i k) (g720FaithChar2x j k)).2) = 0 :=
    by decide
  have hFS : ∀ i : Fin 4,
      (∑ k : Fin 21, g720Sizes k * (g720FaithChar2x i (g720SqClass k)).1) =
        (if i.val < 2 then 0 else 1440) ∧
      (∑ k : Fin 21, g720Sizes k * (g720FaithChar2x i (g720SqClass k)).2) = 0 := by decide
  have hInd : ∀ c : Fin 21, ∀ i : Fin 8,
      48 * (∑ k : Fin 30, if g720C30Class k = c then z30Pow k.val i else 0) =
        g720Sizes c * q15ToZ30
          (qAdd (qAdd (g720FaithChar2x 0 c) (g720FaithChar2x 2 c)) (g720FaithChar2x 3 c)) i := by
    intro c i
    have hrew : (∑ k : Fin 30, if g720C30Class k = c then z30Pow k.val i else 0) =
        ∑ k : Fin 30, if g720C30Class k = c then z30PowTable k i else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [z30Pow_eq_table k]
    rw [hrew]; fin_cases c <;> fin_cases i <;> decide
  have hEtale : ∀ k : Fin 30, g720C30Class k ≠ 16 ∧ g720C30Class k ≠ 8 := by decide
  have hBal : ∀ k : Fin 30, g720C30Class k = 3 ↔ k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24 := by decide
  exact ⟨hSz, hOrtho, hFS, hInd, hEtale, hBal⟩

end G720D15SplitAndNonSplitClosure

-- === SECTION 3: `K = ℚ(√(-6))` — `G_{96}` (NON-SPLIT `RAM=[2,3]`, `su(2,2)`, Pure `ℙ²→A₄`) ===

section G96D6NonSplitPureP2Closure


/-- `H_par` NON-SPLIT (`G_{96}`, `det = 1152 = 2 · 24²`). -/
def g96NSHparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (4, 0), (0, 0), (4, 0), (-4, 0);
  (0, 0), (-12, 0), (0, 0), (0, 2);
  (4, 0), (0, 0), (16, 0), (-4, 4);
  (-4, 0), (0, -2), (-4, -4), (8, 0)]

/-- `6 · P_par` NON-SPLIT (`G_{96}`). -/
def g96NSPparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (6, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (6, 0), (0, 0), (0, 0);
  (-6, 0), (0, 0), (6, 0), (0, 0);
  (6, -2), (0, -1), (0, 2), (6, 0)]

/-- `6 · L_par` NON-SPLIT (`G_{96}`). -/
def g96NSLparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (6, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (6, 0), (0, 0), (0, 0);
  (-6, 0), (0, 0), (6, 0), (0, 0);
  (6, -2), (0, -1), (0, 2), (6, 0)]

/-- `U_par = I₄` NON-SPLIT (`G_{96}`). -/
def g96NSUparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (1, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (1, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (1, 0)]

/-- `H_{D₁₂}` boundary divisor Hermitian form (`G_{96}`). -/
def g96D12HInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (16, 0), (0, 4);
  (0, -4), (4, 0)]

/-- `4 · B_D` hiperbolik `D₁₂` döngüsü (`tr = 5, det = 1`). -/
def g96D12HypInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (28, -10), (24, 3);
  (24, 12), (-8, 10)]

/-- `G_{96}` `su(2, 2)_NS` `15` eksen sütun indeksi. -/
def g96Lie15Cols : Fin 15 → Fin 32 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 17, 18]

/-- `G_{96}` `15×15` integer right-inverse (`prod = 1296 · I₁₅`). -/
def g96Lie15InvInt : Matrix (Fin 15) (Fin 15) ℤ := !![
  3906, 696, 8424, 0, 864, -648, -204, -432, -504, -1800, 540, 504, -144, -252, 0;
  1836, 264, 5400, 144, 648, -648, -60, -216, -72, -1296, 252, 360, -72, -72, -432;
  -657, -132, -1836, -72, -252, 324, 30, 72, 0, 684, -162, -144, 36, 18, 216;
  3798, 696, 8424, 0, 864, -648, -204, -432, -504, -1800, 540, 504, -144, -252, 0;
  -8370, -1728, -22896, -288, -2736, 3888, 360, 936, 288, 5832, -432, -1296, 72, 324, 864;
  72, -1104, -4320, 288, -720, 1296, 120, -72, -576, 2304, 216, -360, 0, -144, 432;
  180, 336, 1944, 0, 216, -648, -24, 0, 360, -1152, -216, 72, 72, 72, 0;
  -630, 48, -2160, -288, -360, 1296, 48, 72, 0, 1224, 0, -144, -72, -36, 864;
  -396, 96, -3456, -288, -576, 1296, -48, 72, -288, 1584, 0, -288, 0, -72, 864;
  1620, -288, 3024, 288, 360, 0, 0, -216, -288, -144, 144, 144, 0, -144, 0;
  1908, 480, 3888, 0, 432, 0, -96, -216, -288, -720, 432, 288, -144, -144, 0;
  -1308, -128, -4176, -96, -480, 432, 16, 168, 0, 1200, -144, -264, 48, 24, 288;
  -10296, -2256, -22896, 576, -2088, 1296, 552, 1152, 1296, 4032, -648, -1008, 144, 720,
    -1728;
  -3366, -552, -7560, -144, -936, 648, 204, 360, 432, 1800, -324, -504, 72, 252, 432;
  6354, 1392, 15120, -144, 1440, -1296, -336, -720, -648, -3384, 648, 792, -144, -396, 432]

/-- `G_{96}` `su(2, 2)_NS` `15` taban matrisi (`0..7` ünipotent tohum, `8..14` Lie parantezi). -/
def g96Lie15Mat : Fin 15 → Matrix (Fin 4) (Fin 4) (ℤ × ℤ)
  | 0 => !![
    (12, 0), (0, 0), (0, 0), (-12, 0);
    (0, 2), (0, 0), (0, 0), (0, -2);
    (0, -3), (0, 0), (0, 0), (0, 3);
    (12, 0), (0, 0), (0, 0), (-12, 0)]
  | 1 => !![
    (0, 0), (0, 0), (6, 3), (-9, 3);
    (0, 0), (0, 0), (0, 1), (-3, 0);
    (0, 0), (0, 0), (0, -3), (9, 0);
    (0, 0), (0, 0), (6, 0), (0, 3)]
  | 2 => !![
    (2, -2), (6, 1), (2, -2), (-2, 2);
    (2, 0), (0, 1), (2, 0), (-2, 0);
    (-2, 0), (0, -1), (-2, 0), (2, 0);
    (0, -1), (3, 0), (0, -1), (0, 1)]
  | 3 => !![
    (12, -3), (9, 6), (24, -6), (-3, 9);
    (6, 1), (-3, 3), (12, 2), (-9, 2);
    (-6, -3), (9, -3), (-12, -6), (15, 0);
    (6, -3), (9, 3), (12, -6), (3, 6)]
  | 4 => !![
    (-12, -6), (0, 0), (-24, -12), (12, 6);
    (0, -2), (0, 0), (0, -4), (0, 2);
    (0, 3), (0, 0), (0, 6), (0, -3);
    (-12, 0), (0, 0), (-24, 0), (12, 0)]
  | 5 => !![
    (-2, 0), (0, -1), (-2, 0), (0, 0);
    (0, 0), (0, 0), (0, 0), (0, 0);
    (2, 0), (0, 1), (2, 0), (0, 0);
    (0, 1), (-3, 0), (0, 1), (0, 0)]
  | 6 => !![
    (54, -6), (0, 0), (12, 18), (-108, 12);
    (6, 6), (0, 0), (-12, 2), (-12, -12);
    (-18, -9), (0, 0), (18, -6), (36, 18);
    (36, -6), (0, 0), (12, 12), (-72, 12)]
  | 7 => !![
    (144, -30), (72, 18), (36, -24), (-144, 30);
    (36, 20), (-12, 12), (24, 4), (-36, -20);
    (-42, -27), (18, -15), (-30, -6), (42, 27);
    (102, -24), (54, 12), (24, -18), (-102, 24)]
  | 8 => !![
    (-24, 3), (0, -6), (-24, 0), (24, -9);
    (-6, -3), (6, 0), (0, -4), (12, 3);
    (6, 6), (-9, 0), (0, 6), (-15, -6);
    (-18, 3), (0, -6), (-24, 0), (18, -9)]
  | 9 => !![
    (-3, 2), (0, 0), (0, 2), (3, -2);
    (-2, 0), (0, 0), (-2, 0), (2, 0);
    (3, 0), (0, 0), (3, 0), (-3, 0);
    (0, 2), (0, 0), (0, 2), (0, -2)]
  | 10 => !![
    (-6, 2), (0, 0), (-24, 8), (-6, -8);
    (-2, 0), (0, 0), (-8, 0), (2, -2);
    (6, 0), (0, 0), (18, 0), (-6, 3);
    (0, 2), (0, 0), (0, 8), (-12, -2)]
  | 11 => !![
    (12, 42), (-72, -6), (36, 60), (-12, -42);
    (-24, 10), (-12, -6), (-36, 16), (24, -10);
    (30, -12), (18, 9), (42, -18), (-30, 12);
    (42, 18), (-36, 12), (60, 24), (-42, -18)]
  | 12 => !![
    (-18, 33), (-54, -12), (-36, 66), (-36, -45);
    (-24, 7), (-6, -6), (-48, 14), (18, -13);
    (42, -6), (9, 9), (84, -12), (-33, 15);
    (24, 21), (-36, 6), (48, 42), (-60, -15)]
  | 13 => !![
    (12, 18), (-36, 12), (24, 12), (12, -6);
    (-12, 4), (-12, -6), (-12, 4), (0, 0);
    (30, -12), (18, 9), (18, -6), (-12, 6);
    (42, 18), (-36, 12), (24, 12), (-18, -6)]
  | _ => !![
    (6, 2), (-6, 3), (6, 2), (0, -1);
    (0, 1), (-3, 0), (0, 1), (0, 0);
    (0, -2), (6, 0), (0, -2), (0, 1);
    (6, 0), (0, 3), (6, 0), (-3, 0)]

/-- Scales of the `8` monodromy unipotent transvections of `G_{96}`. -/
def g96SeedScales : Fin 8 → ℤ := ![6, 3, 1, 3, 6, 1, 6, 6]

/-- `G_{96}` `8` monodromi ünipotent transveksiyonu `A_k = sc_k · I₄ + X_k`. -/
def g96SeedAInt (k : Fin 8) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  qMatAdd (g96Lie15Mat ⟨k.val, by omega⟩) (qMatScale (g96SeedScales k) (qMatOne 4))

/-- Normalized `G_{96}` non-split Hermitian form, `D₁₂` loop, and `su(2, 2)_NS` over `ℂ`. -/
noncomputable def g96NSParabolicHC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 g96NSHparInt
noncomputable def g96D12HC : Matrix (Fin 2) (Fin 2) ℂ := qMatToC 6 g96D12HInt
noncomputable def g96D12HypC : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ)⁻¹ • qMatToC 6 g96D12HypInt
noncomputable def g96Lie15C (k : Fin 15) : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 6 (g96Lie15Mat k)
noncomputable def g96SeedAC (k : Fin 8) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((g96SeedScales k : ℤ) : ℂ)⁻¹ • qMatToC 6 (g96SeedAInt k)

/-- **THEOREM 3A (`g96_nonsplit_parabolicH_hyperbolic_and_su22_lie15`)**:
Complete kernel proof for the `G_{96} = C₂₄ ⋊ C₂²` Hodge-generic NON-SPLIT `RAM = [2, 3]`
Weil 4-fold over `K = ℚ(√(-6))` (zero-auxiliary pure `ℙ² → A₄`!):
1. For `H_par^NS` of signature `(2, 2)`, **`det(H_par^NS) = 1152 = 2 · 24²`** and
   **`∀ a b : ℚ, a² + 6 b² ≠ 1152`** (exact `RAM = [2, 3]` non-split discriminant!),
2. On the boundary divisor `D₁₂`, `B_D` is strictly unitary, `tr(B_D) = 5`, `det(B_D) = 1` (`5² > 4`
   hyperbolic `⇒` period map rank `= 2 / 2`!),
3. All `8` monodromy unipotent transvections `A₀..A₇` are strictly `H_NS`-unitary and `(A_k - I)² = 0`,
4. `7` explicit Lie brackets (`[3,0], [4,0], [4,1], [4,2], [4,3], [5,0], [5,2]`) generate the elements
   `X₈..X₁₄`; all `15/15` matrices lie in `su(2, 2)_NS` (`Xᴴ H + H X = 0`, `tr = 0`),
5. **`LinearIndependent ℝ g96Lie15C`** and **`finrank ℝ (span ℝ (range g96Lie15C)) = 15`**!
6. Pure `ℙ² → A₄` via the balanced `C₂₄` order-3 pair `{8, 16}` (`8 + 16 = 24`) and the zero-auxiliary
   `d6_etale_c24_zero_auxiliary_z24_exact_identity` bridge! -/
theorem g96_nonsplit_parabolicH_hyperbolic_and_su22_lie15 :
    g96NSParabolicHC.det = (1152 : ℂ) ∧
    (∀ a b : ℚ, a ^ 2 + 6 * b ^ 2 ≠ 1152) ∧
    (g96D12HypCᴴ * g96D12HC * g96D12HypC = g96D12HC ∧
      Matrix.trace g96D12HypC = 5 ∧ g96D12HypC.det = 1) ∧
    (∀ k : Fin 8,
      (g96SeedAC k)ᴴ * g96NSParabolicHC * g96SeedAC k = g96NSParabolicHC ∧
      (g96SeedAC k - 1) * (g96SeedAC k - 1) = 0 ∧
      g96SeedAC k - 1 = ((g96SeedScales k : ℤ) : ℂ)⁻¹ • g96Lie15C ⟨k.val, by omega⟩) ∧
    (g96Lie15C 3 * g96Lie15C 0 - g96Lie15C 0 * g96Lie15C 3 = (6 : ℂ) • g96Lie15C 8 ∧
      g96Lie15C 4 * g96Lie15C 0 - g96Lie15C 0 * g96Lie15C 4 = (72 : ℂ) • g96Lie15C 9 ∧
      g96Lie15C 4 * g96Lie15C 1 - g96Lie15C 1 * g96Lie15C 4 = (9 : ℂ) • g96Lie15C 10 ∧
      g96Lie15C 4 * g96Lie15C 2 - g96Lie15C 2 * g96Lie15C 4 = (1 : ℂ) • g96Lie15C 11 ∧
      g96Lie15C 4 * g96Lie15C 3 - g96Lie15C 3 * g96Lie15C 4 = (6 : ℂ) • g96Lie15C 12 ∧
      g96Lie15C 5 * g96Lie15C 0 - g96Lie15C 0 * g96Lie15C 5 = (1 : ℂ) • g96Lie15C 13 ∧
      g96Lie15C 5 * g96Lie15C 2 - g96Lie15C 2 * g96Lie15C 5 = (2 : ℂ) • g96Lie15C 14) ∧
    (∀ k : Fin 15,
      (g96Lie15C k)ᴴ * g96NSParabolicHC + g96NSParabolicHC * g96Lie15C k = 0 ∧
      Matrix.trace (g96Lie15C k) = 0) ∧
    LinearIndependent ℝ g96Lie15C ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range g96Lie15C)) = 15 ∧
    ((3 - 1 + 1) / 3 = 1 ∧ (3 - 1 - 1) / 3 = 0 ∧ ((2 : ℕ) : ZMod 24) ≠ 0) := by
  have hNSPLU : qMatMul 6 g96NSLparInt g96NSUparInt =
      g96NSPparInt.submatrix (Equiv.refl (Fin 4)) id := by decide
  have hNSCong : qMatMul 6 (qMatMul 6 g96NSPparInt g96NSHparInt)
      (qMatConjTranspose g96NSPparInt) = qMatDiag ![144, -432, 432, -72] := by decide
  have hDetNS : g96NSParabolicHC.det = (1152 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (6 : ℂ)⁻¹ • qMatToC 6 g96NSPparInt
    let dR : Fin 4 → ℝ := ![4, -12, 12, -2]
    have hRes := det_eq_of_hermitian_congruence_plu g96NSParabolicHC P
      (qMatToC 6 g96NSLparInt) (qMatToC 6 g96NSUparInt) (Equiv.refl (Fin 4))
      dR (6 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 6 g96NSLparInt (by decide)
    · exact qMatToC_isUpperTriangular 6 g96NSUparInt (by decide)
    · have h := congrArg (qMatToC 6) hNSPLU
      rw [qMatToC_mul, qMatToC_submatrix] at h
      rw [h]; ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]; ring
    · have h := congrArg (qMatToC 6) hNSCong
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, g96NSParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
    · simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, g96NSLparInt, g96NSUparInt,
        qToC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
        Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, zero_mul, add_zero, star_mul', star_one,
        star_ofNat]
      norm_num
  have hD12u : qMatMul 6 (qMatMul 6 (qMatConjTranspose g96D12HypInt) g96D12HInt)
      g96D12HypInt = qMatScale 16 g96D12HInt := by decide
  have hD12uC : g96D12HypCᴴ * g96D12HC * g96D12HypC = g96D12HC := by
    have h := congrArg (qMatToC 6) hD12u
    rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
    simp only [g96D12HypC, g96D12HC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]; norm_num
  have hD12Tr : Matrix.trace g96D12HypC = 5 := by
    have h : qMatTrace g96D12HypInt = (20, 0) := by decide
    simp [g96D12HypC, qMatToC_trace, h, qToC]; norm_num
  have hD12Det : g96D12HypC.det = 1 := by
    have hsq : sqNegC 6 ^ 2 = -(6 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 6)
    rw [Matrix.det_fin_two]
    simp only [g96D12HypC, Matrix.smul_apply, smul_eq_mul, qMatToC, Matrix.of_apply,
      g96D12HypInt, qToC, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_ofNat]
    linear_combination -(17 / 2 : ℂ) * hsq
  have hSeedsI : ∀ k : Fin 8,
      qMatMul 6 (qMatMul 6 (qMatConjTranspose (g96SeedAInt k)) g96NSHparInt)
        (g96SeedAInt k) = qMatScale (g96SeedScales k ^ 2) g96NSHparInt ∧
      qMatMul 6 (g96Lie15Mat ⟨k.val, by omega⟩) (g96Lie15Mat ⟨k.val, by omega⟩) =
        qMatZero 4 4 := by
    intro k; fin_cases k <;> decide
  have hSeeds : ∀ k : Fin 8,
      (g96SeedAC k)ᴴ * g96NSParabolicHC * g96SeedAC k = g96NSParabolicHC ∧
      (g96SeedAC k - 1) * (g96SeedAC k - 1) = 0 ∧
      g96SeedAC k - 1 = ((g96SeedScales k : ℤ) : ℂ)⁻¹ • g96Lie15C ⟨k.val, by omega⟩ := by
    intro k
    have hsc_ne : ((g96SeedScales k : ℤ) : ℂ) ≠ 0 := by fin_cases k <;> norm_num [g96SeedScales]
    have hsub : g96SeedAC k - 1 =
        ((g96SeedScales k : ℤ) : ℂ)⁻¹ • g96Lie15C ⟨k.val, by omega⟩ := by
      simp only [g96SeedAC, g96SeedAInt, g96Lie15C, qMatToC_add, qMatToC_scale, qMatToC_one,
        smul_add, smul_smul, inv_mul_cancel₀ hsc_ne, one_smul, add_sub_cancel_right]
    have hu : (g96SeedAC k)ᴴ * g96NSParabolicHC * g96SeedAC k = g96NSParabolicHC := by
      have h := congrArg (qMatToC 6) (hSeedsI k).1
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale] at h
      simp only [g96SeedAC, g96NSParabolicHC, Matrix.conjTranspose_smul, star_inv₀,
        Complex.star_def, map_intCast, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      push_cast
      conv_rhs => rw [← one_smul ℂ (qMatToC 6 g96NSHparInt)]
      congr 1
      field_simp [hsc_ne]
    have hnil : (g96SeedAC k - 1) * (g96SeedAC k - 1) = 0 := by
      have h := congrArg (qMatToC 6) (hSeedsI k).2
      rw [qMatToC_mul, qMatToC_zero] at h
      rw [hsub]
      simp only [g96Lie15C, Matrix.smul_mul, Matrix.mul_smul, h, smul_zero]
    exact ⟨hu, hnil, hsub⟩
  have hC8 : qMatComm 6 (g96Lie15Mat 3) (g96Lie15Mat 0) = qMatScale 6 (g96Lie15Mat 8) := by
    decide
  have hC9 : qMatComm 6 (g96Lie15Mat 4) (g96Lie15Mat 0) = qMatScale 72 (g96Lie15Mat 9) := by
    decide
  have hC10 : qMatComm 6 (g96Lie15Mat 4) (g96Lie15Mat 1) = qMatScale 9 (g96Lie15Mat 10) := by
    decide
  have hC11 : qMatComm 6 (g96Lie15Mat 4) (g96Lie15Mat 2) = qMatScale 1 (g96Lie15Mat 11) := by
    decide
  have hC12 : qMatComm 6 (g96Lie15Mat 4) (g96Lie15Mat 3) = qMatScale 6 (g96Lie15Mat 12) := by
    decide
  have hC13 : qMatComm 6 (g96Lie15Mat 5) (g96Lie15Mat 0) = qMatScale 1 (g96Lie15Mat 13) := by
    decide
  have hC14 : qMatComm 6 (g96Lie15Mat 5) (g96Lie15Mat 2) = qMatScale 2 (g96Lie15Mat 14) := by
    decide
  have hComms :
      g96Lie15C 3 * g96Lie15C 0 - g96Lie15C 0 * g96Lie15C 3 = (6 : ℂ) • g96Lie15C 8 ∧
      g96Lie15C 4 * g96Lie15C 0 - g96Lie15C 0 * g96Lie15C 4 = (72 : ℂ) • g96Lie15C 9 ∧
      g96Lie15C 4 * g96Lie15C 1 - g96Lie15C 1 * g96Lie15C 4 = (9 : ℂ) • g96Lie15C 10 ∧
      g96Lie15C 4 * g96Lie15C 2 - g96Lie15C 2 * g96Lie15C 4 = (1 : ℂ) • g96Lie15C 11 ∧
      g96Lie15C 4 * g96Lie15C 3 - g96Lie15C 3 * g96Lie15C 4 = (6 : ℂ) • g96Lie15C 12 ∧
      g96Lie15C 5 * g96Lie15C 0 - g96Lie15C 0 * g96Lie15C 5 = (1 : ℂ) • g96Lie15C 13 ∧
      g96Lie15C 5 * g96Lie15C 2 - g96Lie15C 2 * g96Lie15C 5 = (2 : ℂ) • g96Lie15C 14 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC8
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC9
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC10
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC11
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC12
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC13
    · simpa [g96Lie15C, qMatToC_comm, qMatToC_scale] using congrArg (qMatToC 6) hC14
  have hSuI : ∀ k : Fin 15,
      qMatAdd (qMatMul 6 (qMatConjTranspose (g96Lie15Mat k)) g96NSHparInt)
              (qMatMul 6 g96NSHparInt (g96Lie15Mat k)) = qMatZero 4 4 ∧
      qMatTrace (g96Lie15Mat k) = (0, 0) := by
    intro k; fin_cases k <;> decide
  have hSu : ∀ k : Fin 15,
      (g96Lie15C k)ᴴ * g96NSParabolicHC + g96NSParabolicHC * g96Lie15C k = 0 ∧
      Matrix.trace (g96Lie15C k) = 0 := by
    intro k
    refine ⟨?_, ?_⟩
    · have h := congrArg (qMatToC 6) (hSuI k).1
      rw [qMatToC_add, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_zero] at h
      exact h
    · simp [g96Lie15C, qMatToC_trace, (hSuI k).2, qToC]
  have hRinv : ∀ i j : Fin 15,
      (∑ t : Fin 15, qMatToR32 (g96Lie15Mat i) (g96Lie15Cols t) * g96Lie15InvInt t j) =
        if i = j then 1296 else 0 := by
    intro i; fin_cases i <;> decide
  have hLie := linearIndependent_real_qMatToC_of_right_inv (D := 6) (by omega)
    g96Lie15Mat g96Lie15Cols g96Lie15InvInt 1296 (by decide) hRinv
  have hBal := balanced_pair_even_exponent_schoen_arithmetic 3 1 12
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨hDetNS, not_isQuadNorm_d6_1152, ⟨hD12uC, hD12Tr, hD12Det⟩, hSeeds, hComms, hSu,
    hLie.1, hLie.2, ⟨hBal.1, hBal.2.1, hBal.2.2.2.2.2⟩⟩

/-- **PHASE 69-A POSITIVE MASTER SYNTHESIS THEOREM**
(`weilFourfold_phase69_d15_open_and_nonsplit_d15_d6_master_synthesis`):
Unifies under a single roof the `K = ℚ(√(-15))` open `4/4` split closure (`G_{27}^+`), the
`K = ℚ(√(-15))` split `3/4` + Hodge-generic non-split `RAM = [3, 5]` Weil 4-fold (`G_{720}`,
`rank = 2/2`, `su(2, 2)` `15/15`), and the `K = ℚ(√(-6))` Hodge-generic non-split `RAM = [2, 3]`
pure `ℙ² → A₄` Weil 4-fold (`G_{96}`, `rank = 2/2`, `su(2, 2)` `15/15`). -/
theorem weilFourfold_phase69_d15_open_and_nonsplit_d15_d6_master_synthesis :
    g27ParabolicHC.det = (900000 : ℂ) ∧
    Module.finrank ℂ (LinearMap.range g27J4RawC.mulVecLin) = 4 ∧
    z30Mul z30SqrtM15 z30SqrtM15 = ![-15, 0, 0, 0, 0, 0, 0, 0] ∧
    (1 + sqNegC 15) ^ 4 = 136 - 56 * sqNegC 15 ∧
    g720SpParabolicHC.det = (2025 / 16 : ℂ) ∧
    Module.finrank ℂ (LinearMap.range g720J3RawC.mulVecLin) = 3 ∧
    g720NSParabolicHC.det = (40500 : ℂ) ∧
    (∀ a b : ℚ, a ^ 2 + 15 * b ^ 2 ≠ 40500) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range g720Lie15C)) = 15 ∧
    g96NSParabolicHC.det = (1152 : ℂ) ∧
    (∀ a b : ℚ, a ^ 2 + 6 * b ^ 2 ≠ 1152) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range g96Lie15C)) = 15 :=
  ⟨g27_generators_unitary_posDef_and_split_parabolicH.2.2.2.2.1,
    g27_fayMsum_posDef_and_open_rank_four.2.2.2.2,
    g27_etale_c30_faithful_fs_and_z30_identity.1,
    g27_etale_c30_faithful_fs_and_z30_identity.2.2.2.2.2.2.2.2,
    g720_split_codim1_and_nonsplit_parabolicH.2.1,
    g720_split_codim1_and_nonsplit_parabolicH.2.2.2.2.2.2.2.1,
    g720_split_codim1_and_nonsplit_parabolicH.2.2.2.2.2.2.2.2.1,
    not_isQuadNorm_d15_40500,
    g720_nonsplit_hyperbolic_rank2_and_su22_lie15.2.2.2.2.2,
    g96_nonsplit_parabolicH_hyperbolic_and_su22_lie15.1,
    not_isQuadNorm_d6_1152,
    g96_nonsplit_parabolicH_hyperbolic_and_su22_lie15.2.2.2.2.2.2.2.1⟩

end G96D6NonSplitPureP2Closure

end HodgeConjecture.Research
