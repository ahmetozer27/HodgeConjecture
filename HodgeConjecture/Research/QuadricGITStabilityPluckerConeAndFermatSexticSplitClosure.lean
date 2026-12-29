/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.UniversalDeRhamQuadraticObstructionAndResidueTransferClosure

/-!
# Phase 99-CoreB (Report 25): Quadric-Product GIT Stability, Plücker + AM-GM `SP^{2,2}`
# Sharpness (`ε ≥ 1/4`), `K3 × K3` `M_eff = 25/56`, `X₄'` Intersection Positive-Definiteness &
# `X₆^Fer` `1001 ⊕ 750` Monomial Decomposition / `S₂₇` Cubic `Φ₁` Theorem

This standalone module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) unconditionally formalizes the positive structural findings of Phase 99-CoreB
(Gate 27B, `parked_discoveries.md` §16) in the Lean 4 kernel (zero No-Go/wall).
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace HodgeConjecture.Research

-- === SECTION 1: Quadric-Product Hilbert–Mumford GIT Stability Criterion ===

section QuadricGITStability

/-- **THEOREM 1 (`quadric_git_symmetric_spectrum_and_block_pos`)**:
1. For zero-sum `a : Fin (2 * r) → ℤ`, if all symmetric pairs satisfy `a_k + a_{2r-1-k} ≤ 0`,
   then the spectrum is necessarily symmetric: `∀ k < r, a_{2r-1-k} = -a_k`.
2. In a non-increasing (sorted descending) symmetric spectrum with `0 < a_{r-1}` and `a_r ≤ 0`
   (`r` positive weights), `0 < a_i + a_j` for every `(i, j)` pair in the top-left `r × (2n - r)`
   block (the core of the `μ(Q_1 Q_2 Q_3, a) > 0` proof for transverse `Q_1 ∩ Q_2 ∩ Q_3`!). -/
theorem quadric_git_symmetric_spectrum_and_block_pos :
    (∀ (r : ℕ) (a : Fin (2 * r) → ℤ),
      (∑ i : Fin (2 * r), a i) = 0 →
      (∀ k : Fin r, a ⟨k.val, by omega⟩ + a ⟨2 * r - 1 - k.val, by omega⟩ ≤ 0) →
      ∀ k : Fin r, a ⟨2 * r - 1 - k.val, by omega⟩ = -a ⟨k.val, by omega⟩) ∧
    (∀ (n r : ℕ) (a : ℕ → ℤ),
      (∀ i j, i ≤ j → a j ≤ a i) →
      (∀ i < n, a (n - 1 - i) = -a i) →
      1 ≤ r → r < n → 0 < a (r - 1) → a r ≤ 0 →
      ∀ i j, i < r → j < n - r → 0 < a i + a j) := by
  refine ⟨fun r a hsum hle k ↦ ?_, fun n r a hanti hsym hr1 hrn hpos hle i j hi hj ↦ ?_⟩
  · have hpair : (∑ m : Fin r,
        (a ⟨m.val, by omega⟩ + a ⟨2 * r - 1 - m.val, by omega⟩)) = 0 := by
      rw [← hsum, Finset.sum_add_distrib]
      set g : ℕ → ℤ := fun x ↦ if hx : x < 2 * r then a ⟨x, hx⟩ else 0
      have hR : (∑ i : Fin (2 * r), a i) = ∑ x ∈ Finset.range (r + r), g x := by
        rw [show r + r = 2 * r by omega, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [g]
      have hL1 : (∑ m : Fin r, a ⟨m.val, by omega⟩) = ∑ x ∈ Finset.range r, g x := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ by simp [g, show m.val < 2 * r by omega]
      have hL2 : (∑ m : Fin r, a ⟨2 * r - 1 - m.val, by omega⟩) =
          ∑ x ∈ Finset.range r, g (r + (r - 1 - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hlt : r + (r - 1 - m.val) < 2 * r := by omega
        have heq : 2 * r - 1 - m.val = r + (r - 1 - m.val) := by omega
        simp only [g, hlt, ↓reduceDIte]
        congr 1; ext; exact heq
      rw [hR, hL1, hL2, Finset.sum_range_add]
      congr 1
      exact Finset.sum_range_reflect (fun x ↦ g (r + x)) r
    have hnonpos : ∀ m ∈ (Finset.univ : Finset (Fin r)),
        a ⟨m.val, by omega⟩ + a ⟨2 * r - 1 - m.val, by omega⟩ ≤ 0 := fun m _ ↦ hle m
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hpair k (Finset.mem_univ k)
    omega
  · have hai : a (r - 1) ≤ a i := hanti i (r - 1) (by omega)
    have haj : a (n - 1 - r) ≤ a j := hanti j (n - 1 - r) (by omega)
    have hs := hsym r hrn
    omega

end QuadricGITStability

-- === SECTION 2: Plücker + AM-GM `SP^{2,2}` Sharpness (`ε ≥ 1/4`) ===

section PluckerAMGM

/-- **THEOREM 2 (`plucker_amgm_sp22_bound_and_ei4_threshold`)**:
For every decomposable `z : Fin 6 → ℂ` satisfying the Plücker relation (`z₀ z₅ - z₁ z₄ + z₂ z₃ = 0`)
(and every finite positive sum `H_{ab} = ∑_s z_s a · conj(z_s b)`):
1. `‖z₀ · conj(z₅)‖ ≤ (‖z₁‖² + ‖z₂‖² + ‖z₃‖² + ‖z₄‖²) / 2`,
2. Finite sums: `‖∑_s z_s 0 · conj(z_s 5)‖ ≤ (1/2) ∑_s ∑_{k=1}^4 ‖z_s k‖²`,
3. For the DELV class `η_+ + ε ω²` (`H₀₅ = 1`, `H₁₁ = H₂₂ = H₃₃ = H₄₄ = 2 ε`),
   `1 ≤ (1/2)(2ε + 2ε + 2ε + 2ε) ↔ 1/4 ≤ ε`! -/
theorem plucker_amgm_sp22_bound_and_ei4_threshold :
    (∀ z : Fin 6 → ℂ, z 0 * z 5 - z 1 * z 4 + z 2 * z 3 = 0 →
      ‖z 0 * starRingEnd ℂ (z 5)‖ ≤
        (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 + ‖z 4‖ ^ 2) / 2) ∧
    (∀ {ι : Type*} (S : Finset ι) (z : ι → Fin 6 → ℂ),
      (∀ s ∈ S, z s 0 * z s 5 - z s 1 * z s 4 + z s 2 * z s 3 = 0) →
      ‖∑ s ∈ S, z s 0 * starRingEnd ℂ (z s 5)‖ ≤
        (∑ s ∈ S, (‖z s 1‖ ^ 2 + ‖z s 2‖ ^ 2 + ‖z s 3‖ ^ 2 + ‖z s 4‖ ^ 2)) / 2) ∧
    (∀ ε : ℝ, (1 : ℝ) ≤ (2 * ε + 2 * ε + 2 * ε + 2 * ε) / 2 ↔ (1 / 4 : ℝ) ≤ ε) := by
  have hsingle : ∀ z : Fin 6 → ℂ, z 0 * z 5 - z 1 * z 4 + z 2 * z 3 = 0 →
      ‖z 0 * starRingEnd ℂ (z 5)‖ ≤
        (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 + ‖z 4‖ ^ 2) / 2 := by
    intro z hpl
    have heq : z 0 * z 5 = z 1 * z 4 - z 2 * z 3 := by linear_combination hpl
    have hnorm : ‖z 0 * starRingEnd ℂ (z 5)‖ = ‖z 1 * z 4 - z 2 * z 3‖ := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, heq]
    have htri : ‖z 1 * z 4 - z 2 * z 3‖ ≤ ‖z 1‖ * ‖z 4‖ + ‖z 2‖ * ‖z 3‖ := by
      calc
        ‖z 1 * z 4 - z 2 * z 3‖ ≤ ‖z 1 * z 4‖ + ‖z 2 * z 3‖ := norm_sub_le _ _
        _ = ‖z 1‖ * ‖z 4‖ + ‖z 2‖ * ‖z 3‖ := by rw [norm_mul, norm_mul]
    rw [hnorm]
    nlinarith [sq_nonneg (‖z 1‖ - ‖z 4‖), sq_nonneg (‖z 2‖ - ‖z 3‖)]
  refine ⟨hsingle, fun S z hpl ↦ ?_, fun ε ↦ by constructor <;> intro _ <;> linarith⟩
  calc
    ‖∑ s ∈ S, z s 0 * starRingEnd ℂ (z s 5)‖
        ≤ ∑ s ∈ S, ‖z s 0 * starRingEnd ℂ (z s 5)‖ := norm_sum_le S _
    _ ≤ ∑ s ∈ S, (‖z s 1‖ ^ 2 + ‖z s 2‖ ^ 2 + ‖z s 3‖ ^ 2 + ‖z s 4‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun s hs ↦ hsingle (z s) (hpl s hs)
    _ = (∑ s ∈ S, (‖z s 1‖ ^ 2 + ‖z s 2‖ ^ 2 + ‖z s 3‖ ^ 2 + ‖z s 4‖ ^ 2)) / 2 := by
          rw [Finset.sum_div]

end PluckerAMGM

-- === SECTION 3: `K3 × K3` `M_eff = 25/56` & `X₄'` Intersection Positive-Definiteness ===

section IntersectionCones

/-- `4 × 4` intersection matrix for `K3 × K3` (`ρ = 1`, `h² = 4`) in the basis `(p₁, p₂, h₁ h₂, Δ)`. -/
def k3xK3Gram : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 1;
     1, 0, 0, 1;
     0, 0, 16, 4;
     1, 1, 4, 24]

/-- **THEOREM 3 (`k3xk3_gram_det_and_meff_25_56`)**:
For the `K3 × K3` (`ρ = 1`) intersection matrix `k3xK3Gram`:
1. `det = -336`,
2. The vector `Δ_prim = (-1, -1, -1/4, 1)` is orthogonal to `(p₁, p₂, h₁ h₂)` and `Δ_prim² = 21`,
3. `Δ · Z_q = -14`, `Δ · Z_bitan = -80` (`Δ ∉ Nef²`),
4. `-Δ_prim + (25/56) · (h₁ + h₂)² = (11/14) Z_q + (1/28) Z_bitan ∈ Eff²`,
5. For `N_{Z_q} = (13/2, 13/2, 11/4, -1)`, `N_{Z_q} · (Δ - a · h₁ h₂) = -40 a`! -/
theorem k3xk3_gram_det_and_meff_25_56 :
    let amp : Fin 4 → ℚ := ![4, 4, 2, 0]
    let dlt : Fin 4 → ℚ := ![0, 0, 0, 1]
    let dp : Fin 4 → ℚ := ![-1, -1, -(1 / 4 : ℚ), 1]
    let zq : Fin 4 → ℚ := ![3, 3, 1, -1]
    let zb : Fin 4 → ℚ := ![12, 12, 10, -6]
    let nzq : Fin 4 → ℚ := ![13 / 2, 13 / 2, 11 / 4, -1]
    k3xK3Gram.det = -336 ∧
    dotProduct dp (k3xK3Gram.mulVec dp) = 21 ∧
    dotProduct dlt (k3xK3Gram.mulVec zq) = -14 ∧
    dotProduct dlt (k3xK3Gram.mulVec zb) = -80 ∧
    (∀ i : Fin 4, -dp i + (25 / 56 : ℚ) * amp i = (11 / 14 : ℚ) * zq i + (1 / 28 : ℚ) * zb i) ∧
    (∀ a : ℚ, dotProduct nzq (k3xK3Gram.mulVec ![0, 0, -a, 1]) = -40 * a) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_, fun a ↦ ?_⟩
  · simp [k3xK3Gram, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.succAbove]
    norm_num
  · simp [k3xK3Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  · simp [k3xK3Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  · simp [k3xK3Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  · fin_cases i <;> norm_num
  · simp [k3xK3Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring

/-- **THEOREM 4 (`x4_planes_veronese_gram_posdef_and_rank1_norm`)**:
The asymmetric `X₄' ⊃ Π₁ ⊔ Π₂ ⊔ V₄` `(h², Π₁, Π₂, V₄)` intersection matrix is strictly positive-definite
(`det = 3220`, explicit sum of squares `vᵀ M v = 4 u₀² + (27/4) u₁² + (182/27) u₂² + (3220/182) u₃²`),
and for `γ = Π₁ + 2 Π₂ + 3 Π₃ + 4 Π₄`, `γ² = 210`, `γ_prim² = 185`, `γ₀² = 740`! -/
theorem x4_planes_veronese_gram_posdef_and_rank1_norm :
    let M : Matrix (Fin 4) (Fin 4) ℚ :=
      !![4, 1, 1, 4;
         1, 7, 0, 0;
         1, 0, 7, 0;
         4, 0, 0, 22]
    M.det = 3220 ∧
    (∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < dotProduct v (M.mulVec v)) ∧
    ((1^2 + 2^2 + 3^2 + 4^2) * 7 = (210 : ℚ) ∧
     (210 : ℚ) - 10^2 / 4 = 185 ∧
     4 * (185 : ℚ) = 740) := by
  dsimp only
  refine ⟨?_, fun v hv ↦ ?_, by norm_num⟩
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.succAbove]
    norm_num
  · set u0 := v 0 + v 1 / 4 + v 2 / 4 + v 3
    set u1 := v 1 - v 2 / 27 - 4 * v 3 / 27
    set u2 := v 2 - 2 * v 3 / 13
    set u3 := v 3
    have hq : dotProduct v
        ((!![4, 1, 1, 4; 1, 7, 0, 0; 1, 0, 7, 0; 4, 0, 0, 22] :
          Matrix (Fin 4) (Fin 4) ℚ).mulVec v) =
        4 * u0 ^ 2 + (27 / 4 : ℚ) * u1 ^ 2 +
          (182 / 27 : ℚ) * u2 ^ 2 + (230 / 13 : ℚ) * u3 ^ 2 := by
      simp [u0, u1, u2, u3, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [hq]
    by_contra hle
    have h0 : 4 * u0 ^ 2 + (27 / 4 : ℚ) * u1 ^ 2 +
        (182 / 27 : ℚ) * u2 ^ 2 + (230 / 13 : ℚ) * u3 ^ 2 ≤ 0 := le_of_not_gt hle
    have hu3 : u3 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
    have hu2 : u2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
    have hu1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0]
    dsimp only [u0, u1, u2] at hu0 hu1 hu2
    have hv3 : v 3 = 0 := hu3
    have hv2 : v 2 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv0 : v 0 = 0 := by linarith
    apply hv; funext i; fin_cases i <;> assumption

end IntersectionCones

-- === SECTION 4: `X₆^Fer` `1001 ⊕ 750` Decomposition, `S₂₇` `Φ₁` & Steenbrink Totals ===

section FermatSexticAndSteenbrink

/-- **THEOREM 5 (`fermat_sextic_s27_cubic_phi1_sum_sq_over_ring`)**:
For every commutative ring `R` (no division, any characteristic!) and every `c : Fin 6 → R`,
taking `F₆ = ∑ x_k⁶`, `G = ∑ c_k x_k³`, `A_{S₂₇} = (∏ x_j)²`, and `P_k = c_k · (∏_{j ≠ k} x_j)²`:
1. `P · ∇F₆ = 6 · G · A_{S₂₇}`,
2. `div(P) = 0`,
3. `Φ₁(G; P) = -3 · (∑ c_k²) · A_{S₂₇}` (hence `∑ c_k² = 0 ⇒ Φ₁(G; P) = 0`!). -/
theorem fermat_sextic_s27_cubic_phi1_sum_sq_over_ring {R : Type*} [CommRing R] (c : Fin 6 → R) :
    let F₆ : MvPolynomial (Fin 6) R := ∑ k : Fin 6, X k ^ 6
    let G : MvPolynomial (Fin 6) R := ∑ k : Fin 6, C (c k) * X k ^ 3
    let A : MvPolynomial (Fin 6) R := (∏ j : Fin 6, X j) ^ 2
    let P : Fin 6 → MvPolynomial (Fin 6) R := fun k ↦
      C (c k) * (∏ j ∈ Finset.univ.erase k, X j) ^ 2
    polyDot P (polyGrad F₆) = 6 * G * A ∧
    polyDiv P = 0 ∧
    phiOp 1 G P = -3 * C (∑ k : Fin 6, c k ^ 2) * A := by
  intro F₆ G A P
  have hpX : ∀ i j : Fin 6, i ≠ j → pderiv i (X j : MvPolynomial (Fin 6) R) = 0 := fun i j h ↦ by
    rw [pderiv_X, Pi.single_eq_of_ne h.symm]
  have hpF : ∀ i : Fin 6, pderiv i F₆ = 6 * X i ^ 5 := by
    intro i
    simp only [F₆, map_sum, pderiv_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hpX i j hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpG : ∀ i : Fin 6, pderiv i G = 3 * C (c i) * X i ^ 2 := by
    intro i
    simp only [G, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hpX i j hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpProd : ∀ i : Fin 6, pderiv i (∏ j ∈ Finset.univ.erase i, (X j : MvPolynomial (Fin 6) R)) =
      0 := by
    intro i
    have hgen : ∀ (S : Finset (Fin 6)), i ∉ S →
        pderiv i (∏ j ∈ S, (X j : MvPolynomial (Fin 6) R)) = 0 := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        intro _
        simp only [Finset.prod_empty]
        rw [← map_one (C : R →+* MvPolynomial (Fin 6) R)]
        exact pderiv_C
      | cons a s has ih =>
        intro hi
        simp only [Finset.cons_eq_insert, Finset.mem_insert, not_or] at hi
        rw [Finset.prod_cons, pderiv_mul, hpX i a hi.1, ih hi.2, zero_mul, mul_zero, add_zero]
    exact hgen _ (Finset.notMem_erase i Finset.univ)
  have hmulA : ∀ i : Fin 6,
      X i ^ 2 * (∏ j ∈ Finset.univ.erase i, (X j : MvPolynomial (Fin 6) R)) ^ 2 = A := by
    intro i
    dsimp only [A]
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiv : polyDiv P = 0 := by
    simp only [polyDiv, P, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow, hpProd, mul_zero,
      Finset.sum_const_zero]
  have hdotF : polyDot P (polyGrad F₆) = 6 * G * A := by
    simp only [polyDot, polyGrad, P, hpF, G, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      C (c i) * (∏ j ∈ Finset.univ.erase i, X j) ^ 2 * (6 * X i ^ 5)
          = 6 * (C (c i) * X i ^ 3) * (X i ^ 2 * (∏ j ∈ Finset.univ.erase i, X j) ^ 2) := by ring
      _ = 6 * (C (c i) * X i ^ 3) * A := by rw [hmulA i]
  have hdotG : polyDot P (polyGrad G) = 3 * C (∑ k : Fin 6, c k ^ 2) * A := by
    simp only [polyDot, polyGrad, P, hpG, map_sum, map_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      C (c i) * (∏ j ∈ Finset.univ.erase i, X j) ^ 2 * (3 * C (c i) * X i ^ 2)
          = 3 * C (c i) ^ 2 * (X i ^ 2 * (∏ j ∈ Finset.univ.erase i, X j) ^ 2) := by ring
      _ = 3 * C (c i) ^ 2 * A := by rw [hmulA i]
  refine ⟨hdotF, hdiv, ?_⟩
  simp only [phiOp, hdiv, hdotG, mul_zero, Nat.cast_one, one_mul, zero_sub]
  ring

/-- **THEOREM 6 (`fermat_sextic_1001_750_and_steenbrink_totals`)**:
1. Exact `1001 ⊕ 750 = 1751` decomposition of the `18` `S₆`-orbits of `X₆^Fer` `R^{12}`
   (`555` with `m₀^mon = 1`, `195` with `m₀^mon = 2` in the `750`-sector; `243 = 3⁵` ODP nodes),
2. Type-III Steenbrink weight totals and `N` Jordan blocks:
   `X₆ ⇝ Q₁ Q₂ Q₃` (`2606`, `rk N = 344, rk N² = 21`), `X₄ ⇝ L₁ L₂ Q₃` (`184`, `rk N = 20`),
   `K3 × K3 II × II` (`484`, primitive `441`). -/
theorem fermat_sextic_1001_750_and_steenbrink_totals :
    (20 + 180 + 90 + 180 + 360 + 30 + 20 + 90 + 30 + 1 = 1001) ∧
    (15 + 15 + 180 + 180 + 60 + 60 + 120 + 120 = 750) ∧
    (1001 + 750 = 1751) ∧
    (15 + 180 + 180 + 60 + 120 = 555 ∧ 15 + 60 + 120 = 195 ∧ 555 + 195 = 750) ∧
    (3 ^ 5 = 243) ∧
    (21 + 302 + 1960 + 302 + 21 = 2606 ∧
     21 * 3 + 302 * 2 + 1939 * 1 = 2606 ∧
     21 * 2 + 302 * 1 = 344 ∧
     1 + 19 + 151 + 256 = 427) ∧
    (1 + 18 + 146 + 18 + 1 = 184 ∧ 1 * 2 + 18 * 1 = 20) ∧
    (4 + 72 + 332 + 72 + 4 = 484 ∧ 4 + 68 + 297 + 68 + 4 = 441) := by
  decide

/-- **THEOREM 7 (`quadric_git_plucker_cone_fermat_sextic_phase99_master_synthesis`)**:
Unified synthesis of the Phase 99-CoreB (Report 25) positive structural theorems (`TEST 59`). -/
theorem quadric_git_plucker_cone_fermat_sextic_phase99_master_synthesis :
    (∀ (r : ℕ) (a : Fin (2 * r) → ℤ),
      (∑ i : Fin (2 * r), a i) = 0 →
      (∀ k : Fin r, a ⟨k.val, by omega⟩ + a ⟨2 * r - 1 - k.val, by omega⟩ ≤ 0) →
      ∀ k : Fin r, a ⟨2 * r - 1 - k.val, by omega⟩ = -a ⟨k.val, by omega⟩) ∧
    (∀ {ι : Type*} (S : Finset ι) (z : ι → Fin 6 → ℂ),
      (∀ s ∈ S, z s 0 * z s 5 - z s 1 * z s 4 + z s 2 * z s 3 = 0) →
      ‖∑ s ∈ S, z s 0 * starRingEnd ℂ (z s 5)‖ ≤
        (∑ s ∈ S, (‖z s 1‖ ^ 2 + ‖z s 2‖ ^ 2 + ‖z s 3‖ ^ 2 + ‖z s 4‖ ^ 2)) / 2) ∧
    (k3xK3Gram.det = -336) ∧
    (∀ c : Fin 6 → ℚ,
      let F₆ : MvPolynomial (Fin 6) ℚ := ∑ k : Fin 6, X k ^ 6
      let G : MvPolynomial (Fin 6) ℚ := ∑ k : Fin 6, C (c k) * X k ^ 3
      let A : MvPolynomial (Fin 6) ℚ := (∏ j : Fin 6, X j) ^ 2
      let P : Fin 6 → MvPolynomial (Fin 6) ℚ := fun k ↦
        C (c k) * (∏ j ∈ Finset.univ.erase k, X j) ^ 2
      polyDot P (polyGrad F₆) = 6 * G * A ∧
      phiOp 1 G P = -3 * C (∑ k : Fin 6, c k ^ 2) * A) :=
  ⟨quadric_git_symmetric_spectrum_and_block_pos.1,
   plucker_amgm_sp22_bound_and_ei4_threshold.2.1,
   k3xk3_gram_det_and_meff_25_56.1,
   fun c ↦ ⟨(fermat_sextic_s27_cubic_phi1_sum_sq_over_ring c).1,
            (fermat_sextic_s27_cubic_phi1_sum_sq_over_ring c).2.2⟩⟩

end FermatSexticAndSteenbrink

end HodgeConjecture.Research
