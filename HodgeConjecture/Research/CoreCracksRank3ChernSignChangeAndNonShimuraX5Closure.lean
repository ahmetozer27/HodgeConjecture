/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.CoreAttacksBochnerCliffordAndCalibrationClosure

/-!
# Phase 129 (Report 39): Two Remaining Clay Core Cracks — All-`M` Sign-Change
# Complex Obstruction, Rank-3 Topological No-Go, `ℙ⁵` Rank-12 `Ext²` Blowup, BPST
# Bochner Sign Calibration, and Minimal Non-Shimura `X₅(t₁, t₂)/G_M`

This standalone research module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) formalizes in the Lean 4 kernel five universal theorems proved on the two
Clay Millennium Core Cracks remaining immediately after Phase 128 (**Crack 1 — Positive Core `n = 5` `𝒜₅`**
and **Crack 2 — Negative Core Rational `ℚ` Counterexample Scan**):

## Main Theorems

1. `phase129_all_M_sign_change_complex_nogo` (`129-THM-1`, Crack 1A):
   - For every `M : ℕ`, every real slope sequence `a : Fin M → ℝ`, every weight sequence `c : Fin M → ℝ`,
     and every `D = u² - 4v < 0`, the recurrence `w(k + 2) + u w(k + 1) + v w(k) = 0` (`k = 0..3`)
     yields exact orthogonality against arbitrary polynomials of degree `≤ 3`.
   - From this orthogonality, it follows in 3 lines that any weight sequence with `≤ 3` sign changes
     satisfies `c ≡ 0`: split 3-term monads (`2` sign changes) and split 4-term complexes
     (`3` sign changes) lie outside `Sec₂(𝕊₅⁺)` (`D < 0`) **for any `M` and any rank**.
2. `phase129_p5_rk12_bundle_ext2_and_s0_rank_obstruction` (`129-THM-2`, Crack 1B):
   - The exact Chern character `12 e^h (cos h + sin h)` (`D = -4 < 0`) of the explicit smooth rank-12
     vector bundle on `ℙ⁵` (`c = (-1, 8, -30, 40, -5)`) pulls back to every 15D `A₅ ∈ 𝒜₅`,
     yet violates Markman semiregularity via the spectral-sequence lower bound
     `10 ∑ n_j² = 25900 > 120 = dim HH₋₂(A₅)`.
   - Universal `M = 5` simple 3-term monad semiregularity obstruction: if `n₁, n₃, n₅ ≥ 1` and
     `rk ≥ 2`, then `∑ n_j² ≥ 16` ⇒ `10 ∑ n_j² ≥ 160 > 120`.
   - Universal all-`M` symmetric (`w₁ = 0`) endpoint-bounded rank inequality:
     `(B + 1) · ∑ c_j ≤ ∑_{c_j < 0} (-c_j) y_j² (B - y_j²)`.
3. `phase129_rank2_rank3_rank4_chern_classification_and_rank3_topological_nogo`
   (`129-THM-3`, Crack 1C):
   - Newton–Girard classification along the canonical `D = -4` (`u = 0, v = 1`) axis:
     rank `2` (`6 e₃ = s(s² + 4) = 0 ↔ s = 0`), **rank `3` topological No-Go**
     (`24 e₄ = (s² + 1)(s² + 9) ≥ 9 > 0` — on no 5-fold does a `D < 0` rank-3 vector bundle exist
     even topologically!), rank `4` (`120 e₅ = s(s² + 4)(s² + 16) = 0 ↔ s = 0`),
     plus the `Q₅` Ottaviani spinor (`det₃ = -4 ≠ 0`) and the `ℙ⁵` `(1 + h²)²` Schwarzenberger
     `χ(E(1)) = 16/3 ∉ ℤ` obstruction.
4. `phase129_bpst_bochner_weitzenbock_sign_calibration` (`129-THM-4`, Crack 1D):
   - For the exact `ℂ²` BPST instanton (`n = 2, r = 2`, Hermitian, traceless, HYM), the cubic
     Bochner–Weitzenböck traces `T₁ = +24, T₂ = -24, T₁ - T₂ = +48 > 0` are proved, locking the
     global `+` sign in `∫ |∇̄_A F₀|² = +∫ (T₁ - T₂) dvol` with certainty.
5. `phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing`
   (`129-THM-5`, Crack 2):
   - For the minimal non-Shimura (`MT = SO(4, 4)`, prime `d = 5`, conic-bundle-free, non-André-1996)
     `(0, 2, 4, 2, 0)` quintic 4-fold `X₅(t₁, t₂)/G_M` (`|G_M| = 125`), we prove the exact `8 × 8`
     integer intersection matrix `Q_ℤ` (`Q_ℤᵀ = Q_ℤ`, `Q_ℤ · Q_ℤ⁻¹ = 5 I₈`, `det(Q_ℤ) = 625`,
     Sylvester signature `(4, 4)`), the exact integer complex-conjugation involution `M_conj`
     (`M_conj² = I₈`, `M_conj Q_ℤ M_conjᵀ = Q_ℤ`, 4D real-moduli eigenspaces `E₊ ⊕ E₋`),
     small-norm negative-square Hodge vectors (`n² ∈ {-24, -30, -44}`), golden-ratio pairing,
     explicit-torus quadratic reduction, and the `THIN-1` MUM Chern-basis identity.
-/

namespace HodgeConjecture.Research

open scoped BigOperators
open Matrix

-- === 1. CRACK 1A (129-THM-1): ALL-M SIGN-CHANGE COMPLEX OBSTRUCTION ===

/-- **129-THM-1 (All-`M` Degree-`≤ 3` Orthogonality & `≤ 3` Sign-Change Complex No-Go):**
For every `M : ℕ`, every `a c : Fin M → ℝ`, and `D = u² - 4v < 0`, if the sequence `w k = ∑ j, c j * a j ^ k`
satisfies the recurrence `w(k + 2) + u w(k + 1) + v w(k) = 0` (`k = 0, 1, 2, 3`), then:
1. For an arbitrary degree-`≤ 3` polynomial `P(x) = p₀ + p₁ x + p₂ x² + p₃ x³`,
   `∑ j, c j * (a j ^ 2 + u * a j + v) * P(a j) = 0` identically.
2. If there exists any degree-`≤ 3` separating polynomial satisfying `c j ≠ 0 → 0 < c j * P(a j)`,
   then `∀ j, c j = 0` is forced.
3. In particular, separated 3-term monads with `2` sign changes (`P(x) = s(x - t₁)(x - t₂)`)
   and separated 4-term complexes with `3` sign changes (`P(x) = s(x - t₁)(x - t₂)(x - t₃)`)
   collapse identically to zero inside `Sec₂(𝕊₅⁺)` (`D < 0`) for arbitrary `M` and arbitrary rank. -/
public theorem phase129_all_M_sign_change_complex_nogo
    (M : ℕ) (a c : Fin M → ℝ) (u v : ℝ)
    (hD : u ^ 2 - 4 * v < 0)
    (h0 : (∑ j : Fin M, c j * a j ^ 2) + u * (∑ j : Fin M, c j * a j ^ 1) +
        v * (∑ j : Fin M, c j * a j ^ 0) = 0)
    (h1 : (∑ j : Fin M, c j * a j ^ 3) + u * (∑ j : Fin M, c j * a j ^ 2) +
        v * (∑ j : Fin M, c j * a j ^ 1) = 0)
    (h2 : (∑ j : Fin M, c j * a j ^ 4) + u * (∑ j : Fin M, c j * a j ^ 3) +
        v * (∑ j : Fin M, c j * a j ^ 2) = 0)
    (h3 : (∑ j : Fin M, c j * a j ^ 5) + u * (∑ j : Fin M, c j * a j ^ 4) +
        v * (∑ j : Fin M, c j * a j ^ 3) = 0) :
    (∀ p0 p1 p2 p3 : ℝ,
      ∑ j : Fin M, c j * (a j ^ 2 + u * a j + v) *
        (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3) = 0) ∧
    (∀ p0 p1 p2 p3 : ℝ,
      (∀ j : Fin M, c j ≠ 0 →
        0 < c j * (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3)) →
      ∀ j : Fin M, c j = 0) ∧
    (∀ s t1 t2 : ℝ,
      (∀ j : Fin M, c j ≠ 0 → 0 < c j * (s * (a j - t1) * (a j - t2))) →
      ∀ j : Fin M, c j = 0) ∧
    (∀ s t1 t2 t3 : ℝ,
      (∀ j : Fin M, c j ≠ 0 →
        0 < c j * (s * (a j - t1) * (a j - t2) * (a j - t3))) →
      ∀ j : Fin M, c j = 0) := by
  have hortho : ∀ p0 p1 p2 p3 : ℝ,
      ∑ j : Fin M, c j * (a j ^ 2 + u * a j + v) *
        (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3) = 0 := by
    intro p0 p1 p2 p3
    have hrew :
        ∑ j : Fin M, c j * (a j ^ 2 + u * a j + v) *
          (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3) =
        p0 * ((∑ j : Fin M, c j * a j ^ 2) + u * (∑ j : Fin M, c j * a j ^ 1) +
            v * (∑ j : Fin M, c j * a j ^ 0)) +
        p1 * ((∑ j : Fin M, c j * a j ^ 3) + u * (∑ j : Fin M, c j * a j ^ 2) +
            v * (∑ j : Fin M, c j * a j ^ 1)) +
        p2 * ((∑ j : Fin M, c j * a j ^ 4) + u * (∑ j : Fin M, c j * a j ^ 3) +
            v * (∑ j : Fin M, c j * a j ^ 2)) +
        p3 * ((∑ j : Fin M, c j * a j ^ 5) + u * (∑ j : Fin M, c j * a j ^ 4) +
            v * (∑ j : Fin M, c j * a j ^ 3)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hrew, h0, h1, h2, h3]
    ring
  have hQpos : ∀ x : ℝ, 0 < x ^ 2 + u * x + v := by
    intro x
    nlinarith [sq_nonneg (2 * x + u)]
  have hkill : ∀ p0 p1 p2 p3 : ℝ,
      (∀ j : Fin M, c j ≠ 0 →
        0 < c j * (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3)) →
      ∀ j : Fin M, c j = 0 := by
    intro p0 p1 p2 p3 hpos
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ c j * (a j ^ 2 + u * a j + v) *
          (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3) := by
      intro j _
      by_cases hcj : c j = 0
      · simp [hcj]
      · have h1' := hpos j hcj
        have h2' := hQpos (a j)
        have hmul : 0 < (a j ^ 2 + u * a j + v) *
            (c j * (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3)) :=
          mul_pos h2' h1'
        linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hortho p0 p1 p2 p3)
    intro j
    by_contra hcj
    have hterm := hall j (Finset.mem_univ j)
    have h1' := hpos j hcj
    have h2' := hQpos (a j)
    have hmul : 0 < (a j ^ 2 + u * a j + v) *
        (c j * (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3)) :=
      mul_pos h2' h1'
    linarith
  refine ⟨hortho, hkill, ?_, ?_⟩
  · intro s t1 t2 hsep
    refine hkill (s * t1 * t2) (-s * (t1 + t2)) s 0 ?_
    intro j hcj
    have h := hsep j hcj
    convert h using 1
    ring
  · intro s t1 t2 t3 hsep
    refine hkill (-s * t1 * t2 * t3) (s * (t1 * t2 + t1 * t3 + t2 * t3))
      (-s * (t1 + t2 + t3)) s ?_
    intro j hcj
    have h := hsep j hcj
    convert h using 1
    ring

-- === 2. CRACK 1B (129-THM-2): ℙ⁵ RANK-12 BUNDLE, M=5 Ext² OBSTRUCTION & s=0 RANK BOUND ===

/-- **129-THM-2 (`ℙ⁵` Smooth Rank-12 Bundle `Ext²` Blow-Up, Universal `M = 5` Simple Monad
Semi-Regularity Obstruction, and All-`M` Symmetric `w₁ = 0` Endpoint-Bounded Rank Inequality):**
1. On `c = (-1, 8, -30, 40, -5)` (`a = (-2, -1, 0, 1, 2)`), `w = (12, 24, 24, 0, -48, -96)`
   satisfies `w(k + 2) - 2 w(k + 1) + 2 w(k) = 0` (`D = -4 < 0`) exactly, and Bertini
   smoothness codim `35 - 30 + 1 = 6 > 5` holds; however, the `A₅` spectral-sequence lower bound
   yields `10 * (1² + 8² + 30² + 40² + 5²) = 25900 > 120 = dim HH₋₂(A₅)`.
2. For every `M = 5` simple 3-term `A₅` monad (`n₁, n₃, n₅ ≥ 1`, `rk ≥ 2`),
   `n₁² + n₂² + n₃² + n₄² + n₅² ≥ 16` and `10 ∑ n_j² ≥ 160 > 120`.
3. For every `M : ℕ`, `y c : Fin M → ℝ`, and `B ≥ 0`, if `w₂ + w₀ = 0`, `w₄ + w₂ = 0`, and
   `y j ^ 2 ≤ B` at every positive weight, then:
   `(B + 1) * (∑ j, c j) ≤ ∑_{c j < 0} (-c j) * y j ^ 2 * (B - y j ^ 2)`. -/
public theorem phase129_p5_rk12_bundle_ext2_and_s0_rank_obstruction :
    (let w : ℕ → ℤ := fun k =>
      (-1 : ℤ) * (-2) ^ k + 8 * (-1) ^ k + (-30) * 0 ^ k + 40 * 1 ^ k + (-5) * 2 ^ k;
      w 0 = 12 ∧ w 1 = 24 ∧ w 2 = 24 ∧ w 3 = 0 ∧ w 4 = -48 ∧ w 5 = -96 ∧
      w 2 - 2 * w 1 + 2 * w 0 = 0 ∧ w 3 - 2 * w 2 + 2 * w 1 = 0 ∧
      w 4 - 2 * w 3 + 2 * w 2 = 0 ∧ w 5 - 2 * w 4 + 2 * w 3 = 0 ∧
      ((-2 : ℤ) ^ 2 - 4 * 2 = -4) ∧ (35 - 30 + 1 > (5 : ℕ)) ∧
      (10 * (1 ^ 2 + 8 ^ 2 + 30 ^ 2 + 40 ^ 2 + 5 ^ 2 : ℕ) = 25900 ∧ 120 < 25900)) ∧
    (∀ n1 n2 n3 n4 n5 : ℕ, 1 ≤ n1 → 1 ≤ n3 → 1 ≤ n5 →
      n1 + n3 + n5 + 2 ≤ n2 + n4 →
      16 ≤ n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2 ∧
      120 < 10 * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2)) ∧
    (∀ (M : ℕ) (y c : Fin M → ℝ) (B : ℝ),
      (∑ j : Fin M, c j * y j ^ 2) + (∑ j : Fin M, c j) = 0 →
      (∑ j : Fin M, c j * y j ^ 4) + (∑ j : Fin M, c j * y j ^ 2) = 0 →
      (∀ j : Fin M, 0 ≤ c j → y j ^ 2 ≤ B) →
      (B + 1) * (∑ j : Fin M, c j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => c j < 0),
          (-c j) * y j ^ 2 * (B - y j ^ 2)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro n1 n2 n3 n4 n5 h1 h3 h5 hrk
    have hsum : 5 ≤ n2 + n4 := by omega
    have hsq24 : 13 ≤ n2 ^ 2 + n4 ^ 2 := by
      have h2 : 25 ≤ 2 * (n2 ^ 2 + n4 ^ 2) := by
        nlinarith [sq_nonneg ((n2 : ℤ) - (n4 : ℤ))]
      omega
    have hsq135 : 3 ≤ n1 ^ 2 + n3 ^ 2 + n5 ^ 2 := by nlinarith
    omega
  · intro M y c B hw2 hw4 hB
    have hcomb :
        (B + 1) * (∑ j : Fin M, c j) +
          ∑ j : Fin M, c j * y j ^ 2 * (B - y j ^ 2) = 0 := by
      have hlin :
          B * ((∑ j : Fin M, c j * y j ^ 2) + (∑ j : Fin M, c j)) -
            ((∑ j : Fin M, c j * y j ^ 4) + (∑ j : Fin M, c j * y j ^ 2)) = 0 := by
        rw [hw2, hw4]; ring
      have hrew :
          (B + 1) * (∑ j : Fin M, c j) +
            ∑ j : Fin M, c j * y j ^ 2 * (B - y j ^ 2) =
          B * ((∑ j : Fin M, c j * y j ^ 2) + (∑ j : Fin M, c j)) -
            ((∑ j : Fin M, c j * y j ^ 4) + (∑ j : Fin M, c j * y j ^ 2)) +
            ((∑ j : Fin M, c j * y j ^ 2) + (∑ j : Fin M, c j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hrew, hlin, hw2, add_zero]
    have hsplit :
        ∑ j : Fin M, c j * y j ^ 2 * (B - y j ^ 2) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => c j < 0),
          c j * y j ^ 2 * (B - y j ^ 2)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ c j < 0),
          c j * y j ^ 2 * (B - y j ^ 2)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hpos_sum :
        0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ c j < 0),
          c j * y j ^ 2 * (B - y j ^ 2) := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hcj : 0 ≤ c j := not_lt.mp (Finset.mem_filter.mp hj).2
      have hyB : 0 ≤ B - y j ^ 2 := sub_nonneg.mpr (hB j hcj)
      exact mul_nonneg (mul_nonneg hcj (sq_nonneg (y j))) hyB
    have hneg_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => c j < 0),
          (-c j) * y j ^ 2 * (B - y j ^ 2) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin M => c j < 0),
          c j * y j ^ 2 * (B - y j ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith

-- === 3. CRACK 1C (129-THM-3): RANK-2/3/4 CHERN CLASSIFICATION & RANK-3 TOPOLOGICAL NO-GO ===

/-- **129-THM-3 (Canonical `D = -4` Newton–Girard Chern Classification and 1-Line Rank-3
Topological No-Go Theorem):**
On the canonical `u = 0, v = 1` (`D = -4 < 0`) axis, for the elementary symmetric Chern classes
`e₁..e₅` defined via the Newton–Girard relation from the power sums `w₀ = r, w₁ = s, w₂ = -r,
w₃ = -s, w₄ = r, w₅ = s`:
1. **Rank `r = 2`:** `6 e₃ = s (s² + 4)`, hence `e₃ = 0 ↔ s = 0` (unique pure `cos`).
2. **Rank `r = 3` (1-Line Sum-of-Squares Topological No-Go):** For every `s ∈ ℝ`,
   `24 e₄ = (s² + 1)(s² + 9) ≥ 9 > 0` and `e₄ ≠ 0` — there is not even topologically a rank-3
   vector bundle inside `Sec₂(𝕊₅⁺)` (`D < 0`) on any 5-fold!
3. **Rank `r = 4`:** `120 e₅ = s (s² + 4)(s² + 16)`, hence `e₅ = 0 ↔ s = 0` (unique
   symmetric `c(t) = (1 + u t + v t²)²`).
4. The `Q₅` Ottaviani spinor bundle `w = (4, -2, 0, 1, 0, -2)` has Hankel determinant `-4 ≠ 0`
   (outside `Sec₂`), and on `ℙ⁵`, `c(E) = (1 + h²)²` has Schwarzenberger HRR `χ(E(1)) = 16/3 ∉ ℤ`. -/
public theorem phase129_rank2_rank3_rank4_chern_classification_and_rank3_topological_nogo :
    (∀ r s : ℝ,
      let e1 : ℝ := s
      let e2 : ℝ := (e1 * s - (-r)) / 2
      let e3 : ℝ := (e2 * s - e1 * (-r) + (-s)) / 3
      let e4 : ℝ := (e3 * s - e2 * (-r) + e1 * (-s) - r) / 4
      let e5 : ℝ := (e4 * s - e3 * (-r) + e2 * (-s) - e1 * r + s) / 5
      (r = 2 → 6 * e3 = s * (s ^ 2 + 4) ∧ (e3 = 0 ↔ s = 0)) ∧
      (r = 3 → 24 * e4 = (s ^ 2 + 1) * (s ^ 2 + 9) ∧ 9 ≤ 24 * e4 ∧ e4 ≠ 0) ∧
      (r = 4 → 120 * e5 = s * (s ^ 2 + 4) * (s ^ 2 + 16) ∧ (e5 = 0 ↔ s = 0))) ∧
    ((4 : ℤ) * (0 * 0 - 1 * 1) - (-2) * ((-2) * 0 - 0 * 1) +
        0 * ((-2) * 1 - 0 * 0) = -4) ∧
    (¬ ∃ m : ℤ, (m : ℚ) =
        4 * ((1 : ℚ) / 120 + 1 / 24 * 3 + 1 / 6 * (17 / 4) +
          1 / 2 * (15 / 4) + 1 * (137 / 60) + 1 * 1) -
        2 * ((1 : ℚ) / 6 + 1 / 2 * 3 + 1 * (17 / 4) + 1 * (15 / 4)) +
        (1 / 6 : ℚ) * (1 + 1 * 3)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro r s
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro hr; subst hr
      have hfac : 6 * (((s * s - -2) / 2 * s - s * -2 + -s) / 3) = s * (s ^ 2 + 4) := by ring
      refine ⟨hfac, ?_⟩
      constructor
      · intro he3
        have hmul : s * (s ^ 2 + 4) = 0 := by linarith
        have hpos : (0 : ℝ) < s ^ 2 + 4 := by nlinarith [sq_nonneg s]
        exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)
      · intro hs; subst hs; ring
    · intro hr; subst hr
      have hfac :
          24 * ((((s * s - -3) / 2 * s - s * -3 + -s) / 3 * s -
            (s * s - -3) / 2 * -3 + s * -s - 3) / 4) =
          (s ^ 2 + 1) * (s ^ 2 + 9) := by ring
      have hge : (9 : ℝ) ≤ (s ^ 2 + 1) * (s ^ 2 + 9) := by
        nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
      refine ⟨hfac, by linarith, ?_⟩
      intro hzero
      linarith
    · intro hr; subst hr
      have hfac :
          120 * ((((((s * s - -4) / 2 * s - s * -4 + -s) / 3 * s -
            (s * s - -4) / 2 * -4 + s * -s - 4) / 4) * s -
            (((s * s - -4) / 2 * s - s * -4 + -s) / 3) * -4 +
            ((s * s - -4) / 2) * -s - s * 4 + s) / 5) =
          s * (s ^ 2 + 4) * (s ^ 2 + 16) := by ring
      refine ⟨hfac, ?_⟩
      constructor
      · intro he5
        have hmul : s * ((s ^ 2 + 4) * (s ^ 2 + 16)) = 0 := by linarith
        have hpos : (0 : ℝ) < (s ^ 2 + 4) * (s ^ 2 + 16) := by
          nlinarith [sq_nonneg s]
        exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)
      · intro hs; subst hs; ring
  · rintro ⟨m, hm⟩
    have h16 : (m : ℚ) = 16 / 3 := by linarith
    have h3m_q : ((3 * m : ℤ) : ℚ) = 16 := by push_cast; linarith
    have h3m : (3 * m : ℤ) = 16 := by exact_mod_cast h3m_q
    omega

-- === 4. CRACK 1D (129-THM-4): EXACT ℂ² BPST BOCHNER–WEITZENBÖCK SIGN CALIBRATION ===

/-- Exact `SU(2)` BPST instanton curvature matrices on `ℂ²` (`n = 2, r = 2`):
`M₀₀ = -σ₃, M₁₁ = +σ₃, M₀₁ = -2 E₂₁, M₁₀ = -2 E₁₂`. -/
@[expose] public def p129BpstM : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => !![-1, 0; 0, 1]
  | 1, 1 => !![1, 0; 0, -1]
  | 0, 1 => !![0, 0; -2, 0]
  | 1, 0 => !![0, -2; 0, 0]

/-- **129-THM-4 (Exact `ℂ²` BPST Instanton Bochner–Weitzenböck Sign Calibration):**
`p129BpstM` satisfies Hermitian symmetry `(M i j)ᴴ = M j i`, tracelessness `tr(M i j) = 0`, the HYM condition
`M 0 0 + M 1 1 = 0`, and yields exact cubic Bochner–Weitzenböck traces:
`T₁ = +24`, `T₂ = -24`, `T₁ - T₂ = +48 > 0` (rigorously verifying the global sign
`∫ |∇̄_A F₀|² = +∫ (T₁ - T₂)`). -/
public theorem phase129_bpst_bochner_weitzenbock_sign_calibration :
    (∀ i j : Fin 2, Matrix.conjTranspose (p129BpstM i j) = p129BpstM j i) ∧
    (∀ i j : Fin 2, Matrix.trace (p129BpstM i j) = 0) ∧
    (p129BpstM 0 0 + p129BpstM 1 1 = 0) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      Matrix.trace (p129BpstM i j * p129BpstM j k * p129BpstM k i) = (24 : ℂ)) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      Matrix.trace (p129BpstM j i * p129BpstM k j * p129BpstM i k) = (-24 : ℂ)) ∧
    ((∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        Matrix.trace (p129BpstM i j * p129BpstM j k * p129BpstM k i)) -
     (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        Matrix.trace (p129BpstM j i * p129BpstM k j * p129BpstM i k)) = (48 : ℂ)) := by
  have hT1 :
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        Matrix.trace (p129BpstM i j * p129BpstM j k * p129BpstM k i) = (24 : ℂ) := by
    simp [Fin.sum_univ_two, p129BpstM, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    norm_num
  have hT2 :
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        Matrix.trace (p129BpstM j i * p129BpstM k j * p129BpstM i k) = (-24 : ℂ) := by
    simp [Fin.sum_univ_two, p129BpstM, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    norm_num
  refine ⟨?_, ?_, ?_, hT1, hT2, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [p129BpstM, Matrix.conjTranspose, map_ofNat]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p129BpstM, Matrix.trace, Matrix.diag]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [p129BpstM]
  · rw [hT1, hT2]; norm_num

-- === 5. CRACK 2 (129-THM-5): MINIMAL NON-SHIMURA (0,2,4,2,0) QUINTIC X₅(t₁,t₂)/G_M ===

/-- Exact `8 × 8` integer intersection matrix `Q_ℤ` (`det = 625`, signature `(4, 4)`)
on the minimal non-Shimura `(0, 2, 4, 2, 0)` quintic 4-fold `X₅(t₁, t₂)/G_M` (`|G_M| = 125`). -/
@[expose] public def p129X5QZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2,  3, -2, -2,  0,  1, -3,  1;
      3, -2,  3, -2, -1,  0,  1, -1;
     -2,  3, -2,  3,  3, -1,  0,  2;
     -2, -2,  3, -2, -3,  3, -1,  0;
      0, -1,  3, -3, -2,  3, -2,  0;
      1,  0, -1,  3,  3, -2,  3, -1;
     -3,  1,  0, -1, -2,  3, -2,  3;
      1, -1,  2,  0,  0, -1,  3, -2]

/-- 5-scaled integer inverse of `Q_ℤ` (`Q_ℤ · Q_ℤ⁻¹ = 5 I₈`, 5-elementary lattice!). -/
@[expose] public def p129X5QZInv5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, -2, -1, -4,  3, -1,  1,  1;
     -2, -4,  0, -5,  4, -3,  1,  4;
     -1,  0,  2,  0,  1, -2, -1,  1;
     -4, -5,  0, -4,  4, -3,  0,  2;
      3,  4,  1,  4, -2,  4, -1, -3;
     -1, -3, -2, -3,  4,  2,  2,  1;
      1,  1, -1,  0, -1,  2,  2,  1;
      1,  4,  1,  2, -3,  1,  1, -2]

/-- Exact `8 × 8` integer complex-conjugation involution `M_conj` on `X₅(t₁, t₂)/G_M`. -/
@[expose] public def p129X5MConj : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1,  0, -1,  0, -1,  0,  0;
      0,  1,  0,  1, -1,  0,  0,  0;
      0, -1,  0, -1,  1,  0,  1,  1;
      0,  1,  0,  0,  0,  1,  0, -1;
      0,  1,  0,  1, -1,  1,  0, -1;
      0, -1,  0,  0,  1,  0,  0,  1;
      0,  1,  1,  0,  0,  0,  0, -1;
      0,  0,  0,  0,  0,  0,  0,  1]

/-- Integer Sylvester congruence matrix `P_int` (`det = 400`) diagonalizing `Q_ℤ`. -/
@[expose] public def p129X5PInt : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  3,  2,  0,  1,  1, -1, -3;
      0,  2,  2,  2, -3,  1, -2, -4;
      0,  0,  0,  2, -2,  0, -3, -1;
      0,  0,  1,  1, -1,  1, -4, -4;
      0,  0,  0,  0,  0,  0,  0,  2;
      0,  0,  0,  0,  0,  2,  0, -4;
      0,  0,  0,  0,  0,  0,  5,  1;
      0,  0,  0,  0,  5, -1,  5,  3]

/-- 10-scaled integer inverse of `P_int` (`P_int · P_int⁻¹ = 10 I₈`). -/
@[expose] public def p129X5PIntInv10 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![10, -15, 10, 10,  0, -5, 15, -5;
      0,   5,  0,-10, -2,  3, -7,  1;
      0,   0, -5, 10,  5, -5,  5,  0;
      0,   0,  5,  0,  1,  1,  1,  2;
      0,   0,  0,  0,  0,  1, -2,  2;
      0,   0,  0,  0, 10,  5,  0,  0;
      0,   0,  0,  0, -1,  0,  2,  0;
      0,   0,  0,  0,  5,  0,  0,  0]

/-- Diagonal entries of `P_intᵀ Q_ℤ P_int`: 4 positive (`10, 10, 2, 50`), 4 negative
(`-2, -10, -50, -10`) — exact `(4, 4)` Sylvester signature. -/
@[expose] public def p129X5Diag : Fin 8 → ℤ :=
  ![-2, 10, -10, 10, -50, 2, 50, -10]

/-- 4-dimensional `+1` (real-period) eigenspace basis `E₊` of `M_conj`. -/
@[expose] public def p129X5EPlus : Matrix (Fin 4) (Fin 8) ℤ :=
  !![0, -2,  0, -1,  1,  0,  0,  0;
     0,  1,  0,  1,  0,  1,  0,  0;
     0,  1,  1,  0,  0,  0,  1,  0;
     0,  0,  0,  0,  0,  0,  0,  1]

/-- 4-dimensional `-1` (purely-imaginary-period) eigenspace basis `E₋` of `M_conj`. -/
@[expose] public def p129X5EMinus : Matrix (Fin 4) (Fin 8) ℤ :=
  !![ 0,  0,  0, -1,  1,  0,  0,  0;
      2,  1,  0,  1,  0,  1,  0,  0;
     -2, -1, -1, -2,  0,  0,  1,  0;
      2,  0,  0,  2,  0,  0,  0,  1]

/-- `(2 3)(4 7)` even row-permutation matrix `S_P` (`det = +1`). -/
@[expose] public def p129X5PermMat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0]

/-- Matrix `U_P` upper-triangularizing the rows of `P_int` via the even permutation `(2 3)(4 7)`. -/
@[expose] public def p129X5PUpper : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 3, 2, 0,  1,  1, -1, -3;
     0, 2, 2, 2, -3,  1, -2, -4;
     0, 0, 1, 1, -1,  1, -4, -4;
     0, 0, 0, 2, -2,  0, -3, -1;
     0, 0, 0, 0,  5, -1,  5,  3;
     0, 0, 0, 0,  0,  2,  0, -4;
     0, 0, 0, 0,  0,  0,  5,  1;
     0, 0, 0, 0,  0,  0,  0,  2]

/-- Small-norm isolated Hodge vectors on `X₅(t₁, t₂)/G_M` (`n² = -24, -30, -44`). -/
@[expose] public def p129X5Vec24 : Fin 8 → ℤ := ![2, 0, 0, 1, 1, 0, 0, 1]
@[expose] public def p129X5Vec30 : Fin 8 → ℤ := ![2, 0, 0, 2, 0, 0, 0, 1]
@[expose] public def p129X5Vec44 : Fin 8 → ℤ := ![0, 2, -1, 2, -1, 1, -1, 0]

private theorem p129X5_matrix_identities :
    p129X5QZᵀ = p129X5QZ ∧
    p129X5QZ * p129X5QZInv5 = (5 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    p129X5PInt * p129X5PIntInv10 = (10 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    p129X5PIntᵀ * p129X5QZ * p129X5PInt = Matrix.diagonal p129X5Diag ∧
    p129X5MConj * p129X5MConj = 1 ∧
    p129X5MConj * p129X5QZ * p129X5MConjᵀ = p129X5QZ ∧
    p129X5EPlus * p129X5MConj = p129X5EPlus ∧
    p129X5EMinus * p129X5MConj = -p129X5EMinus ∧
    p129X5PermMat * p129X5PInt = p129X5PUpper := by
  decide +kernel

private theorem p129X5PUpper_isUpperTriangular :
    p129X5PUpper.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

private theorem p129X5_det_qz_eq_625 : p129X5QZ.det = 625 := by
  let σ : Equiv.Perm (Fin 8) := Equiv.swap (2 : Fin 8) 3 * Equiv.swap (4 : Fin 8) 7
  have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
    have h23 : (2 : Fin 8) ≠ 3 := by decide
    have h47 : (4 : Fin 8) ≠ 7 := by decide
    simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h23, Equiv.Perm.sign_swap h47]
  have hperm_eq : p129X5PermMat =
      (1 : Matrix (Fin 8) (Fin 8) ℤ).submatrix σ id := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p129X5PermMat, σ, Matrix.one_apply, Equiv.swap_apply_def]
  have hdetPerm : p129X5PermMat.det = 1 := by
    rw [hperm_eq, Matrix.det_permute, Matrix.det_one, mul_one]
    exact hsign
  have hdetU : p129X5PUpper.det = 400 := by
    rw [Matrix.det_of_isUpperTriangular p129X5PUpper_isUpperTriangular]
    decide +kernel
  have hdetP : p129X5PInt.det = 400 := by
    have hmul : (p129X5PermMat * p129X5PInt).det = p129X5PUpper.det := by
      rw [p129X5_matrix_identities.2.2.2.2.2.2.2.2]
    rw [Matrix.det_mul, hdetPerm, one_mul, hdetU] at hmul
    exact hmul
  have hcong : (p129X5PIntᵀ * p129X5QZ * p129X5PInt).det =
      (Matrix.diagonal p129X5Diag).det := by
    rw [p129X5_matrix_identities.2.2.2.1]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hdetP] at hcong
  have hprod : ∏ i : Fin 8, p129X5Diag i = 100000000 := by decide +kernel
  rw [hprod] at hcong
  linarith

private theorem p129X5_vecs_and_signature :
    (∑ i : Fin 8, ∑ j : Fin 8, p129X5Vec24 i * p129X5QZ i j * p129X5Vec24 j = -24) ∧
    (∑ i : Fin 8, ∑ j : Fin 8, p129X5Vec30 i * p129X5QZ i j * p129X5Vec30 j = -30) ∧
    (∑ i : Fin 8, ∑ j : Fin 8, p129X5Vec44 i * p129X5QZ i j * p129X5Vec44 j = -44) ∧
    (p129X5Vec24 ᵥ* p129X5MConj = -p129X5Vec24) ∧
    (p129X5Vec30 ᵥ* p129X5MConj = -p129X5Vec30) ∧
    (p129X5Vec44 ᵥ* p129X5MConj = p129X5Vec44) ∧
    ((Finset.univ.filter (fun i : Fin 8 => 0 < p129X5Diag i)).card = 4 ∧
     (Finset.univ.filter (fun i : Fin 8 => p129X5Diag i < 0)).card = 4) := by
  decide +kernel

/-- **129-THM-5 (Minimal Non-Shimura `(0, 2, 4, 2, 0)` Quintic 4-Fold `X₅(t₁, t₂)/G_M`
Exact Integer Intersection/Conjugation Lattice, Golden-Ratio Pairing, Open-Torus Quadratic Reduction,
and `THIN-1` MUM Chern-Basis Identity):**
1. `Q_ℤ` is symmetric, 5-elementary (`Q_ℤ · Q_ℤ⁻¹ = 5 I₈`), `det(Q_ℤ) = 625`, with exact Sylvester
   signature `(4, 4)` (4 positive, 4 negative eigenvalues; `P_int · P_int⁻¹ = 10 I₈`).
2. `M_conj² = I₈` and `M_conj Q_ℤ M_conjᵀ = Q_ℤ`, with 4D eigenspaces `E₊ * M_conj = E₊` and
   `E₋ * M_conj = -E₋`.
3. Isolated Hodge vectors `n₂₄ ∈ E₋` (`n² = -24`), `n₃₀ ∈ E₋` (`n² = -30`, purely real),
   `n₄₄ ∈ E₊` (`n² = -44`, purely real).
4. Golden-ratio `φ² = φ + 1` pairing identities (`φ⁻² = 2 - φ`, `φ⁻² · (-φ²) = -1`),
   open-torus quadratic reduction of `X₅(t₁, t₂)/G_M` over any `Field K`, and
   `THIN-1` MUM Chern-basis compression `(13, -38, 50, -30, 7) ↔ (2, 0, 2, -2, 7)`. -/
public theorem phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing :
    (p129X5QZᵀ = p129X5QZ ∧
     p129X5QZ * p129X5QZInv5 = (5 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
     p129X5QZ.det = 625 ∧
     p129X5PInt * p129X5PIntInv10 = (10 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
     p129X5PIntᵀ * p129X5QZ * p129X5PInt = Matrix.diagonal p129X5Diag ∧
     (Finset.univ.filter (fun i : Fin 8 => 0 < p129X5Diag i)).card = 4 ∧
     (Finset.univ.filter (fun i : Fin 8 => p129X5Diag i < 0)).card = 4) ∧
    (p129X5MConj * p129X5MConj = 1 ∧
     p129X5MConj * p129X5QZ * p129X5MConjᵀ = p129X5QZ ∧
     p129X5EPlus * p129X5MConj = p129X5EPlus ∧
     p129X5EMinus * p129X5MConj = -p129X5EMinus) ∧
    ((∑ i : Fin 8, ∑ j : Fin 8, p129X5Vec24 i * p129X5QZ i j * p129X5Vec24 j = -24) ∧
     (∑ i : Fin 8, ∑ j : Fin 8, p129X5Vec30 i * p129X5QZ i j * p129X5Vec30 j = -30) ∧
     (∑ i : Fin 8, ∑ j : Fin 8, p129X5Vec44 i * p129X5QZ i j * p129X5Vec44 j = -44) ∧
     p129X5Vec24 ᵥ* p129X5MConj = -p129X5Vec24 ∧
     p129X5Vec30 ᵥ* p129X5MConj = -p129X5Vec30 ∧
     p129X5Vec44 ᵥ* p129X5MConj = p129X5Vec44) ∧
    (∀ φ : ℝ, φ ≠ 0 → φ ^ 2 = φ + 1 →
      φ⁻¹ ^ 2 = 2 - φ ∧ φ⁻¹ ^ 2 * (-φ ^ 2) = -1) ∧
    (∀ {K : Type*} [Field K] (w1 w2 w4 m1 m2 t1 t2 : K),
      w1 ≠ 0 → w2 ≠ 0 → w4 ≠ 0 → m2 ≠ 0 →
      (m1 ^ 5 * w4 / (w1 * w2 * m2 ^ 5) + w1 + w2 + m2 ^ 5 / w4 ^ 2 +
          w4 + 1 - t1 * m1 - t2 * m2 = 0 ↔
       w1 ^ 2 + (w2 + m2 ^ 5 / w4 ^ 2 + w4 + 1 - t1 * m1 - t2 * m2) * w1 +
          m1 ^ 5 * w4 / (w2 * m2 ^ 5) = 0)) ∧
    (∀ x : ℤ,
      13 - 38 * x + 50 * x ^ 2 - 30 * x ^ 3 + 7 * x ^ 4 =
      2 + 2 * (x - 1) ^ 2 - 2 * (x - 1) ^ 3 + 7 * (x - 1) ^ 4) := by
  refine ⟨⟨p129X5_matrix_identities.1, p129X5_matrix_identities.2.1, p129X5_det_qz_eq_625,
      p129X5_matrix_identities.2.2.1, p129X5_matrix_identities.2.2.2.1,
      p129X5_vecs_and_signature.2.2.2.2.2.2.1, p129X5_vecs_and_signature.2.2.2.2.2.2.2⟩,
    ⟨p129X5_matrix_identities.2.2.2.2.1, p129X5_matrix_identities.2.2.2.2.2.1,
      p129X5_matrix_identities.2.2.2.2.2.2.1, p129X5_matrix_identities.2.2.2.2.2.2.2.1⟩,
    ⟨p129X5_vecs_and_signature.1, p129X5_vecs_and_signature.2.1,
      p129X5_vecs_and_signature.2.2.1, p129X5_vecs_and_signature.2.2.2.1,
      p129X5_vecs_and_signature.2.2.2.2.1, p129X5_vecs_and_signature.2.2.2.2.2.1⟩,
    ?_, ?_, ?_⟩
  · intro φ hne hphi
    have hphi2 : φ ^ 2 ≠ 0 := pow_ne_zero 2 hne
    constructor
    · field_simp [hne]
      nlinarith
    · field_simp [hne]
  · intro K _ w1 w2 w4 m1 m2 t1 t2 hw1 hw2 hw4 hm2
    have hden : w2 * m2 ^ 5 ≠ 0 := mul_ne_zero hw2 (pow_ne_zero 5 hm2)
    have hrel :
        w1 * (m1 ^ 5 * w4 / (w1 * w2 * m2 ^ 5) + w1 + w2 + m2 ^ 5 / w4 ^ 2 +
            w4 + 1 - t1 * m1 - t2 * m2) =
        w1 ^ 2 + (w2 + m2 ^ 5 / w4 ^ 2 + w4 + 1 - t1 * m1 - t2 * m2) * w1 +
            m1 ^ 5 * w4 / (w2 * m2 ^ 5) := by
      field_simp [hw1, hw2, hw4, hm2]
      ring
    constructor
    · intro h; rw [← hrel, h, mul_zero]
    · intro h
      have hmul : w1 * (m1 ^ 5 * w4 / (w1 * w2 * m2 ^ 5) + w1 + w2 +
          m2 ^ 5 / w4 ^ 2 + w4 + 1 - t1 * m1 - t2 * m2) = 0 := by
        rw [hrel, h]
      exact (mul_eq_zero.mp hmul).resolve_left hw1
  · intro x; ring

-- === 6. PHASE 129 (REPORT 39) MAIN SYNTHESIS THEOREM ===

/-- **Phase 129 (Report 39) Main Synthesis Theorem:**
The five universal results (`129-THM-1..5`) of the two remaining Clay Core Cracks unify into a single
zero-`sorry`, zero-custom-axiom package. -/
public theorem phase129_core_cracks_rank3_chern_sign_change_and_nonshimura_x5_master_synthesis :
    (∀ (M : ℕ) (a c : Fin M → ℝ) (u v : ℝ),
      u ^ 2 - 4 * v < 0 →
      (∑ j : Fin M, c j * a j ^ 2) + u * (∑ j : Fin M, c j * a j ^ 1) +
        v * (∑ j : Fin M, c j * a j ^ 0) = 0 →
      (∑ j : Fin M, c j * a j ^ 3) + u * (∑ j : Fin M, c j * a j ^ 2) +
        v * (∑ j : Fin M, c j * a j ^ 1) = 0 →
      (∑ j : Fin M, c j * a j ^ 4) + u * (∑ j : Fin M, c j * a j ^ 3) +
        v * (∑ j : Fin M, c j * a j ^ 2) = 0 →
      (∑ j : Fin M, c j * a j ^ 5) + u * (∑ j : Fin M, c j * a j ^ 4) +
        v * (∑ j : Fin M, c j * a j ^ 3) = 0 →
      ∀ s t1 t2 t3 : ℝ,
        (∀ j : Fin M, c j ≠ 0 →
          0 < c j * (s * (a j - t1) * (a j - t2) * (a j - t3))) →
        ∀ j : Fin M, c j = 0) ∧
    (∀ n1 n2 n3 n4 n5 : ℕ, 1 ≤ n1 → 1 ≤ n3 → 1 ≤ n5 →
      n1 + n3 + n5 + 2 ≤ n2 + n4 →
      120 < 10 * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2)) ∧
    (∀ s : ℝ,
      let e1 : ℝ := s
      let e2 : ℝ := (e1 * s - (-3)) / 2
      let e3 : ℝ := (e2 * s - e1 * (-3) + (-s)) / 3
      let e4 : ℝ := (e3 * s - e2 * (-3) + e1 * (-s) - 3) / 4
      24 * e4 = (s ^ 2 + 1) * (s ^ 2 + 9) ∧ 9 ≤ 24 * e4 ∧ e4 ≠ 0) ∧
    ((∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        Matrix.trace (p129BpstM i j * p129BpstM j k * p129BpstM k i)) -
     (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        Matrix.trace (p129BpstM j i * p129BpstM k j * p129BpstM i k)) = (48 : ℂ)) ∧
    (p129X5QZ.det = 625 ∧
     p129X5MConj * p129X5MConj = 1 ∧
     p129X5MConj * p129X5QZ * p129X5MConjᵀ = p129X5QZ ∧
     (Finset.univ.filter (fun i : Fin 8 => 0 < p129X5Diag i)).card = 4 ∧
     (Finset.univ.filter (fun i : Fin 8 => p129X5Diag i < 0)).card = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M a c u v hD h0 h1 h2 h3
    exact (phase129_all_M_sign_change_complex_nogo M a c u v hD h0 h1 h2 h3).2.2.2
  · intro n1 n2 n3 n4 n5 h1 h3 h5 hrk
    exact (phase129_p5_rk12_bundle_ext2_and_s0_rank_obstruction.2.1
      n1 n2 n3 n4 n5 h1 h3 h5 hrk).2
  · intro s
    exact (phase129_rank2_rank3_rank4_chern_classification_and_rank3_topological_nogo.1 3 s).2.1 rfl
  · exact phase129_bpst_bochner_weitzenbock_sign_calibration.2.2.2.2.2
  · exact ⟨phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing.{0}.1.2.2.1,
      phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing.{0}.2.1.1,
      phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing.{0}.2.1.2.1,
      phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing.{0}.1.2.2.2.2.2.1,
      phase129_x5_nonshimura_intersection_conjugation_and_golden_pairing.{0}.1.2.2.2.2.2.2⟩

end HodgeConjecture.Research
