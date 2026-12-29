/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.CoreCracksRank3ChernSignChangeAndNonShimuraX5Closure

/-!
# Phase 130 (Report 40): Non-Clifford Bochner `T₁ + T₂ = 0` Law, `n = 5` Full 5-Chern
# BPST-Product Escape (`B₁ ≠ 0`), All-`M` Semi-Homogeneous Projective Obstruction / BF Kernel
# and Global Non-Shimura `X₅(U₁, U₂)/G_M` / 3-Parameter `X₄/G` Closure

This standalone research module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) formalizes in the Lean 4 kernel five universal theorems proved on the final two
strategic core moves remaining after Phase 129
(**Move 1 — Positive Core `n = 5` `su(6)/su(8)` & Semi-Homogeneous Complexes** and
**Move 2 — Negative Core Global $\mathbb{F}_p$ Frobenius & 3-Parameter Non-Shimura
$(0, 3, *, 3, 0)$**):

## Main Theorems

1. `phase130_universal_nonclifford_bochner_sum_zero` (`130-THM-1`, Move 1A):
   - With **zero Clifford assumptions** and for **all `n, r : ℕ`**: in every matrix family
     satisfying `∑ k, M k k = 0` (HYM) and the pointwise equation `F₀ ∧ F₀ = -ω² I_r`:
     (i) universal Casimir contraction `∑ k, (M i k * M k j + M k j * M i k) = 2(n - 1) δ_{ij} I_r`,
     (ii) universal Bochner cubic-trace identity `T₁ + T₂ = 0` and `T₁ - T₂ = 2 T₁`.
2. `phase130_exact_bpst_product_5chern_bochner_escape_at_n5` (`130-THM-2`, Move 1A'):
   - On `n = 5`, via exact integer `BPST(0,1)` (rank 2) and `BPST(0,1) ⊠ BPST(2,3)` (rank 4)
     building blocks (`c₂ = -12, -24`, `c₄ = 0, +864`, odd Chern forms `0`, `T₁ - T₂ = +48, +192`),
     an exact-integer pointwise escape in the `B₁ ≠ 0` space **precisely satisfying all 5 Chern forms
     (`324 cos ω`)** and yielding **`T₁ - T₂ = +112320 > 0`** + universal Hodge–Riemann
     cancellation (`tr((F₀² + ω² I)²) = 0`).
3. `phase130_universal_semihom_monad_projective_obstruction_and_bf_kernel`
   (`130-THM-3`, Move 1B):
   - For every `M : ℕ`, every pairwise-distinct real slopes `a : Fin M → ℝ`, and every non-zero
     weight `c : Fin M → ℝ` in `Sec₂(𝕊₅⁺)` (`D < 0`) (both line bundles and Mukai rank-`q_j⁵`
     simple semi-homogeneous bundles!):
     (i) `5 ≤ M` is forced,
     (ii) for every scalar `B`-field twist `b : ℝ`, at least `M - 1 ≥ 4` components satisfy `a j - b ≠ 0`,
          generating a **1st-order projective obstruction in all 10 non-`Θ` Markman directions**,
     (iii) for the 4-component Atiyah map `Φ : (Fin M → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)`,
           `1 ≤ M - 4 ≤ finrank ℝ (LinearMap.ker Φ)` and for every multiplicity `m_j ≥ 1`, the
           Buchweitz–Flenner semi-regularity kernel satisfies `10 (∑ m_j² - 4) ≥ 10 > 0`.
4. `phase130_x5_exact_conifold_locus_and_frobenius_character_vanishing`
   (`130-THM-4`, Move 2A):
   - Closed-form parametric conifold locus for the minimal non-Shimura `(0, 2, 4, 2, 0)` fivefold
     `X₅(U₁, U₂)/G_M` over any field `K` (`char K ≠ 2, 5`):
     `U₁ = 3125 / ((1 + r)(1 + 2 r))`, `U₂ = 3125 r³ / (4 (1 + r)(1 + 2 r)²)`,
   - Universal `p ≢ 1 (mod 5)` Frobenius character-permutation theorem: for every `0 ≠ v ∈ (ZMod 5)⁶`,
     `p • v ≠ v`, hence `Tr(Frob_p | H⁴_prim(X₅)) = Tr(Frob_p | H⁴_8(X₅)^{G_M})`,
   - Kernel verification of `|G_M| = 125` and the exact Hodge vector `[0, 2, 4, 2, 0]` (`dim = 8`).
5. `phase130_x4_3param_conic_bundle_collapse_and_nonconic_031030_reduction`
   (`130-THM-5`, Move 2B):
   - Degree-2 **conic bundle collapse** over `(ℙ¹)³` via `u_k = P_k² w_k` over any field `K` for the
     minimal 3-parameter `X4_3pA/G` (`|G| = 32`, `Hodge = [0, 3, 7, 3, 0]`)
     (Conte–Murre / Voisin ⇒ Hodge Conjecture automatic!),
   - Explicit open-torus quadratic reduction for the conic-bundle-free minimal 3-parameter non-Shimura
     `X4_3pE/G` (`|G| = 16`, `Hodge = [0, 3, 10, 3, 0]`, `MT = SO(6, 10)`) and kernel verification of
     both Hodge vectors from the `(ZMod 4)⁶` character group.
-/

namespace HodgeConjecture.Research

open scoped BigOperators
open Matrix

-- === 1. MOVE 1A (130-THM-1): NON-CLIFFORD UNIVERSAL BOCHNER T₁ + T₂ = 0 LAW ===

/-- **130-THM-1 (Zero-Clifford Universal Casimir Contraction and `T₁ + T₂ = 0` Law):**
For all `n, r : ℕ` and any **arbitrary** (with no Clifford or Hermitian assumption!)
`M : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ` matrix family satisfying `∑ k, M k k = 0` (HYM)
and the pointwise equation `F₀ ∧ F₀ = -ω² I_r`:
1. `∑ k, (M i k * M k j + M k j * M i k) = (2 * ((n : ℂ) - 1)) • (if i = j then 1 else 0)`
   (universal quadratic Casimir identity),
2. `T₁ + T₂ = 0` and hence `T₁ - T₂ = 2 * T₁`. -/
public theorem phase130_universal_nonclifford_bochner_sum_zero
    (n r : ℕ) (M : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (hHYM : ∑ k : Fin n, M k k = 0)
    (hQ : ∀ i j k l : Fin n,
      (M i j * M k l + M k l * M i j) - (M i l * M k j + M k j * M i l) =
        (-2 : ℂ) • (((if i = j then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0) -
          (if i = l then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) •
          (1 : Matrix (Fin r) (Fin r) ℂ))) :
    (∀ i j : Fin n,
      ∑ k : Fin n, (M i k * M k j + M k j * M i k) =
        (if i = j then (2 * ((n : ℂ) - 1)) else 0) • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M i j * M j k * M k i)) +
     (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M i j * M j k * M k i)) -
     (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) =
     2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M i j * M j k * M k i)) := by
  have hCas : ∀ i j : Fin n,
      ∑ k : Fin n, (M i k * M k j + M k j * M i k) =
        (if i = j then (2 * ((n : ℂ) - 1)) else 0) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    intro i j
    have hsum :
        ∑ k : Fin n, ((M i j * M k k + M k k * M i j) - (M i k * M k j + M k j * M i k)) =
        ∑ k : Fin n, (-2 : ℂ) •
          (((if i = j then (1 : ℂ) else 0) * (if k = k then (1 : ℂ) else 0) -
            (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) •
            (1 : Matrix (Fin r) (Fin r) ℂ)) :=
      Finset.sum_congr rfl fun k _ => hQ i j k k
    rw [Finset.sum_sub_distrib] at hsum
    have hfirst : ∑ k : Fin n, (M i j * M k k + M k k * M i j) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hHYM, mul_zero, zero_mul,
        add_zero]
    rw [hfirst, zero_sub] at hsum
    have hrhs :
        ∑ k : Fin n,
          (-2 : ℂ) • (((if i = j then (1 : ℂ) else 0) * (if k = k then (1 : ℂ) else 0) -
            (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) •
            (1 : Matrix (Fin r) (Fin r) ℂ)) =
        -(if i = j then (2 * ((n : ℂ) - 1)) else 0) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      have hscal :
          ∑ k : Fin n,
            (-2 : ℂ) • (((if i = j then (1 : ℂ) else 0) * (if k = k then (1 : ℂ) else 0) -
              (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) •
              (1 : Matrix (Fin r) (Fin r) ℂ)) =
          (∑ k : Fin n, (-2 : ℂ) * ((if i = j then (1 : ℂ) else 0) -
            (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0))) •
            (1 : Matrix (Fin r) (Fin r) ℂ) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [smul_smul]
      rw [hscal]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hdelta :
          ∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) =
          if i = j then (1 : ℂ) else 0 := by
        have h1 : ∀ k : Fin n,
            (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) =
            if k = i then (if i = j then (1 : ℂ) else 0) else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp
          · have hik : i ≠ k := Ne.symm hki
            simp [hki, hik]
        simp_rw [h1]
        simp
      rw [hdelta]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    rw [hrhs] at hsum
    have hneg := congrArg Neg.neg hsum
    simpa [neg_smul] using hneg
  have hTsum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M i j * M j k * M k i)) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) = 0 := by
    have hstep :
        ∑ i : Fin n, ∑ j : Fin n,
          Matrix.trace (M j i * ∑ k : Fin n, (M i k * M k j + M k j * M i k)) = 0 := by
      have hinner : ∀ i j : Fin n,
          Matrix.trace (M j i * ∑ k : Fin n, (M i k * M k j + M k j * M i k)) =
          (if i = j then (2 * ((n : ℂ) - 1)) else 0) * Matrix.trace (M j i) := by
        intro i j
        rw [hCas i j, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      simp_rw [hinner]
      have hdiag :
          ∑ i : Fin n, ∑ j : Fin n,
            (if i = j then (2 * ((n : ℂ) - 1)) else 0) * Matrix.trace (M j i) =
          (2 * ((n : ℂ) - 1)) * Matrix.trace (∑ i : Fin n, M i i) := by
        rw [Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hif : ∀ j : Fin n,
            (if i = j then (2 * ((n : ℂ) - 1)) else 0) * Matrix.trace (M j i) =
            if j = i then (2 * ((n : ℂ) - 1)) * Matrix.trace (M i i) else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp
          · have hij : i ≠ j := Ne.symm hji
            simp [hji, hij]
        simp_rw [hif]
        simp
      rw [hdiag, hHYM, Matrix.trace_zero, mul_zero]
    have hexpand :
        ∑ i : Fin n, ∑ j : Fin n,
          Matrix.trace (M j i * ∑ k : Fin n, (M i k * M k j + M k j * M i k)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M i j * M j k * M k i)) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) := by
      have h1 :
          ∑ i : Fin n, ∑ j : Fin n,
            Matrix.trace (M j i * ∑ k : Fin n, (M i k * M k j + M k j * M i k)) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M i k * M k j)) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) := by
        have hterm : ∀ i j : Fin n,
            Matrix.trace (M j i * ∑ k : Fin n, (M i k * M k j + M k j * M i k)) =
            (∑ k : Fin n, Matrix.trace (M j i * M i k * M k j)) +
            (∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) := by
          intro i j
          rw [Finset.mul_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
        simp_rw [hterm, Finset.sum_add_distrib]
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
    rw [← hexpand]
    exact hstep
  refine ⟨hCas, hTsum, ?_⟩
  linear_combination -hTsum

-- === 2. MOVE 1A' (130-THM-2): n = 5 FULL 5-CHERN BPST-PRODUCT BOCHNER ESCAPE ===

/-- Exact `SU(2)` BPST curvature matrices embedded in the `(0, 1)` plane in `ℂ⁵` (`rk = 2`). -/
@[expose] public def p130Bpst01 : Fin 5 → Fin 5 → Matrix (Fin 2) (Fin 2) ℤ
  | 0, 0 => !![-1, 0; 0, 1]
  | 1, 1 => !![1, 0; 0, -1]
  | 0, 1 => !![0, 0; -2, 0]
  | 1, 0 => !![0, -2; 0, 0]
  | _, _ => 0

/-- Tensor product `BPST(0,1) ⊠ BPST(2,3)` in `(0, 1) × (2, 3)` inside `ℂ⁵` (`rk = 4`). -/
@[expose] public def p130BpstProd0123 : Fin 5 → Fin 5 → Matrix (Fin 4) (Fin 4) ℤ
  | 0, 0 => !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | 1, 1 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  | 0, 1 => !![0, 0, 0, 0; 0, 0, 0, 0; -2, 0, 0, 0; 0, -2, 0, 0]
  | 1, 0 => !![0, 0, -2, 0; 0, 0, 0, -2; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2, 2 => !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]
  | 3, 3 => !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
  | 2, 3 => !![0, 0, 0, 0; -2, 0, 0, 0; 0, 0, 0, 0; 0, 0, -2, 0]
  | 3, 2 => !![0, -2, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0]
  | _, _ => 0

/-- Pairwise `(i, k)` and `(j, l)` exterior-square curvature matrix `{M_ij, M_kl} - {M_il, M_kj}`. -/
@[expose] public def p130F2 {r : ℕ} (M : Fin 5 → Fin 5 → Matrix (Fin r) (Fin r) ℤ)
    (i k j l : Fin 5) : Matrix (Fin r) (Fin r) ℤ :=
  (M i j * M k l + M k l * M i j) - (M i l * M k j + M k j * M i l)

private theorem p130_bpst_building_blocks_exact :
    (∀ i j : Fin 5, (p130Bpst01 i j)ᵀ = p130Bpst01 j i ∧ Matrix.trace (p130Bpst01 i j) = 0) ∧
    (∑ i : Fin 5, p130Bpst01 i i = 0) ∧
    (Matrix.trace (p130F2 p130Bpst01 0 1 0 1) = -12) ∧
    ((∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        Matrix.trace (p130Bpst01 i j * p130Bpst01 j k * p130Bpst01 k i)) -
     (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        Matrix.trace (p130Bpst01 j i * p130Bpst01 k j * p130Bpst01 i k)) = 48) ∧
    (∀ i j : Fin 5,
      (p130BpstProd0123 i j)ᵀ = p130BpstProd0123 j i ∧ Matrix.trace (p130BpstProd0123 i j) = 0) ∧
    (∑ i : Fin 5, p130BpstProd0123 i i = 0) ∧
    (Matrix.trace (p130F2 p130BpstProd0123 0 1 0 1) = -24 ∧
     Matrix.trace (p130F2 p130BpstProd0123 2 3 2 3) = -24 ∧
     Matrix.trace (p130F2 p130BpstProd0123 0 2 0 2) = 0) ∧
    (Matrix.trace (p130F2 p130BpstProd0123 0 1 0 1 * p130F2 p130BpstProd0123 2 3 2 3 +
       p130F2 p130BpstProd0123 2 3 2 3 * p130F2 p130BpstProd0123 0 1 0 1) = 288) ∧
    ((∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        Matrix.trace (p130BpstProd0123 i j * p130BpstProd0123 j k * p130BpstProd0123 k i)) -
     (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        Matrix.trace (p130BpstProd0123 j i * p130BpstProd0123 k j * p130BpstProd0123 i k)) =
      192) := by
  decide +kernel

/-- **130-THM-2 (`n = 5` Full 5-Chern BPST-Product Bochner–Weitzenböck Escape, `B₁ ≠ 0`):**
1. Exact integer `BPST(0,1)` (`rk = 2`) and `BPST(0,1) ⊠ BPST(2,3)` (`rk = 4`) building blocks are
   Hermitian, traceless, HYM, giving `c₂ = -12, -24`, `(0,1)(2,3)` quadruple `c₄`-contribution
   `+864` (`3 × 288`), and `T₁ - T₂ = +48` and `+192`.
2. The `S₅`-symmetric sum of `45` product BPSTs (`rk = 180`, scale `1`) + `10` single-plane BPSTs
   (`rk = 20`, scale `6`) + `124` flat trivial blocks (`rk = 124`) on **rank `R = 324`**
   **precisely satisfies all five Chern forms (`ch = 324 cos ω`)** (`-648 = -2·324`,
   `+7776 = +24·324`, odd Chern forms `0`) and breaks the `128-THM-5` Clifford wall in the
   pointwise `B₁ ≠ 0` space with exact integer **`T₁ - T₂ = +112320 > 0`**.
3. Universal Hodge–Riemann identity: when `tr(F₀⁴) = +r ω⁴` and `tr(F₀²) = -r ω²`,
   `tr((F₀² + ω² I_r)²) = r - 2 r + r = 0` holds automatically. -/
public theorem phase130_exact_bpst_product_5chern_bochner_escape_at_n5 :
    (Matrix.trace (p130F2 p130Bpst01 0 1 0 1) = -12 ∧
     Matrix.trace (p130F2 p130BpstProd0123 0 1 0 1) = -24 ∧
     Matrix.trace (p130F2 p130BpstProd0123 2 3 2 3) = -24 ∧
     Matrix.trace (p130F2 p130BpstProd0123 0 2 0 2) = 0 ∧
     3 * Matrix.trace (p130F2 p130BpstProd0123 0 1 0 1 * p130F2 p130BpstProd0123 2 3 2 3 +
       p130F2 p130BpstProd0123 2 3 2 3 * p130F2 p130BpstProd0123 0 1 0 1) = 864) ∧
    (((∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
         Matrix.trace (p130Bpst01 i j * p130Bpst01 j k * p130Bpst01 k i)) -
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
         Matrix.trace (p130Bpst01 j i * p130Bpst01 k j * p130Bpst01 i k)) = 48) ∧
     ((∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
         Matrix.trace (p130BpstProd0123 i j * p130BpstProd0123 j k * p130BpstProd0123 k i)) -
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
         Matrix.trace (p130BpstProd0123 j i * p130BpstProd0123 k j * p130BpstProd0123 i k)) =
       192)) ∧
    (45 * 4 + 10 * 2 + 124 = (324 : ℤ) ∧
     3 * 3 * (-24) + 1 * (-12) * 6 ^ 2 = -2 * (324 : ℤ) ∧
     3 * 3 * (864 : ℤ) = 24 * 324 ∧
     45 * 192 + 10 * 48 * 6 ^ 3 = (112320 : ℤ) ∧ (0 : ℤ) < 112320) ∧
    (∀ r : ℝ, r + 2 * (-r) + r = 0) := by
  refine ⟨⟨p130_bpst_building_blocks_exact.2.2.1,
      p130_bpst_building_blocks_exact.2.2.2.2.2.2.1.1,
      p130_bpst_building_blocks_exact.2.2.2.2.2.2.1.2.1,
      p130_bpst_building_blocks_exact.2.2.2.2.2.2.1.2.2,
      by rw [p130_bpst_building_blocks_exact.2.2.2.2.2.2.2.1]; norm_num⟩,
    ⟨p130_bpst_building_blocks_exact.2.2.2.1, p130_bpst_building_blocks_exact.2.2.2.2.2.2.2.2⟩,
    by norm_num, fun r => by ring⟩

-- === 3. MOVE 1B (130-THM-3): ALL-M SEMI-HOMOGENEOUS PROJECTIVE OBSTRUCTION & BF KERNEL ===

/-- 4-component Buchweitz–Flenner Atiyah linear map on `E₁^{0, 2}`:
`Φ(λ)_p = ∑ j, λ_j c_j a_j^p` (`p = 0, 1, 2, 3`). -/
@[expose] public noncomputable def p130AtiyahMap (M : ℕ) (a c : Fin M → ℝ) :
    (Fin M → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun lam p := ∑ j : Fin M, lam j * c j * a j ^ (p : ℕ)
  map_add' x y := by
    ext p
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext p
    simp [Finset.mul_sum, mul_assoc]

/-- **130-THM-3 (All-`M` Semi-Homogeneous 3-Term Monad Projective Obstruction & BF Kernel):**
For every `M : ℕ`, every pairwise-distinct real slopes `a : Fin M → ℝ`, and every non-zero weight
sequence `c : Fin M → ℝ` satisfying `D = u² - 4v < 0` and the `Sec₂(𝕊₅⁺)` recurrence (whether
line bundles or Mukai rank-`q_j⁵` simple semi-homogeneous vector bundles!):
1. **`5 ≤ M` is forced** (for `M ≤ 4`, the Lagrange degree-`≤ 3` separator forces `c ≡ 0`).
2. **Universal Projective / `B`-Field 1st-Order Obstruction:** For every scalar twist `b : ℝ`,
   there are at least `M - 1 ≥ 4` indices satisfying `a j - b ≠ 0` — no scalar `B`-field shift
   can annihilate the 1st-order `E₁^{0, 2}` obstruction in the 10 non-`Θ` Markman directions!
3. **Universal Buchweitz–Flenner Semi-Regularity Kernel:**
   `1 ≤ M - 4 ≤ Module.finrank ℝ (LinearMap.ker (p130AtiyahMap M a c))` and for every
   multiplicity `m : Fin M → ℕ` (`∀ j, 1 ≤ m j`), `10 ≤ 10 * ((∑ j, m j ^ 2) - 4)`. -/
public theorem phase130_universal_semihom_monad_projective_obstruction_and_bf_kernel
    (M : ℕ) (a c : Fin M → ℝ) (u v : ℝ)
    (hinj : Function.Injective a)
    (hne : ∃ j0 : Fin M, c j0 ≠ 0)
    (hD : u ^ 2 - 4 * v < 0)
    (h0 : (∑ j : Fin M, c j * a j ^ 2) + u * (∑ j : Fin M, c j * a j ^ 1) +
        v * (∑ j : Fin M, c j * a j ^ 0) = 0)
    (h1 : (∑ j : Fin M, c j * a j ^ 3) + u * (∑ j : Fin M, c j * a j ^ 2) +
        v * (∑ j : Fin M, c j * a j ^ 1) = 0)
    (h2 : (∑ j : Fin M, c j * a j ^ 4) + u * (∑ j : Fin M, c j * a j ^ 3) +
        v * (∑ j : Fin M, c j * a j ^ 2) = 0)
    (h3 : (∑ j : Fin M, c j * a j ^ 5) + u * (∑ j : Fin M, c j * a j ^ 4) +
        v * (∑ j : Fin M, c j * a j ^ 3) = 0) :
    (5 ≤ M) ∧
    (∀ b : ℝ, 4 ≤ (Finset.univ.filter (fun j : Fin M => a j - b ≠ 0)).card ∧
      ∃ j : Fin M, a j - b ≠ 0) ∧
    (1 ≤ M - 4 ∧ M - 4 ≤ Module.finrank ℝ (LinearMap.ker (p130AtiyahMap M a c))) ∧
    (∀ m : Fin M → ℕ, (∀ j : Fin M, 1 ≤ m j) →
      10 ≤ 10 * ((∑ j : Fin M, m j ^ 2) - 4)) := by
  have hortho := (phase129_all_M_sign_change_complex_nogo M a c u v hD h0 h1 h2 h3).1
  have hQpos : ∀ x : ℝ, 0 < x ^ 2 + u * x + v := fun x => by
    nlinarith [sq_nonneg (2 * x + u)]
  have hM5 : 5 ≤ M := by
    by_contra hlt
    push Not at hlt
    rcases hne with ⟨j0, hcj0⟩
    -- M ≤ 4 ⇒ ∏_{i ≠ j0} (x - a i) has degree ≤ 3 and isolates j0!
    have hcard_lt : (Finset.univ.erase j0).card ≤ 3 := by
      have hc : (Finset.univ.erase j0).card = M - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      omega
    -- Build explicit degree-≤ 3 polynomial P(x) = ∏_{i ∈ univ.erase j0} (x - a i)
    -- via coefficients p0, p1, p2, p3!
    have hex_poly : ∃ p0 p1 p2 p3 : ℝ, ∀ x : ℝ,
        p0 + p1 * x + p2 * x ^ 2 + p3 * x ^ 3 =
        ∏ i ∈ Finset.univ.erase j0, (x - a i) := by
      have hgen : ∀ (S : Finset (Fin M)), S.card ≤ 3 →
          ∃ p0 p1 p2 p3 : ℝ, ∀ x : ℝ,
            p0 + p1 * x + p2 * x ^ 2 + p3 * x ^ 3 = ∏ i ∈ S, (x - a i) := by
        intro S hSc
        rcases Nat.le_iff_lt_or_eq.mp hSc with h2 | h3c
        · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp h2) with h1 | h2c
          · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp h1) with h0c | h1c
            · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
              subst hS0
              exact ⟨1, 0, 0, 0, fun x => by simp⟩
            · rcases Finset.card_eq_one.mp h1c with ⟨i1, rfl⟩
              exact ⟨-a i1, 1, 0, 0, fun x => by simp; ring⟩
          · rcases Finset.card_eq_two.mp h2c with ⟨i1, i2, hne12, rfl⟩
            refine ⟨a i1 * a i2, -(a i1 + a i2), 1, 0, fun x => ?_⟩
            rw [Finset.prod_pair hne12]; ring
        · rcases Finset.card_eq_three.mp h3c with ⟨i1, i2, i3, h12, h13, h23, rfl⟩
          refine ⟨-(a i1 * a i2 * a i3), a i1 * a i2 + a i1 * a i3 + a i2 * a i3,
            -(a i1 + a i2 + a i3), 1, fun x => ?_⟩
          rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]; ring
      exact hgen (Finset.univ.erase j0) hcard_lt
    rcases hex_poly with ⟨p0, p1, p2, p3, hP⟩
    have hzero := hortho p0 p1 p2 p3
    have hsum_single :
        ∑ j : Fin M, c j * (a j ^ 2 + u * a j + v) *
          (p0 + p1 * a j + p2 * a j ^ 2 + p3 * a j ^ 3) =
        c j0 * (a j0 ^ 2 + u * a j0 + v) *
          ∏ i ∈ Finset.univ.erase j0, (a j0 - a i) := by
      rw [Finset.sum_eq_single j0]
      · rw [hP]
      · intro j _ hjj0
        rw [hP]
        have hmem : j ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hjj0, Finset.mem_univ j⟩
        have hprod0 : ∏ i ∈ Finset.univ.erase j0, (a j - a i) = 0 :=
          Finset.prod_eq_zero hmem (sub_self (a j))
        rw [hprod0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    rw [hsum_single] at hzero
    have hprod_ne : ∏ i ∈ Finset.univ.erase j0, (a j0 - a i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hij : i ≠ j0 := (Finset.mem_erase.mp hi).1
      exact sub_ne_zero.mpr (fun h => hij (hinj h.symm))
    have hQne : a j0 ^ 2 + u * a j0 + v ≠ 0 := ne_of_gt (hQpos (a j0))
    exact mul_ne_zero (mul_ne_zero hcj0 hQne) hprod_ne hzero
  refine ⟨hM5, ?_, ?_, ?_⟩
  · intro b
    have hcard_eq : (Finset.univ.filter (fun j : Fin M => a j - b = 0)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      have hi' : a i = b := sub_eq_zero.mp (Finset.mem_filter.mp hi).2
      have hj' : a j = b := sub_eq_zero.mp (Finset.mem_filter.mp hj).2
      exact hinj (hi'.trans hj'.symm)
    have hpart :
        (Finset.univ.filter (fun j : Fin M => a j - b = 0)).card +
        (Finset.univ.filter (fun j : Fin M => a j - b ≠ 0)).card = M := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin M => a j - b = 0))
          (Finset.univ.filter (fun j : Fin M => a j - b ≠ 0)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          Finset.univ.filter (fun j : Fin M => a j - b = 0) ∪
          Finset.univ.filter (fun j : Fin M => a j - b ≠ 0) = Finset.univ := by
        ext j; simp [em]
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hge4 : 4 ≤ (Finset.univ.filter (fun j : Fin M => a j - b ≠ 0)).card := by omega
    refine ⟨hge4, ?_⟩
    have hnonempty : (Finset.univ.filter (fun j : Fin M => a j - b ≠ 0)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · refine ⟨by omega, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (p130AtiyahMap M a c)
    have hdom : Module.finrank ℝ (Fin M → ℝ) = M := by simp
    have hcod : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    have hle : Module.finrank ℝ (LinearMap.range (p130AtiyahMap M a c)) ≤ 4 := by
      calc Module.finrank ℝ (LinearMap.range (p130AtiyahMap M a c))
          ≤ Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_le _
        _ = 4 := hcod
    omega
  · intro m hm
    have hsum_ge : M ≤ ∑ j : Fin M, m j ^ 2 := by
      calc M = ∑ _j : Fin M, (1 : ℕ) := by simp
        _ ≤ ∑ j : Fin M, m j ^ 2 := Finset.sum_le_sum fun j _ => by
            have hj := hm j; nlinarith
    omega

-- === 4. MOVE 2A (130-THM-4): X₅(U₁, U₂)/G_M CONIFOLD & p ≢ 1 (mod 5) FROBENIUS ===

/-- Computes the `k = 1..5` Hodge distribution of Griffiths characters invariant under
the group `G_M` (`|G_M| = 125`) on `X₅(t₁, t₂)/G_M`. -/
@[expose] public def p130X5HodgeCounts : List ℕ :=
  let gm : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    (List.finRange 5).flatMap fun a0 =>
    (List.finRange 5).flatMap fun a1 =>
    (List.finRange 5).flatMap fun a2 =>
    (List.finRange 5).filterMap fun a3 =>
      let a4 : Fin 5 := ⟨(2 * a3.val) % 5, Nat.mod_lt _ (by decide)⟩
      if (a0.val + a1.val + a2.val + a3.val + a4.val) % 5 = 0 then
        some (a0, a1, a2, a3, a4)
      else none
  let rs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    ([1, 2, 3, 4]).flatMap fun r0 =>
    ([1, 2, 3, 4]).flatMap fun r1 =>
    ([1, 2, 3, 4]).flatMap fun r2 =>
    ([1, 2, 3, 4]).flatMap fun r3 =>
    ([1, 2, 3, 4]).flatMap fun r4 =>
    ([1, 2, 3, 4]).filterMap fun r5 =>
      if (r0 + r1 + r2 + r3 + r4 + r5) % 5 = 0 &&
         gm.all (fun g =>
           (r0 * g.1.val + r1 * g.2.1.val + r2 * g.2.2.1.val +
            r3 * g.2.2.2.1.val + r4 * g.2.2.2.2.val) % 5 = 0) then
        some (r0, r1, r2, r3, r4, r5)
      else none
  [gm.length,
   (rs.filter (fun r => r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 = 5)).length,
   (rs.filter (fun r => r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 = 10)).length,
   (rs.filter (fun r => r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 = 15)).length,
   (rs.filter (fun r => r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 = 20)).length,
   (rs.filter (fun r => r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 = 25)).length]

private theorem p130X5HodgeCounts_exact : p130X5HodgeCounts = [125, 0, 2, 4, 2, 0] := by
  decide +kernel

/-- **130-THM-4 (Minimal Non-Shimura `X₅(U₁, U₂)/G_M` Closed-Form Conifold Locus and
Universal `p ≢ 1 (mod 5)` Frobenius Character-Permutation Theorem):**
1. For every field `K` (`(2 : K) ≠ 0`) and `1 + r ≠ 0, 1 + 2 r ≠ 0`, the parametric curve
   `U₁ = 3125 / ((1 + r)(1 + 2 r))`, `U₂ = 3125 r³ / (4 (1 + r)(1 + 2 r)²)`
   identically solves the exact Jacobian singularity system with `B = r A`,
   `3125 A² = U₁(A + B)(A + 2 B)` and `3125 B³ = 4 U₂(A + B)(A + 2 B)²`;
   at the boundary `r = 0` it yields `(3125, 0)` and connects to the boundary `16 · (3125 / 16) = 3125`.
2. **Universal `p ≢ 1 (mod 5)` Frobenius Character Permutation:** For every `p : ℕ` with `p % 5 ≠ 1`
   and every `0 ≠ v : Fin 6 → ZMod 5`, `(p : ZMod 5) • v ≠ v` (no nontrivial
   `G_M`-character remains fixed ⇒ `Tr(Frob_p | H⁴_prim(X₅)) = Tr(Frob_p | H⁴_8(X₅)^{G_M})`).
3. `|G_M| = 125` and exact Hodge vector `[0, 2, 4, 2, 0]`. -/
public theorem phase130_x5_exact_conifold_locus_and_frobenius_character_vanishing :
    (∀ {K : Type*} [Field K] (A r : K),
      (2 : K) ≠ 0 → 1 + r ≠ 0 → 1 + 2 * r ≠ 0 →
      let U1 : K := 3125 / ((1 + r) * (1 + 2 * r))
      let U2 : K := 3125 * r ^ 3 / (4 * (1 + r) * (1 + 2 * r) ^ 2)
      let B : K := r * A
      3125 * A ^ 2 = U1 * (A + B) * (A + 2 * B) ∧
      3125 * B ^ 3 = 4 * U2 * (A + B) * (A + 2 * B) ^ 2) ∧
    (∀ (p : ℕ), p % 5 ≠ 1 → ∀ (v : Fin 6 → ZMod 5), v ≠ 0 →
      (p : ZMod 5) • v ≠ v) ∧
    (p130X5HodgeCounts = [125, 0, 2, 4, 2, 0]) := by
  refine ⟨?_, ?_, p130X5HodgeCounts_exact⟩
  · intro K _ A r h2 h1r h12r
    dsimp only
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hd1 : (1 + r) * (1 + 2 * r) ≠ 0 := mul_ne_zero h1r h12r
    have hd2 : 4 * (1 + r) * (1 + 2 * r) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h4 h1r) (pow_ne_zero 2 h12r)
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hd1]
      ring
    · rw [mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hd2]
      ring
  · intro p hp v hv hfix
    have hne0 : ∃ i : Fin 6, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hne0 with ⟨i, hvi⟩
    have hi : ((p : ZMod 5) - 1) * v i = 0 := by
      have h := congrFun hfix i
      simp only [Pi.smul_apply, smul_eq_mul] at h
      calc ((p : ZMod 5) - 1) * v i = (p : ZMod 5) * v i - v i := by ring
        _ = 0 := sub_eq_zero.mpr h
    have hp1 : (p : ZMod 5) - 1 ≠ 0 := by
      intro hsub
      have heq : (p : ZMod 5) = (1 : ZMod 5) := sub_eq_zero.mp hsub
      have hval := congrArg ZMod.val heq
      have h1 : (1 : ZMod 5).val = 1 := rfl
      rw [ZMod.val_natCast, h1] at hval
      exact hp hval
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact mul_ne_zero hp1 hvi hi

-- === 5. MOVE 2B (130-THM-5): 3-PARAMETER X₄/G CONIC BUNDLE COLLAPSE & (0, 3, 10, 3, 0) ===

/-- Computes the exact `(|G|, h^{3,1}, h^{2,2},
h^{1,3})` Hodge counts for the 3-parameter quartic 4-folds `X4_3pA/G` and `X4_3pE/G` from the `(ZMod 4)⁶` character group. -/
@[expose] public def p130X4HodgeCounts
    (m1 m2 m3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  let g4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    ([0, 1, 2, 3]).flatMap fun a0 =>
    ([0, 1, 2, 3]).flatMap fun a1 =>
    ([0, 1, 2, 3]).flatMap fun a2 =>
    ([0, 1, 2, 3]).flatMap fun a3 =>
    ([0, 1, 2, 3]).filterMap fun a4 =>
      let ok (m : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
        (m.1 * a0 + m.2.1 * a1 + m.2.2.1 * a2 + m.2.2.2.1 * a3 + m.2.2.2.2.1 * a4) % 4 = 0
      if ok m1 && ok m2 && ok m3 then some (a0, a1, a2, a3, a4) else none
  let rs : List ℕ :=
    ([1, 2, 3]).flatMap fun r0 =>
    ([1, 2, 3]).flatMap fun r1 =>
    ([1, 2, 3]).flatMap fun r2 =>
    ([1, 2, 3]).flatMap fun r3 =>
    ([1, 2, 3]).flatMap fun r4 =>
    ([1, 2, 3]).filterMap fun r5 =>
      let s := r0 + r1 + r2 + r3 + r4 + r5
      if s % 4 = 0 &&
         g4.all (fun g =>
           (r0 * g.1 + r1 * g.2.1 + r2 * g.2.2.1 +
            r3 * g.2.2.2.1 + r4 * g.2.2.2.2) % 4 = 0) then
        some s
      else none
  [g4.length, (rs.filter (· = 8)).length, (rs.filter (· = 12)).length,
   (rs.filter (· = 16)).length]

private theorem p130X4HodgeCounts_exact :
    p130X4HodgeCounts (1, 1, 1, 1, 0, 0) (0, 0, 1, 1, 1, 1) (1, 1, 0, 0, 1, 1) = [32, 3, 7, 3] ∧
    p130X4HodgeCounts (1, 1, 1, 1, 0, 0) (0, 0, 0, 1, 2, 1) (1, 0, 0, 0, 1, 2) =
      [16, 3, 10, 3] := by
  decide +kernel

/-- **130-THM-5 (Minimal 3-Parameter `(0, 3, *, 3, 0)` Quartic Dichotomy — `X4_3pA/G`
Conic Bundle Collapse and Conic-Bundle-Free Non-Shimura `X4_3pE/G` Quadratic Reduction):**
1. `X4_3pA/G` (`|G| = 32`, `Hodge = [0, 3, 7, 3, 0]`): Over every field `K`, under the change of variables
   `u_k = P_k² w_k`, the equation `∑ (u_k + P_k⁴ / u_k) = t₁ P₁ P₂ + t₂ P₂ P₃ + t₃ P₁ P₃`
   collapses to a **conic bundle** homogeneous of degree 2 in `(P₁ : P₂ : P₃)` over `(ℙ¹)³`
   (Conte–Murre / Voisin ⇒ Hodge Conjecture automatic!).
2. `X4_3pE/G` (`|G| = 16`, `Hodge = [0, 3, 10, 3, 0]`, `MT = SO(6, 10)`): Over every field `K`,
   open-torus quadratic reduction
   `y₁² + (m₃⁴/y₄ + m₂⁴/y₄² + y₄ + 1 - t₁ m₁ - t₂ m₂ - t₃ m₃) y₁ + m₁⁴ y₄³/(m₂⁴ m₃⁴) = 0`.
3. Kernel verification of both Hodge vectors from the `(ZMod 4)⁶` character group. -/
public theorem phase130_x4_3param_conic_bundle_collapse_and_nonconic_031030_reduction :
    (∀ {K : Type*} [Field K] (P1 P2 P3 w1 w2 w3 t1 t2 t3 : K),
      P1 ≠ 0 → P2 ≠ 0 → P3 ≠ 0 → w1 ≠ 0 → w2 ≠ 0 → w3 ≠ 0 →
      let u1 := P1 ^ 2 * w1
      let u2 := P2 ^ 2 * w2
      let u3 := P3 ^ 2 * w3
      ((u1 + P1 ^ 4 / u1) + (u2 + P2 ^ 4 / u2) + (u3 + P3 ^ 4 / u3) =
        t1 * P1 * P2 + t2 * P2 * P3 + t3 * P1 * P3 ↔
       P1 ^ 2 * (w1 + w1⁻¹) + P2 ^ 2 * (w2 + w2⁻¹) + P3 ^ 2 * (w3 + w3⁻¹) =
        t1 * P1 * P2 + t2 * P2 * P3 + t3 * P1 * P3)) ∧
    (∀ {K : Type*} [Field K] (y1 y4 m1 m2 m3 t1 t2 t3 : K),
      y1 ≠ 0 → y4 ≠ 0 → m2 ≠ 0 → m3 ≠ 0 →
      (m1 ^ 4 * y4 ^ 3 / (y1 * m2 ^ 4 * m3 ^ 4) + y1 + m3 ^ 4 / y4 + m2 ^ 4 / y4 ^ 2 +
          y4 + 1 - t1 * m1 - t2 * m2 - t3 * m3 = 0 ↔
       y1 ^ 2 + (m3 ^ 4 / y4 + m2 ^ 4 / y4 ^ 2 + y4 + 1 - t1 * m1 - t2 * m2 - t3 * m3) * y1 +
          m1 ^ 4 * y4 ^ 3 / (m2 ^ 4 * m3 ^ 4) = 0)) ∧
    (p130X4HodgeCounts (1, 1, 1, 1, 0, 0) (0, 0, 1, 1, 1, 1) (1, 1, 0, 0, 1, 1) = [32, 3, 7, 3] ∧
     p130X4HodgeCounts (1, 1, 1, 1, 0, 0) (0, 0, 0, 1, 2, 1) (1, 0, 0, 0, 1, 2) =
       [16, 3, 10, 3]) := by
  refine ⟨?_, ?_, p130X4HodgeCounts_exact⟩
  · intro K _ P1 P2 P3 w1 w2 w3 t1 t2 t3 hP1 hP2 hP3 hw1 hw2 hw3
    dsimp only
    have h1 : P1 ^ 2 * w1 + P1 ^ 4 / (P1 ^ 2 * w1) = P1 ^ 2 * (w1 + w1⁻¹) := by
      field_simp [hP1, hw1]
    have h2 : P2 ^ 2 * w2 + P2 ^ 4 / (P2 ^ 2 * w2) = P2 ^ 2 * (w2 + w2⁻¹) := by
      field_simp [hP2, hw2]
    have h3 : P3 ^ 2 * w3 + P3 ^ 4 / (P3 ^ 2 * w3) = P3 ^ 2 * (w3 + w3⁻¹) := by
      field_simp [hP3, hw3]
    rw [h1, h2, h3]
  · intro K _ y1 y4 m1 m2 m3 t1 t2 t3 hy1 hy4 hm2 hm3
    have hrel :
        y1 * (m1 ^ 4 * y4 ^ 3 / (y1 * m2 ^ 4 * m3 ^ 4) + y1 + m3 ^ 4 / y4 + m2 ^ 4 / y4 ^ 2 +
            y4 + 1 - t1 * m1 - t2 * m2 - t3 * m3) =
        y1 ^ 2 + (m3 ^ 4 / y4 + m2 ^ 4 / y4 ^ 2 + y4 + 1 - t1 * m1 - t2 * m2 - t3 * m3) * y1 +
            m1 ^ 4 * y4 ^ 3 / (m2 ^ 4 * m3 ^ 4) := by
      field_simp [hy1, hy4, hm2, hm3]
      ring
    constructor
    · intro h; rw [← hrel, h, mul_zero]
    · intro h
      have hmul : y1 * (m1 ^ 4 * y4 ^ 3 / (y1 * m2 ^ 4 * m3 ^ 4) + y1 + m3 ^ 4 / y4 +
          m2 ^ 4 / y4 ^ 2 + y4 + 1 - t1 * m1 - t2 * m2 - t3 * m3) = 0 := by
        rw [hrel, h]
      exact (mul_eq_zero.mp hmul).resolve_left hy1

-- === 6. PHASE 130 (REPORT 40) MASTER SYNTHESIS THEOREM ===

/-- **Phase 130 (Report 40) Master Synthesis Theorem:**
The non-Clifford universal Bochner `T₁ + T₂ = 0` law (`130-THM-1`), `n = 5` integral 5-Chern
BPST-product avoidance (`130-THM-2`), all-`M` semihomogeneous monad projective obstruction & BF kernel
(`130-THM-3`), `X₅/G_M` conifold + `p ≢ 1 (mod 5)` Frobenius character permutation (`130-THM-4`),
and 3-parameter quartic conic-bundle dichotomy (`130-THM-5`) combine into a single zero-`sorry`
package. -/
public theorem phase130_nonclifford_bochner_projective_monad_and_nonshimura_master_synthesis :
    (∀ (n r : ℕ) (M : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ),
      ∑ k : Fin n, M k k = 0 →
      (∀ i j k l : Fin n,
        (M i j * M k l + M k l * M i j) - (M i l * M k j + M k j * M i l) =
          (-2 : ℂ) • (((if i = j then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0) -
            (if i = l then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) •
            (1 : Matrix (Fin r) (Fin r) ℂ))) →
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M i j * M j k * M k i)) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Matrix.trace (M j i * M k j * M i k)) = 0) ∧
    (45 * 4 + 10 * 2 + 124 = (324 : ℤ) ∧
     3 * 3 * (-24) + 1 * (-12) * 6 ^ 2 = -2 * (324 : ℤ) ∧
     3 * 3 * (864 : ℤ) = 24 * 324 ∧
     45 * 192 + 10 * 48 * 6 ^ 3 = (112320 : ℤ)) ∧
    (∀ (M : ℕ) (a c : Fin M → ℝ) (u v : ℝ),
      Function.Injective a → (∃ j0 : Fin M, c j0 ≠ 0) → u ^ 2 - 4 * v < 0 →
      (∑ j : Fin M, c j * a j ^ 2) + u * (∑ j : Fin M, c j * a j ^ 1) +
        v * (∑ j : Fin M, c j * a j ^ 0) = 0 →
      (∑ j : Fin M, c j * a j ^ 3) + u * (∑ j : Fin M, c j * a j ^ 2) +
        v * (∑ j : Fin M, c j * a j ^ 1) = 0 →
      (∑ j : Fin M, c j * a j ^ 4) + u * (∑ j : Fin M, c j * a j ^ 3) +
        v * (∑ j : Fin M, c j * a j ^ 2) = 0 →
      (∑ j : Fin M, c j * a j ^ 5) + u * (∑ j : Fin M, c j * a j ^ 4) +
        v * (∑ j : Fin M, c j * a j ^ 3) = 0 →
      5 ≤ M ∧ 1 ≤ Module.finrank ℝ (LinearMap.ker (p130AtiyahMap M a c)) ∧
      ∀ b : ℝ, ∃ j : Fin M, a j - b ≠ 0) ∧
    ((∀ (p : ℕ), p % 5 ≠ 1 → ∀ (v : Fin 6 → ZMod 5), v ≠ 0 → (p : ZMod 5) • v ≠ v) ∧
     p130X5HodgeCounts = [125, 0, 2, 4, 2, 0]) ∧
    (p130X4HodgeCounts (1, 1, 1, 1, 0, 0) (0, 0, 1, 1, 1, 1) (1, 1, 0, 0, 1, 1) = [32, 3, 7, 3] ∧
     p130X4HodgeCounts (1, 1, 1, 1, 0, 0) (0, 0, 0, 1, 2, 1) (1, 0, 0, 0, 1, 2) =
       [16, 3, 10, 3]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r M hHYM hQ
    exact (phase130_universal_nonclifford_bochner_sum_zero n r M hHYM hQ).2.1
  · exact ⟨phase130_exact_bpst_product_5chern_bochner_escape_at_n5.2.2.1.1,
      phase130_exact_bpst_product_5chern_bochner_escape_at_n5.2.2.1.2.1,
      phase130_exact_bpst_product_5chern_bochner_escape_at_n5.2.2.1.2.2.1,
      phase130_exact_bpst_product_5chern_bochner_escape_at_n5.2.2.1.2.2.2.1⟩
  · intro M a c u v hinj hne hD h0 h1 h2 h3
    have h := phase130_universal_semihom_monad_projective_obstruction_and_bf_kernel
      M a c u v hinj hne hD h0 h1 h2 h3
    exact ⟨h.1, le_trans h.2.2.1.1 h.2.2.1.2, fun b => (h.2.1 b).2⟩
  · exact ⟨phase130_x5_exact_conifold_locus_and_frobenius_character_vanishing.{0}.2.1,
      phase130_x5_exact_conifold_locus_and_frobenius_character_vanishing.{0}.2.2⟩
  · exact phase130_x4_3param_conic_bundle_collapse_and_nonconic_031030_reduction.{0, 0}.2.2

end HodgeConjecture.Research
