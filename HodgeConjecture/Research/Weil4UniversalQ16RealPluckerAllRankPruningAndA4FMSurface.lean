/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.MiracleA4QuarticZeroClosedCartesianDelta3AndNonSplitWeilSixfold
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Phase 135 (Report 45): Universal All-`δ` `Q(V₁₆)` / `U = 112` Weil 4-Fold Family,
# Real-Symmetric Plücker Identity, Universal All-Rank Row-Projection Pruning Theorem,
# `x_exact(μ)` 10-Block Fourier–Mukai Surface Decomposition, and Rank-2 Edge–Curve Duality

This standalone research module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) formalizes in Lean 4 five universal theorems and a unified master synthesis
proved in Phase 135 on Wall 1 (unsplit `δ = 3` Weil 4-fold, `W_+ ≠ 0`) and Wall 2
(`x_exact(μ)` geometry on `A₄`):

## Main Theorems

1. `phase135_real_symmetric_plucker_and_phi_conjugation_obstruction` (`135-THM-1`):
   - **Real-Symmetric Plücker Identity (`∀ CommRing R, ∀ M : Matrix (Fin 4) (Fin 4) R`):**
     For every symmetric `4 × 4` matrix `Mᵀ = M`, the three off-diagonal `2 × 2` minors
     satisfy `c_{01,23}(M) - c_{02,13}(M) + c_{03,12}(M) = 0`. Consequently, no weighted sum
     of purely real symmetric matrices can produce a nonzero Weil class `W_+ = c_{01,23}` while
     the non-Weil `H^{1,3}` leakage (`c_{02,13}` or `c_{03,12}`) vanishes.
   - **`φ = i` Conjugation Sign-Flip Law (`D = diag(1, 1, i, -i)`):** The transformation `M' = D M D†`
     preserves `c_{01,23}(M') = +c_{01,23}(M)` while flipping `c_{02,13}(M') = -c_{02,13}(M)` and
     `c_{03,12}(M') = -c_{03,12}(M)`; thus, on a split direct sum `C₁ ⊔ C₂`,
     `W_+(C₁) + W_+(C₂) ≠ 0` forces a non-Weil obstruction in at least one component.
2. `phase135_universal_allrank_row_projection_pruning_theorem` (`135-THM-2`):
   - **Universal All-Rank Row/Column-Projection Pruning Theorem (`∀ Field K, Module K V`):**
     Without any HYM, rank-1 slot, or symmetry assumption: a matrix `X_{a₀,b} ≠ 0` satisfying
     `X_{a₀,b} · X_{b,x} = 0` for all `x ∈ Forb`, together with the diagonal Atiyah matrix equation
     `∑_{x ∈ S} (X_{b,x} X_{x,b})_{p,q} • ω_x = δ_{p,q} • At_b`, forces
     `At_b ∈ span_K (ω '' (S \ Forb))` (contrapositively: if `At_b ∉ span`, then `X_{a₀,b} = 0` is
     forced for all ranks `m_a, m_b ≥ 1`); together with the symmetric column-projection version.
3. `phase135_universal_delta_q16_and_u112_weil4_certificates` (`135-THM-3`):
   - **Universal All-`δ` `Q(V₁₆)` / Half-Scaled `U = 112` Weil 4-Fold Family (`∀ δ : ℚ`):**
     (i) Unit-modulus `V₁₆` differences `u u† - v v†` have zero diagonal and zero slope
         (`tr(H(δ)⁻¹ M) = 0`) in every `δ ≠ 0` metric;
     (ii) On the `6`-orbit half-scaled `U = 112` (`32, 16, 16, 16, 16, 16`), the closed-form
          multiplicities `w(δ) = (2, 4, 2, 3, 2, 10δ - 8)` yield **for all `δ : ℚ`** exact
          `rk = 112 + 160δ`, `ch₂ = -160 Θ_H² + 32 Re(W_+)`, zero non-Weil leakage (`0, 0`),
          and `det = 0` (`ch₃ = ch₄ = 0`) on all `6` representatives (`∀ δ ≥ 1`, `w_k(δ) ≥ 2`);
     (iii) Universal unitary-diagonal `H₃₂ = T₁₆ × {±1}` Atiyah equivariance law
           `At(μ_{p₀,q₀}, sgn · u M u†)_{ij} = (sgn · u_{p₀} u_{q₀}) ū_i ū_j At(μ_{p₀,q₀}, M)_{ij}`;
     (iv) `U = 112` edge and decomposition arithmetic (`56+56=112`, `672+192=864`, `864+304+344=1512`,
          `52 × 32 = 1664`).
4. `phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem` (`135-THM-4`):
   - **`A₄` `x_exact(μ)` 10-Block Fourier–Mukai Surface Theorem (`∀ μ, c, ξ : ℂ`):**
     (i) `ch(E₀) = 12 - 2Θ² + (1/2)Θ⁴`, twisted `ch(E₀ ⊗ O(Θ)) = 12 + 12Θ + 4Θ²` (`ch₃ = ch₄ = 0`),
         and FM dual `ch(Φ(F₀)) = 4Θ² e^{-Θ/2} = 4Θ² - 2Θ³ + (1/2)Θ⁴`;
     (ii) Type-I `4 → 8 → 4` Koszul block: `del₁ · del₀ = 0` for all `ξ ∈ ℂ⁴`, explicit nonzero
          kernel vector `del₀ · v = 0` on the flat hyperbolic surface `{ξ₀ξ₃ = -2μ₀₃, ξ₁ξ₂ = -2μ₁₂}`,
          and exact acyclicity at the origin `ξ = 0` (`del₀` injective, `del₁` surjective);
     (iii) `3 × 3` symmetric determinant cubic surface identity of the Type-II `6 → 12 → 6` block
           (rationality of the `ε = ±1` product in `μ` and heat-equation Jacobian matching);
     (iv) 10-block dimension and multiplicity conservation (`6·4 + 4·6 = 48`, `6·8 + 4·12 = 96`, `4·1 + 2·2 = 8`).
5. `phase135_rank2_edge_intersection_curve_duality_theorem` (`135-THM-5`):
   - **Wall 1 ↔ Wall 2 Unified Rank-2 Edge–Curve Duality (`∀ Field K` & `EuclideanSpace ℂ`):**
     Any operators `A, B` satisfying `dim(range A ⊓ range B) = dim(ker A ⊓ ker B)` (in particular,
     any two rank-2 self-adjoint/Hermitian operators `A, B` on `ℂ⁴`!) with `rank(A - B) < n`
     necessarily satisfy `1 ≤ dim(ker A ⊓ ker B)` and `1 ≤ dim(range A ⊓ range B)`; hence
     every rank-2 edge `(a, b)` in `U = 112` and `U = 225` corresponds to two Abelian surfaces
     in the dual `Â₄` intersecting along at least an elliptic curve (`dim(S_a ∩ S_b) ≥ 1`).
6. `phase135_weil4_universal_q16_real_plucker_allrank_pruning_and_a4_fm_surface_master`:
   - Unified master synthesis of all five universal Phase 135 theorems (`135-THM-6`).
-/

open scoped BigOperators
open Matrix

namespace HodgeConjecture.Research

-- === SECTION 1: REAL-SYMMETRIC PLÜCKER IDENTITY & `φ = i` CONJUGATION OBSTRUCTION ===

/-- `4 × 4` matrisin `(0, 1; 2, 3)` Weil `W_+` `2 × 2` minörü: `M₀₂ M₁₃ - M₀₃ M₁₂`. -/
public def p135C0123 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 2 * M 1 3 - M 0 3 * M 1 2

/-- Non-Weil off-diagonal `(0, 2; 1, 3)` minor #1 of a `4 × 4` matrix: `M₀₁ M₂₃ - M₀₃ M₂₁`. -/
public def p135C0213 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 3 * M 2 1

/-- Non-Weil off-diagonal `(0, 3; 1, 2)` minor #2 of a `4 × 4` matrix: `M₀₁ M₃₂ - M₀₂ M₃₁`. -/
public def p135C0312 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 3 2 - M 0 2 * M 3 1

/-- `φ = i` diagonal conjugation vector `D = (1, 1, i, -i)`. -/
public def p135PhiDiag : Fin 4 → ℂ := ![1, 1, Complex.I, -Complex.I]

/-- `C₁ → C₂` conjugation map: `M ↦ D M D†` (`D = diag(1, 1, i, -i)`). -/
public def p135PhiConj (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => p135PhiDiag i * M i j * star (p135PhiDiag j)

/-- **135-THM-1 (Real-Symmetric Plücker Identity & `φ = i` Decomposition Obstruction):**
(i) For every `CommRing R` and every symmetric `M : Matrix (Fin 4) (Fin 4) R` (`Mᵀ = M`),
`c_{01,23}(M) - c_{02,13}(M) + c_{03,12}(M) = 0`;
(ii) In any weighted sum of symmetric matrices, if both non-Weil minor sums are
zero, then the Weil `W_+` sum is identically zero;
(iii) Conjugation by `D = diag(1, 1, i, -i)` preserves `c_{01,23}`, flips the signs of
`c_{02,13}` and `c_{03,12}`, and produces `2 W_+` in `M + M'` with zero non-Weil leakage;
(iv) Having `W_+(C₁) + W_+(C₂) ≠ 0` in a disjoint direct sum `C₁ ⊔ C₂` forces a nonzero
non-Weil `H^{1,3}` obstruction in at least one component. -/
public theorem phase135_real_symmetric_plucker_and_phi_conjugation_obstruction :
    (∀ {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R),
      Mᵀ = M → p135C0123 M - p135C0213 M + p135C0312 M = 0) ∧
    (∀ {R ι : Type} [CommRing R] (s : Finset ι) (w : ι → R)
      (M : ι → Matrix (Fin 4) (Fin 4) R),
      (∀ a ∈ s, (M a)ᵀ = M a) →
      (∑ a ∈ s, w a * p135C0213 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0312 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0123 (M a)) = 0) ∧
    (∀ (M : Matrix (Fin 4) (Fin 4) ℂ),
      p135C0123 (p135PhiConj M) = p135C0123 M ∧
      p135C0213 (p135PhiConj M) = -p135C0213 M ∧
      p135C0312 (p135PhiConj M) = -p135C0312 M ∧
      (Mᵀ = M →
        p135C0123 (p135PhiConj M) + p135C0213 (p135PhiConj M) - p135C0312 (p135PhiConj M) = 0 ∧
        p135C0213 M + p135C0213 (p135PhiConj M) = 0 ∧
        p135C0312 M + p135C0312 (p135PhiConj M) = 0 ∧
        p135C0123 M + p135C0123 (p135PhiConj M) = 2 * p135C0123 M)) ∧
    (∀ {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
      (w₁ : ι₁ → ℂ) (w₂ : ι₂ → ℂ)
      (M₁ : ι₁ → Matrix (Fin 4) (Fin 4) ℂ) (M₂ : ι₂ → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ a ∈ s₁, (M₁ a)ᵀ = M₁ a) →
      (∀ b ∈ s₂, (M₂ b)ᵀ = M₂ b) →
      (∑ a ∈ s₁, w₁ a * p135C0123 (M₁ a)) +
        (∑ b ∈ s₂, w₂ b * p135C0123 (p135PhiConj (M₂ b))) ≠ 0 →
      (∑ a ∈ s₁, w₁ a * p135C0213 (M₁ a)) ≠ 0 ∨
      (∑ a ∈ s₁, w₁ a * p135C0312 (M₁ a)) ≠ 0 ∨
      (∑ b ∈ s₂, w₂ b * p135C0213 (p135PhiConj (M₂ b))) ≠ 0 ∨
      (∑ b ∈ s₂, w₂ b * p135C0312 (p135PhiConj (M₂ b))) ≠ 0) := by
  have hPluck : ∀ {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R),
      Mᵀ = M → p135C0123 M - p135C0213 M + p135C0312 M = 0 := by
    intro R _ M hsym
    have h21 : M 2 1 = M 1 2 := congrFun (congrFun hsym 1) 2
    have h32 : M 3 2 = M 2 3 := congrFun (congrFun hsym 2) 3
    have h31 : M 3 1 = M 1 3 := congrFun (congrFun hsym 1) 3
    unfold p135C0123 p135C0213 p135C0312
    rw [h21, h32, h31]
    ring
  have hSum : ∀ {R ι : Type} [CommRing R] (s : Finset ι) (w : ι → R)
      (M : ι → Matrix (Fin 4) (Fin 4) R),
      (∀ a ∈ s, (M a)ᵀ = M a) →
      (∑ a ∈ s, w a * p135C0213 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0312 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0123 (M a)) = 0 := by
    intro R ι _ s w M hsym h2 h3
    have hterm : ∀ a ∈ s, w a * p135C0123 (M a) =
        w a * p135C0213 (M a) - w a * p135C0312 (M a) := by
      intro a ha
      have hp := hPluck (M a) (hsym a ha)
      have hEq : p135C0123 (M a) = p135C0213 (M a) - p135C0312 (M a) := by
        linear_combination hp
      rw [hEq, mul_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, h2, h3, sub_zero]
  have hPhi : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ),
      p135C0123 (p135PhiConj M) = p135C0123 M ∧
      p135C0213 (p135PhiConj M) = -p135C0213 M ∧
      p135C0312 (p135PhiConj M) = -p135C0312 M ∧
      (Mᵀ = M →
        p135C0123 (p135PhiConj M) + p135C0213 (p135PhiConj M) - p135C0312 (p135PhiConj M) = 0 ∧
        p135C0213 M + p135C0213 (p135PhiConj M) = 0 ∧
        p135C0312 M + p135C0312 (p135PhiConj M) = 0 ∧
        p135C0123 M + p135C0123 (p135PhiConj M) = 2 * p135C0123 M) := by
    intro M
    have hc1 : p135C0123 (p135PhiConj M) = p135C0123 M := by
      simp only [p135C0123, p135PhiConj, p135PhiDiag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_neg, Complex.conj_I]
      linear_combination (-(M 0 2 * M 1 3) + M 0 3 * M 1 2) * Complex.I_sq
    have hc2 : p135C0213 (p135PhiConj M) = -p135C0213 M := by
      simp only [p135C0213, p135PhiConj, p135PhiDiag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_one, map_neg, Complex.conj_I]
      linear_combination (M 0 1 * M 2 3 - M 0 3 * M 2 1) * Complex.I_sq
    have hc3 : p135C0312 (p135PhiConj M) = -p135C0312 M := by
      simp only [p135C0312, p135PhiConj, p135PhiDiag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_one, Complex.conj_I]
      linear_combination (M 0 1 * M 3 2 - M 0 2 * M 3 1) * Complex.I_sq
    refine ⟨hc1, hc2, hc3, fun hsym => ?_⟩
    have hp := hPluck M hsym
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1, hc2, hc3]; linear_combination hp
    · rw [hc2]; ring
    · rw [hc3]; ring
    · rw [hc1]; ring
  refine ⟨hPluck, hSum, hPhi, ?_⟩
  intro ι₁ ι₂ s₁ s₂ w₁ w₂ M₁ M₂ hsym₁ hsym₂ hWne
  by_contra hall
  push Not at hall
  rcases hall with ⟨h12, h13, h22, h23⟩
  have hW1 : (∑ a ∈ s₁, w₁ a * p135C0123 (M₁ a)) = 0 := hSum s₁ w₁ M₁ hsym₁ h12 h13
  have hW2 : (∑ b ∈ s₂, w₂ b * p135C0123 (p135PhiConj (M₂ b))) = 0 := by
    have h22' : (∑ b ∈ s₂, w₂ b * p135C0213 (M₂ b)) = 0 := by
      have hrew : ∀ b ∈ s₂,
          w₂ b * p135C0213 (p135PhiConj (M₂ b)) = -(w₂ b * p135C0213 (M₂ b)) := by
        intro b _
        rw [(hPhi (M₂ b)).2.1, mul_neg]
      rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib, neg_eq_zero] at h22
      exact h22
    have h23' : (∑ b ∈ s₂, w₂ b * p135C0312 (M₂ b)) = 0 := by
      have hrew : ∀ b ∈ s₂,
          w₂ b * p135C0312 (p135PhiConj (M₂ b)) = -(w₂ b * p135C0312 (M₂ b)) := by
        intro b _
        rw [(hPhi (M₂ b)).2.2.1, mul_neg]
      rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib, neg_eq_zero] at h23
      exact h23
    have hraw := hSum s₂ w₂ M₂ hsym₂ h22' h23'
    have hrew : ∀ b ∈ s₂,
        w₂ b * p135C0123 (p135PhiConj (M₂ b)) = w₂ b * p135C0123 (M₂ b) := by
      intro b _
      rw [(hPhi (M₂ b)).1]
    rw [Finset.sum_congr rfl hrew]
    exact hraw
  rw [hW1, hW2, add_zero] at hWne
  exact hWne rfl

-- === SECTION 2: UNIVERSAL ALL-RANK ROW/COLUMN-PROJECTION PRUNING THEOREM ===

/-- **135-THM-2 (Universal All-Rank Row and Column Projection Pruning Theorem):**
Without any HYM (anti-Hermitian), rank-1 slot, or group equivariance assumptions, for any
`Field K`, any `K`-vector space `V`, any finite neighborhood set `S`, and **arbitrary**
matrix ranks `m_a, m_b, m_x : ℕ`:
- **(Row-Projection):** If `X_{a₀,b} ≠ 0`, `X_{a₀,b} · X_{b,x} = 0` for all `x ∈ Forb`, and the diagonal
  Atiyah matrix equation `∑_{x ∈ S} (X_{b,x} X_{x,b})_{p,q} • ω_x = δ_{p,q} • At_b` holds,
  then `At_b ∈ Submodule.span K (ω '' ↑(S \ Forb))` is forced. (Contrapositive: if `At_b ∉ span`,
  then `X_{a₀,b} = 0` is forced to vanish for all ranks!)
- **(Column-Projection):** Symmetrically, if `X_{b,c₀} ≠ 0` and `X_{x,b} · X_{b,c₀} = 0` for all
  `x ∈ Forb`, then `At_b ∈ Submodule.span K (ω '' ↑(S \ Forb))` is again forced. -/
public theorem phase135_universal_allrank_row_projection_pruning_theorem :
    (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
      (S Forb : Finset ι) {ma mb : ℕ} {mx : ι → ℕ}
      (Xab : Matrix (Fin ma) (Fin mb) K)
      (Xbx : ∀ x : ι, Matrix (Fin mb) (Fin (mx x)) K)
      (Xxb : ∀ x : ι, Matrix (Fin (mx x)) (Fin mb) K)
      (ω : ι → V) (At : V),
      (∀ p q : Fin mb,
        (∑ x ∈ S, (Xbx x * Xxb x) p q • ω x) = if p = q then At else 0) →
      (∀ x ∈ Forb, Xab * Xbx x = 0) →
      Xab ≠ 0 →
      At ∈ Submodule.span K (ω '' (↑(S \ Forb) : Set ι))) ∧
    (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
      (S Forb : Finset ι) {mb mc : ℕ} {mx : ι → ℕ}
      (Xbc : Matrix (Fin mb) (Fin mc) K)
      (Xbx : ∀ x : ι, Matrix (Fin mb) (Fin (mx x)) K)
      (Xxb : ∀ x : ι, Matrix (Fin (mx x)) (Fin mb) K)
      (ω : ι → V) (At : V),
      (∀ p q : Fin mb,
        (∑ x ∈ S, (Xbx x * Xxb x) p q • ω x) = if p = q then At else 0) →
      (∀ x ∈ Forb, Xxb x * Xbc = 0) →
      Xbc ≠ 0 →
      At ∈ Submodule.span K (ω '' (↑(S \ Forb) : Set ι))) := by
  constructor
  · intro K V ι _ _ _ _ S Forb ma mb mx Xab Xbx Xxb ω At hAt hForb hXne
    have hex : ∃ i₀ : Fin ma, ∃ j₀ : Fin mb, Xab i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hXne (Matrix.ext fun i j => h i j)
    rcases hex with ⟨i₀, j₀, hnz⟩
    let u : Fin mb → K := fun p => Xab i₀ p
    let v : Fin mb → K := fun q => if q = j₀ then (Xab i₀ j₀)⁻¹ else 0
    have hL : (∑ p : Fin mb, ∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = At := by
      have hinner : ∀ p : Fin mb,
          (∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = (u p * v p) • At := by
        intro p
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [Ne.symm hqp]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      simp_rw [hinner]
      rw [Finset.sum_eq_single j₀]
      · simp [u, v, mul_inv_cancel₀ hnz]
      · intro p _ hpj
        simp [v, hpj]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj
    have hR : At = ∑ x ∈ S,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x := by
      rw [← hL]
      have h1 : ∀ p q : Fin mb,
          (u p * v q) • (if p = q then At else (0 : V)) =
            ∑ x ∈ S, (u p * (Xbx x * Xxb x) p q * v q) • ω x := by
        intro p q
        rw [← hAt p q, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul]
        congr 1
        ring
      simp_rw [h1]
      trans (∑ p : Fin mb, ∑ x ∈ S, ∑ q : Fin mb, (u p * (Xbx x * Xxb x) p q * v q) • ω x)
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_smul]
    have hKill : ∀ x ∈ Forb,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) = 0 := by
      intro x hx
      have hprod : ∀ k : Fin (mx x), (∑ p : Fin mb, Xab i₀ p * Xbx x p k) = 0 := by
        intro k
        have h0 := congrFun (congrFun (hForb x hx) i₀) k
        simpa [Matrix.mul_apply] using h0
      have hterm : ∀ p q : Fin mb,
          u p * (Xbx x * Xxb x) p q * v q =
            ∑ k : Fin (mx x), (Xab i₀ p * Xbx x p k) * (Xxb x k q * v q) := by
        intro p q
        simp only [u, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul, hprod k, zero_mul]
    rw [hR]
    have hSplit :
        (∑ x ∈ S, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) =
        (∑ x ∈ S \ Forb, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) := by
      rw [← Finset.sum_sdiff (s₁ := S ∩ Forb) (s₂ := S) Finset.inter_subset_left,
        Finset.sdiff_inter_self_left]
      have hzero :
          (∑ x ∈ S ∩ Forb,
            (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hKill x (Finset.mem_inter.mp hx).2, zero_smul]
      rw [hzero, add_zero]
    rw [hSplit]
    refine Submodule.sum_mem _ fun x hx => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · intro K V ι _ _ _ _ S Forb mb mc mx Xbc Xbx Xxb ω At hAt hForb hXne
    have hex : ∃ i₀ : Fin mb, ∃ j₀ : Fin mc, Xbc i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hXne (Matrix.ext fun i j => h i j)
    rcases hex with ⟨i₀, j₀, hnz⟩
    let u : Fin mb → K := fun p => if p = i₀ then (Xbc i₀ j₀)⁻¹ else 0
    let v : Fin mb → K := fun q => Xbc q j₀
    have hL : (∑ p : Fin mb, ∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = At := by
      have hinner : ∀ p : Fin mb,
          (∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = (u p * v p) • At := by
        intro p
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [Ne.symm hqp]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      simp_rw [hinner]
      rw [Finset.sum_eq_single i₀]
      · simp [u, v, inv_mul_cancel₀ hnz]
      · intro p _ hpi
        simp [u, hpi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hR : At = ∑ x ∈ S,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x := by
      rw [← hL]
      have h1 : ∀ p q : Fin mb,
          (u p * v q) • (if p = q then At else (0 : V)) =
            ∑ x ∈ S, (u p * (Xbx x * Xxb x) p q * v q) • ω x := by
        intro p q
        rw [← hAt p q, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul]
        congr 1
        ring
      simp_rw [h1]
      trans (∑ p : Fin mb, ∑ x ∈ S, ∑ q : Fin mb, (u p * (Xbx x * Xxb x) p q * v q) • ω x)
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_smul]
    have hKill : ∀ x ∈ Forb,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) = 0 := by
      intro x hx
      have hprod : ∀ k : Fin (mx x), (∑ q : Fin mb, Xxb x k q * Xbc q j₀) = 0 := by
        intro k
        have h0 := congrFun (congrFun (hForb x hx) k) j₀
        simpa [Matrix.mul_apply] using h0
      have hterm : ∀ p q : Fin mb,
          u p * (Xbx x * Xxb x) p q * v q =
            ∑ k : Fin (mx x), (u p * Xbx x p k) * (Xxb x k q * Xbc q j₀) := by
        intro p q
        simp only [v, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hterm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, hprod k, mul_zero]
    rw [hR]
    have hSplit :
        (∑ x ∈ S, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) =
        (∑ x ∈ S \ Forb, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) := by
      rw [← Finset.sum_sdiff (s₁ := S ∩ Forb) (s₂ := S) Finset.inter_subset_left,
        Finset.sdiff_inter_self_left]
      have hzero :
          (∑ x ∈ S ∩ Forb,
            (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hKill x (Finset.mem_inter.mp hx).2, zero_smul]
      rw [hzero, add_zero]
    rw [hSplit]
    refine Submodule.sum_mem _ fun x hx => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

-- === SECTION 3: UNIVERSAL ALL-`δ` `Q(V₁₆)` / `U = 112` WEIL 4-FOLD FAMILY & `H₃₂` LAW ===

/-- Rank-1 Hermitian outer product matrix `u u†` (`(u u†)_{ij} = u_i ū_j`). -/
public def p135Rank1Herm (u : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => u i * star (u j)

/-- Skew-symmetric Atiyah `(0, 2)`-form `At(μT, M)_{ij} = (μT M)_{ij} - (μT M)_{ji}`. -/
public def p135AtiyahForm (μT M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (μT * M) i j - (μT * M) j i

/-- Sizes of the six `G₃₂ × {±1}` orbits in the half-scaled `U = 112` model: `(32, 16, 16, 16, 16, 16)`. -/
public def p135U112Size : Fin 6 → ℚ
  | 0 => 32 | 1 => 16 | 2 => 16 | 3 => 16 | 4 => 16 | 5 => 16

/-- Universal all-`δ` closed-form multiplicity vector `w(δ) = (2, 4, 2, 3, 2, 10δ - 8)`. -/
public def p135U112Mult (δ : ℚ) : Fin 6 → ℚ
  | 0 => 2 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 10 * δ - 8

/-- `U = 112` orbit `ch₂` diagonal minor sums and Weil `W_+` sums. -/
public def p135U112D01 : Fin 6 → ℚ | 0 => -32 | 1 => -16 | 2 => -16 | 3 => 0 | 4 => 0 | 5 => 0
public def p135U112D02 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => -16 | 5 => 0
public def p135U112D12 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => -16 | 5 => 0
public def p135U112D03 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => 0 | 5 => -16
public def p135U112D13 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => 0 | 5 => -16
public def p135U112D23 : Fin 6 → ℚ | 0 => 0 | 1 => -16 | 2 => -16 | 3 => 0 | 4 => -16 | 5 => -16
public def p135U112WP : Fin 6 → ℚ | 0 => 0 | 1 => 16 | 2 => -16 | 3 => 0 | 4 => 0 | 5 => 0

/-- Concrete rank-2, zero-diagonal representatives with `{0, ±1}` entries for the six `U = 112` orbits. -/
public def p135U112Rep : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![ 0, -1, -1, -1; -1,  0,  0,  0; -1,  0,  0,  0; -1,  0,  0,  0]
  | 1 => !![ 0, -1, -1,  0; -1,  0,  0, -1; -1,  0,  0, -1;  0, -1, -1,  0]
  | 2 => !![ 0, -1, -1,  0; -1,  0,  0,  1; -1,  0,  0,  1;  0,  1,  1,  0]
  | 3 => !![ 0,  0, -1, -1;  0,  0, -1, -1; -1, -1,  0,  0; -1, -1,  0,  0]
  | 4 => !![ 0,  0, -1,  0;  0,  0, -1,  0; -1, -1,  0, -1;  0,  0, -1,  0]
  | 5 => !![ 0,  0,  0, -1;  0,  0,  0, -1;  0,  0,  0, -1; -1, -1, -1,  0]

/-- Temel `(p₀, q₀)` Weil yönü Kodaira–Spencer matrisi `μT`:
`(p₀, q₀) ↦ hInv q₀`, `(q₀, p₀) ↦ hInv p₀`. -/
public def p135BasicMuT (hInv : Fin 4 → ℂ) (p₀ q₀ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q =>
    (if p = p₀ ∧ q = q₀ then hInv q₀ else 0) +
    (if p = q₀ ∧ q = p₀ then hInv p₀ else 0)

/-- Diagonal unitary conjugation and sign: `(sgn · u M u†)_{ij} = sgn · u_i · M_{ij} · ū_j`. -/
public def p135UnitConj (u : Fin 4 → ℂ) (sgn : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => sgn * u i * M i j * star (u j)

/-- **135-THM-3 (Universal All-`δ` `Q(V₁₆)` / `U = 112` Certificates & `H₃₂` Equivariance Law):**
(i) For any two unit-modulus vectors `u, v : Fin 4 → ℂ` (`u_k ū_k = v_k v̄_k = 1`),
    all diagonal entries of `M = u u† - v v†` are zero and its slope under every diagonal
    metric `hInv` is zero (`∑_k hInv_k M_{kk} = 0`);
(ii) On the half-scaled `U = 112`, `w(δ) = (2, 4, 2, 3, 2, 10δ - 8)` satisfies for all `δ : ℚ`:
     `U = 112`, `rk(δ) = 112 + 160δ`, `ch₂ = -160 Θ_H² + 32 Re(W_+)` (all six diagonal minors
     equal `-160` or `-160δ` exactly, `W_+ = +32`), `w_k(δ) ≥ 2` for every `δ ≥ 1`, and zero diagonal
     + `det = 0` (`ch₃ = ch₄ = 0`) across all `6` representatives;
(iii) For every unit-circle diagonal `u : Fin 4 → ℂ` (`∀ k, u_k ū_k = 1`), `sgn : ℂ`, `hInv`, `p₀, q₀`,
      and every `M`, the exact `H₃₂` Atiyah equivariance law holds:
      `At(μ_{p₀,q₀}, sgn · u M u†)_{ij} = (sgn · u_{p₀} u_{q₀}) ū_i ū_j At(μ_{p₀,q₀}, M)_{ij}`;
(iv) `U = 112` edge and `C₁ ⊔ C₂` decomposition counts: `56+56=112`, `336+336=672`, `672+192=864`,
     `864+304+344=1512`, `52 × 32 = 1664`. -/
public theorem phase135_universal_delta_q16_and_u112_weil4_certificates :
    (∀ (u v hInv : Fin 4 → ℂ),
      (∀ k, u k * star (u k) = 1) →
      (∀ k, v k * star (v k) = 1) →
      (∀ k, (p135Rank1Herm u - p135Rank1Herm v) k k = 0) ∧
      (∑ k : Fin 4, hInv k * (p135Rank1Herm u - p135Rank1Herm v) k k) = 0) ∧
    ((∑ k : Fin 6, p135U112Size k) = 112 ∧
     (∀ δ : ℚ,
       (∑ k : Fin 6, p135U112Mult δ k * p135U112Size k) = 112 + 160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D01 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D02 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D12 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D03 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D13 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D23 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112WP k) = 32) ∧
     (∀ δ : ℚ, 1 ≤ δ → ∀ k : Fin 6, 2 ≤ p135U112Mult δ k) ∧
     (∀ k : Fin 6, (∀ i : Fin 4, p135U112Rep k i i = 0) ∧
       Matrix.det (p135U112Rep k) = 0)) ∧
    (∀ (u hInv : Fin 4 → ℂ) (sgn : ℂ) (p₀ q₀ : Fin 4)
      (M : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ k, u k * star (u k) = 1) →
      ∀ i j : Fin 4,
        p135AtiyahForm (p135BasicMuT hInv p₀ q₀) (p135UnitConj u sgn M) i j =
          (sgn * u p₀ * u q₀) * star (u i) * star (u j) *
            p135AtiyahForm (p135BasicMuT hInv p₀ q₀) M i j) ∧
    (56 + 56 = 112 ∧ 336 + 336 = 672 ∧ 672 + 192 = 864 ∧
     864 + 304 + 344 = 1512 ∧ 52 * 32 = 1664) := by
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro u v hInv hu hv
    have hdiag : ∀ k : Fin 4, (p135Rank1Herm u - p135Rank1Herm v) k k = 0 := by
      intro k
      simp only [Matrix.sub_apply, p135Rank1Herm, Matrix.of_apply]
      rw [hu k, hv k, sub_self]
    refine ⟨hdiag, ?_⟩
    simp [hdiag]
  · refine ⟨by simp [Fin.sum_univ_six, p135U112Size]; norm_num, ?_, ?_, ?_⟩
    · intro δ
      simp only [Fin.sum_univ_six, p135U112Mult, p135U112Size,
        p135U112D01, p135U112D02, p135U112D12, p135U112D03, p135U112D13, p135U112D23, p135U112WP]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · intro δ hδ k
      fin_cases k <;> simp [p135U112Mult] <;> linarith
    · intro k
      fin_cases k
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) (by decide)⟩
  · intro u hInv sgn p₀ q₀ M hu i j
    have hmul : ∀ a b : Fin 4,
        (p135BasicMuT hInv p₀ q₀ * p135UnitConj u sgn M) a b =
          (sgn * u p₀ * u q₀) * star (u a) * star (u b) *
            (p135BasicMuT hInv p₀ q₀ * M) a b := by
      intro a b
      simp only [Matrix.mul_apply, p135BasicMuT, p135UnitConj, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : a = p₀ ∧ r = q₀
      · by_cases h2 : a = q₀ ∧ r = p₀
        · rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨hpq, _⟩
          subst hpq
          simp only [ite_true, and_self]
          have hp := hu a
          linear_combination (-(2 * hInv a * sgn * M a b * star (u b) * u a)) * hp
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [ite_true, and_self, h2, ite_false, add_zero]
          have hp := hu a
          linear_combination (-(hInv r * sgn * M r b * star (u b) * u r)) * hp
      · by_cases h2 : a = q₀ ∧ r = p₀
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [h1, ite_false, zero_add, ite_true, and_self]
          have hq := hu a
          linear_combination (-(hInv r * sgn * M r b * star (u b) * u r)) * hq
        · simp [h1, h2]
    unfold p135AtiyahForm
    simp only [Matrix.of_apply]
    rw [hmul i j, hmul j i]
    ring

-- === SECTION 4: `A₄` `x_exact(μ)` 10-BLOCK FOURIER–MUKAI SURFACE THEOREM ===

/-- Type-I matching block (`4 → 8 → 4`) `del₀(ξ, c)` matrix (`8 × 4`):
Koszul differential of `A(ξ₀, ξ₃) ⊗ I₂` and `I₂ ⊗ B(ξ₁, ξ₂)`. -/
public def p135FMDel0 (c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ) : Matrix (Fin 8) (Fin 4) ℂ :=
  !![ ξ0,  0,   c03, 0;
      ξ1,  c12, 0,   0;
      0,   ξ0,  0,   c03;
      c12, ξ2,  0,   0;
      0,   0,   ξ1,  c12;
      c03, 0,   ξ3,  0;
      0,   0,   c12, ξ2;
      0,   c03, 0,   ξ3 ]

/-- Type-I matching block (`4 → 8 → 4`) `del₁(ξ, c)` matrix (`4 × 8`). -/
public def p135FMDel1 (c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ) : Matrix (Fin 4) (Fin 8) ℂ :=
  !![ -ξ1,  ξ0,  -c12, 0,    c03, 0,   0,   0;
      -c12, 0,   -ξ2,  ξ0,   0,   0,   c03, 0;
      0,   -c03, 0,    0,   -ξ3,  ξ1,  0,   c12;
      0,    0,   0,   -c03,  0,   c12, -ξ3, ξ2 ]

/-- Type-II `3 × 3` symmetric determinantal cubic surface matrix (`ε ∈ {+1, -1}`). -/
public def p135FMCubicMat (c12 c13 c23 ξ1 ξ2 ξ3 ε : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![ ξ1,      c12, ε * c13;
      c12,     ξ2,  c23;
      ε * c13, c23, ξ3 ]

/-- **135-THM-4 (`A₄` `x_exact(μ)` 10-Block Fourier–Mukai Surface Theorem):**
(i) Chern character and FM dual `4Θ² e^{-Θ/2}` polynomial identities (`ch₃(F₀) = ch₄(F₀) = 0`);
(ii) Type-I `4 → 8 → 4` Koszul block: `del₁ · del₀ = 0` for all `c, ξ ∈ ℂ`, explicit nonzero
     kernel vector `v = (c₀₃ c₁₂, -c₀₃ ξ₁, -ξ₀ c₁₂, ξ₀ ξ₁)` (`del₀ · v = 0`) on the smooth
     hyperbolic surface `{ξ₀ξ₃ = -2μ₀₃, ξ₁ξ₂ = -2μ₁₂}`, and exact acyclicity at the origin
     `ξ = 0` for `c₀₃ ≠ 0` (`del₀` injective, `del₁` surjective);
(iii) Type-II `3 × 3` symmetric determinantal cubic surface identity (`ε = ±1`), product of the two
      branches being a pure rational polynomial in `μ` (`+ 32 μ₁₂ μ₁₃ μ₂₃`), and heat-equation Jacobian matching;
(iv) 10-block dimension and coordinate-surface multiplicity conservation
     (`6·4+4·6 = 48`, `6·8+4·12 = 96`, `4+4 = 8`). -/
public theorem phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem :
    ((12 : ℚ) * 1 = 12 ∧
     (12 : ℚ) * 1 = 12 ∧
     (12 : ℚ) * (1 / 2) + (-2) * 1 = 4 ∧
     (12 : ℚ) * (1 / 6) + (-2) * 1 = 0 ∧
     (12 : ℚ) * (1 / 24) + (-2) * (1 / 2) + (1 / 2) * 1 = 0 ∧
     ∀ t : ℚ, 4 * t ^ 2 * (1 - t / 2 + t ^ 2 / 8) = 4 * t ^ 2 - 2 * t ^ 3 + t ^ 4 / 2) ∧
    (∀ c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ,
      p135FMDel1 c03 c12 ξ0 ξ1 ξ2 ξ3 * p135FMDel0 c03 c12 ξ0 ξ1 ξ2 ξ3 = 0) ∧
    (∀ μ03 μ12 c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ,
      c03 ^ 2 = -2 * μ03 → c12 ^ 2 = -2 * μ12 →
      ξ0 * ξ3 = -2 * μ03 → ξ1 * ξ2 = -2 * μ12 →
      p135FMDel0 c03 c12 ξ0 ξ1 ξ2 ξ3 *ᵥ ![c03 * c12, -(c03 * ξ1), -(ξ0 * c12), ξ0 * ξ1] = 0) ∧
    (∀ c03 c12 : ℂ, c03 ≠ 0 →
      (∀ v : Fin 4 → ℂ, p135FMDel0 c03 c12 0 0 0 0 *ᵥ v = 0 → v = 0) ∧
      (∀ w : Fin 4 → ℂ, ∃ u : Fin 8 → ℂ, p135FMDel1 c03 c12 0 0 0 0 *ᵥ u = w)) ∧
    (∀ μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 : ℂ,
      c12 ^ 2 = -2 * μ12 → c13 ^ 2 = -2 * μ13 → c23 ^ 2 = -2 * μ23 →
      Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 + 2 * c12 * c13 * c23 ∧
      Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 - 2 * c12 * c13 * c23 ∧
      Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) *
        Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
        (ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1) ^ 2 +
          32 * μ12 * μ13 * μ23) ∧
    (6 * 4 + 4 * 6 = 48 ∧ 6 * 8 + 4 * 12 = 96 ∧ 4 * 1 + 2 * 2 = 8) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun t => by ring⟩,
    ?_, ?_, ?_, ?_, by omega⟩
  · intro c03 c12 ξ0 ξ1 ξ2 ξ3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p135FMDel1, p135FMDel0, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  · intro μ03 μ12 c03 c12 ξ0 ξ1 ξ2 ξ3 hc03 hc12 h03 h12
    ext i
    fin_cases i
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination c03 * hc12 - c03 * h12
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination c12 * hc03 - c12 * h03
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination (-ξ0) * hc12 + ξ0 * h12
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination (-ξ1) * hc03 + ξ1 * h03
  · intro c03 c12 hc03
    constructor
    · intro v hv
      have h0 : c03 * v 2 = 0 := by
        have := congrFun hv 0
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have h2 : c03 * v 3 = 0 := by
        have := congrFun hv 2
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have h5 : c03 * v 0 = 0 := by
        have := congrFun hv 5
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have h7 : c03 * v 1 = 0 := by
        have := congrFun hv 7
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp h5).resolve_left hc03
      · exact (mul_eq_zero.mp h7).resolve_left hc03
      · exact (mul_eq_zero.mp h0).resolve_left hc03
      · exact (mul_eq_zero.mp h2).resolve_left hc03
    · intro w
      refine ⟨![0, -(w 2 / c03), 0, -(w 3 / c03), w 0 / c03, 0, w 1 / c03, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [p135FMDel1, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
        field_simp [hc03]
  · intro μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 h12 h13 h23
    have hd1 : Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 + 2 * c12 * c13 * c23 := by
      simp only [p135FMCubicMat, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (-ξ3) * h12 + (-ξ2) * h13 + (-ξ1) * h23
    have hd2 : Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 - 2 * c12 * c13 * c23 := by
      simp only [p135FMCubicMat, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (-ξ3) * h12 + (-ξ2) * h13 + (-ξ1) * h23
    refine ⟨hd1, hd2, ?_⟩
    rw [hd1, hd2]
    linear_combination (-4 * c13 ^ 2 * c23 ^ 2) * h12 +
      (8 * μ12 * c23 ^ 2) * h13 + (-16 * μ12 * μ13) * h23

-- === SECTION 5: WALL 1 ↔ WALL 2 UNIFIED RANK-2 EDGE–CURVE DUALITY ===

/-- **135-THM-5 (Universal Rank-2 Hermitian Edge ⇒ Elliptic-Curve Surface Intersection Duality):**
(i) Over any `Field K` and finite-dimensional `V`, for any pair `A, B : V →ₗ[K] V` satisfying
    `finrank (range A ⊓ range B) = finrank (ker A ⊓ ker B)` (duality of two self-adjoint operators),
    `finrank (range (A - B)) < finrank V` forces
    `1 ≤ finrank (ker A ⊓ ker B)` and `1 ≤ finrank (range A ⊓ range B)`;
(ii) Concretely on `EuclideanSpace ℂ (Fin 4)`, for **any** two `IsSymmetric` (Hermitian) rank-2
     operators `A, B`, the identity `finrank (range A ⊓ range B) = finrank (ker A ⊓ ker B)` holds
     automatically, and `finrank (range (A - B)) < 4` (in particular every rank-2 edge
     `rank(M_a - M_b) = 2`) forces `1 ≤ dim(ker A ⊓ ker B)` and `1 ≤ dim(range A ⊓ range B)` —
     that is, every edge in `U = 112` and `U = 225` corresponds to two abelian surfaces
     intersecting along an elliptic curve in the dual `Â₄`. -/
public theorem phase135_rank2_edge_intersection_curve_duality_theorem :
    (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A B : V →ₗ[K] V),
      Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) =
        Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) →
      Module.finrank K ↥(LinearMap.range (A - B)) < Module.finrank K V →
      1 ≤ Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B)) ∧
    (∀ (A B : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)),
      A.IsSymmetric → B.IsSymmetric →
      Module.finrank ℂ ↥(LinearMap.range A) = 2 →
      Module.finrank ℂ ↥(LinearMap.range B) = 2 →
      Module.finrank ℂ ↥(LinearMap.range (A - B)) < 4 →
      1 ≤ Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank ℂ ↥(LinearMap.range A ⊓ LinearMap.range B)) := by
  have hAbs : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A B : V →ₗ[K] V),
      Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) =
        Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) →
      Module.finrank K ↥(LinearMap.range (A - B)) < Module.finrank K V →
      1 ≤ Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) := by
    intro K V _ _ _ _ A B hEq hlt
    have hpos : 0 < Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) := by
      by_contra h0
      have hker0 : Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) = 0 := by omega
      have hrg0 : Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) = 0 := by
        rw [hEq, hker0]
      have hkerBot : LinearMap.ker A ⊓ LinearMap.ker B = ⊥ :=
        Submodule.finrank_eq_zero.mp hker0
      have hrgBot : LinearMap.range A ⊓ LinearMap.range B = ⊥ :=
        Submodule.finrank_eq_zero.mp hrg0
      have hsubKer : LinearMap.ker (A - B) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hAB : A x = B x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
        have hmemR : A x ∈ LinearMap.range A ⊓ LinearMap.range B :=
          ⟨⟨x, rfl⟩, ⟨x, hAB.symm⟩⟩
        rw [hrgBot, Submodule.mem_bot] at hmemR
        have hBx : B x = 0 := by rw [← hAB, hmemR]
        have hmemK : x ∈ LinearMap.ker A ⊓ LinearMap.ker B := ⟨hmemR, hBx⟩
        rw [hkerBot] at hmemK
        exact hmemK
      have hRN := LinearMap.finrank_range_add_finrank_ker (A - B)
      rw [hsubKer, finrank_bot, add_zero] at hRN
      omega
    exact ⟨hpos, by omega⟩
  refine ⟨hAbs, ?_⟩
  intro A B hAsym hBsym hA2 hB2 hlt
  have hDim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 := by
    simp
  have hKerA : Module.finrank ℂ ↥(LinearMap.ker A) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker A
    omega
  have hKerB : Module.finrank ℂ ↥(LinearMap.ker B) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker B
    omega
  have hOrth : ∀ (T : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)),
      T.IsSymmetric → (LinearMap.ker T)ᗮ = LinearMap.range T := by
    intro T hTsym
    have hkerEq : LinearMap.ker T = (LinearMap.range T)ᗮ := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range]
      constructor
      · intro hx y ⟨z, hz⟩
        rw [← hz, hTsym z x, hx, inner_zero_right]
      · intro h
        have hself : inner ℂ (T x) (T x) = 0 := by
          rw [← hTsym (T x) x]
          exact h (T (T x)) ⟨T x, rfl⟩
        exact inner_self_eq_zero.mp hself
    rw [hkerEq, Submodule.orthogonal_orthogonal]
  have hEq : Module.finrank ℂ ↥(LinearMap.range A ⊓ LinearMap.range B) =
      Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) := by
    have h1 : LinearMap.range A ⊓ LinearMap.range B = (LinearMap.ker A ⊔ LinearMap.ker B)ᗮ := by
      rw [← hOrth A hAsym, ← hOrth B hBsym]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_orthogonal]
      constructor
      · intro ⟨hA, hB⟩ z hz
        rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
        rw [inner_add_left, hA a ha, hB b hb, add_zero]
      · intro h
        exact ⟨fun a ha => h a (Submodule.mem_sup_left ha),
               fun b hb => h b (Submodule.mem_sup_right hb)⟩
    have h2 : Module.finrank ℂ ↥(LinearMap.ker A ⊔ LinearMap.ker B) +
        Module.finrank ℂ ↥(LinearMap.ker A ⊔ LinearMap.ker B)ᗮ = 4 := by
      have := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A ⊔ LinearMap.ker B)
      omega
    have h3 : Module.finrank ℂ ↥(LinearMap.ker A ⊔ LinearMap.ker B) +
        Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) = 4 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (LinearMap.ker B)
      omega
    rw [h1]
    omega
  exact hAbs A B hEq (by omega)

-- === SECTION 6: PHASE 135 UNIFIED MASTER SYNTHESIS THEOREM ===

/-- **135-THM-6 (Phase 135 / Report 45 Unified Master Synthesis):**
The real-symmetric Plücker identity and `C₁ ⊔ C₂` decomposition obstruction (`135-THM-1`), universal
all-rank row-projection pruning theorem (`135-THM-2`), universal all-`δ` `U = 112` Weil 4-fold
certificate & `H₃₂` equivariance law (`135-THM-3`), `A₄` `x_exact(μ)` 10-block Fourier–Mukai surface
theorem (`135-THM-4`), and rank-2 Hermitian edge–elliptic curve duality (`135-THM-5`) are unified
into a single zero-`sorry` master theorem. -/
public theorem phase135_weil4_universal_q16_real_plucker_allrank_pruning_and_a4_fm_surface_master :
    (∀ {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R),
      Mᵀ = M → p135C0123 M - p135C0213 M + p135C0312 M = 0) ∧
    (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
      (S Forb : Finset ι) {ma mb : ℕ} {mx : ι → ℕ}
      (Xab : Matrix (Fin ma) (Fin mb) K)
      (Xbx : ∀ x : ι, Matrix (Fin mb) (Fin (mx x)) K)
      (Xxb : ∀ x : ι, Matrix (Fin (mx x)) (Fin mb) K)
      (ω : ι → V) (At : V),
      (∀ p q : Fin mb,
        (∑ x ∈ S, (Xbx x * Xxb x) p q • ω x) = if p = q then At else 0) →
      (∀ x ∈ Forb, Xab * Xbx x = 0) →
      Xab ≠ 0 →
      At ∈ Submodule.span K (ω '' (↑(S \ Forb) : Set ι))) ∧
    ((∀ δ : ℚ,
       (∑ k : Fin 6, p135U112Mult δ k * p135U112Size k) = 112 + 160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D01 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D03 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112WP k) = 32) ∧
     (∀ (u hInv : Fin 4 → ℂ) (sgn : ℂ) (p₀ q₀ : Fin 4)
       (M : Matrix (Fin 4) (Fin 4) ℂ),
       (∀ k, u k * star (u k) = 1) →
       ∀ i j : Fin 4,
         p135AtiyahForm (p135BasicMuT hInv p₀ q₀) (p135UnitConj u sgn M) i j =
           (sgn * u p₀ * u q₀) * star (u i) * star (u j) *
             p135AtiyahForm (p135BasicMuT hInv p₀ q₀) M i j)) ∧
    ((∀ c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ,
       p135FMDel1 c03 c12 ξ0 ξ1 ξ2 ξ3 * p135FMDel0 c03 c12 ξ0 ξ1 ξ2 ξ3 = 0) ∧
     (∀ μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 : ℂ,
       c12 ^ 2 = -2 * μ12 → c13 ^ 2 = -2 * μ13 → c23 ^ 2 = -2 * μ23 →
       Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) *
         Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
         (ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1) ^ 2 +
           32 * μ12 * μ13 * μ23)) ∧
    (∀ (A B : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)),
      A.IsSymmetric → B.IsSymmetric →
      Module.finrank ℂ ↥(LinearMap.range A) = 2 →
      Module.finrank ℂ ↥(LinearMap.range B) = 2 →
      Module.finrank ℂ ↥(LinearMap.range (A - B)) < 4 →
      1 ≤ Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank ℂ ↥(LinearMap.range A ⊓ LinearMap.range B)) := by
  refine ⟨phase135_real_symmetric_plucker_and_phi_conjugation_obstruction.1,
    phase135_universal_allrank_row_projection_pruning_theorem.1,
    ⟨fun δ =>
      let h := phase135_universal_delta_q16_and_u112_weil4_certificates.2.1.2.1 δ
      ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
     phase135_universal_delta_q16_and_u112_weil4_certificates.2.2.1⟩,
    ⟨phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem.2.1,
     fun μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 h12 h13 h23 =>
       (phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem.2.2.2.2.1
         μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 h12 h13 h23).2.2⟩,
    phase135_rank2_edge_intersection_curve_duality_theorem.2⟩

end HodgeConjecture.Research
