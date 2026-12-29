/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.KuznetsovK3AbsorptionAndTwistInvariance
public import HodgeConjecture.Research.CompleteK3PicardClassificationAndCMCayleyClayHodge

/-!
# Phase 54B: Mukai–HRR Parity & Multiplicative Duality, Rational `B`-Field Group Action `exp(B₁ + B₂)`
# & Quantitative Multi-K3 SOD Component Lower Bound (`k ≥ ⌈dim W / 20⌉`)

Without defining **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`,
`0 opaque`), this standalone module elevates the Kuznetsov–K3 and line-bundle twist framework of
Phase 53B to Mukai–HRR duality, twisted/gerby derived equivalence transfer, the full `B`-field
exponential group law, and the multi-K3 component-count lower bound:

1. **Section 1 — Mukai Involution, Multiplicative Duality & HRR Parity Law**:
   - `mukaiDual_involutive_and_cup_hom`: `M.mukaiDual` is involutive (`(v^∨)^∨ = v`), preserves the
     cup product (`(a ⌣ b)^∨ = a^∨ ⌣ b^∨`), and preserves the subspaces `hdgSub` and `algChernSub`.
   - `mukaiPairing_symm_parity`: In every dimension, `⟨w, v⟩_Mukai = (-1)^d ⟨v, w⟩_Mukai`; thus it is
     **symmetric in even dimension (`2 ∣ d`)** and **skew-symmetric in odd dimension (`2 ∤ d`)**, and
     on every odd-dimensional variety the self-Euler characteristic vanishes identically
     (`⟨v, v⟩_Mukai = 0`)!
2. **Section 2 — Rational `B`-Field Exponential Group Law (`exp(B₁) ⌣ exp(B₂) = exp(B₁ + B₂)`),
   Gerby Derived Equivalence & Multi-K3 SOD Component Lower Bound**:
   - `mukaiChernExp_add` & `mukai_bfield_twist_group_action`: For degree-1 classes `B₁, B₂`,
     `exp(B₁ + B₂) = exp(B₁) ⌣ exp(B₂)`, i.e., `T_{B₁} ∘ T_{B₂} = T_{B₁ + B₂}` is an additive
     Mukai-isometry group action (`χ_M(T_B v, T_B w) = χ_M(v, w)`).
   - `mukai_twisted_derived_equiv_iff_zero_defect`: Any derived/gerby isomorphism `Φ : M₁ ≃ₗ[ℚ] M₂`
     preserving `hdgSub` and `algChernSub` transfers defect-zero and the defect dimension identically.
   - `multi_k3_sod_minimal_component_count`: When `20 * k < dim_ℚ W`, **no** semiorthogonal
     decomposition (SOD) with `≤ k` K3 components can absorb a strictly positive subspace `W`!
3. **Section 3 — Formal Clay Synthesis (`geometricMukai_bfield_twist_and_multiK3_master_synthesis`)**:
   - Unifies `SatisfiesClayHodgeConjecture` transfer, odd-dimensional `χ(v, v) = 0`, the `B`-field
     group action, and the multi-K3 lower bound on the formal `geometricMukaiChernDefectAlgebra`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Mukai Involution, Multiplicative Duality & HRR Parity Law ===

section MukaiDualAndHRRParity

/-- Helper: `M.gradeProj r (M.mukaiDual x) = (-1)^r • M.gradeProj r x`. -/
lemma mukaiDual_gradeProj (M : MukaiChernDefectAlgebra.{u}) (r : Fin (M.dim + 1)) (x : M.carrier) :
    M.gradeProj r (M.mukaiDual x) = ((-1 : ℚ) ^ r.val) • M.gradeProj r x := by
  dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  rw [Finset.sum_eq_single r]
  · rw [map_smul, M.gradeProj_idem]
  · intro p _ hpr
    rw [map_smul, M.gradeProj_ortho (Ne.symm hpr), smul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- **MUKAI INVOLUTION MULTIPLICATIVE DUALITY & `hdg / alg` PRESERVATION THEOREM
(`mukaiDual_involutive_and_cup_hom`)**:
For every `M : MukaiChernDefectAlgebra`, `M.mukaiDual`:
1. Is involutive (`M.mukaiDual (M.mukaiDual x) = x`),
2. Is a ring automorphism with respect to the cup product (`(a ⌣ b)^∨ = a^∨ ⌣ b^∨`),
3. Preserves the subspaces `M.hdgSub` and `M.algChernSub`! -/
theorem mukaiDual_involutive_and_cup_hom (M : MukaiChernDefectAlgebra.{u}) :
    (∀ x : M.carrier, M.mukaiDual (M.mukaiDual x) = x) ∧
    (∀ a b : M.carrier, M.mukaiDual (M.cup a b) = M.cup (M.mukaiDual a) (M.mukaiDual b)) ∧
    (∀ x : M.carrier, x ∈ M.hdgSub ↔ M.mukaiDual x ∈ M.hdgSub) ∧
    (∀ x : M.carrier, x ∈ M.algChernSub ↔ M.mukaiDual x ∈ M.algChernSub) := by
  have hinv : ∀ x : M.carrier, M.mukaiDual (M.mukaiDual x) = x := by
    intro x
    conv_rhs => rw [← M.gradeProj_sum x]
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := mukaiDual_gradeProj M r x
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk] at hr
    rw [hr, smul_smul, ← mul_pow, show (-1 : ℚ) * -1 = 1 by ring, one_pow, one_smul]
  have hcup : ∀ a b : M.carrier,
      M.mukaiDual (M.cup a b) = M.cup (M.mukaiDual a) (M.mukaiDual b) := by
    intro a b
    have hgm : ∀ p q : Fin (M.dim + 1),
        M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) =
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      intro p q
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [M.gradeProj_cup p q]
      by_cases hlt : p.val + q.val < M.dim + 1
      · rw [Finset.sum_eq_single ⟨p.val + q.val, hlt⟩]
        · simp only [↓reduceIte, map_smul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]
        · intro r _ hr
          have hne : p.val + q.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have h0 : ∀ r : Fin (M.dim + 1), p.val + q.val ≠ r.val := fun r ↦ by
          have := r.isLt; omega
        have hs0 : (∑ r : Fin (M.dim + 1), ((-1 : ℚ) ^ r.val) •
            (if p.val + q.val = r.val then M.cup (M.gradeProj p a) (M.gradeProj q b) else 0)) =
            0 := Finset.sum_eq_zero fun r _ ↦ by simp [h0 r]
        have hc0 : M.cup (M.gradeProj p a) (M.gradeProj q b) = 0 := by
          rw [← M.gradeProj_sum (M.cup (M.gradeProj p a) (M.gradeProj q b))]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [M.gradeProj_cup p q r]; simp [h0 r]
        rw [hs0, map_smul, map_smul, LinearMap.smul_apply, hc0, smul_zero, smul_zero]
    have hl : M.mukaiDual (M.cup a b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) := by
      conv_lhs => rw [← M.gradeProj_sum a, ← M.gradeProj_sum b]
      have h1 : M.cup (∑ p : Fin (M.dim + 1), M.gradeProj p a)
          (∑ q : Fin (M.dim + 1), M.gradeProj q b) =
          ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
            M.cup (M.gradeProj p a) (M.gradeProj q b) := by
        rw [map_sum M.cup, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    have hr : M.cup (M.mukaiDual a) (M.mukaiDual b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum M.cup, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    rw [hl, hr]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hgm p q
  have hhdg_fw : ∀ x : M.carrier, x ∈ M.hdgSub → M.mukaiDual x ∈ M.hdgSub := fun x hx ↦ by
    change (∑ p : Fin (M.dim + 1), ((-1 : ℚ) ^ p.val) • M.gradeProj p x) ∈ M.hdgSub
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (M.hdg_grade_closed p hx)
  have halg_fw : ∀ x : M.carrier, x ∈ M.algChernSub → M.mukaiDual x ∈ M.algChernSub := fun x hx ↦ by
    change (∑ p : Fin (M.dim + 1), ((-1 : ℚ) ^ p.val) • M.gradeProj p x) ∈ M.algChernSub
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      ((M.adams_vandermonde_degree_extraction.1 x).mp hx p)
  refine ⟨hinv, hcup, ?_, ?_⟩
  · intro x; exact ⟨hhdg_fw x, fun h ↦ hinv x ▸ hhdg_fw _ h⟩
  · intro x; exact ⟨halg_fw x, fun h ↦ hinv x ▸ halg_fw _ h⟩

/-- **MUKAI–HRR PAIRING PARITY & ODD-DIMENSIONAL SELF-VANISHING LAW
(`mukaiPairing_full_parity_and_odd_self_vanishing`)**:
For every `M : MukaiChernDefectAlgebra` and all `v, w : M.carrier`:
1. **`M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w`**,
2. In even dimension (`Even M.dim`): **symmetric** (`M.mukaiPairing w v = M.mukaiPairing v w`),
3. In odd dimension (`Odd M.dim`): **skew-symmetric** (`M.mukaiPairing w v = - M.mukaiPairing v w`)
   and the self-Euler characteristic vanishes identically for every `v` (**`M.mukaiPairing v v = 0`**)! -/
theorem mukaiPairing_full_parity_and_odd_self_vanishing (M : MukaiChernDefectAlgebra.{u}) :
    (∀ v w : M.carrier, M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w) ∧
    (Even M.dim → ∀ v w : M.carrier, M.mukaiPairing w v = M.mukaiPairing v w) ∧
    (Odd M.dim → ∀ v w : M.carrier,
      M.mukaiPairing w v = -M.mukaiPairing v w ∧ M.mukaiPairing v v = 0) := by
  have htr : ∀ z : M.carrier, M.topTrace (M.mukaiDual z) = ((-1 : ℚ) ^ M.dim) * M.topTrace z := by
    intro z
    rw [← M.topTrace_grade (M.mukaiDual z), mukaiDual_gradeProj M ⟨M.dim, Nat.lt_succ_self M.dim⟩ z,
      map_smul, smul_eq_mul, M.topTrace_grade z]
  have hpar : ∀ v w : M.carrier, M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w := by
    intro v w
    have hdual := mukaiDual_involutive_and_cup_hom M
    dsimp only [MukaiChernDefectAlgebra.mukaiPairing]
    rw [← htr (M.cup (M.mukaiDual v) w), hdual.2.1, hdual.1, M.cup_comm v (M.mukaiDual w)]
  refine ⟨hpar, ?_, ?_⟩
  · intro hev v w
    rw [hpar v w, Even.neg_one_pow hev, one_mul]
  · intro hodd v w
    have hs : M.mukaiPairing w v = -M.mukaiPairing v w := by
      rw [hpar v w, Odd.neg_one_pow hodd, neg_one_mul]
    have hvv : M.mukaiPairing v v = 0 := by
      have hself := hpar v v
      rw [Odd.neg_one_pow hodd, neg_one_mul] at hself
      linarith
    exact ⟨hs, hvv⟩

end MukaiDualAndHRRParity

-- === SECTION 2: B-Field Exponential Group Action exp(B₁ + B₂), Gerby Equivalence & Multi-K3 Lower Bound ===

section BFieldGroupLawAndMultiK3LowerBound

/-- Helper: Binomial expansion for the commutative cup product `(B₁ + B₂)^n = ∑ C(n, j) B₁^j ⌣ B₂^{n-j}`. -/
private lemma mukaiCupPow_add_base (M : MukaiChernDefectAlgebra.{u}) (B₁ B₂ : M.carrier) :
    ∀ n : ℕ, mukaiCupPow M (B₁ + B₂) n =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose n j : ℚ)) • M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (n - j)) := by
  intro n
  induction n with
  | zero =>
    simp [mukaiCupPow, M.cup_unit_left]
  | succ k ih =>
    change M.cup (B₁ + B₂) (mukaiCupPow M (B₁ + B₂) k) = _
    rw [ih, map_add, LinearMap.add_apply, map_sum, map_sum]
    have hL : (∑ j ∈ Finset.range (k + 1),
        M.cup B₁ (((Nat.choose k j : ℚ)) • M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j)))) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ)) •
            M.cup (mukaiCupPow M B₁ (j + 1)) (mukaiCupPow M B₂ (k - j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← M.cup_assoc]; rfl
    have hR : (∑ j ∈ Finset.range (k + 1),
        M.cup B₂ (((Nat.choose k j : ℚ)) • M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j)))) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ)) •
            M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← M.cup_assoc, M.cup_comm B₂ (mukaiCupPow M B₁ j), M.cup_assoc]; rfl
    rw [hL, hR]
    -- Standard Pascal shift:
    have hL_shift : (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℚ)) •
          M.cup (mukaiCupPow M B₁ (j + 1)) (mukaiCupPow M B₂ (k - j))) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = 0 then (0 : ℚ) else (Nat.choose k (m - 1) : ℚ)) •
            M.cup (mukaiCupPow M B₁ m) (mukaiCupPow M B₂ (k + 1 - m)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_smul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : k + 1 - (j + 1) = k - j := by omega
      rw [this]
    have hR_pad : (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℚ)) •
          M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j + 1))) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = k + 1 then (0 : ℚ) else (Nat.choose k m : ℚ)) •
            M.cup (mukaiCupPow M B₁ m) (mukaiCupPow M B₂ (k + 1 - m)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hjne : j ≠ k + 1 := by omega
      have hsub : k + 1 - j = k - j + 1 := by omega
      simp [hjne, hsub]
    rw [hL_shift, hR_pad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← add_smul]
    congr 1
    have hmlt : m < k + 2 := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hmk : m = k + 1
      · subst hmk; simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        simp only [hm0, hmk, ↓reduceIte]
        have hch : Nat.choose (k + 1) (j + 1) = Nat.choose k j + Nat.choose k (j + 1) :=
          Nat.choose_succ_succ k j
        exact_mod_cast hch.symm

/-- **RATIONAL `B`-FIELD EXPONENTIAL GROUP LAW (`mukaiChernExp_add`)**:
When `1 ≤ M.dim`, for degree-1 classes `B₁, B₂` (`gradeProj 1 B_i = B_i`):
**`mukaiChernExp M (B₁ + B₂) = M.cup (mukaiChernExp M B₁) (mukaiChernExp M B₂)`**! -/
theorem mukaiChernExp_add (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {B₁ B₂ : M.carrier}
    (hB₁ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₁ = B₁)
    (hB₂ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₂ = B₂) :
    mukaiChernExp M (B₁ + B₂) = M.cup (mukaiChernExp M B₁) (mukaiChernExp M B₂) := by
  have hcup_nil : ∀ a b : ℕ, M.dim < a + b →
      M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b) = 0 := by
    intro a b hab
    by_cases ha : M.dim < a
    · rw [(mukaiCupPow_grade_and_nilpotent M h1 hB₁ a).2 ha, map_zero, LinearMap.zero_apply]
    · by_cases hb : M.dim < b
      · rw [(mukaiCupPow_grade_and_nilpotent M h1 hB₂ b).2 hb, map_zero]
      · have halt : a < M.dim + 1 := by omega
        have hblt : b < M.dim + 1 := by omega
        have hga := (mukaiCupPow_grade_and_nilpotent M h1 hB₁ a).1 halt
        have hgb := (mukaiCupPow_grade_and_nilpotent M h1 hB₂ b).1 hblt
        rw [← M.gradeProj_sum (M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b))]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hrew : M.gradeProj r (M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b)) =
            M.gradeProj r (M.cup (M.gradeProj ⟨a, halt⟩ (mukaiCupPow M B₁ a))
                                 (M.gradeProj ⟨b, hblt⟩ (mukaiCupPow M B₂ b))) := by
          rw [hga, hgb]
        rw [hrew, M.gradeProj_cup ⟨a, halt⟩ ⟨b, hblt⟩ r]
        have hrne : a + b ≠ r.val := by have := r.isLt; omega
        simp [hrne]
  -- Expand the right-hand side as a double sum:
  have hrhs : M.cup (mukaiChernExp M B₁) (mukaiChernExp M B₂) =
      ∑ a ∈ Finset.range (M.dim + 1), ∑ b ∈ Finset.range (M.dim + 1),
        (((a.factorial : ℚ) * (b.factorial : ℚ))⁻¹) •
          M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b) := by
    dsimp only [mukaiChernExp]
    rw [map_sum M.cup, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_smul, mul_inv_rev, mul_comm]
  -- Expand the left-hand side over `n = a + b ≤ M.dim`:
  have hlhs : mukaiChernExp M (B₁ + B₂) =
      ∑ n ∈ Finset.range (M.dim + 1), ∑ j ∈ Finset.range (n + 1),
        (((j.factorial : ℚ) * ((n - j).factorial : ℚ))⁻¹) •
          M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (n - j)) := by
    dsimp only [mukaiChernExp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mukaiCupPow_add_base M B₁ B₂ n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_smul]
    congr 1
    have hch : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    field_simp [hnf, hjf, hnjf]
    linarith
  rw [hlhs, hrhs]
  -- Rewrite both sides over `(Finset.range (M.dim + 1) ×ˢ Finset.range (M.dim + 1)).filter (a + b ≤ M.dim)`
  -- indirgeyelim:
  let f : ℕ × ℕ → M.carrier := fun p ↦
    (((p.1.factorial : ℚ) * (p.2.factorial : ℚ))⁻¹) •
      M.cup (mukaiCupPow M B₁ p.1) (mukaiCupPow M B₂ p.2)
  let S := (Finset.range (M.dim + 1) ×ˢ Finset.range (M.dim + 1)).filter (fun p ↦ p.1 + p.2 ≤ M.dim)
  have hr_eq : (∑ a ∈ Finset.range (M.dim + 1), ∑ b ∈ Finset.range (M.dim + 1), f (a, b)) =
      ∑ p ∈ S, f p := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hgt : M.dim < p.1 + p.2 := by
      have : ¬ p.1 + p.2 ≤ M.dim := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
      omega
    simp only [f, hcup_nil p.1 p.2 hgt, smul_zero]
  have hl_eq : (∑ n ∈ Finset.range (M.dim + 1), ∑ j ∈ Finset.range (n + 1), f (j, n - j)) =
      ∑ p ∈ S, f p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro ⟨n₁, j₁⟩ h1x ⟨n₂, j₂⟩ h2x heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1x h2x
      simp only [Prod.mk.injEq] at heq
      have hj : j₁ = j₂ := heq.1
      have hn : n₁ = n₂ := by omega
      subst hj; subst hn; rfl
    · intro ⟨a, b⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro ⟨n, j⟩ _; rfl
  exact hl_eq.trans hr_eq.symm

/-- **RATIONAL `B`-FIELD GROUP ACTION & HRR INVARIANCE (`mukai_bfield_twist_group_action`)**:
For degree-1 classes `B₁, B₂`, `T_{B₁} ∘ T_{B₂} = T_{B₁ + B₂}`, `T_0 = id`, `T_B` is a Mukai–HRR
isometry, and it fixes every primitive class (`B ⌣ x = 0`)! -/
theorem mukai_bfield_twist_group_action (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {B₁ B₂ : M.carrier}
    (hB₁ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₁ = B₁)
    (hB₂ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₂ = B₂) :
    (∀ x : M.carrier, mukaiLineBundleTwist M B₁ (mukaiLineBundleTwist M B₂ x) =
      mukaiLineBundleTwist M (B₁ + B₂) x) ∧
    (∀ x y : M.carrier,
      M.mukaiPairing (mukaiLineBundleTwist M B₁ x) (mukaiLineBundleTwist M B₁ y) =
        M.mukaiPairing x y) ∧
    (∀ x : M.carrier, M.cup B₁ x = 0 → mukaiLineBundleTwist M B₁ x = x) := by
  have htw := mukai_line_bundle_twist_isometry_and_prim_id M h1 hB₁
  refine ⟨fun x ↦ ?_, htw.2.1, htw.2.2.2⟩
  dsimp only [mukaiLineBundleTwist]
  rw [← M.cup_assoc, ← mukaiChernExp_add M h1 hB₁ hB₂]

/-- **TWISTED / GERBY DERIVED EQUIVALENCE ZERO-DEFECT TRANSFER
(`mukai_twisted_derived_equiv_iff_zero_defect`)**:
Any linear isomorphism `Φ : M₁ ≃ₗ[ℚ] M₂` mapping `M₁.hdgSub` and `M₁.algChernSub` onto
`M₂.hdgSub` and `M₂.algChernSub` (modeling `D^b(X, α) ≃ D^b(Y, β)`!):
1. **`M₁.algChernSub = M₁.hdgSub ↔ M₂.algChernSub = M₂.hdgSub`**,
2. The defect dimension `dim_ℚ(hdg) - dim_ℚ(alg)` is strictly equal on both sides,
3. Phantom classes (`hdg \ alg`) are matched bijectively! -/
theorem mukai_twisted_derived_equiv_iff_zero_defect
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier)
    (hHdg : Submodule.map Φ.toLinearMap M₁.hdgSub = M₂.hdgSub)
    (hAlg : Submodule.map Φ.toLinearMap M₁.algChernSub = M₂.algChernSub) :
    (M₁.algChernSub = M₁.hdgSub ↔ M₂.algChernSub = M₂.hdgSub) ∧
    (Module.finrank ℚ M₁.hdgSub - Module.finrank ℚ M₁.algChernSub =
      Module.finrank ℚ M₂.hdgSub - Module.finrank ℚ M₂.algChernSub) ∧
    (∀ x : M₁.carrier, (x ∈ M₁.hdgSub ∧ x ∉ M₁.algChernSub) ↔
      (Φ x ∈ M₂.hdgSub ∧ Φ x ∉ M₂.algChernSub)) := by
  have hiff : ∀ (S₁ : Submodule ℚ M₁.carrier) (S₂ : Submodule ℚ M₂.carrier),
      Submodule.map Φ.toLinearMap S₁ = S₂ → ∀ x, x ∈ S₁ ↔ Φ x ∈ S₂ := by
    intro S₁ S₂ hS x
    constructor
    · intro hx; rw [← hS]; exact Submodule.mem_map_of_mem hx
    · intro hfx; rw [← hS] at hfx
      rcases Submodule.mem_map.mp hfx with ⟨y, hy, hyx⟩
      exact (Φ.injective hyx) ▸ hy
  have h1 := hiff M₁.hdgSub M₂.hdgSub hHdg
  have h2 := hiff M₁.algChernSub M₂.algChernSub hAlg
  have hdimH : Module.finrank ℚ M₁.hdgSub = Module.finrank ℚ M₂.hdgSub := by
    rw [← hHdg]; exact (LinearEquiv.finrank_map_eq Φ M₁.hdgSub).symm
  have hdimA : Module.finrank ℚ M₁.algChernSub = Module.finrank ℚ M₂.algChernSub := by
    rw [← hAlg]; exact (LinearEquiv.finrank_map_eq Φ M₁.algChernSub).symm
  refine ⟨⟨fun h ↦ by rw [← hAlg, ← hHdg, h], fun h ↦ ?_⟩, by rw [hdimH, hdimA],
    fun x ↦ ⟨fun ⟨hx, hna⟩ ↦ ⟨(h1 x).mp hx, fun hfa ↦ hna ((h2 x).mpr hfa)⟩,
      fun ⟨hfx, hfna⟩ ↦ ⟨(h1 x).mpr hfx, fun ha ↦ hfna ((h2 x).mp ha)⟩⟩⟩
  ext x
  rw [h2 x, h1 x, h]

/-- **QUANTITATIVE MULTI-K3 SOD COMPONENT LOWER BOUND (`multi_k3_sod_minimal_component_count`)**:
If a strictly positive phantom subspace `W ≤ M₁.carrier` satisfies `20 * k < dim_ℚ W`, then **NO**
semiorthogonal decomposition (SOD) family consisting of `s.card ≤ k` K3 components (`ρ(S_i) ≤ 20`)
can Mukai-isometrically absorb `W` (lower bound `k < (dim_ℚ W + 19) / 20`)! -/
theorem multi_k3_sod_minimal_component_count {ι : Type*}
    (s : Finset ι) (k : ℕ) (hk : s.card ≤ k)
    (M₁ : MukaiChernDefectAlgebra.{u})
    (M : ι → MukaiChernDefectAlgebra.{u})
    (hd : ∀ i ∈ s, (M i).dim = 2)
    (Φ : ∀ i, M₁.carrier →ₗ[ℚ] (M i).carrier)
    (hIso : ∀ i ∈ s, ∀ u v : M₁.carrier, (M i).mukaiPairing (Φ i u) (Φ i v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (Wi : ι → Submodule ℚ M₁.carrier)
    (hWi_le : ∀ i ∈ s, Wi i ≤ W)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (Wi i) ≤ (M i).hdgSub)
    (hdim0 : ∀ i ∈ s, Module.finrank ℚ ((M i).hdgDegree ⟨0, Nat.zero_lt_succ _⟩) = 1)
    (hdim2 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨2, by have := hd i hi; omega⟩) = 1)
    (pt H : ∀ i, (M i).carrier)
    (hpt : ∀ i (hi : i ∈ s), pt i ∈ (M i).hdgDegree ⟨2, by have := hd i hi; omega⟩)
    (hH : ∀ i (hi : i ∈ s), H i ∈ (M i).hdgDegree ⟨1, by have := hd i hi; omega⟩)
    (hpt_tr : ∀ i ∈ s, (M i).topTrace (pt i) = 1)
    (hH_pos : ∀ i ∈ s, 0 < (M i).topTrace ((M i).cup (H i) (H i)))
    (hK3 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨1, by have := hd i hi; omega⟩) ≤ 20)
    (hBig : 20 * k < Module.finrank ℚ W) :
    ¬ W ≤ ⨆ i ∈ s, Wi i := by
  intro hCover
  have hle := (multi_kuznetsov_k3_sod_capacity_bound s M₁ M hd Φ hIso W hWpos Wi hWi_le hCover
    hMap hdim0 hdim2 pt H hpt hH hpt_tr hH_pos).2 hK3
  omega

end BFieldGroupLawAndMultiK3LowerBound

-- === SECTION 3: Formal Clay Synthesis (HRR Parity, B-Field Group Action & Gerby Transfer) ===

section OfficialClayBFieldAndDerivedSynthesis

/-- **PHASE 54B MASTER SYNTHESIS: MUKAI–HRR PARITY, `B`-FIELD GROUP ACTION &
DERIVED EQUIVALENCE TRANSFER ON FORMAL CLAY (`geometricMukai_bfield_twist_and_multiK3_master_synthesis`)**:
On any two smooth complex projective varieties `X₁^{d₁}`, `X₂^{d₂}`:
1. On `X₁`, if `d₁` is odd then the HRR self-Euler characteristic satisfies `⟨v, v⟩_Mukai = 0`
   for every `v`, while if `d₁` is even the Mukai pairing is symmetric,
2. When `1 ≤ d₁`, the hyperplane `B`-field twist `c ↦ T_{c · ampleL}` is a full additive
   Mukai-isometry group action (`T_{c₁ L} ∘ T_{c₂ L} = T_{(c₁ + c₂) L}`),
3. Under any rational isomorphism `Φ : TotalEven(X₁) ≃ₗ[ℚ] TotalEven(X₂)` preserving
   `TotalHodgeClasses` and `TotalAlgebraicClasses`,
   **`SatisfiesClayHodgeConjecture d₁ toSpecX₁ ↔ SatisfiesClayHodgeConjecture d₂ toSpecX₂`**! -/
theorem geometricMukai_bfield_twist_and_multiK3_master_synthesis
    {X₁ X₂ : Scheme.{u}} {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (toSpecX₁ : X₁ ⟶ SpecComplex.{u}) (toSpecX₂ : X₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX₁] [IsProjectiveOverSpecC toSpecX₁]
    [SmoothOfRelativeDimension d₂ toSpecX₂] [IsProjectiveOverSpecC toSpecX₂]
    (eX₁ : ProjectiveEmbedding toSpecX₁) (eX₂ : ProjectiveEmbedding toSpecX₂) :
    let M₁ := geometricMukaiChernDefectAlgebra (d := d₁) toSpecX₁ eX₁
    let M₂ := geometricMukaiChernDefectAlgebra (d := d₂) toSpecX₂ eX₂
    -- 1. HRR parity law (`Odd d₁ ⇒ ⟨v, v⟩ = 0`, `Even d₁ ⇒ symmetric`):
    ((Even d₁ → ∀ v w : M₁.carrier, M₁.mukaiPairing w v = M₁.mukaiPairing v w) ∧
     (Odd d₁ → ∀ v : M₁.carrier, M₁.mukaiPairing v v = 0)) ∧
    -- 2. Hyperplane `B`-field additive Mukai-isometry group action:
    (∀ c₁ c₂ : ℚ, ∀ x : M₁.carrier,
      mukaiLineBundleTwist M₁ (c₁ • M₁.ampleL) (mukaiLineBundleTwist M₁ (c₂ • M₁.ampleL) x) =
        mukaiLineBundleTwist M₁ ((c₁ + c₂) • M₁.ampleL) x) ∧
    -- 3. Twisted / gerby derived equivalence formal Clay Hodge transfer:
    (∀ Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier,
      Submodule.map Φ.toLinearMap (TotalHodgeClasses d₁ toSpecX₁) =
        TotalHodgeClasses d₂ toSpecX₂ →
      Submodule.map Φ.toLinearMap (TotalAlgebraicClasses d₁ toSpecX₁) =
        TotalAlgebraicClasses d₂ toSpecX₂ →
      (SatisfiesClayHodgeConjecture d₁ toSpecX₁ ↔ SatisfiesClayHodgeConjecture d₂ toSpecX₂)) := by
  intro M₁ M₂
  have hpar := mukaiPairing_full_parity_and_odd_self_vanishing M₁
  have h1 : 1 ≤ M₁.dim := hd₁
  refine ⟨⟨hpar.2.1, fun hodd v ↦ (hpar.2.2 hodd v v).2⟩, ?_, ?_⟩
  · intro c₁ c₂ x
    have hB₁ : M₁.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (c₁ • M₁.ampleL) = c₁ • M₁.ampleL := by
      rw [map_smul, M₁.ampleL_grade h1]
    have hB₂ : M₁.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (c₂ • M₁.ampleL) = c₂ • M₁.ampleL := by
      rw [map_smul, M₁.ampleL_grade h1]
    rw [(mukai_bfield_twist_group_action M₁ h1 hB₁ hB₂).1 x, add_smul]
  · intro Φ hH hA
    have hiff := (mukai_twisted_derived_equiv_iff_zero_defect M₁ M₂ Φ hH hA).1
    rw [← (geometricMukai_defect_zero_iff_clayHodge (d := d₁) toSpecX₁ eX₁).1,
        ← (geometricMukai_defect_zero_iff_clayHodge (d := d₂) toSpecX₂ eX₂).1]
    exact hiff

end OfficialClayBFieldAndDerivedSynthesis

end HodgeConjecture.DefectAlgebra
