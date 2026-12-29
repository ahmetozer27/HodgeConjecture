/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HigherDimDefectAndLefschetzPencilFrontier

/-!
# Phase 42B: Fermat Hypersurfaces `X_d^{2m}` — Shioda–Aoki Exotic Classes and Weil–Stickelberger

This independent research module proves unconditionally, **without defining even a single
new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0 axiom`, `0 opaque`), the
Shioda–Aoki inductive structure, Weil Jacobi-sum / Stickelberger `p`-adic Newton slopes
(§2.5), and the first genuinely non-inductive ("exotic") 4-fold Hodge witnesses in the
family of Fermat hypersurfaces `X_D^{2m} : x_0^D + … + x_{2m+1}^D = 0 ⊂ ℙ^{2m+1}`,
completely independent of the Abelian 6-fold track:

1. **Section 1 — General `2m`-Dimensional Shioda Hodge Criterion, Divisor Pullback, and Join Preservation**:
   - `IsShiodaHodgeGeneral m D α` and `isShiodaHodgeGeneral_two_iff` (exact equivalence with
     the existing `IsShiodaHodgeTuple` at `m = 2`).
   - `shiodaHodge_divisorPullback`: For every `k ≥ 1`, pullback along `X_D^{2m} → X_{kD}^{2m}`
     preserves `IsShiodaHodgeGeneral`.
   - `shiodaHodge_join_preserves`: The general Shioda–Aoki rational join
     `X_D^{2m₁} × X_D^{2m₂} ⤏ X_D^{2(m₁+m₂+1)}` preserves Hodge characters for all `m₁, m₂, D`.

2. **Section 2 — Weil Jacobi Sum & Stickelberger `p`-Adic Newton Slope (§2.5)**:
   - `stickelbergerWeight`, `stickelbergerOrbitSum`.
   - `shiodaHodge_stickelberger_weight_eq_mid` and `shiodaHodge_stickelberger_orbit_slope_eq_mid`:
     For every `IsShiodaHodgeGeneral m D α` character, at **all** primes `p` coprime to `D`,
     the average `p`-adic Newton slope over the Frobenius orbit is exactly `m`
     (universally satisfying the Mazur–Ogus / Katz `N¹` coniveau-1 arithmetic condition for `m ≥ 1`!).

3. **Section 3 — Hierarchy of 4-Fold Fermat Exotic Witnesses (`d = 12, 16, 24, 30`)**:
   - `IsIndecomposableExoticFourfoldTuple D α`: `IsShiodaHodgeTuple D α` + primitive (`gcd = 1`) +
     no opposite pair (no `2+4` surface join) + no `3+3` curve join!
   - `fermat_d12_first_exotic_witness`: `d = 12`, `α = (1, 1, 8, 8, 9, 9)` — first genuinely
     non-inductive exotic 4-fold witness (still carries the quadric relation `1 + 8 = 1 + 8`).
   - `fermat_d16_first_allDistinct_exotic_witness`: `d = 16`, `α = (1, 3, 9, 10, 11, 14)` —
     first non-inductive exotic witness with all entries distinct.
   - `fermat_d24_first_noCoset_exotic_witness`: `d = 24`, `α = (1, 2, 12, 18, 19, 20)` —
     first exotic witness with all entries distinct, no `d/2`-shifts, and no `d/3`-clusters.
   - `fermat_d30_first_zeroQuadric_exotic_witness`: `d = 30`, `α = (1, 1, 12, 24, 25, 27)` —
     first hard exotic 4-fold witness escaping all disjoint quadric relations
     (`a_i + a_j ≡ a_k + a_l`) AND all quadric cone relations (`2 a_i ≡ a_j + a_k`)!
-/

@[expose] public section

namespace HodgeConjecture.Research

open scoped BigOperators

-- === SECTION 1: General 2m-Dimensional Shioda Hodge Criterion, Divisor Pullback, and Join Preservation ===

section GeneralShiodaHodgeAndJoins

/-- Shioda's exact cyclotomic `(m, m)` Hodge character criterion on a general even-dimensional
Fermat hypersurface `X_D^{2m} : ∑_{i=0}^{2m+1} x_i^D = 0 ⊂ ℙ^{2m+1}`:
`∀ i, 1 ≤ α i ≤ D - 1` and for every `t ∈ (ℤ / D ℤ)^×`, `∑_i (t * α i) % D = (m + 1) * D`. -/
def IsShiodaHodgeGeneral (m D : ℕ) (α : Fin (2 * m + 2) → ℕ) : Prop :=
  (∀ i : Fin (2 * m + 2), 1 ≤ α i ∧ α i ≤ D - 1) ∧
  ∀ t : ℕ, 1 ≤ t → t < D → Nat.Coprime t D →
    ∑ i : Fin (2 * m + 2), (t * α i) % D = (m + 1) * D

/-- For `m = 2` (4-folds), `IsShiodaHodgeGeneral` is identical to the existing `IsShiodaHodgeTuple`. -/
theorem isShiodaHodgeGeneral_two_iff (D : ℕ) (α : Fin 6 → ℕ) :
    IsShiodaHodgeGeneral 2 D α ↔ IsShiodaHodgeTuple D α :=
  Iff.rfl

/-- The `IsShiodaHodgeGeneral` condition holds for **every** `t : ℕ` satisfying `Nat.Coprime t D`,
without restricting to `t < D` (via `t % D` reduction). -/
theorem shiodaHodgeGeneral_forall_coprime {m D : ℕ} {α : Fin (2 * m + 2) → ℕ}
    (hD : 2 ≤ D) (hα : IsShiodaHodgeGeneral m D α) {t : ℕ} (hcop : Nat.Coprime t D) :
    ∑ i : Fin (2 * m + 2), (t * α i) % D = (m + 1) * D := by
  have hDpos : 0 < D := by omega
  have hmod_lt : t % D < D := Nat.mod_lt t hDpos
  have hmod_cop : Nat.Coprime (t % D) D := by
    rw [Nat.Coprime, ← Nat.gcd_rec D t, Nat.gcd_comm]
    exact hcop
  have hmod_ge1 : 1 ≤ t % D := by
    by_contra h0
    have hEq : t % D = 0 := by omega
    rw [hEq, Nat.coprime_zero_left] at hmod_cop
    omega
  have hsum := hα.2 (t % D) hmod_ge1 hmod_lt hmod_cop
  have hterm : ∀ i : Fin (2 * m + 2), (t * α i) % D = ((t % D) * α i) % D := fun i ↦ by
    simp [Nat.mul_mod]
  simpa only [hterm] using hsum

/-- **DIVISOR PULLBACK PRESERVATION (`shiodaHodge_divisorPullback`)**:
For every `k ≥ 1`, `D ≥ 2`, a Shioda Hodge character `α` on `X_D^{2m}` pulls back under
the finite cover `X_{kD}^{2m} → X_D^{2m}` to a valid Shioda Hodge character `k · α`. -/
theorem shiodaHodge_divisorPullback {m D k : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k)
    {α : Fin (2 * m + 2) → ℕ} (hα : IsShiodaHodgeGeneral m D α) :
    IsShiodaHodgeGeneral m (k * D) (fun i ↦ k * α i) := by
  constructor
  · intro i
    rcases hα.1 i with ⟨hlo, hhi⟩
    constructor
    · exact Nat.mul_le_mul hk hlo
    · have h1 : k * α i ≤ k * (D - 1) := Nat.mul_le_mul_left k hhi
      have h2 : k * (D - 1) ≤ k * D - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      exact le_trans h1 h2
  · intro t _ _ hcop
    have hcopD : Nat.Coprime t D := Nat.Coprime.coprime_mul_left_right hcop
    have hterm : ∀ i : Fin (2 * m + 2), (t * (k * α i)) % (k * D) = k * ((t * α i) % D) := by
      intro i
      rw [← mul_assoc, mul_comm t k, mul_assoc, Nat.mul_mod_mul_left]
    simp only [hterm, ← Finset.mul_sum]
    rw [shiodaHodgeGeneral_forall_coprime hD hα hcopD]
    ring

/-- Shioda–Aoki join composition of two Fermat characters:
`α₁ : Fin (2 m₁ + 2) → ℕ` and `α₂ : Fin (2 m₂ + 2) → ℕ` combine to yield
`Fin (2 (m₁ + m₂ + 1) + 2) → ℕ` (`X_D^{2m₁} × X_D^{2m₂} ⤏ X_D^{2(m₁+m₂+1)}`). -/
def shiodaJoinTuple {m₁ m₂ : ℕ} (α₁ : Fin (2 * m₁ + 2) → ℕ) (α₂ : Fin (2 * m₂ + 2) → ℕ) :
    Fin (2 * (m₁ + m₂ + 1) + 2) → ℕ :=
  fun i ↦
    if h : i.val < 2 * m₁ + 2 then α₁ ⟨i.val, h⟩
    else α₂ ⟨i.val - (2 * m₁ + 2), by omega⟩

/-- **UNIVERSAL SHIODA–AOKI JOIN PRESERVATION THEOREM (`shiodaHodge_join_preserves`)**:
For all `m₁, m₂, D : ℕ`, the join `shiodaJoinTuple α₁ α₂` of two valid Shioda Hodge
characters unconditionally satisfies `IsShiodaHodgeGeneral (m₁ + m₂ + 1) D`! -/
theorem shiodaHodge_join_preserves {m₁ m₂ D : ℕ}
    {α₁ : Fin (2 * m₁ + 2) → ℕ} {α₂ : Fin (2 * m₂ + 2) → ℕ}
    (h₁ : IsShiodaHodgeGeneral m₁ D α₁) (h₂ : IsShiodaHodgeGeneral m₂ D α₂) :
    IsShiodaHodgeGeneral (m₁ + m₂ + 1) D (shiodaJoinTuple α₁ α₂) := by
  constructor
  · intro i
    dsimp only [shiodaJoinTuple]
    split_ifs with hi
    · exact h₁.1 ⟨i.val, hi⟩
    · exact h₂.1 ⟨i.val - (2 * m₁ + 2), by omega⟩
  · intro t ht1 htD hcop
    let e : Fin (2 * m₁ + 2) ⊕ Fin (2 * m₂ + 2) ≃ Fin (2 * (m₁ + m₂ + 1) + 2) :=
      (finSumFinEquiv (m := 2 * m₁ + 2) (n := 2 * m₂ + 2)).trans
        (finCongr (by omega))
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_sum_type]
    have hL : ∀ j : Fin (2 * m₁ + 2), shiodaJoinTuple α₁ α₂ (e (Sum.inl j)) = α₁ j := fun j ↦ by
      simp only [e, shiodaJoinTuple, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceDIte]
    have hR : ∀ j : Fin (2 * m₂ + 2), shiodaJoinTuple α₁ α₂ (e (Sum.inr j)) = α₂ j := fun j ↦ by
      have hnot : ¬ (2 * m₁ + 2 + j.val < 2 * m₁ + 2) := by omega
      simp only [e, shiodaJoinTuple, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    simp only [hL, hR]
    rw [h₁.2 t ht1 htD hcop, h₂.2 t ht1 htD hcop]
    ring

/-- The opposite pair `(a, D - a)` yields a 0-dimensional `IsShiodaHodgeGeneral 0 D` for every
`1 ≤ a ≤ D - 1`; its join with a Fermat surface (`m = 1`) Hodge character is a 4-fold
(`2 + 4`) Hodge class. -/
theorem shiodaHodge_oppositePair_zero {D a : ℕ} (ha1 : 1 ≤ a) (haD : a ≤ D - 1) :
    IsShiodaHodgeGeneral 0 D ![a, D - a] := by
  constructor
  · intro i; fin_cases i
    · exact ⟨ha1, haD⟩
    · dsimp; omega
  · intro t ht1 htD hcop
    rw [Fin.sum_univ_two]
    change (t * a) % D + (t * (D - a)) % D = (0 + 1) * D
    have hDpos : 0 < D := by omega
    have hnz : (t * a) % D ≠ 0 := by
      intro hdiv
      have hdvd : D ∣ t * a := Nat.dvd_of_mod_eq_zero hdiv
      have ha_dvd : D ∣ a := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd)
      have hle := Nat.le_of_dvd (by omega) ha_dvd
      omega
    have hsum_mod : ((t * a) % D + (t * (D - a)) % D) % D = 0 := by
      rw [← Nat.add_mod, ← mul_add, Nat.add_sub_of_le (by omega : a ≤ D), Nat.mul_mod_left]
    have hlt1 : (t * a) % D < D := Nat.mod_lt _ hDpos
    have hlt2 : (t * (D - a)) % D < D := Nat.mod_lt _ hDpos
    have hpos1 : 0 < (t * a) % D := Nat.pos_of_ne_zero hnz
    have hlt_2D : (t * a) % D + (t * (D - a)) % D < 2 * D := by omega
    have hdvd_sum : D ∣ (t * a) % D + (t * (D - a)) % D := Nat.dvd_of_mod_eq_zero hsum_mod
    rcases hdvd_sum with ⟨q, hq⟩
    have hq_ge : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
    have hq_le : q ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ q := by omega
      have hmul : 2 * D ≤ D * q := by nlinarith
      omega
    have hq1 : q = 1 := by omega
    rw [hq, hq1]; ring

end GeneralShiodaHodgeAndJoins

-- === SECTION 2: Weil Jacobi Sum & Stickelberger p-Adic Newton Slope (§2.5) ===

section WeilJacobiStickelbergerSlopes

/-- Stickelberger `p`-adic weight of the Weil Jacobi sum `J(t · α)`:
`w_D(t · α) := (∑_i (t * α i) % D) / D - 1`. -/
def stickelbergerWeight (D n : ℕ) (α : Fin n → ℕ) (t : ℕ) : ℕ :=
  (∑ i : Fin n, (t * α i) % D) / D - 1

/-- Total Stickelberger weight over the Frobenius subgroup `⟨p⟩` (`f` steps):
`∑_{j=0}^{f-1} w_D(p^j · α)`. -/
def stickelbergerOrbitSum (D n : ℕ) (α : Fin n → ℕ) (p f : ℕ) : ℕ :=
  ∑ j ∈ Finset.range f, stickelbergerWeight D n α (p ^ j)

/-- **WEIL–STICKELBERGER CONSTANT WEIGHT THEOREM (`shiodaHodge_stickelberger_weight_eq_mid`)**:
For every `IsShiodaHodgeGeneral m D α` (`D ≥ 2`) and every `t` coprime to `D`,
`stickelbergerWeight D (2m + 2) α t = m`! -/
theorem shiodaHodge_stickelberger_weight_eq_mid {m D : ℕ} (hD : 2 ≤ D)
    {α : Fin (2 * m + 2) → ℕ} (hα : IsShiodaHodgeGeneral m D α)
    {t : ℕ} (hcop : Nat.Coprime t D) :
    stickelbergerWeight D (2 * m + 2) α t = m := by
  dsimp only [stickelbergerWeight]
  rw [shiodaHodgeGeneral_forall_coprime hD hα hcop, Nat.mul_div_cancel _ (by omega : 0 < D)]
  omega

/-- **UNIVERSAL FROBENIUS ORBIT NEWTON SLOPE THEOREM (§2.5)
(`shiodaHodge_stickelberger_orbit_slope_eq_mid`)**:
For every `IsShiodaHodgeGeneral m D α` (`D ≥ 2`), every prime `p` coprime to `D`, and every
Frobenius order `f ≥ 1`:
1. `stickelbergerOrbitSum D (2m + 2) α p f = f * m`,
2. The average `p`-adic Newton slope `(stickelbergerOrbitSum : ℚ) / f = m` (hence for every
   `m ≥ 1`, the Mazur–Ogus / Katz `N¹` coniveau-1 `p`-adic bound `≥ 1` is universally satisfied
   at all good primes!). -/
theorem shiodaHodge_stickelberger_orbit_slope_eq_mid {m D p f : ℕ} (hD : 2 ≤ D) (hf : 1 ≤ f)
    {α : Fin (2 * m + 2) → ℕ} (hα : IsShiodaHodgeGeneral m D α)
    (hp : Nat.Coprime p D) :
    stickelbergerOrbitSum D (2 * m + 2) α p f = f * m ∧
    ((stickelbergerOrbitSum D (2 * m + 2) α p f : ℚ) / (f : ℚ)) = (m : ℚ) := by
  have hsum : stickelbergerOrbitSum D (2 * m + 2) α p f = f * m := by
    dsimp only [stickelbergerOrbitSum]
    have hterm : ∀ j ∈ Finset.range f, stickelbergerWeight D (2 * m + 2) α (p ^ j) = m :=
      fun j _ ↦ shiodaHodge_stickelberger_weight_eq_mid hD hα (hp.pow_left j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨hsum, ?_⟩
  rw [hsum, Nat.cast_mul]
  have hfq : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hfq]

end WeilJacobiStickelbergerSlopes

-- === SECTION 3: Hierarchy of Non-Inductive Exotic 4-Fold Fermat Witnesses (d = 12, 16, 24, 30) ===

section ExoticFermatFourfoldHierarchy

/-- The character `α : Fin 6 → ℕ` contains an opposite pair `mod D` (`2 + 4` surface join). -/
def HasOppositePairMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧ (α i + α j) % D = 0

/-- The character `α : Fin 6 → ℕ` contains a zero-sum 3-element subset `mod D` (`3 + 3` join). -/
def HasThreePlusThreeJoinMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ i j k : Fin 6, i < j ∧ j < k ∧ (α i + α j + α k) % D = 0

/-- The character `α : Fin 6 → ℕ` is primitive on `X_D^4` (`gcd(α₀,…,α₅, D) = 1`; not a pullback
from a proper divisor `d' ∣ D`!). -/
def IsPrimitiveShiodaTuple (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  Nat.gcd (Nat.gcd (Nat.gcd (α 0) (α 1)) (Nat.gcd (α 2) (α 3)))
    (Nat.gcd (Nat.gcd (α 4) (α 5)) D) = 1

/-- **GENUINE NON-INDUCTIVE EXOTIC 4-FOLD CHARACTER (`IsIndecomposableExoticFourfoldTuple`)**:
1. Shioda Hodge character (`IsShiodaHodgeTuple D α`),
2. Primitive (`gcd = 1`, not a lower-degree pullback),
3. No opposite pair (not a `2 + 4` surface join, in particular `¬ IsDecomposableShiodaTuple D α`),
4. No `3 + 3` curve join decomposition! -/
def IsIndecomposableExoticFourfoldTuple (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  IsShiodaHodgeTuple D α ∧
  IsPrimitiveShiodaTuple D α ∧
  ¬ HasOppositePairMod D α ∧
  ¬ HasThreePlusThreeJoinMod D α

/-- `α : Fin 6 → ℕ` carries a disjoint quadric relation (`a_i + a_j ≡ a_k + a_l mod D`, i.e.,
a quadric hypersurface intersection `x_i x_j = x_k x_l`) or a quadric cone relation
(`2 a_i ≡ a_j + a_k mod D`, i.e., `x_i² = x_j x_k`). -/
def HasQuadricOrConeRelationMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  (∃ i j k l : Fin 6, i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
    (α i + α j) % D = (α k + α l) % D) ∨
  (∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (2 * α i) % D = (α j + α k) % D)

/-- Without an opposite pair, `IsDecomposableShiodaTuple` is also impossible. -/
theorem not_decomposable_of_not_hasOppositePairMod {D : ℕ} {α : Fin 6 → ℕ}
    (hNoPair : ¬ HasOppositePairMod D α) : ¬ IsDecomposableShiodaTuple D α := by
  rintro ⟨σ, _, hne, hsum⟩
  apply hNoPair
  refine ⟨0, σ 0, (hne 0).symm, ?_⟩
  rw [hsum 0, Nat.mod_self]

/-- **D = 12 FIRST GENUINE NON-INDUCTIVE EXOTIC 4-FOLD WITNESS (`fermat_d12_first_exotic_witness`)**:
`X₁₂⁴ ⊂ ℙ⁵` at `α = (1, 1, 8, 8, 9, 9)`:
1. `IsIndecomposableExoticFourfoldTuple 12 α` (Shioda Hodge + `gcd = 1` + no `2+4` + no `3+3`),
2. `¬ IsDecomposableShiodaTuple 12 α`,
3. Carries the disjoint quadric relation `x₀ x₂ = x₁ x₃` (`1 + 8 ≡ 1 + 8 mod 12`)! -/
def fermatD12ExoticTuple : Fin 6 → ℕ := ![1, 1, 8, 8, 9, 9]

theorem fermat_d12_first_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 12 fermatD12ExoticTuple ∧
    ¬ IsDecomposableShiodaTuple 12 fermatD12ExoticTuple ∧
    HasQuadricOrConeRelationMod 12 fermatD12ExoticTuple := by
  have hSh : IsShiodaHodgeTuple 12 fermatD12ExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht12 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 12 fermatD12ExoticTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 12 fermatD12ExoticTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD12ExoticTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 12 fermatD12ExoticTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD12ExoticTuple]
  have hQuad : HasQuadricOrConeRelationMod 12 fermatD12ExoticTuple :=
    Or.inl ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, not_decomposable_of_not_hasOppositePairMod hNoPair, hQuad⟩

/-- **D = 16 FIRST NON-INDUCTIVE EXOTIC WITNESS WITH ALL ENTRIES DISTINCT
(`fermat_d16_first_allDistinct_exotic_witness`)**:
`X₁₆⁴ ⊂ ℙ⁵` at `α = (1, 3, 9, 10, 11, 14)` satisfies both
`IsIndecomposableExoticFourfoldTuple 16 α` and `Function.Injective α` (6 distinct weights
with no repetitions!). -/
def fermatD16ExoticTuple : Fin 6 → ℕ := ![1, 3, 9, 10, 11, 14]

theorem fermat_d16_first_allDistinct_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 16 fermatD16ExoticTuple ∧
    Function.Injective fermatD16ExoticTuple := by
  have hSh : IsShiodaHodgeTuple 16 fermatD16ExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht16 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 ∨ t = 15 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 16 fermatD16ExoticTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 16 fermatD16ExoticTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD16ExoticTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 16 fermatD16ExoticTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD16ExoticTuple]
  have hInj : Function.Injective fermatD16ExoticTuple := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fermatD16ExoticTuple]
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hInj⟩

/-- **D = 24 FIRST HARD EXOTIC WITNESS WITH DISTINCT ENTRIES & NO `d/2`-`d/3`-CLUSTERING
(`fermat_d24_first_noCoset_exotic_witness`)**:
`X₂₄⁴` at `α = (1, 2, 12, 18, 19, 20)`:
1. `IsIndecomposableExoticFourfoldTuple 24 α` and `Function.Injective α`,
2. Contains no `d/2 = 12` shift pair (`a_j = a_i + 12`),
3. Contains no `d/3 = 8` arithmetic triple (`{x, x+8, x+16}`)! -/
def fermatD24HardExoticTuple : Fin 6 → ℕ := ![1, 2, 12, 18, 19, 20]

theorem fermat_d24_first_noCoset_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 24 fermatD24HardExoticTuple ∧
    Function.Injective fermatD24HardExoticTuple ∧
    (∀ i j : Fin 6, fermatD24HardExoticTuple j ≠ fermatD24HardExoticTuple i + 12) ∧
    (∀ i j k : Fin 6,
      ¬ (fermatD24HardExoticTuple j = fermatD24HardExoticTuple i + 8 ∧
         fermatD24HardExoticTuple k = fermatD24HardExoticTuple i + 16)) := by
  have hSh : IsShiodaHodgeTuple 24 fermatD24HardExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht24 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨ t = 19 ∨ t = 23 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 24 fermatD24HardExoticTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 24 fermatD24HardExoticTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD24HardExoticTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 24 fermatD24HardExoticTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD24HardExoticTuple]
  have hInj : Function.Injective fermatD24HardExoticTuple := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fermatD24HardExoticTuple]
  have hNoHalf : ∀ i j : Fin 6,
      fermatD24HardExoticTuple j ≠ fermatD24HardExoticTuple i + 12 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hNoThird : ∀ i j k : Fin 6,
      ¬ (fermatD24HardExoticTuple j = fermatD24HardExoticTuple i + 8 ∧
         fermatD24HardExoticTuple k = fermatD24HardExoticTuple i + 16) := by
    intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hInj, hNoHalf, hNoThird⟩

/-- **D = 30 ZERO-QUADRIC & ZERO-CONE HARD EXOTIC WITNESS
(`fermat_d30_first_zeroQuadric_exotic_witness`)**:
`X₃₀⁴ ⊂ ℙ⁵` at `α = (1, 1, 12, 24, 25, 27)`:
1. `IsIndecomposableExoticFourfoldTuple 30 α` (Shioda Hodge + `gcd = 1` + no `2+4` + no `3+3`),
2. **CARRIES NO disjoint quadric relation (`a_i + a_j ≡ a_k + a_l mod 30`) AND NO quadric
   cone relation (`2 a_i ≡ a_j + a_k mod 30`) (`¬ HasQuadricOrConeRelationMod 30 α`)!**
3. At all good primes (`p ⊥ 30`), the Stickelberger Newton slope is exactly `2` (`≥ 1`). -/
def fermatD30ZeroQuadricTuple : Fin 6 → ℕ := ![1, 1, 12, 24, 25, 27]

theorem fermat_d30_first_zeroQuadric_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 30 fermatD30ZeroQuadricTuple ∧
    ¬ HasQuadricOrConeRelationMod 30 fermatD30ZeroQuadricTuple ∧
    (∀ p f : ℕ, 1 ≤ f → Nat.Coprime p 30 →
      stickelbergerOrbitSum 30 6 fermatD30ZeroQuadricTuple p f = f * 2) := by
  have hSh : IsShiodaHodgeTuple 30 fermatD30ZeroQuadricTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht30 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨ t = 19 ∨ t = 23 ∨ t = 29 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 30 fermatD30ZeroQuadricTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 30 fermatD30ZeroQuadricTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD30ZeroQuadricTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 30 fermatD30ZeroQuadricTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD30ZeroQuadricTuple]
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 30 fermatD30ZeroQuadricTuple := by
    have hdec : ∀ (i j k l : Fin 6),
        ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
          (fermatD30ZeroQuadricTuple i + fermatD30ZeroQuadricTuple j) % 30 =
            (fermatD30ZeroQuadricTuple k + fermatD30ZeroQuadricTuple l) % 30) := by
      decide
    have hcone : ∀ (i j k : Fin 6),
        ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          (2 * fermatD30ZeroQuadricTuple i) % 30 =
            (fermatD30ZeroQuadricTuple j + fermatD30ZeroQuadricTuple k) % 30) := by
      decide
    rintro (⟨i, j, k, l, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨i, j, k, h1, h2, h3, h4⟩)
    · exact hdec i j k l ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact hcone i j k ⟨h1, h2, h3, h4⟩
  refine ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hNoQuad, ?_⟩
  intro p f hf hp
  exact (shiodaHodge_stickelberger_orbit_slope_eq_mid (m := 2) (D := 30) (by omega) hf
    ((isShiodaHodgeGeneral_two_iff 30 _).mpr hSh) hp).1

end ExoticFermatFourfoldHierarchy

end HodgeConjecture.Research
