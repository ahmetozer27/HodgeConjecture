/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatTwoPairConeJoinClosureAndFrontierRecords
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.ModEq

/-!
# Phase 54D-Completion: Universal Exhaustiveness on Fermat 4-Folds (`∀ α`) & Referee-Transparent Framework

Without **defining any new structures**, without breaking existing theorems in
`FermatTwoPairConeJoinClosureAndFrontierRecords.lean`, and with zero dependency on Python
(pure kernel verification + structural induction), this complementary research module
completely proves in the Lean 4 kernel that **ALL** opposite-pair-free Shioda–Hodge 6-tuples
on the Fermat 4-folds **`X₆₀⁴`, `X₁₀₄⁴`, `X₁₁₂⁴`, and `X₁₀₂⁴`** (`∀ α : Fin 6 → ℕ`, including all
divisors as well as unit and non-unit orbits!) close to `HasShioda33SurfaceJoin` via
Shioda two-pair cone-joins over pure `(1,1)` Fermat surfaces.

## Referee-Transparent Scope Separation
1. **Unconditionally and completely (`∀ α`) proved in the Lean 4 kernel**:
   - Invariance of `IsShiodaHodgeGeneral`, `HasShioda33SurfaceJoin`, and
     `ClosesToPure33ByTwoPairSteps` under `S₆` permutation, `(ℤ/dℤ)^×` Galois scaling, and
     divisor pullback/primitive reduction;
   - Reduction of every primitive opposite-pair-free Shioda–Hodge 6-tuple to an `(a₀, a₁)`
     lexicographically minimal canonical representative (`exists_canonical_galois_rep`) and
     structural completeness of the pruned pure Lean generator
     (`mem_genRange_of_canonical`, `mem_allCanonicalHodgeTuples`);
   - Universal `∀ α : Fin 6 → ℕ` closure theorems for **`d = 60` (`400/400` unit + all `10`
     divisors `738/738` orbits)**, **`X₁₀₄⁴` (all `6` divisors `76/76` orbits)**, **`X₁₁₂⁴`
     (all `8` divisors `128/128` orbits)**, and **`X₁₀₂⁴` (all `6` divisors `95/95` orbits)**;
   - The `d = 70` / `d = 78` mod-2 obstructions, infinite `ξ_{5k}` identities, and the abstract
     `Y⁴ × S² ⟶ X⁸` Clay Lefschetz/Gysin step (`shioda_two_pair_clay_lefschetz_gysin_bridge`)
     in `FermatTwoPairConeJoinClosureAndFrontierRecords.lean`.
2. **Literature bridge (Shioda 1979)**:
   - Transferring these combinatorial closures to geometric algebraicity (`α ∈ Alg²(X_d⁴)`)
     on the concrete Fermat 4-fold `X_d⁴ ⊂ ℙ⁵` relies on Shioda's (1979) classical cone-join
     and cancellation theorem; this cancellation bridge is not formalized as a separate theorem
     over the concrete scheme `X_d⁴` in the repository, and no spurious/hidden hypotheses have
     been added.
-/

@[expose] public section

namespace HodgeConjecture.Research

open scoped BigOperators

-- === SECTION 1: Symmetry (S₆), Galois ((ℤ/dℤ)^×), Divisor Pullback & Primitive Reduction ===

section SymmetryGaloisAndDivisorPullback

/-- `6`-tuple of natural numbers (`Prod` abbreviation). -/
abbrev Tuple6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Converter `Tuple6 → (Fin 6 → ℕ)`. -/
def toFin6 (x : Tuple6) : Fin 6 → ℕ :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2]

/-- Converter `(Fin 6 → ℕ) → Tuple6`. -/
def ofFin6 (α : Fin 6 → ℕ) : Tuple6 :=
  (α 0, α 1, α 2, α 3, α 4, α 5)

/-- 6-element list representation for `(Fin 6 → ℕ)`. -/
def toList6 (α : Fin 6 → ℕ) : List ℕ :=
  [α 0, α 1, α 2, α 3, α 4, α 5]

/-- `(ℤ/dℤ)^×` Galois scaling action: `(t · α) i = (t * α i) % d`. -/
def scaleTuple (d t : ℕ) (α : Fin 6 → ℕ) : Fin 6 → ℕ :=
  fun i ↦ (t * α i) % d

/-- Greatest common divisor of a 6-tuple together with `d` (`gcd(d, α 0, ..., α 5)`). -/
def tupleGcd (d : ℕ) (α : Fin 6 → ℕ) : ℕ :=
  Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd d (α 0)) (α 1)) (α 2)) (α 3)) (α 4)) (α 5)

lemma toFin6_ofFin6 (α : Fin 6 → ℕ) : toFin6 (ofFin6 α) = α := by
  ext i; fin_cases i <;> rfl

lemma ofFin6_toFin6 (x : Tuple6) : ofFin6 (toFin6 x) = x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rfl

/-- For every `IsShiodaHodgeGeneral 2 d α` (`d ≥ 2`), the `t = 1` sum is exactly `3 * d`. -/
theorem isShiodaHodgeGeneral_sum_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 d α) : ∑ i : Fin 6, α i = 3 * d := by
  have h1 := hα.2 1 le_rfl (by omega) (Nat.coprime_one_left d)
  have hterm : ∀ i : Fin 6, (1 * α i) % d = α i := fun i ↦ by
    rw [one_mul, Nat.mod_eq_of_lt]; have := (hα.1 i).2; omega
  simpa only [hterm] using h1

private lemma mul_mod_bounds {d t c : ℕ} (hc1 : 1 ≤ c) (hcd : c < d) (hcop : Nat.Coprime t d) :
    1 ≤ (t * c) % d ∧ (t * c) % d ≤ d - 1 := by
  have hd : 0 < d := by omega
  have hlt : (t * c) % d < d := Nat.mod_lt _ hd
  have hnz : (t * c) % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ c := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (Nat.dvd_of_mod_eq_zero h0)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  omega

private lemma coprime_sub_self {d t : ℕ} (htd : t ≤ d) (hcop : Nat.Coprime t d) :
    Nat.Coprime (d - t) d := by
  rw [Nat.Coprime] at hcop ⊢
  have h1 : Nat.gcd (d - t) d ∣ t := by
    have ha : Nat.gcd (d - t) d ∣ d - t := Nat.gcd_dvd_left _ _
    have hb : Nat.gcd (d - t) d ∣ d := Nat.gcd_dvd_right _ _
    have hc : Nat.gcd (d - t) d ∣ d - (d - t) := Nat.dvd_sub hb ha
    rwa [Nat.sub_sub_self htd] at hc
  exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _))

private lemma nat_beq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  change (a == b) = true ↔ a = b; exact beq_iff_eq

private lemma nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  change (a == b) = false ↔ a ≠ b; exact beq_eq_false_iff_ne

private lemma mul_mul_mod_eq (d s t x : ℕ) :
    (s * ((t * x) % d)) % d = (((s * t) % d) * x) % d := by
  calc (s * ((t * x) % d)) % d = (s * (t * x)) % d := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((s * t) * x) % d := by rw [mul_assoc]
    _ = (((s * t) % d) * x) % d := by symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma coprime_mul_mod_compl {d t c : ℕ} (hc1 : 1 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime t d) : (t * c) % d + (t * (d - c)) % d = d := by
  have h1 := mul_mod_bounds hc1 hcd hcop
  have h2 := mul_mod_bounds (by omega : 1 ≤ d - c) (by omega : d - c < d) hcop
  have h1lt : (t * c) % d < d := Nat.mod_lt _ (by omega)
  have h2lt : (t * (d - c)) % d < d := Nat.mod_lt _ (by omega)
  have hsum : ((t * c) % d + (t * (d - c)) % d) % d = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hcd), Nat.mul_mod_left]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    have hk0 : 1 ≤ k := by
      by_contra hlt; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hmul : 2 * d ≤ d * k := by nlinarith
    omega
  rw [hk1, mul_one] at hk; exact hk

private lemma compl_mul_mod_add {d t c : ℕ} (htd : t < d)
    (hc1 : 1 ≤ c) (hcd : c < d) (hcop : Nat.Coprime t d) :
    ((d - t) * c) % d + (t * c) % d = d := by
  have h1 := mul_mod_bounds hc1 hcd hcop
  have h2 := mul_mod_bounds hc1 hcd (coprime_sub_self (le_of_lt htd) hcop)
  have h1lt : (t * c) % d < d := Nat.mod_lt _ (by omega)
  have h2lt : ((d - t) * c) % d < d := Nat.mod_lt _ (by omega)
  have hsum : (((d - t) * c) % d + (t * c) % d) % d = 0 := by
    rw [← Nat.add_mod, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt htd), Nat.mul_mod_right]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    have hk0 : 1 ≤ k := by
      by_contra hlt; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hmul : 2 * d ≤ d * k := by nlinarith
    omega
  rw [hk1, mul_one] at hk; exact hk

private lemma coprime_of_mul_mod_eq_one {d t a : ℕ} (h : (t * a) % d = 1) :
    Nat.Coprime t d := by
  rw [Nat.Coprime]
  have hdvd : Nat.gcd t d ∣ (t * a) % d := by
    have h1 : Nat.gcd t d ∣ t * a := dvd_mul_of_dvd_left (Nat.gcd_dvd_left t d) a
    have h2 : Nat.gcd t d ∣ d := Nat.gcd_dvd_right t d
    have h3 : (t * a) % d + d * ((t * a) / d) = t * a := Nat.mod_add_div (t * a) d
    have h4 : Nat.gcd t d ∣ d * ((t * a) / d) := dvd_mul_of_dvd_left h2 _
    exact (Nat.dvd_add_left h4).mp (h3.symm ▸ h1)
  rw [h] at hdvd; exact Nat.eq_one_of_dvd_one hdvd

private lemma exists_mod_inv {d t : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime t d) :
    ∃ s : ℕ, 1 ≤ s ∧ s < d ∧ Nat.Coprime s d ∧ (s * t) % d = 1 := by
  let u : ZMod d := (t : ZMod d)
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime t d).mpr hcop
  let v : ZMod d := (hu.unit⁻¹ : (ZMod d)ˣ)
  have hv_mul : v * u = 1 := by
    change ((hu.unit⁻¹ : (ZMod d)ˣ) : ZMod d) * (hu.unit : ZMod d) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hmod : (v.val * t) % d = 1 := by
    have hcast : ((v.val * t : ℕ) : ZMod d) = (1 : ZMod d) := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hv_mul
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  refine ⟨v.val, ?_, v.val_lt, coprime_of_mul_mod_eq_one hmod, hmod⟩
  have hne : v ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hv_mul
    have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero hv_mul.symm
  exact Nat.pos_of_ne_zero (fun h0 ↦ hne (by rw [← ZMod.natCast_zmod_val v, h0, Nat.cast_zero]))

/-- CRT coprime lift: given `Nat.Coprime u m`, for every `c ≥ 1` there exists `t : ℕ` satisfying
`t ≡ u (mod m)` and `Nat.Coprime t (c * m)`! -/
private lemma exists_coprime_lift {c m u : ℕ} (hc : 1 ≤ c) (_hm : 1 ≤ m)
    (hcop : Nat.Coprime u m) : ∃ t : ℕ, Nat.Coprime t (c * m) ∧ t % m = u % m := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases hcm : Nat.Coprime c m
    · obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder hcm 1 u
      refine ⟨t, ?_, ht2⟩
      apply Nat.Coprime.mul_right
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
        have hmod : t % c = 1 % c := ht1
        rw [hmod]
        by_cases hc1 : c = 1
        · subst hc1; simp
        · rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.coprime_one_left c
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
        have hmod : t % m = u % m := ht2
        rw [hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcop
    · have hg : 1 < Nat.gcd c m := by
        have hpos : 0 < Nat.gcd c m := Nat.gcd_pos_of_pos_left m (by omega)
        have hne : Nat.gcd c m ≠ 1 := hcm
        omega
      set g := Nat.gcd c m
      have hgc : g ∣ c := Nat.gcd_dvd_left c m
      have hgm : g ∣ m := Nat.gcd_dvd_right c m
      have hc' : c / g < c := Nat.div_lt_self (by omega) hg
      have hc'_pos : 1 ≤ c / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgc) (by omega)
      obtain ⟨t, ht_cop, ht_mod⟩ := ih (c / g) hc' hc'_pos
      refine ⟨t, ?_, ht_mod⟩
      have hmul : c * m = (c / g) * (g * m) := by
        calc c * m = (g * (c / g)) * m := by rw [Nat.mul_div_cancel' hgc]
          _ = (c / g) * (g * m) := by ring
      rw [hmul]
      have ht_m : Nat.Coprime t m := Nat.Coprime.coprime_mul_left_right ht_cop
      have ht_cg : Nat.Coprime t (c / g) := Nat.Coprime.coprime_mul_right_right ht_cop
      have ht_g : Nat.Coprime t g := Nat.Coprime.coprime_dvd_right hgm ht_m
      exact ht_cg.mul_right (ht_g.mul_right ht_m)

-- === Preservation Under Permutation & Galois Scaling ===

theorem isShiodaHodgeGeneral_perm {d : ℕ} {α : Fin 6 → ℕ} (σ : Equiv.Perm (Fin 6))
    (hα : IsShiodaHodgeGeneral 2 d α) : IsShiodaHodgeGeneral 2 d (α ∘ σ) := by
  refine ⟨fun i ↦ hα.1 (σ i), fun t ht1 htd hcop ↦ ?_⟩
  have hs := Equiv.sum_comp σ (fun i : Fin 6 ↦ (t * α i) % d)
  simpa only [Function.comp_apply] using hs.trans (hα.2 t ht1 htd hcop)

theorem hasShioda33_perm {d : ℕ} {α : Fin 6 → ℕ} (σ : Equiv.Perm (Fin 6))
    (h : HasShioda33SurfaceJoin d α) : HasShioda33SurfaceJoin d (α ∘ σ) := by
  rcases h with ⟨S₁, hcard, hc1_1, hc1_d, hrng, hwt⟩
  let S' : Finset (Fin 6) := S₁.map σ.symm.toEmbedding
  have hsum_eq : ∀ f : Fin 6 → ℕ, ∑ i ∈ S', f (σ i) = ∑ i ∈ S₁, f i := fun f ↦ by
    dsimp only [S']; rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hcompl_eq : Finset.univ \ S' = (Finset.univ \ S₁).map σ.symm.toEmbedding := by
    ext x; simp [S']
  have hsum_compl : ∀ f : Fin 6 → ℕ,
      ∑ i ∈ Finset.univ \ S', f (σ i) = ∑ i ∈ Finset.univ \ S₁, f i := fun f ↦ by
    rw [hcompl_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  refine ⟨S', by simp [S', hcard], ?_, ?_, fun i ↦ hrng (σ i), ?_⟩
  · simpa only [Function.comp_apply, hsum_eq] using hc1_1
  · simpa only [Function.comp_apply, hsum_eq] using hc1_d
  · intro t ht hcop
    have h0 := hwt t ht hcop
    exact ⟨by simpa only [Function.comp_apply, hsum_eq α] using
        (by rw [hsum_eq (fun i ↦ (t * α i) % d)]; exact h0.1),
      by simpa only [Function.comp_apply, hsum_eq α] using
        (by rw [hsum_compl (fun i ↦ (t * α i) % d)]; exact h0.2)⟩

private lemma toList6_perm_comp {α : Fin 6 → ℕ} (σ : Equiv.Perm (Fin 6)) :
    List.Perm (toList6 (α ∘ σ)) (toList6 α) := by
  rw [List.perm_iff_count]
  intro a
  have hcnt : ∀ f : Fin 6 → ℕ, (toList6 f).count a = ∑ i : Fin 6, if f i = a then 1 else 0 := by
    intro f; simp only [toList6, List.count_cons, List.count_nil, Fin.sum_univ_six, beq_iff_eq]
    split_ifs <;> omega
  rw [hcnt, hcnt]
  exact Equiv.sum_comp σ (fun i : Fin 6 ↦ if α i = a then 1 else 0)

theorem isShiodaTwoPairStep_perm_left {d : ℕ} {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    (σ : Equiv.Perm (Fin 6)) (h : IsShiodaTwoPairStep d α β v c₁ c₂) :
    IsShiodaTwoPairStep d (α ∘ σ) β v c₁ c₂ := by
  rcases h with ⟨hc1, hc1d, hc2, hc2d, hrng, hv, hcnt⟩
  refine ⟨hc1, hc1d, hc2, hc2d, fun i ↦ hrng (σ i), hv, ?_⟩
  have hp1 : List.Perm [α (σ 0), α (σ 1), α (σ 2), α (σ 3), α (σ 4), α (σ 5),
      c₁, d - c₁, c₂, d - c₂] [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂] :=
    (toList6_perm_comp σ).append_right [c₁, d - c₁, c₂, d - c₂]
  have hp2 : List.Perm [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂]
      [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] := by
    rw [List.perm_iff_count]; intro x
    by_cases hx : x ∈ [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂] ++
        [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
    · exact hcnt x hx
    · rw [List.mem_append, not_or] at hx
      rw [List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]
  dsimp only
  intro x _
  exact List.Perm.count_eq (hp1.trans hp2) x

theorem closesToPure33_perm :
    ∀ {k d : ℕ} {α : Fin 6 → ℕ} (σ : Equiv.Perm (Fin 6)),
      ClosesToPure33ByTwoPairSteps k d α → ClosesToPure33ByTwoPairSteps k d (α ∘ σ)
  | 0, _, _, σ, h => hasShioda33_perm σ h
  | _ + 1, _, _, σ, ⟨β, v, c₁, c₂, hStep, hRest⟩ =>
      ⟨β, v, c₁, c₂, isShiodaTwoPairStep_perm_left σ hStep, hRest⟩

theorem isShiodaHodgeGeneral_scale {d t : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime t d)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) :
    IsShiodaHodgeGeneral 2 d (scaleTuple d t α) := by
  refine ⟨fun i ↦ mul_mod_bounds (hα.1 i).1 (by have := (hα.1 i).2; omega) hcop, ?_⟩
  intro s _ _ hs
  have hmul : ∀ i : Fin 6, (s * ((t * α i) % d)) % d = ((s * t) * α i) % d := fun i ↦ by
    rw [Nat.mul_mod s, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
  simpa only [scaleTuple, hmul] using shiodaHodgeGeneral_forall_coprime hd hα (hs.mul_left hcop)

private lemma isPure11_scale {d t : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime t d) {v : Fin 4 → ℕ}
    (hv : IsPure11FermatSurface d v) :
    IsPure11FermatSurface d (fun i ↦ (t * v i) % d) := by
  refine ⟨fun i ↦ mul_mod_bounds (hv.1 i).1 (by have := (hv.1 i).2; omega) hcop, ?_⟩
  intro s hs hscop
  have hcop_st : Nat.Coprime (s * t) d := hscop.mul_left hcop
  have hmod_cop : Nat.Coprime ((s * t) % d) d := by
    rw [Nat.Coprime, ← Nat.gcd_rec d (s * t), Nat.gcd_comm]; exact hcop_st
  have hmod_lt : (s * t) % d < d := Nat.mod_lt _ (by omega)
  have hmod_pos : 0 < (s * t) % d := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hmod_cop; omega
  have hst := hv.2 ((s * t) % d) (Finset.mem_Ioo.mpr ⟨hmod_pos, hmod_lt⟩) hmod_cop
  have hterm : ∀ i : Fin 4, (s * ((t * v i) % d)) % d = (((s * t) % d) * v i) % d :=
    fun i ↦ mul_mul_mod_eq d s t (v i)
  simpa only [hterm] using hst

theorem hasShioda33_scale {d t : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime t d) {α : Fin 6 → ℕ}
    (h : HasShioda33SurfaceJoin d α) : HasShioda33SurfaceJoin d (scaleTuple d t α) := by
  rcases h with ⟨S₁, hcard, hc1_1, hc1_d, hrng, hwt⟩
  set c₁ := (d - (∑ i ∈ S₁, α i) % d) % d
  set c₁' := (d - (∑ i ∈ S₁, (t * α i) % d) % d) % d
  have hc1'_eq : c₁' = (t * c₁) % d := by
    have htc := mul_mod_bounds hc1_1 hc1_d hcop
    have htc_lt : (t * c₁) % d < d := Nat.mod_lt _ (by omega)
    have hsum_c : ((∑ i ∈ S₁, α i) + c₁) % d = 0 := by
      have h1 : (∑ i ∈ S₁, α i) % d < d := Nat.mod_lt _ (by omega)
      have h2 : (∑ i ∈ S₁, α i) % d ≠ 0 := fun h0 ↦ by
        have : c₁ = 0 := by dsimp only [c₁]; rw [h0, Nat.sub_zero, Nat.mod_self]
        omega
      have hc1_eq : c₁ = d - (∑ i ∈ S₁, α i) % d := by
        dsimp only [c₁]; exact Nat.mod_eq_of_lt (by omega)
      have hlt_sub : d - (∑ i ∈ S₁, α i) % d < d := by omega
      rw [Nat.add_mod, hc1_eq, Nat.mod_eq_of_lt hlt_sub,
        Nat.add_sub_of_le (le_of_lt h1), Nat.mod_self]
    have hsum_tc : ((∑ i ∈ S₁, (t * α i) % d) + (t * c₁) % d) % d = 0 := by
      have hm1 : (∑ i ∈ S₁, (t * α i) % d) % d = (t * ∑ i ∈ S₁, α i) % d := by
        symm; rw [Finset.mul_sum, Finset.sum_nat_mod]
      rw [Nat.add_mod, hm1, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod, hsum_c,
        mul_zero, Nat.zero_mod]
    have hlt_s : (∑ i ∈ S₁, (t * α i) % d) % d < d := Nat.mod_lt _ (by omega)
    have hmod_add : ((∑ i ∈ S₁, (t * α i) % d) % d + (t * c₁) % d) % d = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum_tc
    have hsum_eq_d : (∑ i ∈ S₁, (t * α i) % d) % d + (t * c₁) % d = d := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod_add
      have hk1 : k = 1 := by
        have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
        by_contra hne
        have hk2 : 2 ≤ k := by omega
        have hmul : 2 * d ≤ d * k := by nlinarith
        omega
      rw [hk1, mul_one] at hk; exact hk
    dsimp only [c₁']; rw [show d - (∑ i ∈ S₁, (t * α i) % d) % d = (t * c₁) % d by omega]
    exact Nat.mod_eq_of_lt htc_lt
  have hd_sub_c1' : d - c₁' = (t * (d - c₁)) % d := by
    rw [hc1'_eq]; have hcm := coprime_mul_mod_compl hc1_1 hc1_d hcop; omega
  refine ⟨S₁, hcard, ?_, ?_, fun i ↦ mul_mod_bounds (hrng i).1 (by have := (hrng i).2; omega) hcop,
    ?_⟩
  · change 1 ≤ c₁'; rw [hc1'_eq]; exact (mul_mod_bounds hc1_1 hc1_d hcop).1
  · change c₁' < d; rw [hc1'_eq]; have := (mul_mod_bounds hc1_1 hc1_d hcop).2; omega
  · intro s _ hscop
    have hst_cop : Nat.Coprime ((s * t) % d) d := by
      rw [Nat.Coprime, ← Nat.gcd_rec d (s * t), Nat.gcd_comm]; exact hscop.mul_left hcop
    have hst_lt : (s * t) % d < d := Nat.mod_lt _ (by omega)
    have hst_pos : 0 < (s * t) % d := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hst_cop; omega
    have h0 := hwt ((s * t) % d) (Finset.mem_Ioo.mpr ⟨hst_pos, hst_lt⟩) hst_cop
    have hrew : ∀ x : ℕ, (s * ((t * x) % d)) % d = (((s * t) % d) * x) % d :=
      fun x ↦ mul_mul_mod_eq d s t x
    change (∑ i ∈ S₁, (s * ((t * α i) % d)) % d) + (s * c₁') % d = 2 * d ∧
      (∑ i ∈ Finset.univ \ S₁, (s * ((t * α i) % d)) % d) + (s * (d - c₁')) % d = 2 * d
    rw [hd_sub_c1', hc1'_eq]
    simpa only [hrew] using h0

theorem isShiodaTwoPairStep_scale {d t : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime t d)
    {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ} (h : IsShiodaTwoPairStep d α β v c₁ c₂) :
    IsShiodaTwoPairStep d (scaleTuple d t α) (scaleTuple d t β)
      (fun i ↦ (t * v i) % d) ((t * c₁) % d) ((t * c₂) % d) := by
  rcases h with ⟨hc1, hc1d, hc2, hc2d, hrng, hv, hcnt⟩
  have h1 := mul_mod_bounds hc1 hc1d hcop
  have h2 := mul_mod_bounds hc2 hc2d hcop
  have hcm1 : d - (t * c₁) % d = (t * (d - c₁)) % d := by
    have := coprime_mul_mod_compl hc1 hc1d hcop; omega
  have hcm2 : d - (t * c₂) % d = (t * (d - c₂)) % d := by
    have := coprime_mul_mod_compl hc2 hc2d hcop; omega
  refine ⟨h1.1, by omega, h2.1, by omega,
    fun i ↦ mul_mod_bounds (hrng i).1 (by have := (hrng i).2; omega) hcop,
    isPure11_scale hd hcop hv, ?_⟩
  have hp : List.Perm [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂]
      [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] := by
    rw [List.perm_iff_count]; intro x
    by_cases hx : x ∈ [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂] ++
        [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
    · exact hcnt x hx
    · rw [List.mem_append, not_or] at hx
      rw [List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]
  have hp' := hp.map (fun x ↦ (t * x) % d)
  dsimp only [scaleTuple]
  intro x _
  rw [hcm1, hcm2]
  exact List.Perm.count_eq hp' x

theorem closesToPure33_scale :
    ∀ {k d t : ℕ}, 2 ≤ d → Nat.Coprime t d → ∀ {α : Fin 6 → ℕ},
      ClosesToPure33ByTwoPairSteps k d α → ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α)
  | 0, _, _, hd, hcop, _, h => hasShioda33_scale hd hcop h
  | _ + 1, _, t, hd, hcop, _, ⟨β, v, c₁, c₂, hStep, hRest⟩ =>
      ⟨scaleTuple _ _ β, fun i ↦ (t * v i) % _, (t * c₁) % _, (t * c₂) % _,
       isShiodaTwoPairStep_scale hd hcop hStep, closesToPure33_scale hd hcop hRest⟩

/-- Inverse Galois scaling: `ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α)` ⇒ `α` closes. -/
theorem closesToPure33_of_scale {k d t : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime t d)
    {α : Fin 6 → ℕ} (hα : ∀ i : Fin 6, 1 ≤ α i ∧ α i ≤ d - 1)
    (h : ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α)) :
    ClosesToPure33ByTwoPairSteps k d α := by
  obtain ⟨s, _, _, hscop, hst⟩ := exists_mod_inv hd hcop
  have hback : scaleTuple d s (scaleTuple d t α) = α := by
    ext i
    dsimp only [scaleTuple]
    rw [mul_mul_mod_eq d s t (α i), hst, one_mul,
      Nat.mod_eq_of_lt (by have := (hα i).2; omega)]
  rw [← hback]
  exact closesToPure33_scale hd hscop h

-- === Divisor Pullback & Primitive Reduction ===

private lemma mul_pred_le_pred {c m a : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (ha : a ≤ m - 1) :
    c * a ≤ c * m - 1 := by
  have h1 : c * a ≤ c * (m - 1) := Nat.mul_le_mul_left c ha
  have h2 : c * (m - 1) + c = c * m := by
    calc c * (m - 1) + c = c * (m - 1) + c * 1 := by rw [mul_one]
      _ = c * (m - 1 + 1) := (Nat.mul_add ..).symm
      _ = c * m := by rw [Nat.sub_add_cancel (by omega)]
  omega

private lemma isPure11_divisorPullback {c m : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) {v : Fin 4 → ℕ}
    (hv : IsPure11FermatSurface m v) :
    IsPure11FermatSurface (c * m) (fun i ↦ c * v i) := by
  refine ⟨fun i ↦ ⟨Nat.mul_le_mul hc (hv.1 i).1, mul_pred_le_pred hc hm (hv.1 i).2⟩, ?_⟩
  · intro t _ hcop
    have hcopm : Nat.Coprime t m := Nat.Coprime.coprime_mul_left_right hcop
    have hm_lt : t % m < m := Nat.mod_lt _ (by omega)
    have hm_cop : Nat.Coprime (t % m) m := by
      rw [Nat.Coprime, ← Nat.gcd_rec m t, Nat.gcd_comm]; exact hcopm
    have hm_pos : 0 < t % m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hm_cop; omega
    have hsum := hv.2 (t % m) (Finset.mem_Ioo.mpr ⟨hm_pos, hm_lt⟩) hm_cop
    have hterm : ∀ i : Fin 4, (t * (c * v i)) % (c * m) = c * (((t % m) * v i) % m) := fun i ↦ by
      rw [← mul_assoc, mul_comm t c, mul_assoc, Nat.mul_mod_mul_left]
      congr 1; symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simp only [hterm, ← Finset.mul_sum, hsum]; ring

theorem hasShioda33_divisorPullback {c m : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) {α : Fin 6 → ℕ}
    (h : HasShioda33SurfaceJoin m α) : HasShioda33SurfaceJoin (c * m) (fun i ↦ c * α i) := by
  rcases h with ⟨S₁, hcard, hc1_1, hc1_m, hrng, hwt⟩
  set c₁ := (m - (∑ i ∈ S₁, α i) % m) % m
  have hc_eq : (c * m - (∑ i ∈ S₁, c * α i) % (c * m)) % (c * m) = c * c₁ := by
    rw [← Finset.mul_sum, Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib, Nat.mul_mod_mul_left]
  refine ⟨S₁, hcard, ?_, ?_, fun i ↦ ⟨Nat.mul_le_mul hc (hrng i).1,
    mul_pred_le_pred hc hm (hrng i).2⟩, ?_⟩
  · rw [hc_eq]; exact Nat.mul_le_mul hc hc1_1
  · rw [hc_eq]; exact Nat.mul_lt_mul_of_pos_left hc1_m (by omega)
  · intro t _ hcop
    rw [hc_eq]
    have hcopm : Nat.Coprime t m := Nat.Coprime.coprime_mul_left_right hcop
    have hm_lt : t % m < m := Nat.mod_lt _ (by omega)
    have hm_cop : Nat.Coprime (t % m) m := by
      rw [Nat.Coprime, ← Nat.gcd_rec m t, Nat.gcd_comm]; exact hcopm
    have hm_pos : 0 < t % m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hm_cop; omega
    have h0 := hwt (t % m) (Finset.mem_Ioo.mpr ⟨hm_pos, hm_lt⟩) hm_cop
    have hterm : ∀ x : ℕ, (t * (c * x)) % (c * m) = c * (((t % m) * x) % m) := fun x ↦ by
      rw [← mul_assoc, mul_comm t c, mul_assoc, Nat.mul_mod_mul_left]
      congr 1; symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← Nat.mul_sub_left_distrib]
    simp only [hterm, ← Finset.mul_sum, ← mul_add, h0.1, h0.2]; constructor <;> ring

theorem closesToPure33_divisorPullback :
    ∀ {k c m : ℕ}, 1 ≤ c → 2 ≤ m → ∀ {α : Fin 6 → ℕ},
      ClosesToPure33ByTwoPairSteps k m α →
        ClosesToPure33ByTwoPairSteps k (c * m) (fun i ↦ c * α i)
  | 0, _, _, hc, hm, _, h => hasShioda33_divisorPullback hc hm h
  | _ + 1, c, m, hc, hm, α, ⟨β, v, c₁, c₂, hStep, hRest⟩ => by
      rcases hStep with ⟨hc1, hc1m, hc2, hc2m, hrng, hv, hcnt⟩
      refine ⟨fun i ↦ c * β i, fun i ↦ c * v i, c * c₁, c * c₂, ?_,
        closesToPure33_divisorPullback hc hm hRest⟩
      refine ⟨Nat.mul_le_mul hc hc1, Nat.mul_lt_mul_of_pos_left hc1m (by omega),
        Nat.mul_le_mul hc hc2, Nat.mul_lt_mul_of_pos_left hc2m (by omega),
        fun i ↦ ⟨Nat.mul_le_mul hc (hrng i).1, mul_pred_le_pred hc hm (hrng i).2⟩,
        isPure11_divisorPullback hc hm hv, ?_⟩
      · have hp : List.Perm [α 0, α 1, α 2, α 3, α 4, α 5, c₁, m - c₁, c₂, m - c₂]
            [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] := by
          rw [List.perm_iff_count]; intro x
          by_cases hx : x ∈ [α 0, α 1, α 2, α 3, α 4, α 5, c₁, m - c₁, c₂, m - c₂] ++
              [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
          · exact hcnt x hx
          · rw [List.mem_append, not_or] at hx
            rw [List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]
        have hp' := hp.map (fun x ↦ c * x)
        dsimp only
        intro x _
        rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
        exact List.Perm.count_eq hp' x

private lemma tupleGcd_dvd_d (d : ℕ) (α : Fin 6 → ℕ) : tupleGcd d α ∣ d := by
  dsimp only [tupleGcd]
  exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)))))

private lemma tupleGcd_dvd_apply (d : ℕ) (α : Fin 6 → ℕ) (i : Fin 6) : tupleGcd d α ∣ α i := by
  dsimp only [tupleGcd]
  fin_cases i
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))))
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
        (Nat.gcd_dvd_right _ _))))
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_right _ _))
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

private lemma dvd_tupleGcd {k d : ℕ} {α : Fin 6 → ℕ} (hd : k ∣ d) (hα : ∀ i : Fin 6, k ∣ α i) :
    k ∣ tupleGcd d α := by
  dsimp only [tupleGcd]
  exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd
    (Nat.dvd_gcd hd (hα 0)) (hα 1)) (hα 2)) (hα 3)) (hα 4)) (hα 5)

private lemma tupleGcd_perm (d : ℕ) (α : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 6)) :
    tupleGcd d (α ∘ σ) = tupleGcd d α :=
  Nat.dvd_antisymm
    (dvd_tupleGcd (tupleGcd_dvd_d d _) fun i ↦ by
      have h := tupleGcd_dvd_apply d (α ∘ σ) (σ.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h)
    (dvd_tupleGcd (tupleGcd_dvd_d d _) fun i ↦ tupleGcd_dvd_apply d α (σ i))

private lemma tupleGcd_scale {d t : ℕ} (hcop : Nat.Coprime t d) (α : Fin 6 → ℕ) :
    tupleGcd d (scaleTuple d t α) = tupleGcd d α := by
  apply Nat.dvd_antisymm
  · refine dvd_tupleGcd (tupleGcd_dvd_d d _) fun i ↦ ?_
    set g := tupleGcd d (scaleTuple d t α)
    have hgd : g ∣ d := tupleGcd_dvd_d d _
    have hgi : g ∣ (t * α i) % d := tupleGcd_dvd_apply d _ i
    have hti : g ∣ t * α i := by
      have h1 : (t * α i) % d + d * ((t * α i) / d) = t * α i := Nat.mod_add_div _ _
      rw [← h1]; exact dvd_add hgi (dvd_mul_of_dvd_left hgd _)
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.coprime_dvd_left hgd hcop.symm) hti
  · refine dvd_tupleGcd (tupleGcd_dvd_d d _) fun i ↦ ?_
    set g := tupleGcd d α
    have hgd : g ∣ d := tupleGcd_dvd_d d _
    have hgi : g ∣ α i := tupleGcd_dvd_apply d _ i
    have hti : g ∣ t * α i := dvd_mul_of_dvd_right hgi t
    have h1 : (t * α i) % d + d * ((t * α i) / d) = t * α i := Nat.mod_add_div _ _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hgd _)).mp (h1.symm ▸ hti)

/-- **PRIMITIVE REDUCTION THEOREM (`primitivize_shiodaHodge`)**:
For any `d ≥ 3` and opposite-pair-free `IsShiodaHodgeGeneral 2 d α` 6-tuple, dividing by
`c = tupleGcd d α` yields `m = d / c`, `α' i = α i / c` satisfying:
`c ∣ d`, `3 ≤ m`, `d = c * m`, `α = c · α'`, `IsShiodaHodgeGeneral 2 m α'`, opposite-pair-free,
and **primitive** (`tupleGcd m α' = 1`)! -/
theorem primitivize_shiodaHodge {d : ℕ} (hd : 3 ≤ d) {α : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 d α) (hopp : ∀ i j : Fin 6, α i + α j ≠ d) :
    let c := tupleGcd d α
    let m := d / c
    let α' : Fin 6 → ℕ := fun i ↦ α i / c
    1 ≤ c ∧ 3 ≤ m ∧ d = c * m ∧ (∀ i : Fin 6, α i = c * α' i) ∧
    IsShiodaHodgeGeneral 2 m α' ∧ (∀ i j : Fin 6, α' i + α' j ≠ m) ∧ tupleGcd m α' = 1 := by
  intro c m α'
  have hcd : c ∣ d := tupleGcd_dvd_d d α
  have hca : ∀ i : Fin 6, c ∣ α i := tupleGcd_dvd_apply d α
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ by
    have hd0 : d = 0 := by rw [h0, zero_dvd_iff] at hcd; exact hcd
    omega
  have hd_eq : d = c * m := (Nat.mul_div_cancel' hcd).symm
  have hα_eq : ∀ i : Fin 6, α i = c * α' i := fun i ↦ (Nat.mul_div_cancel' (hca i)).symm
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have hc_ge : d ≤ c := by rw [hd_eq]; nlinarith
    have hle := Nat.le_of_dvd (by have := (hα.1 0).1; omega) (hca 0)
    have hlt0 := (hα.1 0).2
    omega
  have hrng' : ∀ i : Fin 6, 1 ≤ α' i ∧ α' i ≤ m - 1 := fun i ↦ by
    have h1 := (hα.1 i).1; have h2 := (hα.1 i).2; have heq := hα_eq i
    have hpos : 1 ≤ α' i := by
      by_contra h0; have : α' i = 0 := by omega
      rw [this, mul_zero] at heq; omega
    have hhi : α' i < m := by
      by_contra hge
      have hge' : m ≤ α' i := by omega
      have hmul : d ≤ α i := by rw [hd_eq, heq]; exact Nat.mul_le_mul_left c hge'
      omega
    omega
  have hopp' : ∀ i j : Fin 6, α' i + α' j ≠ m := fun i j h ↦ by
    apply hopp i j
    rw [hα_eq i, hα_eq j, ← mul_add, h, ← hd_eq]
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by omega
    have h0 : α' 0 = 1 := by have := hrng' 0; omega
    exact hopp' 0 0 (by omega)
  have hsh' : IsShiodaHodgeGeneral 2 m α' := by
    refine ⟨hrng', fun u hu1 hum hucop ↦ ?_⟩
    obtain ⟨t, ht_cop, ht_mod⟩ := exists_coprime_lift hc_pos (by omega : 1 ≤ m) hucop
    have hsum := shiodaHodgeGeneral_forall_coprime (by omega : 2 ≤ d) hα (hd_eq ▸ ht_cop)
    have hterm : ∀ i : Fin 6, (t * α i) % d = c * ((u * α' i) % m) := fun i ↦ by
      rw [hα_eq i, hd_eq, ← mul_assoc, mul_comm t c, mul_assoc, Nat.mul_mod_mul_left,
        Nat.mul_mod t, ht_mod, ← Nat.mul_mod u]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.mul_sum, hd_eq] at hsum
    have h3 : c * (3 * m) = 3 * (c * m) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) (hsum.trans h3.symm)
  have hprim : tupleGcd m α' = 1 := by
    set g := tupleGcd m α'
    have hgd : g ∣ m := tupleGcd_dvd_d m α'
    have hga : ∀ i : Fin 6, g ∣ α' i := tupleGcd_dvd_apply m α'
    have hcg_d : c * g ∣ d := by rw [hd_eq]; exact Nat.mul_dvd_mul_left c hgd
    have hcg_a : ∀ i : Fin 6, c * g ∣ α i := fun i ↦ by
      rw [hα_eq i]; exact Nat.mul_dvd_mul_left c (hga i)
    have hle := Nat.le_of_dvd (by omega : 0 < c) (dvd_tupleGcd hcg_d hcg_a)
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 ↦ by
      have : m = 0 := by rw [h0, zero_dvd_iff] at hgd; exact hgd
      omega
    nlinarith
  exact ⟨hc_pos, hm_ge3, hd_eq, hα_eq, hsh', hopp', hprim⟩

end SymmetryGaloisAndDivisorPullback

-- === SECTION 2: Canonical Sorted + Galois Minimal Representative & Pruning Lemmas ===

section CanonicalRepresentativeAndPruning

/-- Carry sum for every `IsShiodaHodgeGeneral 2 d α` (`d ≥ 2`) and `Nat.Coprime t d`:
`∑ i, (t * α i) / d = 3 * (t - 1)`. -/
theorem shiodaHodge_carry_sum {d t : ℕ} (hd : 2 ≤ d) (ht1 : 1 ≤ t) (hcop : Nat.Coprime t d)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) :
    ∑ i : Fin 6, (t * α i) / d = 3 * (t - 1) := by
  have hsum1 := isShiodaHodgeGeneral_sum_eq hd hα
  have hsumt := shiodaHodgeGeneral_forall_coprime hd hα hcop
  have hdivmod : ∀ i : Fin 6, (t * α i) % d + d * ((t * α i) / d) = t * α i :=
    fun i ↦ Nat.mod_add_div _ _
  have htot : (∑ i : Fin 6, (t * α i) % d) + d * (∑ i : Fin 6, (t * α i) / d) =
      t * (∑ i : Fin 6, α i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hdivmod i
  rw [hsumt, hsum1] at htot
  have hsub : d * (∑ i : Fin 6, (t * α i) / d) = d * (3 * (t - 1)) := by
    have hmul : t * (3 * d) = 3 * d + d * (3 * (t - 1)) := by
      have : t = 1 + (t - 1) := by omega
      conv_lhs => rw [this]
      ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hsub

/-- In a sorted `1 ≤ α i ≤ d - 1` 6-tuple with `a₀ = α 0`, `(t * a_i) / d ≤ t - 1`. -/
private lemma mul_div_le_pred {d t a : ℕ} (ht : 1 ≤ t) (ha : a ≤ d - 1) (hd : 2 ≤ d) :
    (t * a) / d ≤ t - 1 := by
  have hlt : t * a < d * t := by
    have : a < d := by omega
    nlinarith
  have h2 : (t * a) / d < t := Nat.div_lt_of_lt_mul hlt
  omega

/-- Helper: pure `Nat` involution weight function (`hdeltaNat`) for `mode ∈ {0, 1, 2}`. -/
def hdeltaNat (mode half third twoThird a : Nat) : Nat :=
  bif Nat.beq mode 1 then
    bif Nat.beq (Nat.mod a 2) 0 then 1
    else bif Nat.ble half a then 0 else 2
  else bif Nat.beq mode 2 then
    match Nat.mod a 3 with
    | 0 => 2
    | 1 => bif Nat.ble twoThird a then 0 else 3
    | _ => bif Nat.ble third a then 1 else 4
  else 0

/-- Target sum for `mode` (`0 → 0`, `1 → 6`, `2 → 12`). -/
def hdTgtOf (mode : Nat) : Nat :=
  bif Nat.beq mode 1 then 6 else bif Nat.beq mode 2 then 12 else 0

/-- Single-term upper bound for `mode` (`0 → 0`, `1 → 2`, `2 → 4`). -/
def hdMaxOf (mode : Nat) : Nat :=
  bif Nat.beq mode 1 then 2 else bif Nat.beq mode 2 then 4 else 0

/-- Soundness condition for `mode` (`mode = 1`: `4 ∣ d`; `mode = 2`: `3 ∣ d` and `gcd(d/3+1, d) = 1`). -/
def ModeSound (d mode : ℕ) : Prop :=
  mode = 0 ∨ (mode = 1 ∧ 4 ∣ d) ∨ (mode = 2 ∧ 3 ∣ d ∧ Nat.Coprime (d / 3 + 1) d)

private lemma hdeltaNat_le_max (mode half third twoThird a : ℕ) :
    hdeltaNat mode half third twoThird a ≤ hdMaxOf mode := by
  unfold hdeltaNat hdMaxOf
  by_cases h1 : mode = 1
  · subst h1
    change (bif Nat.beq (a % 2) 0 then 1 else bif Nat.ble half a then 0 else 2) ≤ 2
    cases Nat.beq (a % 2) 0
    · cases Nat.ble half a <;> simp
    · simp
  · by_cases h2 : mode = 2
    · subst h2
      change (match a % 3 with
        | 0 => 2
        | 1 => bif Nat.ble twoThird a then 0 else 3
        | _ => bif Nat.ble third a then 1 else 4) ≤ 4
      have hm : a % 3 < 3 := Nat.mod_lt a (by omega)
      set r := a % 3
      interval_cases r
      · simp
      · cases Nat.ble twoThird a <;> simp
      · cases Nat.ble third a <;> simp
    · have hb1 : Nat.beq mode 1 = false := nat_beq_false.mpr h1
      have hb2 : Nat.beq mode 2 = false := nat_beq_false.mpr h2
      simp [hb1, hb2]

/-- Involution sum theorem for `mode ∈ {0, 1, 2}`: when `ModeSound d mode`,
`∑ i, hdeltaNat mode (d/2) (d/3) (2*(d/3)) (α i) = hdTgtOf mode`. -/
theorem shiodaHodge_hdelta_sum {d mode : ℕ} (hd : 3 ≤ d) (hmode : ModeSound d mode)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) :
    ∑ i : Fin 6, hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α i) = hdTgtOf mode := by
  rcases hmode with rfl | ⟨rfl, h4⟩ | ⟨rfl, h3, hcop3⟩
  · simp [hdeltaNat, hdTgtOf]
  · obtain ⟨k, rfl⟩ := h4
    have hk : 1 ≤ k := by omega
    have hhalf : 4 * k / 2 = 2 * k := by omega
    have hcop_t : Nat.Coprime (2 * k + 1) (4 * k) := by
      rw [Nat.Coprime]
      have hd1 : Nat.gcd (2 * k + 1) (4 * k) ∣ 2 * (2 * k + 1) - 4 * k :=
        Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
      have heq : 2 * (2 * k + 1) - 4 * k = 2 := by omega
      rw [heq] at hd1
      have hodd : ¬ 2 ∣ (2 * k + 1) := by omega
      have hle := Nat.le_of_dvd (by omega) hd1
      have hpos : 1 ≤ Nat.gcd (2 * k + 1) (4 * k) := Nat.gcd_pos_of_pos_left _ (by omega)
      by_contra hne
      have h2 : Nat.gcd (2 * k + 1) (4 * k) = 2 := by omega
      have hdv := Nat.gcd_dvd_left (2 * k + 1) (4 * k)
      rw [h2] at hdv
      exact hodd hdv
    have hsum1 := isShiodaHodgeGeneral_sum_eq (by omega) hα
    have hsumt := hα.2 (2 * k + 1) (by omega) (by omega) hcop_t
    have hpt : ∀ i : Fin 6, ((2 * k + 1) * α i) % (4 * k) + 2 * k =
        α i + 2 * k * hdeltaNat 1 (4 * k / 2) (4 * k / 3) (2 * (4 * k / 3)) (α i) := by
      intro i
      have hi1 := (hα.1 i).1; have hi2 := (hα.1 i).2
      have hdiv2 : α i = 2 * (α i / 2) + α i % 2 := (Nat.div_add_mod (α i) 2).symm
      rw [hhalf]
      change ((2 * k + 1) * α i) % (4 * k) + 2 * k =
        α i + 2 * k * (bif Nat.beq (α i % 2) 0 then 1 else bif Nat.ble (2 * k) (α i) then 0 else 2)
      by_cases hev : α i % 2 = 0
      · have hb : Nat.beq (α i % 2) 0 = true := nat_beq_true.mpr hev
        rw [hb, Bool.cond_true]
        have heq : (2 * k + 1) * α i = α i + (α i / 2) * (4 * k) := by nlinarith
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hb : Nat.beq (α i % 2) 0 = false := nat_beq_false.mpr hev
        have hrem1 : α i % 2 = 1 := by omega
        rw [hb, Bool.cond_false]
        by_cases hge : 2 * k ≤ α i
        · have hbl : Nat.ble (2 * k) (α i) = true := Nat.ble_eq.mpr hge
          rw [hbl, Bool.cond_true]
          have heq : (2 * k + 1) * α i = (α i - 2 * k) + (α i / 2 + 1) * (4 * k) := by
            have h1 : α i - 2 * k + 2 * k = α i := Nat.sub_add_cancel hge
            nlinarith
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        · have hbl : Nat.ble (2 * k) (α i) = false := by
            cases h : Nat.ble (2 * k) (α i)
            · rfl
            · exact absurd (Nat.ble_eq.mp h) hge
          rw [hbl, Bool.cond_false]
          have heq : (2 * k + 1) * α i = (α i + 2 * k) + (α i / 2) * (4 * k) := by nlinarith
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have htot : (∑ i : Fin 6, ((2 * k + 1) * α i) % (4 * k)) + 12 * k =
        (∑ i : Fin 6, α i) + 2 * k *
          ∑ i : Fin 6, hdeltaNat 1 (4 * k / 2) (4 * k / 3) (2 * (4 * k / 3)) (α i) := by
      have h12 : 12 * k = ∑ _i : Fin 6, 2 * k := by simp; ring
      rw [h12, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    rw [hsumt, hsum1] at htot
    change _ = 6
    have : 2 * k * ∑ i : Fin 6, hdeltaNat 1 (4 * k / 2) (4 * k / 3) (2 * (4 * k / 3)) (α i) =
        2 * k * 6 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k) this
  · obtain ⟨k, rfl⟩ := h3
    have hk : 1 ≤ k := by omega
    have hthird : 3 * k / 3 = k := by omega
    have hcop_t : Nat.Coprime (k + 1) (3 * k) := by rwa [hthird] at hcop3
    have hsum1 := isShiodaHodgeGeneral_sum_eq (by omega) hα
    have hsumt : ∑ i : Fin 6, ((k + 1) * α i) % (3 * k) = 3 * (3 * k) :=
      shiodaHodgeGeneral_forall_coprime (by omega) hα hcop_t
    have hpt : ∀ i : Fin 6, ((k + 1) * α i) % (3 * k) + 2 * k =
        α i + k * hdeltaNat 2 (3 * k / 2) (3 * k / 3) (2 * (3 * k / 3)) (α i) := by
      intro i
      have hi1 := (hα.1 i).1; have hi2 := (hα.1 i).2
      rw [hthird]
      change ((k + 1) * α i) % (3 * k) + 2 * k = α i + k * (match α i % 3 with
        | 0 => 2
        | 1 => bif Nat.ble (2 * k) (α i) then 0 else 3
        | _ => bif Nat.ble k (α i) then 1 else 4)
      have hm : α i % 3 < 3 := Nat.mod_lt (α i) (by omega)
      have hq : α i = 3 * (α i / 3) + α i % 3 := (Nat.div_add_mod (α i) 3).symm
      set r := α i % 3
      interval_cases r
      · have heq : (k + 1) * α i = α i + (α i / 3) * (3 * k) := by nlinarith
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; simp; omega
      · by_cases hge : 2 * k ≤ α i
        · have hbl : Nat.ble (2 * k) (α i) = true := Nat.ble_eq.mpr hge
          simp only [hbl, Bool.cond_true]
          have h1 : α i - 2 * k + 2 * k = α i := Nat.sub_add_cancel hge
          have heq : (k + 1) * α i = (α i - 2 * k) + (α i / 3 + 1) * (3 * k) := by nlinarith
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        · have hbl : Nat.ble (2 * k) (α i) = false := by
            cases h : Nat.ble (2 * k) (α i)
            · rfl
            · exact absurd (Nat.ble_eq.mp h) hge
          simp only [hbl, Bool.cond_false]
          have heq : (k + 1) * α i = (α i + k) + (α i / 3) * (3 * k) := by nlinarith
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases hge : k ≤ α i
        · have hbl : Nat.ble k (α i) = true := Nat.ble_eq.mpr hge
          simp only [hbl, Bool.cond_true]
          have h1 : α i - k + k = α i := Nat.sub_add_cancel hge
          have heq : (k + 1) * α i = (α i - k) + (α i / 3 + 1) * (3 * k) := by nlinarith
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        · have hbl : Nat.ble k (α i) = false := by
            cases h : Nat.ble k (α i)
            · rfl
            · exact absurd (Nat.ble_eq.mp h) hge
          simp only [hbl, Bool.cond_false]
          have heq : (k + 1) * α i = (α i + 2 * k) + (α i / 3) * (3 * k) := by nlinarith
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have htot : (∑ i : Fin 6, ((k + 1) * α i) % (3 * k)) + 12 * k =
        (∑ i : Fin 6, α i) + k *
          ∑ i : Fin 6, hdeltaNat 2 (3 * k / 2) (3 * k / 3) (2 * (3 * k / 3)) (α i) := by
      have h12 : 12 * k = ∑ _i : Fin 6, 2 * k := by simp; ring
      rw [h12, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    rw [hsumt, hsum1] at htot
    change _ = 12
    have : k * ∑ i : Fin 6, hdeltaNat 2 (3 * k / 2) (3 * k / 3) (2 * (3 * k / 3)) (α i) =
        k * 12 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) this

/-- **CANONICAL SORTED + GALOIS `(a₀, a₁)` LEXICOGRAPHICALLY MINIMAL REPRESENTATIVE THEOREM
(`exists_canonical_galois_rep`)**:
For every `d ≥ 3` and primitive, opposite-pair-free `IsShiodaHodgeGeneral 2 d α` 6-tuple, there
exist `Nat.Coprime t d` and `σ : Equiv.Perm (Fin 6)` such that `β := (scaleTuple d t α) ∘ σ`:
1. Is sorted (`Monotone β`),
2. Is `IsShiodaHodgeGeneral 2 d β`, opposite-pair-free (`∀ i j, β i + β j ≠ d`), and primitive,
3. For `g := β 0`, satisfies `1 ≤ g`, `g ≤ d / 2`, `g ∣ d`, and `∀ i : Fin 6, g ≤ Nat.gcd (β i) d`,
4. When `β 0 = 1`, for every `k, j : Fin 6` (`j ≠ k`) and every `s` satisfying `(s * β k) % d = 1`,
   `β 1 ≤ (s * β j) % d`! -/
theorem exists_canonical_galois_rep {d : ℕ} (hd : 3 ≤ d) {α : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 d α) (hopp : ∀ i j : Fin 6, α i + α j ≠ d)
    (hprim : tupleGcd d α = 1) :
    ∃ (t : ℕ) (σ : Equiv.Perm (Fin 6)), Nat.Coprime t d ∧
      let β := (scaleTuple d t α) ∘ σ
      Monotone β ∧ IsShiodaHodgeGeneral 2 d β ∧ (∀ i j : Fin 6, β i + β j ≠ d) ∧
      tupleGcd d β = 1 ∧ 1 ≤ β 0 ∧ β 0 ≤ d / 2 ∧ β 0 ∣ d ∧
      (∀ i : Fin 6, β 0 ≤ Nat.gcd (β i) d) ∧
      (β 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * β k) % d = 1 →
        β 1 ≤ (s * β j) % d) := by
  let U : Finset ℕ := (Finset.Ioo 0 d).filter (fun t ↦ Nat.Coprime t d)
  have hU_ne : U.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, Nat.coprime_one_left d⟩⟩
  let key : ℕ → ℕ := fun t ↦
    let f := (scaleTuple d t α) ∘ Tuple.sort (scaleTuple d t α)
    f 0 * d + f 1
  obtain ⟨t, htU, ht_min⟩ := Finset.exists_min_image U key hU_ne
  have ht_cop : Nat.Coprime t d := (Finset.mem_filter.mp htU).2
  let σ : Equiv.Perm (Fin 6) := Tuple.sort (scaleTuple d t α)
  let β : Fin 6 → ℕ := (scaleTuple d t α) ∘ σ
  have hmono : Monotone β := Tuple.monotone_sort (scaleTuple d t α)
  have hβ_sh : IsShiodaHodgeGeneral 2 d β := isShiodaHodgeGeneral_perm σ
    (isShiodaHodgeGeneral_scale (by omega) ht_cop hα)
  have hβ_opp : ∀ i j : Fin 6, β i + β j ≠ d := by
    intro i j hij
    have hsum0 : (t * (α (σ i) + α (σ j))) % d = 0 := by
      rw [mul_add, Nat.add_mod]; change (β i + β j) % d = 0; rw [hij, Nat.mod_self]
    have hdvd : d ∣ α (σ i) + α (σ j) :=
      Nat.Coprime.dvd_of_dvd_mul_left ht_cop.symm (Nat.dvd_of_mod_eq_zero hsum0)
    have h1 := (hα.1 (σ i)).1; have h2 := (hα.1 (σ i)).2
    have h3 := (hα.1 (σ j)).1; have h4 := (hα.1 (σ j)).2
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have hq0 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      by_contra hne
      have hq2 : 2 ≤ q := by omega
      have hmul : 2 * d ≤ d * q := by nlinarith
      omega
    rw [hq1, mul_one] at hq; exact hopp (σ i) (σ j) hq
  have hβ_prim : tupleGcd d β = 1 := by
    rw [tupleGcd_perm, tupleGcd_scale ht_cop, hprim]
  -- Main minimality lemma: for every coprime s, β 0 ≤ (sort(s·β)) 0, and if equal then β 1 ≤ …
  have hmin_scale : ∀ s : ℕ, Nat.Coprime s d →
      let γ := (scaleTuple d s β) ∘ Tuple.sort (scaleTuple d s β)
      β 0 * d + β 1 ≤ γ 0 * d + γ 1 := by
    intro s hscop
    set s' := (s * t) % d
    have hs'_cop : Nat.Coprime s' d := by
      rw [Nat.Coprime, ← Nat.gcd_rec d (s * t), Nat.gcd_comm]; exact hscop.mul_left ht_cop
    have hs'_lt : s' < d := Nat.mod_lt _ (by omega)
    have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hs'_cop; omega
    have hs'_mem : s' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hs'_pos, hs'_lt⟩, hs'_cop⟩
    have hle := ht_min s' hs'_mem
    -- `scaleTuple d s β` and `scaleTuple d s' α` have the same multiset (up to permutation)!
    have heq_f : scaleTuple d s β = (scaleTuple d s' α) ∘ σ := by
      ext i; dsimp only [scaleTuple, β, Function.comp_apply, s']
      exact mul_mul_mod_eq d s t (α (σ i))
    have hsort_eq : (scaleTuple d s β) ∘ Tuple.sort (scaleTuple d s β) =
        (scaleTuple d s' α) ∘ Tuple.sort (scaleTuple d s' α) := by
      have hp1 : List.Perm (toList6 ((scaleTuple d s β) ∘ Tuple.sort (scaleTuple d s β)))
          (toList6 ((scaleTuple d s' α) ∘ Tuple.sort (scaleTuple d s' α))) := by
        refine (toList6_perm_comp _).trans ?_
        rw [heq_f]
        exact (toList6_perm_comp σ).trans (toList6_perm_comp _).symm
      have hpw : ∀ f : Fin 6 → ℕ, Monotone f → List.Pairwise (· ≤ ·) (toList6 f) := fun f hf ↦ by
        simp only [toList6, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const,
          and_true]
        exact ⟨⟨hf (by decide : (0 : Fin 6) ≤ 1), hf (by decide : (0 : Fin 6) ≤ 2),
          hf (by decide : (0 : Fin 6) ≤ 3), hf (by decide : (0 : Fin 6) ≤ 4),
          hf (by decide : (0 : Fin 6) ≤ 5)⟩,
          ⟨hf (by decide : (1 : Fin 6) ≤ 2), hf (by decide : (1 : Fin 6) ≤ 3),
          hf (by decide : (1 : Fin 6) ≤ 4), hf (by decide : (1 : Fin 6) ≤ 5)⟩,
          ⟨hf (by decide : (2 : Fin 6) ≤ 3), hf (by decide : (2 : Fin 6) ≤ 4),
          hf (by decide : (2 : Fin 6) ≤ 5)⟩,
          ⟨hf (by decide : (3 : Fin 6) ≤ 4), hf (by decide : (3 : Fin 6) ≤ 5)⟩,
          hf (by decide : (4 : Fin 6) ≤ 5)⟩
      have heql := hp1.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (hpw _ (Tuple.monotone_sort _)) (hpw _ (Tuple.monotone_sort _))
      ext i
      have hget := congrArg (fun l ↦ l.getD i.val 0) heql
      fin_cases i <;> simpa [toList6] using hget
    simpa only [key, hsort_eq, β, σ] using hle
  have hβ0_le_gcd : ∀ i : Fin 6, β 0 ≤ Nat.gcd (β i) d := by
    intro i
    set g' := Nat.gcd (β i) d
    have hg'_pos : 1 ≤ g' := Nat.gcd_pos_of_pos_left d (by have := (hβ_sh.1 i).1; omega)
    have hg'_dvd_d : g' ∣ d := Nat.gcd_dvd_right (β i) d
    have hg'_dvd_b : g' ∣ β i := Nat.gcd_dvd_left (β i) d
    set m' := d / g'
    set u' := β i / g'
    have hd_eq : d = g' * m' := (Nat.mul_div_cancel' hg'_dvd_d).symm
    have hb_eq : β i = g' * u' := (Nat.mul_div_cancel' hg'_dvd_b).symm
    have hm'_ge2 : 2 ≤ m' := by
      by_contra hlt
      have : d ≤ g' := by rw [hd_eq]; nlinarith
      have hle := Nat.le_of_dvd (by have := (hβ_sh.1 i).1; omega) hg'_dvd_b
      have := (hβ_sh.1 i).2; omega
    have hu'_cop : Nat.Coprime u' m' := by
      have h1 : g' * Nat.gcd u' m' = g' := by
        rw [← Nat.gcd_mul_left, ← hb_eq, ← hd_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g') (h1.trans (mul_one g').symm)
    obtain ⟨s0, _, _, hs0_cop, hs0_inv⟩ := exists_mod_inv hm'_ge2 hu'_cop
    obtain ⟨s, hs_cop, hs_mod⟩ := exists_coprime_lift hg'_pos (by omega : 1 ≤ m') hs0_cop
    have hs_cop_d : Nat.Coprime s d := hd_eq ▸ hs_cop
    have hhit : (s * β i) % d = g' := by
      rw [hb_eq, hd_eq, ← mul_assoc, mul_comm s g', mul_assoc, Nat.mul_mod_mul_left,
        Nat.mul_mod s, hs_mod, ← Nat.mul_mod s0, hs0_inv, mul_one]
    have hle := hmin_scale s hs_cop_d
    set γ := (scaleTuple d s β) ∘ Tuple.sort (scaleTuple d s β)
    have hγ0_le : γ 0 ≤ g' := by
      let j := (Tuple.sort (scaleTuple d s β)).symm i
      have h1 : γ 0 ≤ γ j := Tuple.monotone_sort _ (Fin.zero_le j)
      have h2 : γ j = g' := by
        dsimp only [γ, j, Function.comp_apply, scaleTuple]
        rw [Equiv.apply_symm_apply]; exact hhit
      omega
    have hγ1_lt : γ 1 < d := by
      have h1 : 1 ≤ γ 1 ∧ γ 1 ≤ d - 1 :=
        (isShiodaHodgeGeneral_perm (Tuple.sort (scaleTuple d s β))
          (isShiodaHodgeGeneral_scale (by omega) hs_cop_d hβ_sh)).1 1
      omega
    have hβ1_lt : β 1 < d := by have := (hβ_sh.1 1).2; omega
    by_contra hgt
    have : g' + 1 ≤ β 0 := by omega
    nlinarith
  have hβ0_dvd : β 0 ∣ d := by
    have h1 := hβ0_le_gcd 0
    have h2 : Nat.gcd (β 0) d ≤ β 0 := Nat.gcd_le_left d (by have := (hβ_sh.1 0).1; omega)
    have heq : Nat.gcd (β 0) d = β 0 := le_antisymm h2 h1
    rw [← heq]; exact Nat.gcd_dvd_right _ _
  have hβ0_le_half : β 0 ≤ d / 2 := by
    have hsum := isShiodaHodgeGeneral_sum_eq (by omega) hβ_sh
    have hle : ∀ i : Fin 6, β 0 ≤ β i := fun i ↦ hmono (Fin.zero_le i)
    simp only [Fin.sum_univ_six] at hsum
    have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    omega
  have hlex1 : β 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * β k) % d = 1 →
      β 1 ≤ (s * β j) % d := by
    intro h0 k j s hjk hsk
    have hscop : Nat.Coprime s d := coprime_of_mul_mod_eq_one hsk
    have hle := hmin_scale s hscop
    set γ := (scaleTuple d s β) ∘ Tuple.sort (scaleTuple d s β)
    have hle' : β 0 * d + β 1 ≤ γ 0 * d + γ 1 := hle
    have hγ_sh := isShiodaHodgeGeneral_perm (Tuple.sort (scaleTuple d s β))
      (isShiodaHodgeGeneral_scale (by omega) hscop hβ_sh)
    let τ := Tuple.sort (scaleTuple d s β)
    let k' := τ.symm k
    let j' := τ.symm j
    have hkj' : j' ≠ k' := fun heq ↦ hjk (τ.symm.injective heq)
    have hγk' : γ k' = 1 := by
      dsimp only [γ, k', Function.comp_apply, scaleTuple]; rw [Equiv.apply_symm_apply]; exact hsk
    have hγj' : γ j' = (s * β j) % d := by
      dsimp only [γ, j', Function.comp_apply, scaleTuple]; rw [Equiv.apply_symm_apply]
    have hγ0 : γ 0 = 1 := by
      have h1 : 1 ≤ γ 0 := (hγ_sh.1 0).1
      have h2 : γ 0 ≤ γ k' := Tuple.monotone_sort _ (Fin.zero_le k')
      omega
    have hγ1_le : γ 1 ≤ (s * β j) % d := by
      rw [← hγj']
      by_cases hj0 : j' = 0
      · rw [hj0] at hkj' ⊢
        have hk_ge1 : (1 : Fin 6) ≤ k' := by
          have hk0 : k'.val ≠ 0 := fun h0' ↦ hkj' (Fin.ext h0').symm
          exact Fin.le_def.mpr (by change 1 ≤ k'.val; omega)
        have h1 : γ 1 ≤ γ k' := Tuple.monotone_sort _ hk_ge1
        have h2 : 1 ≤ γ 0 := (hγ_sh.1 0).1
        omega
      · have hj_ge1 : (1 : Fin 6) ≤ j' := by
          have hj0' : j'.val ≠ 0 := fun h0' ↦ hj0 (Fin.ext h0')
          exact Fin.le_def.mpr (by change 1 ≤ j'.val; omega)
        exact Tuple.monotone_sort _ hj_ge1
    rw [h0, hγ0] at hle'
    omega
  exact ⟨t, σ, ht_cop, hmono, hβ_sh, hβ_opp, hβ_prim, (hβ_sh.1 0).1, hβ0_le_half, hβ0_dvd,
    hβ0_le_gcd, hlex1⟩

end CanonicalRepresentativeAndPruning

-- === SECTION 3: Pure Kernel Pruned Generator, Structural Completeness & Closure Verifier ===

section PrunedCanonicalGeneratorAndSoundness

/-- Kuyruk-özyinelemeli `Nat` döngüsü (`lo + n` üzerinden `0..rem-1`). -/
def natLoop (lo : Nat) (step : Nat → List Tuple6 → List Tuple6) :
    Nat → List Tuple6 → List Tuple6
  | 0, acc => acc
  | n + 1, acc => natLoop lo step n (step (Nat.add lo n) acc)

private lemma mem_natLoop_of_mem {lo : Nat} {step : Nat → List Tuple6 → List Tuple6}
    (hmono : ∀ k acc x, x ∈ acc → x ∈ step k acc) :
    ∀ rem acc x, x ∈ acc → x ∈ natLoop lo step rem acc
  | 0, _, _, hx => hx
  | n + 1, acc, x, hx => mem_natLoop_of_mem hmono n (step (Nat.add lo n) acc) x (hmono _ acc x hx)

private lemma mem_natLoop_of_hit {lo : Nat} {step : Nat → List Tuple6 → List Tuple6}
    (hmono : ∀ k acc x, x ∈ acc → x ∈ step k acc)
    {a : Nat} {x : Tuple6} (hhit : ∀ acc, x ∈ step a acc) :
    ∀ rem acc, lo ≤ a → a < lo + rem → x ∈ natLoop lo step rem acc
  | 0, _, h1, h2 => by omega
  | n + 1, acc, h1, h2 => by
      dsimp only [natLoop]
      by_cases heq : a = lo + n
      · rw [heq] at hhit
        exact mem_natLoop_of_mem hmono n _ x (hhit acc)
      · exact mem_natLoop_of_hit hmono hhit n (step (Nat.add lo n) acc) h1 (by omega)

private lemma mem_cond_true {α : Type*} {x : α} {b : Bool} {t f : List α}
    (hb : b = true) (ht : x ∈ t) : x ∈ (bif b then t else f) := by
  rw [hb]; exact ht

private lemma mem_cond_false {α : Type*} {x : α} {b : Bool} {t f : List α}
    (hb : b = false) (hf : x ∈ f) : x ∈ (bif b then t else f) := by
  rw [hb]; exact hf

private lemma mem_cond_both {α : Type*} {x : α} {b : Bool} {t f : List α}
    (ht : x ∈ t) (hf : x ∈ f) : x ∈ (bif b then t else f) := by
  cases b <;> assumption

private lemma mem_natLoop_mono {lo rem : Nat} {step : Nat → List Tuple6 → List Tuple6}
    {acc : List Tuple6} {x : Tuple6} (hx : x ∈ acc)
    (hmono : ∀ k acc x, x ∈ acc → x ∈ step k acc) : x ∈ natLoop lo step rem acc :=
  mem_natLoop_of_mem hmono rem acc x hx

private lemma bool_cond_true_eq {b c : Bool} (hb : b = true) (hc : c = true) :
    (bif b then c else false) = true := by
  rw [hb, hc]; rfl

def natMin (a b : Nat) : Nat := bif Nat.ble a b then a else b
def natMax (a b : Nat) : Nat := bif Nat.ble a b then b else a

private lemma natMin_eq (a b : Nat) : natMin a b = min a b := by
  dsimp only [natMin]
  cases h : Nat.ble a b
  · have hgt : b < a := by
      have : ¬ a ≤ b := fun hle ↦ by rw [Nat.ble_eq.mpr hle] at h; cases h
      omega
    simp [Nat.min_eq_right (le_of_lt hgt)]
  · simp [Nat.min_eq_left (Nat.ble_eq.mp h)]

private lemma natMax_eq (a b : Nat) : natMax a b = max a b := by
  dsimp only [natMax]
  cases h : Nat.ble a b
  · have hgt : b < a := by
      have : ¬ a ≤ b := fun hle ↦ by rw [Nat.ble_eq.mpr hle] at h; cases h
      omega
    simp [Nat.max_eq_left (le_of_lt hgt)]
  · simp [Nat.max_eq_right (Nat.ble_eq.mp h)]

/-- Does `a` have a divisor in the list `ms`? (`g > 1` fast `gcd(a, d) ≥ g` test). -/
def okDivs (a : Nat) : List Nat → Bool
  | [] => false
  | m :: ms => bif Nat.beq (Nat.mod a m) 0 then true else okDivs a ms

/-- Test whether a `6`-tuple is primitive with respect to the primes `ps`. -/
def isPrimList (a0 a1 a2 a3 a4 a5 : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    bif Nat.beq (Nat.mod a0 p) 0 then
    bif Nat.beq (Nat.mod a1 p) 0 then
    bif Nat.beq (Nat.mod a2 p) 0 then
    bif Nat.beq (Nat.mod a3 p) 0 then
    bif Nat.beq (Nat.mod a4 p) 0 then
    bif Nat.beq (Nat.mod a5 p) 0 then false
    else isPrimList a0 a1 a2 a3 a4 a5 ps
    else isPrimList a0 a1 a2 a3 a4 a5 ps
    else isPrimList a0 a1 a2 a3 a4 a5 ps
    else isPrimList a0 a1 a2 a3 a4 a5 ps
    else isPrimList a0 a1 a2 a3 a4 a5 ps
    else isPrimList a0 a1 a2 a3 a4 a5 ps

/-- `U` birim listesi üzerinde saf `Nat` Shioda–Hodge `∑ (t * a_i) % d == 3 * d` testi. -/
def isHodgeBool (d d3 a0 a1 a2 a3 a4 a5 : Nat) : List Nat → Bool
  | [] => true
  | t :: ts =>
    let s := Nat.add (Nat.add (Nat.add (Nat.mod (Nat.mul t a0) d) (Nat.mod (Nat.mul t a1) d))
              (Nat.add (Nat.mod (Nat.mul t a2) d) (Nat.mod (Nat.mul t a3) d)))
              (Nat.add (Nat.mod (Nat.mul t a4) d) (Nat.mod (Nat.mul t a5) d))
    bif Nat.beq s d3 then isHodgeBool d d3 a0 a1 a2 a3 a4 a5 ts else false

/-- `k = 3` carry range and `W₃(t) = t*s3 - d*c3 ∈ [d+2, 3d-2]` test for a single `t`. -/
def check1Carry (d d2 d3m2 t tgt s3 c3 lo4 hi4 lo5 hi5 : Nat) : Bool :=
  let qlo := Nat.add (Nat.div (Nat.mul t lo4) d) (Nat.div (Nat.mul t lo5) d)
  bif Nat.ble (Nat.add c3 qlo) tgt then
    let qhi := Nat.add (Nat.div (Nat.mul t hi4) d) (Nat.div (Nat.mul t hi5) d)
    bif Nat.ble tgt (Nat.add c3 qhi) then
      let w3 := Nat.sub (Nat.mul t s3) (Nat.mul d c3)
      bif Nat.ble d2 w3 then Nat.ble w3 d3m2 else false
    else false
  else false

/-- `k = 3` zero-`Nat.mod` carry + `W₃` test for the remaining `Urest` units. -/
def checkA3Rest (d d2 d3m2 a0 a1 a2 a3 s3 lo4 hi4 lo5 hi5 : Nat) : List Nat → Bool
  | [] => true
  | t :: ts =>
    let c3 := Nat.add (Nat.add (Nat.div (Nat.mul t a0) d) (Nat.div (Nat.mul t a1) d))
              (Nat.add (Nat.div (Nat.mul t a2) d) (Nat.div (Nat.mul t a3) d))
    let tgt := Nat.mul 3 (Nat.sub t 1)
    bif check1Carry d d2 d3m2 t tgt s3 c3 lo4 hi4 lo5 hi5 then
      checkA3Rest d d2 d3m2 a0 a1 a2 a3 s3 lo4 hi4 lo5 hi5 ts
    else false

/-- Unified pure `Nat` pruned canonical Shioda–Hodge generator (in the interval `[lo1, hi1]`):
uses `g = 1` Galois inverse-sieving when `useInv = true`, and `g > 1` `okDivs` sieving when
`useDivs = true`; its completeness is structurally proved with `0` Python dependency
(`mem_genRange_of_canonical`). -/
def genRange (d g t1 t2 t3 t4 mode lo1 hi1 : Nat) (useInv useDivs : Bool)
    (invFn : Nat → Nat) (ms ps U Urest : List Nat) : List Tuple6 :=
  let dm1 := Nat.sub d 1
  let d2 := Nat.add d 2
  let d2x := Nat.mul 2 d
  let d3 := Nat.mul 3 d
  let d3m2 := Nat.sub d3 2
  let tgt1 := Nat.mul 3 (Nat.sub t1 1)
  let tgt2 := Nat.mul 3 (Nat.sub t2 1)
  let tgt3 := Nat.mul 3 (Nat.sub t3 1)
  let tgt4 := Nat.mul 3 (Nat.sub t4 1)
  let half := Nat.div d 2
  let third := Nat.div d 3
  let twoThird := Nat.mul 2 third
  let hdTgt := hdTgtOf mode
  let hdMax := hdMaxOf mode
  let hd0 := hdeltaNat mode half third twoThird g
  let q0_1 := Nat.div (Nat.mul t1 g) d
  let q0_2 := Nat.div (Nat.mul t2 g) d
  let q0_3 := Nat.div (Nat.mul t3 g) d
  let q0_4 := Nat.div (Nat.mul t4 g) d
  let step1 : Nat → List Tuple6 → List Tuple6 := fun a1 acc1 ↦
    bif (bif useDivs then okDivs a1 ms else true) then
    bif Nat.beq (Nat.add a1 g) d then acc1 else
    let i1 := bif useInv then invFn a1 else 0
    bif (bif Nat.beq i1 0 then true else Nat.ble a1 i1) then
    let q1_1 := Nat.div (Nat.mul t1 a1) d
    let c1_1 := Nat.add q0_1 q1_1
    bif Nat.ble (Nat.add c1_1 (Nat.mul 4 q1_1)) tgt1 then
    bif Nat.ble tgt1 (Nat.add c1_1 (Nat.mul 4 (Nat.sub t1 1))) then
    let q1_2 := Nat.div (Nat.mul t2 a1) d
    let c1_2 := Nat.add q0_2 q1_2
    bif Nat.ble (Nat.add c1_2 (Nat.mul 4 q1_2)) tgt2 then
    bif Nat.ble tgt2 (Nat.add c1_2 (Nat.mul 4 (Nat.sub t2 1))) then
    let q1_3 := Nat.div (Nat.mul t3 a1) d
    let c1_3 := Nat.add q0_3 q1_3
    bif Nat.ble (Nat.add c1_3 (Nat.mul 4 q1_3)) tgt3 then
    bif Nat.ble tgt3 (Nat.add c1_3 (Nat.mul 4 (Nat.sub t3 1))) then
    let q1_4 := Nat.div (Nat.mul t4 a1) d
    let c1_4 := Nat.add q0_4 q1_4
    let hd1 := Nat.add hd0 (hdeltaNat mode half third twoThird a1)
    let s1 := Nat.add g a1
    let lo2 := natMax a1 (Nat.sub (Nat.sub d3 s1) (Nat.mul 3 dm1))
    let hi2 := natMin dm1 (Nat.div (Nat.sub d3 s1) 4)
    bif Nat.ble lo2 hi2 then
      let step2 : Nat → List Tuple6 → List Tuple6 := fun a2 acc2 ↦
        bif (bif useDivs then okDivs a2 ms else true) then
        bif Nat.beq (Nat.add a2 g) d then acc2 else
        bif Nat.beq (Nat.add a2 a1) d then acc2 else
        bif (bif Nat.beq i1 0 then true else Nat.ble a1 (Nat.mod (Nat.mul i1 a2) d)) then
        let i2 := bif useInv then invFn a2 else 0
        bif (bif Nat.beq i2 0 then true else
              bif Nat.ble a1 i2 then Nat.ble a1 (Nat.mod (Nat.mul i2 a1) d) else false) then
        let q2_1 := Nat.div (Nat.mul t1 a2) d
        let c2_1 := Nat.add c1_1 q2_1
        bif Nat.ble (Nat.add c2_1 (Nat.mul 3 q2_1)) tgt1 then
        bif Nat.ble tgt1 (Nat.add c2_1 (Nat.mul 3 (Nat.sub t1 1))) then
        let q2_2 := Nat.div (Nat.mul t2 a2) d
        let c2_2 := Nat.add c1_2 q2_2
        bif Nat.ble (Nat.add c2_2 (Nat.mul 3 q2_2)) tgt2 then
        bif Nat.ble tgt2 (Nat.add c2_2 (Nat.mul 3 (Nat.sub t2 1))) then
        let q2_3 := Nat.div (Nat.mul t3 a2) d
        let c2_3 := Nat.add c1_3 q2_3
        bif Nat.ble (Nat.add c2_3 (Nat.mul 3 q2_3)) tgt3 then
        bif Nat.ble tgt3 (Nat.add c2_3 (Nat.mul 3 (Nat.sub t3 1))) then
        let q2_4 := Nat.div (Nat.mul t4 a2) d
        let c2_4 := Nat.add c1_4 q2_4
        bif Nat.ble (Nat.add c2_4 (Nat.mul 3 q2_4)) tgt4 then
        bif Nat.ble tgt4 (Nat.add c2_4 (Nat.mul 3 (Nat.sub t4 1))) then
        let hd2 := Nat.add hd1 (hdeltaNat mode half third twoThird a2)
        bif Nat.ble hd2 hdTgt then
        bif Nat.ble hdTgt (Nat.add hd2 (Nat.mul 3 hdMax)) then
        let s2 := Nat.add s1 a2
        let lo3 := natMax a2 (Nat.sub (Nat.sub d3 s2) (Nat.mul 2 dm1))
        let hi3 := natMin dm1 (Nat.div (Nat.sub d3 s2) 3)
        bif Nat.ble lo3 hi3 then
          let step3 : Nat → List Tuple6 → List Tuple6 := fun a3 acc3 ↦
            bif (bif useDivs then okDivs a3 ms else true) then
            bif Nat.beq (Nat.add a3 g) d then acc3 else
            bif Nat.beq (Nat.add a3 a1) d then acc3 else
            bif Nat.beq (Nat.add a3 a2) d then acc3 else
            bif (bif Nat.beq i1 0 then true else Nat.ble a1 (Nat.mod (Nat.mul i1 a3) d)) then
            bif (bif Nat.beq i2 0 then true else Nat.ble a1 (Nat.mod (Nat.mul i2 a3) d)) then
            let s3 := Nat.add s2 a3
            bif Nat.beq s3 d2x then acc3 else
            let q3_1 := Nat.div (Nat.mul t1 a3) d
            let c3_1 := Nat.add c2_1 q3_1
            bif Nat.ble (Nat.add c3_1 (Nat.mul 2 q3_1)) tgt1 then
            bif Nat.ble tgt1 (Nat.add c3_1 (Nat.mul 2 (Nat.sub t1 1))) then
            let q3_2 := Nat.div (Nat.mul t2 a3) d
            let c3_2 := Nat.add c2_2 q3_2
            bif Nat.ble (Nat.add c3_2 (Nat.mul 2 q3_2)) tgt2 then
            bif Nat.ble tgt2 (Nat.add c3_2 (Nat.mul 2 (Nat.sub t2 1))) then
            let q3_3 := Nat.div (Nat.mul t3 a3) d
            let c3_3 := Nat.add c2_3 q3_3
            bif Nat.ble (Nat.add c3_3 (Nat.mul 2 q3_3)) tgt3 then
            bif Nat.ble tgt3 (Nat.add c3_3 (Nat.mul 2 (Nat.sub t3 1))) then
            let q3_4 := Nat.div (Nat.mul t4 a3) d
            let c3_4 := Nat.add c2_4 q3_4
            bif Nat.ble (Nat.add c3_4 (Nat.mul 2 q3_4)) tgt4 then
            bif Nat.ble tgt4 (Nat.add c3_4 (Nat.mul 2 (Nat.sub t4 1))) then
            let hd3 := Nat.add hd2 (hdeltaNat mode half third twoThird a3)
            bif Nat.ble hd3 hdTgt then
            bif Nat.ble hdTgt (Nat.add hd3 (Nat.mul 2 hdMax)) then
            let remS := Nat.sub d3 s3
            let lo4 := natMax a3 (Nat.sub remS dm1)
            let hi4 := natMin dm1 (Nat.div remS 2)
            bif Nat.ble lo4 hi4 then
            let lo5 := Nat.div (Nat.add remS 1) 2
            let hi5 := natMin dm1 (Nat.sub remS a3)
            bif check1Carry d d2 d3m2 t1 tgt1 s3 c3_1 lo4 hi4 lo5 hi5 then
            bif check1Carry d d2 d3m2 t2 tgt2 s3 c3_2 lo4 hi4 lo5 hi5 then
            bif check1Carry d d2 d3m2 t3 tgt3 s3 c3_3 lo4 hi4 lo5 hi5 then
            bif check1Carry d d2 d3m2 t4 tgt4 s3 c3_4 lo4 hi4 lo5 hi5 then
            let i3 := bif useInv then invFn a3 else 0
            bif (bif Nat.beq i3 0 then true else
                  bif Nat.ble a1 i3 then
                    bif Nat.ble a1 (Nat.mod (Nat.mul i3 a1) d) then
                      Nat.ble a1 (Nat.mod (Nat.mul i3 a2) d) else false
                  else false) then
            bif checkA3Rest d d2 d3m2 g a1 a2 a3 s3 lo4 hi4 lo5 hi5 Urest then
              let r1 := Nat.sub tgt1 c3_1
              let r2 := Nat.sub tgt2 c3_2
              let r3 := Nat.sub tgt3 c3_3
              let r4 := Nat.sub tgt4 c3_4
              let step4 : Nat → List Tuple6 → List Tuple6 := fun a4 acc4 ↦
                let a5 := Nat.sub remS a4
                bif Nat.beq (Nat.add (Nat.div (Nat.mul t1 a4) d)
                      (Nat.div (Nat.mul t1 a5) d)) r1 then
                bif Nat.beq (Nat.add (Nat.div (Nat.mul t2 a4) d)
                      (Nat.div (Nat.mul t2 a5) d)) r2 then
                bif Nat.beq (Nat.add (Nat.div (Nat.mul t3 a4) d)
                      (Nat.div (Nat.mul t3 a5) d)) r3 then
                bif Nat.beq (Nat.add (Nat.div (Nat.mul t4 a4) d)
                      (Nat.div (Nat.mul t4 a5) d)) r4 then
                bif Nat.beq (Nat.add (Nat.add hd3 (hdeltaNat mode half third twoThird a4))
                      (hdeltaNat mode half third twoThird a5)) hdTgt then
                bif (bif useDivs then okDivs a4 ms else true) then
                bif (bif useDivs then okDivs a5 ms else true) then
                bif Nat.beq (Nat.add a4 a5) d then acc4 else
                bif Nat.beq (Nat.add a4 g) d then acc4 else
                bif Nat.beq (Nat.add a4 a1) d then acc4 else
                bif Nat.beq (Nat.add a4 a2) d then acc4 else
                bif Nat.beq (Nat.add a4 a3) d then acc4 else
                bif Nat.beq (Nat.add a5 g) d then acc4 else
                bif Nat.beq (Nat.add a5 a1) d then acc4 else
                bif Nat.beq (Nat.add a5 a2) d then acc4 else
                bif Nat.beq (Nat.add a5 a3) d then acc4 else
                bif (bif Nat.beq i1 0 then true else
                      bif Nat.ble a1 (Nat.mod (Nat.mul i1 a4) d) then
                        Nat.ble a1 (Nat.mod (Nat.mul i1 a5) d) else false) then
                bif isPrimList g a1 a2 a3 a4 a5 ps then
                  bif isHodgeBool d d3 g a1 a2 a3 a4 a5 U then
                    (g, a1, a2, a3, a4, a5) :: acc4
                  else acc4
                else acc4 else acc4 else acc4 else acc4 else acc4 else acc4 else acc4 else acc4
                else acc4
              natLoop lo4 step4 (Nat.sub (Nat.add hi4 1) lo4) acc3
            else acc3 else acc3 else acc3 else acc3 else acc3 else acc3 else acc3 else acc3
            else acc3 else acc3 else acc3 else acc3 else acc3 else acc3 else acc3 else acc3
            else acc3 else acc3 else acc3 else acc3
          natLoop lo3 step3 (Nat.sub (Nat.add hi3 1) lo3) acc2
        else acc2 else acc2 else acc2 else acc2 else acc2 else acc2 else acc2 else acc2
        else acc2 else acc2 else acc2 else acc2 else acc2 else acc2
      natLoop lo2 step2 (Nat.sub (Nat.add hi2 1) lo2) acc1
    else acc1 else acc1 else acc1 else acc1 else acc1 else acc1 else acc1 else acc1 else acc1
  bif Nat.ble lo1 hi1 then natLoop lo1 step1 (Nat.sub (Nat.add hi1 1) lo1) [] else []

/-- Inverse-table soundness: if `invFn a ≠ 0`, then `(invFn a * a) % d = 1`. -/
def InvSound (d : ℕ) (invFn : ℕ → ℕ) : Prop :=
  ∀ a < d, invFn a ≠ 0 → (invFn a * a) % d = 1

/-- Divisor-filter soundness: if `1 ≤ a < d` and `g ≤ gcd(a, d)`, then `okDivs a ms = true`. -/
def DivsSound (d g : ℕ) (ms : List ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a < d → g ≤ Nat.gcd a d → okDivs a ms = true

/-- Half-units list soundness. -/
def UnitsHalfSound (d : ℕ) (U : List ℕ) : Prop :=
  (∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d) ∧
  (∀ t : ℕ, 2 ≤ t → t ≤ d / 2 → Nat.Coprime t d → t ∈ U)

private lemma invSound_zero (d : ℕ) : InvSound d (fun _ ↦ 0) :=
  fun _ _ h ↦ absurd rfl h

private lemma invSound_of_check (d : ℕ) (invFn : ℕ → ℕ)
    (h : (List.range d).all (fun a ↦ Nat.beq (invFn a) 0 ||
      Nat.beq (Nat.mod (Nat.mul (invFn a) a) d) 1) = true) : InvSound d invFn := by
  intro a ha hne
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [Bool.or_eq_true, nat_beq_true] at h1
  rcases h1 with h0 | h1
  · exact absurd h0 hne
  · exact h1

private lemma okDivs_of_dvd {a b : ℕ} (h : b ∣ a) :
    ∀ ms : List ℕ, okDivs b ms = true → okDivs a ms = true
  | [], h0 => by cases h0
  | m :: ms, h0 => by
      dsimp only [okDivs] at h0 ⊢
      cases hb : Nat.beq (Nat.mod b m) 0
      · rw [hb] at h0; simp only [Bool.cond_false] at h0
        cases ha : Nat.beq (Nat.mod a m) 0 <;> simp [okDivs_of_dvd h ms h0]
      · have hmb : m ∣ b := Nat.dvd_of_mod_eq_zero (nat_beq_true.mp hb)
        have hma : Nat.mod a m = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans hmb h)
        rw [nat_beq_true.mpr hma]; rfl

private lemma divsSound_of_check (d g : ℕ) (ms : List ℕ)
    (h : (List.range d).all (fun k ↦ Nat.beq k 0 || !Nat.beq (Nat.mod d k) 0 ||
      Nat.blt k g || okDivs k ms) = true) : DivsSound d g ms := by
  intro a ha1 had hg
  set k := Nat.gcd a d
  have hk_lt : k < d := lt_of_le_of_lt (Nat.gcd_le_left d (by omega)) had
  have hk_pos : 1 ≤ k := Nat.gcd_pos_of_pos_left d (by omega)
  have hk_dvd_d : d % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a d)
  have h1 := List.all_eq_true.mp h k (List.mem_range.mpr hk_lt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_true,
    nat_beq_false, Nat.blt_eq] at h1
  rcases h1 with ((h0 | hnd) | hlt) | hok
  · omega
  · exact absurd hk_dvd_d hnd
  · omega
  · exact okDivs_of_dvd (Nat.gcd_dvd_left a d) ms hok

private lemma isPrimList_of_tupleGcd {d : ℕ} {α : Fin 6 → ℕ} (hprim : tupleGcd d α = 1)
    {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d) :
    isPrimList (α 0) (α 1) (α 2) (α 3) (α 4) (α 5) ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hp := hps p (List.mem_cons_self ..)
      have hrest := ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
      dsimp only [isPrimList]
      change (bif Nat.beq (α 0 % p) 0 then
        bif Nat.beq (α 1 % p) 0 then
          bif Nat.beq (α 2 % p) 0 then
            bif Nat.beq (α 3 % p) 0 then
              bif Nat.beq (α 4 % p) 0 then
                bif Nat.beq (α 5 % p) 0 then false else _
              else _ else _ else _ else _ else _) = true
      by_cases h0 : α 0 % p = 0
      · rw [nat_beq_true.mpr h0, Bool.cond_true]
        by_cases h1 : α 1 % p = 0
        · rw [nat_beq_true.mpr h1, Bool.cond_true]
          by_cases h2 : α 2 % p = 0
          · rw [nat_beq_true.mpr h2, Bool.cond_true]
            by_cases h3 : α 3 % p = 0
            · rw [nat_beq_true.mpr h3, Bool.cond_true]
              by_cases h4 : α 4 % p = 0
              · rw [nat_beq_true.mpr h4, Bool.cond_true]
                by_cases h5 : α 5 % p = 0
                · exfalso
                  have hdvd : p ∣ tupleGcd d α := dvd_tupleGcd hp.2 fun i ↦ by
                    fin_cases i <;> exact Nat.dvd_of_mod_eq_zero ‹_›
                  rw [hprim] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
                · rw [nat_beq_false.mpr h5, Bool.cond_false]; exact hrest
              · rw [nat_beq_false.mpr h4, Bool.cond_false]; exact hrest
            · rw [nat_beq_false.mpr h3, Bool.cond_false]; exact hrest
          · rw [nat_beq_false.mpr h2, Bool.cond_false]; exact hrest
        · rw [nat_beq_false.mpr h1, Bool.cond_false]; exact hrest
      · rw [nat_beq_false.mpr h0, Bool.cond_false]; exact hrest

private lemma isHodgeBool_of_shioda {d : ℕ} (hd : 2 ≤ d) {α : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 d α) :
    ∀ U : List ℕ, (∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d) →
      isHodgeBool d (3 * d) (α 0) (α 1) (α 2) (α 3) (α 4) (α 5) U = true
  | [], _ => rfl
  | t :: ts, hU => by
      have ht := hU t (List.mem_cons_self ..)
      have hs := hα.2 t ht.1 ht.2.1 ht.2.2
      rw [Fin.sum_univ_six] at hs
      dsimp only [isHodgeBool]
      have heq : Nat.add (Nat.add (Nat.add (Nat.mod (Nat.mul t (α 0)) d)
          (Nat.mod (Nat.mul t (α 1)) d))
          (Nat.add (Nat.mod (Nat.mul t (α 2)) d) (Nat.mod (Nat.mul t (α 3)) d)))
          (Nat.add (Nat.mod (Nat.mul t (α 4)) d) (Nat.mod (Nat.mul t (α 5)) d)) = 3 * d := by
        change (((t * α 0) % d + (t * α 1) % d) + ((t * α 2) % d + (t * α 3) % d)) +
          ((t * α 4) % d + (t * α 5) % d) = 3 * d
        omega
      rw [nat_beq_true.mpr heq, Bool.cond_true]
      exact isHodgeBool_of_shioda hd hα ts (fun s hs' ↦ hU s (List.mem_cons_of_mem t hs'))

private lemma check1Carry_of_shioda {d t : ℕ} (hd : 3 ≤ d) (ht1 : 1 ≤ t) (htd : t < d)
    (hcop : Nat.Coprime t d) {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α)
    (hmono : Monotone α) :
    let s3 := α 0 + α 1 + α 2 + α 3
    let c3 := (t * α 0) / d + (t * α 1) / d + (t * α 2) / d + (t * α 3) / d
    let remS := 3 * d - s3
    let lo4 := natMax (α 3) (remS - (d - 1))
    let hi4 := natMin (d - 1) (remS / 2)
    let lo5 := (remS + 1) / 2
    let hi5 := natMin (d - 1) (remS - α 3)
    check1Carry d (d + 2) (3 * d - 2) t (3 * (t - 1)) s3 c3 lo4 hi4 lo5 hi5 = true := by
  intro s3 c3 remS lo4 hi4 lo5 hi5
  have hsum1 := isShiodaHodgeGeneral_sum_eq (by omega) hα
  have hsumt : ∑ i : Fin 6, (t * α i) % d = 3 * d := hα.2 t ht1 htd hcop
  have hcar := shiodaHodge_carry_sum (by omega) ht1 hcop hα
  rw [Fin.sum_univ_six] at hsum1 hsumt hcar
  have hr4 := hα.1 4; have hr5 := hα.1 5
  have h34 : α 3 ≤ α 4 := hmono (by decide)
  have h45 : α 4 ≤ α 5 := hmono (by decide)
  have hrem : α 4 + α 5 = remS := by dsimp only [remS, s3]; omega
  have hlo4 : lo4 ≤ α 4 := by dsimp only [lo4]; rw [natMax_eq]; omega
  have hhi4 : α 4 ≤ hi4 := by dsimp only [hi4]; rw [natMin_eq]; omega
  have hlo5 : lo5 ≤ α 5 := by dsimp only [lo5]; omega
  have hhi5 : α 5 ≤ hi5 := by dsimp only [hi5]; rw [natMin_eq]; omega
  have hqlo : (t * lo4) / d + (t * lo5) / d ≤ (t * α 4) / d + (t * α 5) / d :=
    Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_left t hlo4))
      (Nat.div_le_div_right (Nat.mul_le_mul_left t hlo5))
  have hqhi : (t * α 4) / d + (t * α 5) / d ≤ (t * hi4) / d + (t * hi5) / d :=
    Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_left t hhi4))
      (Nat.div_le_div_right (Nat.mul_le_mul_left t hhi5))
  have h1 : c3 + ((t * lo4) / d + (t * lo5) / d) ≤ 3 * (t - 1) := by dsimp only [c3]; omega
  have h2 : 3 * (t - 1) ≤ c3 + ((t * hi4) / d + (t * hi5) / d) := by dsimp only [c3]; omega
  have hw3_eq : t * s3 - d * c3 =
      (t * α 0) % d + (t * α 1) % d + (t * α 2) % d + (t * α 3) % d := by
    have d0 := Nat.mod_add_div (t * α 0) d; have d1 := Nat.mod_add_div (t * α 1) d
    have d2 := Nat.mod_add_div (t * α 2) d; have d3 := Nat.mod_add_div (t * α 3) d
    have hmul : t * s3 =
        ((t * α 0) % d + (t * α 1) % d + (t * α 2) % d + (t * α 3) % d) + d * c3 := by
      dsimp only [s3, c3]; nlinarith
    omega
  have hm4 := mul_mod_bounds hr4.1 (by omega) hcop
  have hm5 := mul_mod_bounds hr5.1 (by omega) hcop
  have h3 : d + 2 ≤ t * s3 - d * c3 := by rw [hw3_eq]; omega
  have h4 : t * s3 - d * c3 ≤ 3 * d - 2 := by rw [hw3_eq]; omega
  dsimp only [check1Carry]
  change (bif Nat.ble (c3 + ((t * lo4) / d + (t * lo5) / d)) (3 * (t - 1)) then
    bif Nat.ble (3 * (t - 1)) (c3 + ((t * hi4) / d + (t * hi5) / d)) then
      bif Nat.ble (d + 2) (t * s3 - d * c3) then Nat.ble (t * s3 - d * c3) (3 * d - 2) else false
    else false else false) = true
  rw [Nat.ble_eq.mpr h1, Bool.cond_true, Nat.ble_eq.mpr h2, Bool.cond_true,
    Nat.ble_eq.mpr h3, Bool.cond_true, Nat.ble_eq.mpr h4]

private lemma checkA3Rest_of_shioda {d : ℕ} (hd : 3 ≤ d) {α : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 d α) (hmono : Monotone α) :
    ∀ Urest : List ℕ, (∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d) →
      let s3 := α 0 + α 1 + α 2 + α 3
      let remS := 3 * d - s3
      let lo4 := natMax (α 3) (remS - (d - 1))
      let hi4 := natMin (d - 1) (remS / 2)
      let lo5 := (remS + 1) / 2
      let hi5 := natMin (d - 1) (remS - α 3)
      checkA3Rest d (d + 2) (3 * d - 2) (α 0) (α 1) (α 2) (α 3) s3 lo4 hi4 lo5 hi5 Urest = true
  | [], _ => rfl
  | t :: ts, hU => by
      have ht := hU t (List.mem_cons_self ..)
      dsimp only [checkA3Rest]
      have h1 := check1Carry_of_shioda hd ht.1 ht.2.1 ht.2.2 hα hmono
      have hrew : Nat.add (Nat.add (Nat.div (Nat.mul t (α 0)) d) (Nat.div (Nat.mul t (α 1)) d))
          (Nat.add (Nat.div (Nat.mul t (α 2)) d) (Nat.div (Nat.mul t (α 3)) d)) =
          (t * α 0) / d + (t * α 1) / d + (t * α 2) / d + (t * α 3) / d := by
        change ((t * α 0) / d + (t * α 1) / d) + ((t * α 2) / d + (t * α 3) / d) = _; omega
      rw [hrew]
      change (bif check1Carry d (d + 2) (3 * d - 2) t (3 * (t - 1)) _ _ _ _ _ _ then _
        else false) = true
      rw [h1, Bool.cond_true]
      exact checkA3Rest_of_shioda hd hα hmono ts (fun s hs ↦ hU s (List.mem_cons_of_mem t hs))

/-- **STRUCTURAL COMPLETENESS THEOREM FOR THE GENERATOR (`mem_genRange_of_canonical`)**:
Every sorted, primitive, opposite-pair-free, and `(a₀, a₁)` lexicographically minimal canonical
`IsShiodaHodgeGeneral 2 d α` 6-tuple (`α 0 = g`, `lo1 ≤ α 1 ≤ hi1`) is **necessarily an element**
of the list produced by the pure Lean generator `genRange`! -/
theorem mem_genRange_of_canonical {d g t1 t2 t3 t4 mode lo1 hi1 : ℕ}
    {useInv useDivs : Bool} {invFn : ℕ → ℕ} {ms ps U Urest : List ℕ}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hinv : useInv = true → g = 1 ∧ InvSound d invFn)
    (hdivs : useDivs = true → DivsSound d g ms)
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    {α : Fin 6 → ℕ}
    (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ d) (hprim : tupleGcd d α = 1)
    (hg0 : α 0 = g) (hgcd : ∀ i : Fin 6, g ≤ Nat.gcd (α i) d)
    (hlex1 : α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 →
      α 1 ≤ (s * α j) % d)
    (ha1_lo : lo1 ≤ α 1) (ha1_hi : α 1 ≤ hi1) :
    ofFin6 α ∈ genRange d g t1 t2 t3 t4 mode lo1 hi1 useInv useDivs invFn ms ps U Urest := by
  have hsum1 := isShiodaHodgeGeneral_sum_eq (by omega) hα
  simp only [Fin.sum_univ_six] at hsum1
  have hr0 := hα.1 0; have hr1 := hα.1 1; have hr2 := hα.1 2
  have hr3 := hα.1 3; have hr4 := hα.1 4; have hr5 := hα.1 5
  have h01 : α 0 ≤ α 1 := hmono (by decide); have h12 : α 1 ≤ α 2 := hmono (by decide)
  have h23 : α 2 ≤ α 3 := hmono (by decide); have h34 : α 3 ≤ α 4 := hmono (by decide)
  have h45 : α 4 ≤ α 5 := hmono (by decide)
  have hcar1 := shiodaHodge_carry_sum (by omega) ht1.1 ht1.2.2 hα
  have hcar2 := shiodaHodge_carry_sum (by omega) ht2.1 ht2.2.2 hα
  have hcar3 := shiodaHodge_carry_sum (by omega) ht3.1 ht3.2.2 hα
  have hcar4 := shiodaHodge_carry_sum (by omega) ht4.1 ht4.2.2 hα
  simp only [Fin.sum_univ_six] at hcar1 hcar2 hcar3 hcar4
  have hhd := shiodaHodge_hdelta_sum hd hmode hα
  simp only [Fin.sum_univ_six] at hhd
  have hhd_le : ∀ i : Fin 6,
      hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α i) ≤ hdMaxOf mode :=
    fun i ↦ hdeltaNat_le_max mode (d / 2) (d / 3) (2 * (d / 3)) (α i)
  have hokDiv : ∀ i : Fin 6, (bif useDivs then okDivs (α i) ms else true) = true := fun i ↦ by
    cases hu : useDivs
    · rfl
    · exact hdivs hu (α i) (hα.1 i).1 (by have := (hα.1 i).2; omega) (hgcd i)
  have hinv_ok : ∀ (k j : Fin 6), j ≠ k →
      let iv := bif useInv then invFn (α k) else 0
      (bif Nat.beq iv 0 then true else Nat.ble (α 1) ((iv * α j) % d)) = true := by
    intro k j hjk
    cases hu : useInv
    · rfl
    · dsimp only [Bool.cond_true]
      rcases hinv hu with ⟨hg1, hinvS⟩
      by_cases h0 : invFn (α k) = 0
      · rw [nat_beq_true.mpr h0]; rfl
      · rw [nat_beq_false.mpr h0, Bool.cond_false, Nat.ble_eq]
        have hklt : α k < d := by have := (hα.1 k).2; omega
        exact hlex1 (hg0.trans hg1) k j (invFn (α k)) hjk (hinvS (α k) hklt h0)
  have hinv_self0 : ∀ (k : Fin 6), k ≠ 0 →
      let iv := bif useInv then invFn (α k) else 0
      (bif Nat.beq iv 0 then true else Nat.ble (α 1) iv) = true := by
    intro k hk0
    cases hu : useInv
    · rfl
    · dsimp only [Bool.cond_true]
      rcases hinv hu with ⟨hg1, hinvS⟩
      by_cases h0 : invFn (α k) = 0
      · rw [nat_beq_true.mpr h0]; rfl
      · rw [nat_beq_false.mpr h0, Bool.cond_false, Nat.ble_eq]
        have hklt : α k < d := by have := (hα.1 k).2; omega
        have h1 := hlex1 (hg0.trans hg1) k 0 (invFn (α k)) hk0.symm (hinvS (α k) hklt h0)
        rw [hg0, hg1, mul_one] at h1
        have hlt : invFn (α k) % d ≤ invFn (α k) := Nat.mod_le _ _
        omega
  have hq_mono : ∀ (t : ℕ) (i j : Fin 6), i ≤ j → (t * α i) / d ≤ (t * α j) / d :=
    fun t i j hij ↦ Nat.div_le_div_right (Nat.mul_le_mul_left t (hmono hij))
  have hq_ub : ∀ (t : ℕ), 1 ≤ t → ∀ i : Fin 6, (t * α i) / d ≤ t - 1 :=
    fun t ht i ↦ mul_div_le_pred ht (hα.1 i).2 (by omega)
  -- Main `genRange` unfolding and 4-level `mem_natLoop_of_hit` application:
  unfold genRange
  have hlo1_hi1 : lo1 ≤ hi1 := le_trans ha1_lo ha1_hi
  rw [Nat.ble_eq.mpr hlo1_hi1, Bool.cond_true]
  refine mem_natLoop_of_hit ?_ ?_ (Nat.sub (Nat.add hi1 1) lo1) [] ha1_lo
    (by change α 1 < lo1 + (hi1 + 1 - lo1); omega)
  · -- Monotonicity of `step1`: every branch returns either `acc` or `natLoop` / `x :: acc`
    intro a1 acc1 x hx
    repeat
      first
      | exact hx
      | exact List.mem_cons_of_mem _ hx
      | refine mem_cond_both ?_ ?_
      | (apply mem_natLoop_mono hx; clear hx; intro _ _ _ hx)
  · -- `ofFin6 α` is captured inside `step1 (α 1) acc1`!
    intro acc1
    have hneq10 : Nat.beq (Nat.add (α 1) g) d = false :=
      nat_beq_false.mpr (by rw [← hg0]; exact hopp 1 0)
    have hok1 := hokDiv 1
    have hi1_ok := hinv_self0 1 (by decide)
    have h1a : (t1 * g) / d + (t1 * α 1) / d + 4 * ((t1 * α 1) / d) ≤ 3 * (t1 - 1) := by
      rw [← hg0]; have := hq_mono t1 1 2 (by decide); have := hq_mono t1 1 3 (by decide)
      have := hq_mono t1 1 4 (by decide); have := hq_mono t1 1 5 (by decide); omega
    have h1b : 3 * (t1 - 1) ≤ (t1 * g) / d + (t1 * α 1) / d + 4 * (t1 - 1) := by
      rw [← hg0]; have := hq_ub t1 ht1.1 2; have := hq_ub t1 ht1.1 3
      have := hq_ub t1 ht1.1 4; have := hq_ub t1 ht1.1 5; omega
    have h2a : (t2 * g) / d + (t2 * α 1) / d + 4 * ((t2 * α 1) / d) ≤ 3 * (t2 - 1) := by
      rw [← hg0]; have := hq_mono t2 1 2 (by decide); have := hq_mono t2 1 3 (by decide)
      have := hq_mono t2 1 4 (by decide); have := hq_mono t2 1 5 (by decide); omega
    have h2b : 3 * (t2 - 1) ≤ (t2 * g) / d + (t2 * α 1) / d + 4 * (t2 - 1) := by
      rw [← hg0]; have := hq_ub t2 ht2.1 2; have := hq_ub t2 ht2.1 3
      have := hq_ub t2 ht2.1 4; have := hq_ub t2 ht2.1 5; omega
    have h3a : (t3 * g) / d + (t3 * α 1) / d + 4 * ((t3 * α 1) / d) ≤ 3 * (t3 - 1) := by
      rw [← hg0]; have := hq_mono t3 1 2 (by decide); have := hq_mono t3 1 3 (by decide)
      have := hq_mono t3 1 4 (by decide); have := hq_mono t3 1 5 (by decide); omega
    have h3b : 3 * (t3 - 1) ≤ (t3 * g) / d + (t3 * α 1) / d + 4 * (t3 - 1) := by
      rw [← hg0]; have := hq_ub t3 ht3.1 2; have := hq_ub t3 ht3.1 3
      have := hq_ub t3 ht3.1 4; have := hq_ub t3 ht3.1 5; omega
    have ha2_lo : natMax (α 1) (3 * d - (g + α 1) - 3 * (d - 1)) ≤ α 2 := by
      rw [natMax_eq, ← hg0]; omega
    have ha2_hi : α 2 ≤ natMin (d - 1) ((3 * d - (g + α 1)) / 4) := by
      rw [natMin_eq, ← hg0]; omega
    have hlo2_hi2 : natMax (α 1) (3 * d - (g + α 1) - 3 * (d - 1)) ≤
        natMin (d - 1) ((3 * d - (g + α 1)) / 4) := le_trans ha2_lo ha2_hi
    dsimp only []
    refine mem_cond_true hok1 ?_
    refine mem_cond_false hneq10 ?_
    refine mem_cond_true hi1_ok ?_
    refine mem_cond_true (Nat.ble_eq.mpr h1a) ?_
    refine mem_cond_true (Nat.ble_eq.mpr h1b) ?_
    refine mem_cond_true (Nat.ble_eq.mpr h2a) ?_
    refine mem_cond_true (Nat.ble_eq.mpr h2b) ?_
    refine mem_cond_true (Nat.ble_eq.mpr h3a) ?_
    refine mem_cond_true (Nat.ble_eq.mpr h3b) ?_
    refine mem_cond_true (Nat.ble_eq.mpr hlo2_hi2) ?_
    refine mem_natLoop_of_hit ?_ ?_ _ acc1 ha2_lo
      (by change α 2 < natMax (α 1) (3 * d - (g + α 1) - 3 * (d - 1)) +
        (natMin (d - 1) ((3 * d - (g + α 1)) / 4) + 1 -
          natMax (α 1) (3 * d - (g + α 1) - 3 * (d - 1))); omega)
    · intro a2 acc2 x hx
      repeat
        first
        | exact hx
        | exact List.mem_cons_of_mem _ hx
        | refine mem_cond_both ?_ ?_
        | (apply mem_natLoop_mono hx; clear hx; intro _ _ _ hx)
    · intro acc2
      have hok2 := hokDiv 2
      have hneq20 : Nat.beq (Nat.add (α 2) g) d = false :=
        nat_beq_false.mpr (by rw [← hg0]; exact hopp 2 0)
      have hneq21 : Nat.beq (Nat.add (α 2) (α 1)) d = false :=
        nat_beq_false.mpr (hopp 2 1)
      have hi1_2 := hinv_ok 1 2 (by decide)
      have hi2_ok : (bif Nat.beq (bif useInv then invFn (α 2) else 0) 0 then true else
          bif Nat.ble (α 1) (bif useInv then invFn (α 2) else 0) then
            Nat.ble (α 1) (Nat.mod (Nat.mul (bif useInv then invFn (α 2) else 0) (α 1)) d)
          else false) = true := by
        have hA := hinv_self0 2 (by decide)
        have hB := hinv_ok 2 1 (by decide)
        dsimp only [] at hA hB
        cases hz : Nat.beq (bif useInv then invFn (α 2) else 0) 0
        · rw [Bool.cond_false]
          rw [hz, Bool.cond_false] at hA hB
          exact bool_cond_true_eq hA hB
        · rfl
      have h21a : (t1 * g) / d + (t1 * α 1) / d + (t1 * α 2) / d + 3 * ((t1 * α 2) / d) ≤
          3 * (t1 - 1) := by
        rw [← hg0]; have := hq_mono t1 2 3 (by decide); have := hq_mono t1 2 4 (by decide)
        have := hq_mono t1 2 5 (by decide); omega
      have h21b : 3 * (t1 - 1) ≤ (t1 * g) / d + (t1 * α 1) / d + (t1 * α 2) / d +
          3 * (t1 - 1) := by
        rw [← hg0]; have := hq_ub t1 ht1.1 3; have := hq_ub t1 ht1.1 4; have := hq_ub t1 ht1.1 5
        omega
      have h22a : (t2 * g) / d + (t2 * α 1) / d + (t2 * α 2) / d + 3 * ((t2 * α 2) / d) ≤
          3 * (t2 - 1) := by
        rw [← hg0]; have := hq_mono t2 2 3 (by decide); have := hq_mono t2 2 4 (by decide)
        have := hq_mono t2 2 5 (by decide); omega
      have h22b : 3 * (t2 - 1) ≤ (t2 * g) / d + (t2 * α 1) / d + (t2 * α 2) / d +
          3 * (t2 - 1) := by
        rw [← hg0]; have := hq_ub t2 ht2.1 3; have := hq_ub t2 ht2.1 4; have := hq_ub t2 ht2.1 5
        omega
      have h23a : (t3 * g) / d + (t3 * α 1) / d + (t3 * α 2) / d + 3 * ((t3 * α 2) / d) ≤
          3 * (t3 - 1) := by
        rw [← hg0]; have := hq_mono t3 2 3 (by decide); have := hq_mono t3 2 4 (by decide)
        have := hq_mono t3 2 5 (by decide); omega
      have h23b : 3 * (t3 - 1) ≤ (t3 * g) / d + (t3 * α 1) / d + (t3 * α 2) / d +
          3 * (t3 - 1) := by
        rw [← hg0]; have := hq_ub t3 ht3.1 3; have := hq_ub t3 ht3.1 4; have := hq_ub t3 ht3.1 5
        omega
      have h24a : (t4 * g) / d + (t4 * α 1) / d + (t4 * α 2) / d + 3 * ((t4 * α 2) / d) ≤
          3 * (t4 - 1) := by
        rw [← hg0]; have := hq_mono t4 2 3 (by decide); have := hq_mono t4 2 4 (by decide)
        have := hq_mono t4 2 5 (by decide); omega
      have h24b : 3 * (t4 - 1) ≤ (t4 * g) / d + (t4 * α 1) / d + (t4 * α 2) / d +
          3 * (t4 - 1) := by
        rw [← hg0]; have := hq_ub t4 ht4.1 3; have := hq_ub t4 ht4.1 4; have := hq_ub t4 ht4.1 5
        omega
      have hhd2a : hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) g +
          hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 1) +
          hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 2) ≤ hdTgtOf mode := by
        rw [← hg0]; omega
      have hhd2b : hdTgtOf mode ≤ hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) g +
          hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 1) +
          hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 2) + 3 * hdMaxOf mode := by
        rw [← hg0]; have := hhd_le 3; have := hhd_le 4; have := hhd_le 5; omega
      have ha3_lo : natMax (α 2) (3 * d - (g + α 1 + α 2) - 2 * (d - 1)) ≤ α 3 := by
        rw [natMax_eq, ← hg0]; omega
      have ha3_hi : α 3 ≤ natMin (d - 1) ((3 * d - (g + α 1 + α 2)) / 3) := by
        rw [natMin_eq, ← hg0]; omega
      have hlo3_hi3 : natMax (α 2) (3 * d - (g + α 1 + α 2) - 2 * (d - 1)) ≤
          natMin (d - 1) ((3 * d - (g + α 1 + α 2)) / 3) := le_trans ha3_lo ha3_hi
      refine mem_cond_true hok2 ?_
      refine mem_cond_false hneq20 ?_
      refine mem_cond_false hneq21 ?_
      refine mem_cond_true hi1_2 ?_
      refine mem_cond_true hi2_ok ?_
      refine mem_cond_true (Nat.ble_eq.mpr h21a) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h21b) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h22a) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h22b) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h23a) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h23b) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h24a) ?_
      refine mem_cond_true (Nat.ble_eq.mpr h24b) ?_
      refine mem_cond_true (Nat.ble_eq.mpr hhd2a) ?_
      refine mem_cond_true (Nat.ble_eq.mpr hhd2b) ?_
      refine mem_cond_true (Nat.ble_eq.mpr hlo3_hi3) ?_
      refine mem_natLoop_of_hit ?_ ?_ _ acc2 ha3_lo
        (by change α 3 < natMax (α 2) (3 * d - (g + α 1 + α 2) - 2 * (d - 1)) +
          (natMin (d - 1) ((3 * d - (g + α 1 + α 2)) / 3) + 1 -
            natMax (α 2) (3 * d - (g + α 1 + α 2) - 2 * (d - 1))); omega)
      · intro a3 acc3 x hx
        repeat
          first
          | exact hx
          | exact List.mem_cons_of_mem _ hx
          | refine mem_cond_both ?_ ?_
          | (apply mem_natLoop_mono hx; clear hx; intro _ _ _ hx)
      · intro acc3
        have hok3 := hokDiv 3
        have hneq30 : Nat.beq (Nat.add (α 3) g) d = false :=
          nat_beq_false.mpr (by rw [← hg0]; exact hopp 3 0)
        have hneq31 : Nat.beq (Nat.add (α 3) (α 1)) d = false :=
          nat_beq_false.mpr (hopp 3 1)
        have hneq32 : Nat.beq (Nat.add (α 3) (α 2)) d = false :=
          nat_beq_false.mpr (hopp 3 2)
        have hi1_3 := hinv_ok 1 3 (by decide)
        have hi2_3 := hinv_ok 2 3 (by decide)
        have hs3_ne : Nat.beq (Nat.add (Nat.add (Nat.add g (α 1)) (α 2)) (α 3))
            (Nat.mul 2 d) = false :=
          nat_beq_false.mpr fun h2d ↦ hopp 4 5 (by
            change g + α 1 + α 2 + α 3 = 2 * d at h2d; rw [← hg0] at h2d; omega)
        have h31a : (t1 * g) / d + (t1 * α 1) / d + (t1 * α 2) / d + (t1 * α 3) / d +
            2 * ((t1 * α 3) / d) ≤ 3 * (t1 - 1) := by
          rw [← hg0]; have := hq_mono t1 3 4 (by decide); have := hq_mono t1 3 5 (by decide); omega
        have h31b : 3 * (t1 - 1) ≤ (t1 * g) / d + (t1 * α 1) / d + (t1 * α 2) / d +
            (t1 * α 3) / d + 2 * (t1 - 1) := by
          rw [← hg0]; have := hq_ub t1 ht1.1 4; have := hq_ub t1 ht1.1 5; omega
        have h32a : (t2 * g) / d + (t2 * α 1) / d + (t2 * α 2) / d + (t2 * α 3) / d +
            2 * ((t2 * α 3) / d) ≤ 3 * (t2 - 1) := by
          rw [← hg0]; have := hq_mono t2 3 4 (by decide); have := hq_mono t2 3 5 (by decide); omega
        have h32b : 3 * (t2 - 1) ≤ (t2 * g) / d + (t2 * α 1) / d + (t2 * α 2) / d +
            (t2 * α 3) / d + 2 * (t2 - 1) := by
          rw [← hg0]; have := hq_ub t2 ht2.1 4; have := hq_ub t2 ht2.1 5; omega
        have h33a : (t3 * g) / d + (t3 * α 1) / d + (t3 * α 2) / d + (t3 * α 3) / d +
            2 * ((t3 * α 3) / d) ≤ 3 * (t3 - 1) := by
          rw [← hg0]; have := hq_mono t3 3 4 (by decide); have := hq_mono t3 3 5 (by decide); omega
        have h33b : 3 * (t3 - 1) ≤ (t3 * g) / d + (t3 * α 1) / d + (t3 * α 2) / d +
            (t3 * α 3) / d + 2 * (t3 - 1) := by
          rw [← hg0]; have := hq_ub t3 ht3.1 4; have := hq_ub t3 ht3.1 5; omega
        have h34a : (t4 * g) / d + (t4 * α 1) / d + (t4 * α 2) / d + (t4 * α 3) / d +
            2 * ((t4 * α 3) / d) ≤ 3 * (t4 - 1) := by
          rw [← hg0]; have := hq_mono t4 3 4 (by decide); have := hq_mono t4 3 5 (by decide); omega
        have h34b : 3 * (t4 - 1) ≤ (t4 * g) / d + (t4 * α 1) / d + (t4 * α 2) / d +
            (t4 * α 3) / d + 2 * (t4 - 1) := by
          rw [← hg0]; have := hq_ub t4 ht4.1 4; have := hq_ub t4 ht4.1 5; omega
        have hhd3a : hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) g +
            hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 1) +
            hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 2) +
            hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 3) ≤ hdTgtOf mode := by
          rw [← hg0]; omega
        have hhd3b : hdTgtOf mode ≤ hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) g +
            hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 1) +
            hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 2) +
            hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 3) + 2 * hdMaxOf mode := by
          rw [← hg0]; have := hhd_le 4; have := hhd_le 5; omega
        have ha4_lo : natMax (α 3) (3 * d - (g + α 1 + α 2 + α 3) - (d - 1)) ≤ α 4 := by
          rw [natMax_eq, ← hg0]; omega
        have ha4_hi : α 4 ≤ natMin (d - 1) ((3 * d - (g + α 1 + α 2 + α 3)) / 2) := by
          rw [natMin_eq, ← hg0]; omega
        have hlo4_hi4 : natMax (α 3) (3 * d - (g + α 1 + α 2 + α 3) - (d - 1)) ≤
            natMin (d - 1) ((3 * d - (g + α 1 + α 2 + α 3)) / 2) := le_trans ha4_lo ha4_hi
        have hc1_ok := check1Carry_of_shioda hd ht1.1 ht1.2.1 ht1.2.2 hα hmono
        have hc2_ok := check1Carry_of_shioda hd ht2.1 ht2.2.1 ht2.2.2 hα hmono
        have hc3_ok := check1Carry_of_shioda hd ht3.1 ht3.2.1 ht3.2.2 hα hmono
        have hc4_ok := check1Carry_of_shioda hd ht4.1 ht4.2.1 ht4.2.2 hα hmono
        have hrest_ok := checkA3Rest_of_shioda hd hα hmono Urest hUrest
        have hi3_ok : (bif Nat.beq (bif useInv then invFn (α 3) else 0) 0 then true else
            bif Nat.ble (α 1) (bif useInv then invFn (α 3) else 0) then
              bif Nat.ble (α 1)
                (Nat.mod (Nat.mul (bif useInv then invFn (α 3) else 0) (α 1)) d) then
                Nat.ble (α 1)
                  (Nat.mod (Nat.mul (bif useInv then invFn (α 3) else 0) (α 2)) d)
              else false else false) = true := by
          have hA := hinv_self0 3 (by decide)
          have hB := hinv_ok 3 1 (by decide)
          have hC := hinv_ok 3 2 (by decide)
          dsimp only [] at hA hB hC
          cases hz : Nat.beq (bif useInv then invFn (α 3) else 0) 0
          · rw [Bool.cond_false]
            rw [hz, Bool.cond_false] at hA hB hC
            exact bool_cond_true_eq hA (bool_cond_true_eq hB hC)
          · rfl
        rw [hg0] at hc1_ok hc2_ok hc3_ok hc4_ok hrest_ok
        refine mem_cond_true hok3 ?_
        refine mem_cond_false hneq30 ?_
        refine mem_cond_false hneq31 ?_
        refine mem_cond_false hneq32 ?_
        refine mem_cond_true hi1_3 ?_
        refine mem_cond_true hi2_3 ?_
        refine mem_cond_false hs3_ne ?_
        refine mem_cond_true (Nat.ble_eq.mpr h31a) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h31b) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h32a) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h32b) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h33a) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h33b) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h34a) ?_
        refine mem_cond_true (Nat.ble_eq.mpr h34b) ?_
        refine mem_cond_true (Nat.ble_eq.mpr hhd3a) ?_
        refine mem_cond_true (Nat.ble_eq.mpr hhd3b) ?_
        refine mem_cond_true (Nat.ble_eq.mpr hlo4_hi4) ?_
        refine mem_cond_true hc1_ok ?_
        refine mem_cond_true hc2_ok ?_
        refine mem_cond_true hc3_ok ?_
        refine mem_cond_true hc4_ok ?_
        refine mem_cond_true hi3_ok ?_
        refine mem_cond_true hrest_ok ?_
        refine mem_natLoop_of_hit ?_ ?_ _ acc3 ha4_lo
          (by change α 4 < natMax (α 3) (3 * d - (g + α 1 + α 2 + α 3) - (d - 1)) +
            (natMin (d - 1) ((3 * d - (g + α 1 + α 2 + α 3)) / 2) + 1 -
              natMax (α 3) (3 * d - (g + α 1 + α 2 + α 3) - (d - 1))); omega)
        · intro a4 acc4 x hx
          repeat
            first
            | exact hx
            | exact List.mem_cons_of_mem _ hx
            | (refine mem_cond_both ?_ ?_)
        · intro acc4
          have ha5_eq : 3 * d - (g + α 1 + α 2 + α 3) - α 4 = α 5 := by rw [← hg0]; omega
          have heq_r1 : (t1 * α 4) / d + (t1 * α 5) / d =
              3 * (t1 - 1) - ((t1 * g) / d + (t1 * α 1) / d + (t1 * α 2) / d + (t1 * α 3) / d) :=
            Nat.eq_sub_of_add_eq' (by rw [← hg0]; simpa only [add_assoc] using hcar1)
          have heq_r2 : (t2 * α 4) / d + (t2 * α 5) / d =
              3 * (t2 - 1) - ((t2 * g) / d + (t2 * α 1) / d + (t2 * α 2) / d + (t2 * α 3) / d) :=
            Nat.eq_sub_of_add_eq' (by rw [← hg0]; simpa only [add_assoc] using hcar2)
          have heq_r3 : (t3 * α 4) / d + (t3 * α 5) / d =
              3 * (t3 - 1) - ((t3 * g) / d + (t3 * α 1) / d + (t3 * α 2) / d + (t3 * α 3) / d) :=
            Nat.eq_sub_of_add_eq' (by rw [← hg0]; simpa only [add_assoc] using hcar3)
          have heq_r4 : (t4 * α 4) / d + (t4 * α 5) / d =
              3 * (t4 - 1) - ((t4 * g) / d + (t4 * α 1) / d + (t4 * α 2) / d + (t4 * α 3) / d) :=
            Nat.eq_sub_of_add_eq' (by rw [← hg0]; simpa only [add_assoc] using hcar4)
          have heq_hd : hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) g +
              hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 1) +
              hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 2) +
              hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 3) +
              hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 4) +
              hdeltaNat mode (d / 2) (d / 3) (2 * (d / 3)) (α 5) = hdTgtOf mode := by
            rw [← hg0]; exact hhd
          have hok4 := hokDiv 4; have hok5 := hokDiv 5
          have h45ne : Nat.beq (Nat.add (α 4) (α 5)) d = false :=
            nat_beq_false.mpr (hopp 4 5)
          have h40ne : Nat.beq (Nat.add (α 4) g) d = false :=
            nat_beq_false.mpr (by rw [← hg0]; exact hopp 4 0)
          have h41ne : Nat.beq (Nat.add (α 4) (α 1)) d = false :=
            nat_beq_false.mpr (hopp 4 1)
          have h42ne : Nat.beq (Nat.add (α 4) (α 2)) d = false :=
            nat_beq_false.mpr (hopp 4 2)
          have h43ne : Nat.beq (Nat.add (α 4) (α 3)) d = false :=
            nat_beq_false.mpr (hopp 4 3)
          have h50ne : Nat.beq (Nat.add (α 5) g) d = false :=
            nat_beq_false.mpr (by rw [← hg0]; exact hopp 5 0)
          have h51ne : Nat.beq (Nat.add (α 5) (α 1)) d = false :=
            nat_beq_false.mpr (hopp 5 1)
          have h52ne : Nat.beq (Nat.add (α 5) (α 2)) d = false :=
            nat_beq_false.mpr (hopp 5 2)
          have h53ne : Nat.beq (Nat.add (α 5) (α 3)) d = false :=
            nat_beq_false.mpr (hopp 5 3)
          have hi1_45 : (bif Nat.beq (bif useInv then invFn (α 1) else 0) 0 then true else
              bif Nat.ble (α 1)
                (Nat.mod (Nat.mul (bif useInv then invFn (α 1) else 0) (α 4)) d) then
                Nat.ble (α 1)
                  (Nat.mod (Nat.mul (bif useInv then invFn (α 1) else 0) (α 5)) d)
              else false) = true := by
            have hA := hinv_ok 1 4 (by decide)
            have hB := hinv_ok 1 5 (by decide)
            dsimp only [] at hA hB
            cases hz : Nat.beq (bif useInv then invFn (α 1) else 0) 0
            · rw [Bool.cond_false]
              rw [hz, Bool.cond_false] at hA hB
              exact bool_cond_true_eq hA hB
            · rfl
          have hpr_ok := isPrimList_of_tupleGcd hprim hps
          have hhdg_ok := isHodgeBool_of_shioda (by omega) hα U hU
          rw [hg0] at hpr_ok hhdg_ok
          have ha5' : Nat.sub (Nat.sub (Nat.mul 3 d)
              (Nat.add (Nat.add (Nat.add g (α 1)) (α 2)) (α 3))) (α 4) = α 5 := ha5_eq
          refine mem_cond_true (by rw [ha5']; exact nat_beq_true.mpr heq_r1) ?_
          refine mem_cond_true (by rw [ha5']; exact nat_beq_true.mpr heq_r2) ?_
          refine mem_cond_true (by rw [ha5']; exact nat_beq_true.mpr heq_r3) ?_
          refine mem_cond_true (by rw [ha5']; exact nat_beq_true.mpr heq_r4) ?_
          refine mem_cond_true (by rw [ha5']; exact nat_beq_true.mpr heq_hd) ?_
          refine mem_cond_true hok4 ?_
          refine mem_cond_true (by rw [ha5']; exact hok5) ?_
          refine mem_cond_false (by rw [ha5']; exact h45ne) ?_
          refine mem_cond_false h40ne ?_
          refine mem_cond_false h41ne ?_
          refine mem_cond_false h42ne ?_
          refine mem_cond_false h43ne ?_
          refine mem_cond_false (by rw [ha5']; exact h50ne) ?_
          refine mem_cond_false (by rw [ha5']; exact h51ne) ?_
          refine mem_cond_false (by rw [ha5']; exact h52ne) ?_
          refine mem_cond_false (by rw [ha5']; exact h53ne) ?_
          refine mem_cond_true (by rw [ha5']; exact hi1_45) ?_
          refine mem_cond_true (by rw [ha5']; exact hpr_ok) ?_
          refine mem_cond_true (by rw [ha5']; exact hhdg_ok) ?_
          rw [ha5', ← hg0]; exact List.mem_cons_self ..

/-- Bir `d ≥ 3` derecesinde `gs` bölenleri üzerinden saf Lean kanonik Shioda–Hodge listesi
(`List (Fin 6 → ℕ)`). -/
def allCanonicalHodgeTuples (d t1 t2 t3 t4 mode : ℕ) (gs ps U Urest : List ℕ) :
    List (Fin 6 → ℕ) :=
  (gs.flatMap fun g ↦
    genRange d g t1 t2 t3 t4 mode g ((3 * d - g) / 5) false false (fun _ ↦ 0) [] ps U Urest).map
    toFin6

/-- **FULL CANONICAL LIST COMPLETENESS THEOREM FOR THE GENERATOR (`mem_allCanonicalHodgeTuples`)**:
Every sorted, primitive, opposite-pair-free `IsShiodaHodgeGeneral 2 d α` 6-tuple satisfying
`α 0 ∈ gs` and `∀ i, α 0 ≤ Nat.gcd (α i) d` is an exact element of the list
`allCanonicalHodgeTuples`. -/
theorem mem_allCanonicalHodgeTuples {d t1 t2 t3 t4 mode : ℕ} {gs ps U Urest : List ℕ}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    {α : Fin 6 → ℕ}
    (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ d) (hprim : tupleGcd d α = 1)
    (hgmem : α 0 ∈ gs) (hgcd : ∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d)
    (hlex1 : α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 →
      α 1 ≤ (s * α j) % d) :
    α ∈ allCanonicalHodgeTuples d t1 t2 t3 t4 mode gs ps U Urest := by
  have hsum := isShiodaHodgeGeneral_sum_eq (by omega) hα
  rw [Fin.sum_univ_six] at hsum
  have h01 : α 0 ≤ α 1 := hmono (by decide); have h12 : α 1 ≤ α 2 := hmono (by decide)
  have h13 : α 1 ≤ α 3 := hmono (by decide); have h14 : α 1 ≤ α 4 := hmono (by decide)
  have h15 : α 1 ≤ α 5 := hmono (by decide)
  have hmem := mem_genRange_of_canonical (g := α 0) (lo1 := α 0) (hi1 := (3 * d - α 0) / 5)
    (useInv := false) (useDivs := false) (invFn := fun _ ↦ 0) (ms := [])
    hd ht1 ht2 ht3 ht4 hmode (fun h ↦ by cases h) (fun h ↦ by cases h) hps hU hUrest
    hmono hα hopp hprim rfl hgcd hlex1 h01 (by omega)
  refine List.mem_map.mpr ⟨ofFin6 α, ?_, toFin6_ofFin6 α⟩
  exact List.mem_flatMap.mpr ⟨α 0, hgmem, hmem⟩

-- === Closure Verifier (3+3 Surface Join ∨ Known Witness Orbit) ===

/-- Pure `(1,1)` surface join test for a single triple `(a, b, c)` over units `1 :: U`. -/
def check33Triple (d d2 a b c : Nat) (U1 : List Nat) : Bool :=
  let s := Nat.mod (Nat.add (Nat.add a b) c) d
  let k := Nat.mod (Nat.sub d s) d
  bif Nat.beq k 0 then false else
  U1.all (fun t ↦
    Nat.beq (Nat.add (Nat.add (Nat.mod (Nat.mul t a) d) (Nat.mod (Nat.mul t b) d))
      (Nat.add (Nat.mod (Nat.mul t c) d) (Nat.mod (Nat.mul t k) d))) d2)

/-- Pure `HasShioda33SurfaceJoin` test over `10` possible `{0, i, j}` triples on `Tuple6`. -/
def hasShioda33Bool (d : Nat) (U1 : List Nat) (x : Tuple6) : Bool :=
  let d2 := Nat.mul 2 d
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1
  let a3 := x.2.2.2.1; let a4 := x.2.2.2.2.1; let a5 := x.2.2.2.2.2
  check33Triple d d2 a0 a1 a2 U1 || check33Triple d d2 a0 a1 a3 U1 ||
  check33Triple d d2 a0 a1 a4 U1 || check33Triple d d2 a0 a1 a5 U1 ||
  check33Triple d d2 a0 a2 a3 U1 || check33Triple d d2 a0 a2 a4 U1 ||
  check33Triple d d2 a0 a2 a5 U1 || check33Triple d d2 a0 a3 a4 U1 ||
  check33Triple d d2 a0 a3 a5 U1 || check33Triple d d2 a0 a4 a5 U1

/-- Insertion sort of a 6-element list (for `inWitnessOrbitBool`). -/
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => bif Nat.ble a b then a :: b :: bs else b :: insertNat a bs

def sortListNat : List Nat → List Nat
  | [] => []
  | a :: as => insertNat a (sortListNat as)

def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => bif Nat.beq a b then eqListNat as bs else false
  | _, _ => false

def sortTuple6List (x : Tuple6) : List Nat :=
  sortListNat [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2]

def scaleTuple6 (d t : Nat) (x : Tuple6) : Tuple6 :=
  (Nat.mod (Nat.mul t x.1) d, Nat.mod (Nat.mul t x.2.1) d, Nat.mod (Nat.mul t x.2.2.1) d,
   Nat.mod (Nat.mul t x.2.2.2.1) d, Nat.mod (Nat.mul t x.2.2.2.2.1) d,
   Nat.mod (Nat.mul t x.2.2.2.2.2) d)

/-- Whether `x` lies in the Galois × `S₆` orbit of the witness list `W` for some `t ∈ Uall`. -/
def inWitnessOrbitBool (d : Nat) (W : List Tuple6) (Uall : List Nat) (x : Tuple6) : Bool :=
  Uall.any (fun t ↦
    let sx := sortTuple6List (scaleTuple6 d t x)
    W.any (fun w ↦ eqListNat sx (sortTuple6List w)))

/-- Combined closure test: either directly `3+3`, or in a known witness orbit. -/
def checkClosedBool (d : Nat) (W : List Tuple6) (U1 Uall : List Nat) (x : Tuple6) : Bool :=
  hasShioda33Bool d U1 x || inWitnessOrbitBool d W Uall x

private lemma insertNat_perm (a : Nat) : ∀ l : List Nat, List.Perm (insertNat a l) (a :: l)
  | [] => List.Perm.refl _
  | b :: bs => by
      dsimp only [insertNat]
      cases Nat.ble a b
      · simp only [Bool.cond_false]
        exact (List.Perm.cons b (insertNat_perm a bs)).trans (List.Perm.swap a b bs)
      · exact List.Perm.refl _

private lemma sortListNat_perm : ∀ l : List Nat, List.Perm (sortListNat l) l
  | [] => List.Perm.refl _
  | a :: as => (insertNat_perm a (sortListNat as)).trans (List.Perm.cons a (sortListNat_perm as))

private lemma eqListNat_eq : ∀ l₁ l₂ : List Nat, eqListNat l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
      dsimp only [eqListNat] at h
      cases hb : Nat.beq a b
      · rw [hb] at h; cases h
      · rw [hb, Bool.cond_true] at h
        rw [nat_beq_true.mp hb, eqListNat_eq as bs h]

private lemma exists_perm_of_perm_toList6 {α β : Fin 6 → ℕ}
    (hp : List.Perm (toList6 α) (toList6 β)) : ∃ σ : Equiv.Perm (Fin 6), α ∘ σ = β := by
  have hp' : List.Perm (toList6 (α ∘ Tuple.sort α)) (toList6 (β ∘ Tuple.sort β)) :=
    (toList6_perm_comp _).trans (hp.trans (toList6_perm_comp _).symm)
  have hpw : ∀ f : Fin 6 → ℕ, Monotone f → List.Pairwise (· ≤ ·) (toList6 f) := fun f hf ↦ by
    simp only [toList6, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const,
      and_true]
    exact ⟨⟨hf (by decide : (0 : Fin 6) ≤ 1), hf (by decide : (0 : Fin 6) ≤ 2),
      hf (by decide : (0 : Fin 6) ≤ 3), hf (by decide : (0 : Fin 6) ≤ 4),
      hf (by decide : (0 : Fin 6) ≤ 5)⟩,
      ⟨hf (by decide : (1 : Fin 6) ≤ 2), hf (by decide : (1 : Fin 6) ≤ 3),
      hf (by decide : (1 : Fin 6) ≤ 4), hf (by decide : (1 : Fin 6) ≤ 5)⟩,
      ⟨hf (by decide : (2 : Fin 6) ≤ 3), hf (by decide : (2 : Fin 6) ≤ 4),
      hf (by decide : (2 : Fin 6) ≤ 5)⟩,
      ⟨hf (by decide : (3 : Fin 6) ≤ 4), hf (by decide : (3 : Fin 6) ≤ 5)⟩,
      hf (by decide : (4 : Fin 6) ≤ 5)⟩
  have heq := hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (hpw _ (Tuple.monotone_sort α)) (hpw _ (Tuple.monotone_sort β))
  have hfun : α ∘ Tuple.sort α = β ∘ Tuple.sort β := by
    ext i; have h := congrArg (fun l ↦ l.getD i.val 0) heq
    fin_cases i <;> simpa [toList6] using h
  refine ⟨(Tuple.sort β).symm.trans (Tuple.sort α), ?_⟩
  ext i
  change (α ∘ Tuple.sort α) ((Tuple.sort β).symm i) = β i
  rw [hfun]; simp

private lemma check33Triple_sound {d : ℕ} (hd : 3 ≤ d) {U : List ℕ} (hU : UnitsHalfSound d U)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) {i j : Fin 6}
    (hi0 : (0 : Fin 6) < i) (hij : i < j)
    (hchk : check33Triple d (2 * d) (α 0) (α i) (α j) (1 :: U) = true) :
    HasShioda33SurfaceJoin d α := by
  let S₁ : Finset (Fin 6) := {0, i, j}
  have h0i : (0 : Fin 6) ≠ i := ne_of_lt hi0
  have h0j : (0 : Fin 6) ≠ j := ne_of_lt (lt_trans hi0 hij)
  have hij' : i ≠ j := ne_of_lt hij
  have hcard : S₁.card = 3 := by
    dsimp only [S₁]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hij']
    · simp [h0i, h0j]
  have hsumS : ∀ f : Fin 6 → ℕ, ∑ x ∈ S₁, f x = f 0 + f i + f j := fun f ↦ by
    dsimp only [S₁]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [hij']
    · simp [h0i, h0j]
  dsimp only [check33Triple] at hchk
  set k := (d - (α 0 + α i + α j) % d) % d
  change (bif Nat.beq k 0 then false else
    (1 :: U).all (fun t ↦
      Nat.beq (Nat.add (Nat.add (Nat.mod (Nat.mul t (α 0)) d) (Nat.mod (Nat.mul t (α i)) d))
        (Nat.add (Nat.mod (Nat.mul t (α j)) d) (Nat.mod (Nat.mul t k) d))) (2 * d))) = true
    at hchk
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    have hb : Nat.beq k 0 = true := nat_beq_true.mpr h0
    rw [hb] at hchk; cases hchk
  rw [nat_beq_false.mpr hk_ne, Bool.cond_false] at hchk
  have hk_lt : k < d := Nat.mod_lt _ (by omega)
  have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
  have hwt_half : ∀ t ∈ 1 :: U,
      (t * α 0) % d + (t * α i) % d + (t * α j) % d + (t * k) % d = 2 * d := by
    intro t ht
    have h1 := List.all_eq_true.mp hchk t ht
    have h2 := nat_beq_true.mp h1
    change ((t * α 0) % d + (t * α i) % d) + ((t * α j) % d + (t * k) % d) = 2 * d at h2
    omega
  refine ⟨S₁, hcard, ?_, ?_, hα.1, ?_⟩
  · change 1 ≤ (d - (∑ x ∈ S₁, α x) % d) % d; rw [hsumS]; exact hk_ge1
  · change (d - (∑ x ∈ S₁, α x) % d) % d < d; rw [hsumS]; exact hk_lt
  · intro t ht hcop
    have ht1 : 1 ≤ t := by have := (Finset.mem_Ioo.mp ht).1; omega
    have htd : t < d := (Finset.mem_Ioo.mp ht).2
    have hS1_wt : (t * α 0) % d + (t * α i) % d + (t * α j) % d + (t * k) % d = 2 * d := by
      by_cases hle : t ≤ d / 2
      · by_cases h1 : t = 1
        · exact hwt_half 1 (List.mem_cons_self ..) |> fun h ↦ by rwa [h1]
        · exact hwt_half t (List.mem_cons_of_mem 1 (hU.2 t (by omega) hle hcop))
      · set t' := d - t
        have ht'_cop : Nat.Coprime t' d := coprime_sub_self (le_of_lt htd) hcop
        have ht'_le : t' ≤ d / 2 := by omega
        have ht'_pos : 1 ≤ t' := by omega
        have hmem : t' ∈ 1 :: U := by
          by_cases h1 : t' = 1
          · rw [h1]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem 1 (hU.2 t' (by omega) ht'_le ht'_cop)
        have hw' := hwt_half t' hmem
        have hc0 := compl_mul_mod_add (by omega) (hα.1 0).1 (by have := (hα.1 0).2; omega) ht'_cop
        have hci := compl_mul_mod_add (by omega) (hα.1 i).1 (by have := (hα.1 i).2; omega) ht'_cop
        have hcj := compl_mul_mod_add (by omega) (hα.1 j).1 (by have := (hα.1 j).2; omega) ht'_cop
        have hck := compl_mul_mod_add (by omega) hk_ge1 hk_lt ht'_cop
        have hdt : d - t' = t := by omega
        rw [hdt] at hc0 hci hcj hck
        omega
    have hfull : ∑ x : Fin 6, (t * α x) % d = 3 * d := hα.2 t ht1 htd hcop
    have hsplit := Finset.sum_sdiff (f := fun x : Fin 6 ↦ (t * α x) % d) (Finset.subset_univ S₁)
    have hcompl_k := coprime_mul_mod_compl hk_ge1 hk_lt hcop
    have hS1_sum : ∑ x ∈ S₁, α x = α 0 + α i + α j := hsumS α
    have hS1_t : ∑ x ∈ S₁, (t * α x) % d = (t * α 0) % d + (t * α i) % d + (t * α j) % d :=
      hsumS (fun x ↦ (t * α x) % d)
    rw [hS1_sum]
    change (∑ x ∈ S₁, (t * α x) % d) + (t * k) % d = 2 * d ∧
      (∑ x ∈ Finset.univ \ S₁, (t * α x) % d) + (t * (d - k)) % d = 2 * d
    rw [hS1_t] at hsplit ⊢
    omega

theorem checkClosedBool_sound {d K : ℕ} (hd : 3 ≤ d) {W : List Tuple6} {U Uall : List ℕ}
    (hU : UnitsHalfSound d U) (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α)
    (hchk : checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true) :
    ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  dsimp only [checkClosedBool] at hchk
  rw [Bool.or_eq_true] at hchk
  rcases hchk with h33 | horb
  · refine ⟨0, Nat.zero_le K, ?_⟩
    dsimp only [hasShioda33Bool, ofFin6] at h33
    simp only [Bool.or_eq_true] at h33
    rcases h33 with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 1) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 1) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 1) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 1) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 2) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 2) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 2) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 3) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 3) (by decide) h
    · exact check33Triple_sound hd hU hα (by decide : (0 : Fin 6) < 4) (by decide) h
  · dsimp only [inWitnessOrbitBool] at horb
    rw [List.any_eq_true] at horb
    rcases horb with ⟨t, htU, hWany⟩
    rw [List.any_eq_true] at hWany
    rcases hWany with ⟨w, hwW, heq⟩
    have hlist_eq := eqListNat_eq _ _ heq
    have hp1 : List.Perm (toList6 (scaleTuple d t α)) (toList6 (toFin6 w)) := by
      have hA : sortTuple6List (scaleTuple6 d t (ofFin6 α)) =
          sortListNat (toList6 (scaleTuple d t α)) := rfl
      have hB : sortTuple6List w = sortListNat (toList6 (toFin6 w)) := by
        rcases w with ⟨w0, w1, w2, w3, w4, w5⟩; rfl
      rw [hA, hB] at hlist_eq
      exact (sortListNat_perm _).symm.trans (hlist_eq ▸ sortListNat_perm _)
    obtain ⟨σ, hσ⟩ := exists_perm_of_perm_toList6 hp1
    obtain ⟨k, hkK, hkw⟩ := hW w hwW
    refine ⟨k, hkK, ?_⟩
    have hsc : ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α) := by
      have hperm := closesToPure33_perm σ.symm (hσ ▸ hkw)
      have heq' : (scaleTuple d t α ∘ σ) ∘ σ.symm = scaleTuple d t α := by ext i; simp
      rwa [heq'] at hperm
    exact closesToPure33_of_scale (by omega) (hUall t htU) hα.1 hsc

/-- Exhaustive `g`-divisor check: if `g ∉ gs`, then every `k ≥ g` (`k ∣ d, k < d`) is divisible by
a common prime `p ∈ ps`, so no primitive 6-tuple can have minimum divisor `g`! -/
private lemma mem_validGs_of_primitive {d : ℕ} (hd : 3 ≤ d) {gs ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hchk : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) (hprim : tupleGcd d α = 1)
    (hg1 : 1 ≤ α 0) (hgh : α 0 ≤ d / 2) (hgd : α 0 ∣ d)
    (hgcd : ∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d) : α 0 ∈ gs := by
  have h1 := List.all_eq_true.mp hchk (α 0) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_true,
    nat_beq_false, List.any_eq_true] at h1
  rcases h1 with ((h0 | hnd) | ⟨g0, hg0, heq⟩) | ⟨p, hp, hall⟩
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hgd) hnd
  · exact heq ▸ hg0
  · exfalso
    have hp2 := hps p hp
    have hdvd_all : ∀ i : Fin 6, p ∣ α i := fun i ↦ by
      set k := Nat.gcd (α i) d
      have hk_lt : k < d := lt_of_le_of_lt (Nat.gcd_le_left d (by have := (hα.1 i).1; omega))
        (by have := (hα.1 i).2; omega)
      have hk_dvd : d % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right (α i) d)
      have hk_ge : α 0 ≤ k := hgcd i
      have h2 := List.all_eq_true.mp hall k (List.mem_range.mpr hk_lt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false,
        nat_beq_true] at h2
      rcases h2 with (hlt | hnd) | hpmod
      · omega
      · exact absurd hk_dvd hnd
      · exact dvd_trans (Nat.dvd_of_mod_eq_zero hpmod) (Nat.gcd_dvd_left (α i) d)
    have hpd : p ∣ tupleGcd d α := dvd_tupleGcd hp2.2 hdvd_all
    rw [hprim] at hpd
    have := Nat.le_of_dvd (by omega) hpd
    omega

/-- Helper: establishes `UnitsHalfSound` + `Uall` soundness via a single kernel `decide +kernel`. -/
private lemma unitsHalfSound_of_check (d : ℕ) (U : List ℕ)
    (h1 : U.all (fun t ↦ Nat.ble 1 t && Nat.blt t d && Nat.beq (Nat.gcd t d) 1) = true)
    (h2 : (List.range (d / 2 + 1)).all (fun t ↦ Nat.blt t 2 || !Nat.beq (Nat.gcd t d) 1 ||
      U.any (fun s ↦ Nat.beq s t)) = true) : UnitsHalfSound d U := by
  refine ⟨fun t ht ↦ ?_, fun t ht2 hth hcop ↦ ?_⟩
  · have h := List.all_eq_true.mp h1 t ht
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, nat_beq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · have h := List.all_eq_true.mp h2 t (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false,
      List.any_eq_true, nat_beq_true] at h
    rcases h with (hlt | hnc) | ⟨s, hs, rfl⟩
    · omega
    · exact absurd hcop hnc
    · exact hs

private lemma uallCoprime_of_check (d : ℕ) (Uall : List ℕ)
    (h : Uall.all (fun t ↦ Nat.beq (Nat.gcd t d) 1) = true) :
    ∀ t ∈ Uall, Nat.Coprime t d := fun t ht ↦
  nat_beq_true.mp (List.all_eq_true.mp h t ht)

/-- **UNIVERSAL PRIMITIVE CLOSURE BRIDGE (`primitive_universal_closure_of_genCheck`)**:
At a degree `d ≥ 3`, if `gs` covers all primitive minimum divisors and for every `g ∈ gs`,
every canonical 6-tuple generated by `genRange` gives `checkClosedBool = true`, then **EVERY**
primitive opposite-pair-free Shioda–Hodge 6-tuple at degree `d` closes via pure `(1,1)` surfaces
in `≤ K` steps! -/
private lemma primitive_universal_closure_of_split {d K : ℕ} (hd : 3 ≤ d)
    {W : List Tuple6} {U Uall gs ps : List ℕ}
    (hU : UnitsHalfSound d U) (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hgs : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hcover : ∀ (α : Fin 6 → ℕ), Monotone α → IsShiodaHodgeGeneral 2 d α →
      (∀ i j : Fin 6, α i + α j ≠ d) → tupleGcd d α = 1 → α 0 ∈ gs →
      (∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d) →
      (α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 → α 1 ≤ (s * α j) % d) →
      checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      tupleGcd d α = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp hprim
  obtain ⟨t, σ, ht_cop, hmono, hβ_sh, hβ_opp, hβ_prim, hβ0_1, hβ0_h, hβ0_d, hβ_gcd, hlex1⟩ :=
    exists_canonical_galois_rep hd hα hopp hprim
  set β := (scaleTuple d t α) ∘ σ
  have hmem_g : β 0 ∈ gs :=
    mem_validGs_of_primitive hd hps hgs hβ_sh hβ_prim hβ0_1 hβ0_h hβ0_d hβ_gcd
  have hchk := hcover β hmono hβ_sh hβ_opp hβ_prim hmem_g hβ_gcd hlex1
  obtain ⟨k, hkK, hcl_β⟩ := checkClosedBool_sound hd hU hUall hW hβ_sh hchk
  refine ⟨k, hkK, ?_⟩
  have hcl_sc : ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α) := by
    have h1 := closesToPure33_perm σ.symm hcl_β
    have heq : β ∘ σ.symm = scaleTuple d t α := by ext i; dsimp only [β]; simp
    rwa [heq] at h1
  exact closesToPure33_of_scale (by omega) ht_cop hα.1 hcl_sc

/-- Helper lemma checking all-closed on `genRange` for a single-chunk `g`. -/
private lemma genRange_all_closed_hit {d g t1 t2 t3 t4 mode lo1 hi1 : ℕ}
    {useInv useDivs : Bool} {invFn : ℕ → ℕ} {ms ps U Urest Uall : List ℕ} {W : List Tuple6}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hinv : useInv = true → g = 1 ∧ InvSound d invFn)
    (hdivs : useDivs = true → DivsSound d g ms)
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hall : (genRange d g t1 t2 t3 t4 mode lo1 hi1 useInv useDivs invFn ms ps U Urest).all
      (checkClosedBool d W (1 :: U) Uall) = true)
    {α : Fin 6 → ℕ} (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ d) (hprim : tupleGcd d α = 1)
    (hg0 : α 0 = g) (hgcd : ∀ i : Fin 6, g ≤ Nat.gcd (α i) d)
    (hlex1 : α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 → α 1 ≤ (s * α j) % d)
    (ha1_lo : lo1 ≤ α 1) (ha1_hi : α 1 ≤ hi1) :
    checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true :=
  List.all_eq_true.mp hall (ofFin6 α)
    (mem_genRange_of_canonical hd ht1 ht2 ht3 ht4 hmode hinv hdivs hps hU hUrest
      hmono hα hopp hprim hg0 hgcd hlex1 ha1_lo ha1_hi)

/-- When `α 0 = g`, `α 1` always lies in the interval `[g, (3 * d - g) / 5]`. -/
private lemma canonical_a1_bounds {d g : ℕ} (hd : 3 ≤ d) {α : Fin 6 → ℕ}
    (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α) (hg0 : α 0 = g) :
    g ≤ α 1 ∧ α 1 ≤ (3 * d - g) / 5 := by
  have hsum := isShiodaHodgeGeneral_sum_eq (by omega) hα
  simp only [Fin.sum_univ_six] at hsum
  have h01 : α 0 ≤ α 1 := hmono (by decide); have h12 : α 1 ≤ α 2 := hmono (by decide)
  have h13 : α 1 ≤ α 3 := hmono (by decide); have h14 : α 1 ≤ α 4 := hmono (by decide)
  have h15 : α 1 ≤ α 5 := hmono (by decide)
  omega

/-- One-line primitive full closure builder for small/fast degrees (all `g ∈ gs`). -/
private lemma primitive_universal_of_fastAll {d K t1 t2 t3 t4 mode : ℕ}
    {W : List Tuple6} {U Urest Uall gs ps : List ℕ}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hU : UnitsHalfSound d U) (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hgs : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hall : gs.all (fun g ↦
      (genRange d g t1 t2 t3 t4 mode g ((3 * d - g) / 5) false false (fun _ ↦ 0) [] ps U Urest).all
        (checkClosedBool d W (1 :: U) Uall)) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      tupleGcd d α = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  refine primitive_universal_closure_of_split hd hU hUall hW hps hgs ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  have hb := canonical_a1_bounds hd hmono hα rfl
  have hg_ok := List.all_eq_true.mp hall (α 0) hmem_g
  exact genRange_all_closed_hit hd ht1 ht2 ht3 ht4 hmode
    (fun h ↦ by cases h) (fun h ↦ by cases h) hps hU.1 hUrest hg_ok
    hmono hα hopp hprim rfl hgcd hlex1 hb.1 hb.2

/-- If every divisor `m ∣ d` (`3 ≤ m`) closes primitively, then **ALL** opposite-pair-free
Shioda–Hodge 6-tuples on `d` (primitive or non-primitive!) close in `≤ K` steps! -/
private lemma full_universal_of_all_divisors {d K : ℕ} (hd : 3 ≤ d)
    (hdivs : ∀ m : ℕ, 3 ≤ m → m ∣ d →
      ∀ α' : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 m α' → (∀ i j : Fin 6, α' i + α' j ≠ m) →
        tupleGcd m α' = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k m α') :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp
  obtain ⟨hc1, hm3, hd_eq, hα_eq, hsh', hopp', hprim'⟩ := primitivize_shiodaHodge hd hα hopp
  set c := tupleGcd d α
  set m := d / c
  have hmd : m ∣ d := ⟨c, by rw [mul_comm]; exact hd_eq⟩
  obtain ⟨k, hkK, hcl'⟩ := hdivs m hm3 hmd (fun i ↦ α i / c) hsh' hopp' hprim'
  refine ⟨k, hkK, ?_⟩
  have hpull := closesToPure33_divisorPullback hc1 (by omega : 2 ≤ m) hcl'
  have hfun : (fun i ↦ c * (α i / c)) = α := by ext i; exact (hα_eq i).symm
  rwa [← hd_eq, hfun] at hpull

private lemma mem_divisors_of_check (d : ℕ) (ms : List ℕ)
    (h : (List.range (d + 1)).all (fun m ↦ Nat.blt m 3 || !Nat.beq (Nat.mod d m) 0 ||
      ms.any (fun k ↦ Nat.beq m k)) = true)
    {m : ℕ} (hm3 : 3 ≤ m) (hmd : m ∣ d) (hd : 1 ≤ d) : m ∈ ms := by
  have hle : m ≤ d := Nat.le_of_dvd (by omega) hmd
  have h1 := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false,
    List.any_eq_true, nat_beq_true] at h1
  rcases h1 with (hlt | hnd) | ⟨k, hk, rfl⟩
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hmd) hnd
  · exact hk

end PrunedCanonicalGeneratorAndSoundness

-- === SECTION 4: Universal `∀ α` Full Closure Theorems (d = 60, X₁₀₄⁴, X₁₁₂⁴, X₁₀₂⁴) ===

section UniversalFermatFourfoldCompleteness

private def inv60 (x : Nat) : Nat :=
  (bif Nat.ble x 29 then
    (bif Nat.ble x 14 then
      (bif Nat.ble x 7 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 0 else 0))
        else
          (bif Nat.ble x 5 then
            (bif Nat.ble x 4 then 0 else 0)
          else
            (bif Nat.ble x 6 then 0 else 43)))
      else
        (bif Nat.ble x 11 then
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then 0 else 0)
          else
            (bif Nat.ble x 10 then 0 else 11))
        else
          (bif Nat.ble x 13 then (bif Nat.ble x 12 then 0 else 37) else 0)))
    else
      (bif Nat.ble x 22 then
        (bif Nat.ble x 18 then
          (bif Nat.ble x 16 then
            (bif Nat.ble x 15 then 0 else 0)
          else
            (bif Nat.ble x 17 then 53 else 0))
        else
          (bif Nat.ble x 20 then
            (bif Nat.ble x 19 then 19 else 0)
          else
            (bif Nat.ble x 21 then 0 else 0)))
      else
        (bif Nat.ble x 26 then
          (bif Nat.ble x 24 then
            (bif Nat.ble x 23 then 47 else 0)
          else
            (bif Nat.ble x 25 then 0 else 0))
        else
          (bif Nat.ble x 28 then (bif Nat.ble x 27 then 0 else 0) else 29))))
  else
    (bif Nat.ble x 44 then
      (bif Nat.ble x 37 then
        (bif Nat.ble x 33 then
          (bif Nat.ble x 31 then
            (bif Nat.ble x 30 then 0 else 31)
          else
            (bif Nat.ble x 32 then 0 else 0))
        else
          (bif Nat.ble x 35 then
            (bif Nat.ble x 34 then 0 else 0)
          else
            (bif Nat.ble x 36 then 0 else 13)))
      else
        (bif Nat.ble x 41 then
          (bif Nat.ble x 39 then
            (bif Nat.ble x 38 then 0 else 0)
          else
            (bif Nat.ble x 40 then 0 else 41))
        else
          (bif Nat.ble x 43 then (bif Nat.ble x 42 then 0 else 7) else 0)))
    else
      (bif Nat.ble x 52 then
        (bif Nat.ble x 48 then
          (bif Nat.ble x 46 then
            (bif Nat.ble x 45 then 0 else 0)
          else
            (bif Nat.ble x 47 then 23 else 0))
        else
          (bif Nat.ble x 50 then
            (bif Nat.ble x 49 then 49 else 0)
          else
            (bif Nat.ble x 51 then 0 else 0)))
      else
        (bif Nat.ble x 56 then
          (bif Nat.ble x 54 then
            (bif Nat.ble x 53 then 17 else 0)
          else
            (bif Nat.ble x 55 then 0 else 0))
        else
          (bif Nat.ble x 58 then (bif Nat.ble x 57 then 0 else 0) else 59)))))

private lemma inv60_sound : InvSound 60 inv60 :=
  invSound_of_check 60 inv60 (by decide +kernel)

private def inv104 (x : Nat) : Nat :=
  (bif Nat.ble x 51 then
    (bif Nat.ble x 25 then
      (bif Nat.ble x 12 then
        (bif Nat.ble x 6 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 35))
          else
            (bif Nat.ble x 5 then (bif Nat.ble x 4 then 0 else 21) else 0))
        else
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then (bif Nat.ble x 7 then 15 else 0) else 81)
          else
            (bif Nat.ble x 11 then (bif Nat.ble x 10 then 0 else 19) else 0)))
      else
        (bif Nat.ble x 19 then
          (bif Nat.ble x 16 then
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 0 else 0)
            else
              (bif Nat.ble x 15 then 7 else 0))
          else
            (bif Nat.ble x 18 then (bif Nat.ble x 17 then 49 else 0) else 11))
        else
          (bif Nat.ble x 22 then
            (bif Nat.ble x 21 then (bif Nat.ble x 20 then 0 else 5) else 0)
          else
            (bif Nat.ble x 24 then (bif Nat.ble x 23 then 95 else 0) else 25))))
    else
      (bif Nat.ble x 38 then
        (bif Nat.ble x 32 then
          (bif Nat.ble x 29 then
            (bif Nat.ble x 27 then
              (bif Nat.ble x 26 then 0 else 27)
            else
              (bif Nat.ble x 28 then 0 else 61))
          else
            (bif Nat.ble x 31 then (bif Nat.ble x 30 then 0 else 47) else 0))
        else
          (bif Nat.ble x 35 then
            (bif Nat.ble x 34 then (bif Nat.ble x 33 then 41 else 0) else 3)
          else
            (bif Nat.ble x 37 then (bif Nat.ble x 36 then 0 else 45) else 0)))
      else
        (bif Nat.ble x 45 then
          (bif Nat.ble x 42 then
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 0 else 0)
            else
              (bif Nat.ble x 41 then 33 else 0))
          else
            (bif Nat.ble x 44 then (bif Nat.ble x 43 then 75 else 0) else 37))
        else
          (bif Nat.ble x 48 then
            (bif Nat.ble x 47 then (bif Nat.ble x 46 then 0 else 31) else 0)
          else
            (bif Nat.ble x 50 then (bif Nat.ble x 49 then 17 else 0) else 51)))))
  else
    (bif Nat.ble x 77 then
      (bif Nat.ble x 64 then
        (bif Nat.ble x 58 then
          (bif Nat.ble x 55 then
            (bif Nat.ble x 53 then
              (bif Nat.ble x 52 then 0 else 53)
            else
              (bif Nat.ble x 54 then 0 else 87))
          else
            (bif Nat.ble x 57 then (bif Nat.ble x 56 then 0 else 73) else 0))
        else
          (bif Nat.ble x 61 then
            (bif Nat.ble x 60 then (bif Nat.ble x 59 then 67 else 0) else 29)
          else
            (bif Nat.ble x 63 then (bif Nat.ble x 62 then 0 else 71) else 0)))
      else
        (bif Nat.ble x 71 then
          (bif Nat.ble x 68 then
            (bif Nat.ble x 66 then
              (bif Nat.ble x 65 then 0 else 0)
            else
              (bif Nat.ble x 67 then 59 else 0))
          else
            (bif Nat.ble x 70 then (bif Nat.ble x 69 then 101 else 0) else 63))
        else
          (bif Nat.ble x 74 then
            (bif Nat.ble x 73 then (bif Nat.ble x 72 then 0 else 57) else 0)
          else
            (bif Nat.ble x 76 then (bif Nat.ble x 75 then 43 else 0) else 77))))
    else
      (bif Nat.ble x 90 then
        (bif Nat.ble x 84 then
          (bif Nat.ble x 81 then
            (bif Nat.ble x 79 then
              (bif Nat.ble x 78 then 0 else 79)
            else
              (bif Nat.ble x 80 then 0 else 9))
          else
            (bif Nat.ble x 83 then (bif Nat.ble x 82 then 0 else 99) else 0))
        else
          (bif Nat.ble x 87 then
            (bif Nat.ble x 86 then (bif Nat.ble x 85 then 93 else 0) else 55)
          else
            (bif Nat.ble x 89 then (bif Nat.ble x 88 then 0 else 97) else 0)))
      else
        (bif Nat.ble x 97 then
          (bif Nat.ble x 94 then
            (bif Nat.ble x 92 then
              (bif Nat.ble x 91 then 0 else 0)
            else
              (bif Nat.ble x 93 then 85 else 0))
          else
            (bif Nat.ble x 96 then (bif Nat.ble x 95 then 23 else 0) else 89))
        else
          (bif Nat.ble x 100 then
            (bif Nat.ble x 99 then (bif Nat.ble x 98 then 0 else 83) else 0)
          else
            (bif Nat.ble x 102 then (bif Nat.ble x 101 then 69 else 0) else 103))))))

private lemma inv104_sound : InvSound 104 inv104 :=
  invSound_of_check 104 inv104 (by decide +kernel)

private def inv112 (x : Nat) : Nat :=
  (bif Nat.ble x 55 then
    (bif Nat.ble x 27 then
      (bif Nat.ble x 13 then
        (bif Nat.ble x 6 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 75))
          else
            (bif Nat.ble x 5 then (bif Nat.ble x 4 then 0 else 45) else 0))
        else
          (bif Nat.ble x 10 then
            (bif Nat.ble x 8 then
              (bif Nat.ble x 7 then 0 else 0)
            else
              (bif Nat.ble x 9 then 25 else 0))
          else
            (bif Nat.ble x 12 then (bif Nat.ble x 11 then 51 else 0) else 69)))
      else
        (bif Nat.ble x 20 then
          (bif Nat.ble x 17 then
            (bif Nat.ble x 15 then
              (bif Nat.ble x 14 then 0 else 15)
            else
              (bif Nat.ble x 16 then 0 else 33))
          else
            (bif Nat.ble x 19 then (bif Nat.ble x 18 then 0 else 59) else 0))
        else
          (bif Nat.ble x 24 then
            (bif Nat.ble x 22 then
              (bif Nat.ble x 21 then 0 else 0)
            else
              (bif Nat.ble x 23 then 39 else 0))
          else
            (bif Nat.ble x 26 then (bif Nat.ble x 25 then 9 else 0) else 83))))
    else
      (bif Nat.ble x 41 then
        (bif Nat.ble x 34 then
          (bif Nat.ble x 31 then
            (bif Nat.ble x 29 then
              (bif Nat.ble x 28 then 0 else 85)
            else
              (bif Nat.ble x 30 then 0 else 47))
          else
            (bif Nat.ble x 33 then (bif Nat.ble x 32 then 0 else 17) else 0))
        else
          (bif Nat.ble x 38 then
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then 0 else 0)
            else
              (bif Nat.ble x 37 then 109 else 0))
          else
            (bif Nat.ble x 40 then (bif Nat.ble x 39 then 23 else 0) else 41)))
      else
        (bif Nat.ble x 48 then
          (bif Nat.ble x 45 then
            (bif Nat.ble x 43 then
              (bif Nat.ble x 42 then 0 else 99)
            else
              (bif Nat.ble x 44 then 0 else 5))
          else
            (bif Nat.ble x 47 then (bif Nat.ble x 46 then 0 else 31) else 0))
        else
          (bif Nat.ble x 52 then
            (bif Nat.ble x 50 then
              (bif Nat.ble x 49 then 0 else 0)
            else
              (bif Nat.ble x 51 then 11 else 0))
          else
            (bif Nat.ble x 54 then (bif Nat.ble x 53 then 93 else 0) else 55)))))
  else
    (bif Nat.ble x 83 then
      (bif Nat.ble x 69 then
        (bif Nat.ble x 62 then
          (bif Nat.ble x 59 then
            (bif Nat.ble x 57 then
              (bif Nat.ble x 56 then 0 else 57)
            else
              (bif Nat.ble x 58 then 0 else 19))
          else
            (bif Nat.ble x 61 then (bif Nat.ble x 60 then 0 else 101) else 0))
        else
          (bif Nat.ble x 66 then
            (bif Nat.ble x 64 then
              (bif Nat.ble x 63 then 0 else 0)
            else
              (bif Nat.ble x 65 then 81 else 0))
          else
            (bif Nat.ble x 68 then (bif Nat.ble x 67 then 107 else 0) else 13)))
      else
        (bif Nat.ble x 76 then
          (bif Nat.ble x 73 then
            (bif Nat.ble x 71 then
              (bif Nat.ble x 70 then 0 else 71)
            else
              (bif Nat.ble x 72 then 0 else 89))
          else
            (bif Nat.ble x 75 then (bif Nat.ble x 74 then 0 else 3) else 0))
        else
          (bif Nat.ble x 80 then
            (bif Nat.ble x 78 then
              (bif Nat.ble x 77 then 0 else 0)
            else
              (bif Nat.ble x 79 then 95 else 0))
          else
            (bif Nat.ble x 82 then (bif Nat.ble x 81 then 65 else 0) else 27))))
    else
      (bif Nat.ble x 97 then
        (bif Nat.ble x 90 then
          (bif Nat.ble x 87 then
            (bif Nat.ble x 85 then
              (bif Nat.ble x 84 then 0 else 29)
            else
              (bif Nat.ble x 86 then 0 else 103))
          else
            (bif Nat.ble x 89 then (bif Nat.ble x 88 then 0 else 73) else 0))
        else
          (bif Nat.ble x 94 then
            (bif Nat.ble x 92 then
              (bif Nat.ble x 91 then 0 else 0)
            else
              (bif Nat.ble x 93 then 53 else 0))
          else
            (bif Nat.ble x 96 then (bif Nat.ble x 95 then 79 else 0) else 97)))
      else
        (bif Nat.ble x 104 then
          (bif Nat.ble x 101 then
            (bif Nat.ble x 99 then
              (bif Nat.ble x 98 then 0 else 43)
            else
              (bif Nat.ble x 100 then 0 else 61))
          else
            (bif Nat.ble x 103 then (bif Nat.ble x 102 then 0 else 87) else 0))
        else
          (bif Nat.ble x 108 then
            (bif Nat.ble x 106 then
              (bif Nat.ble x 105 then 0 else 0)
            else
              (bif Nat.ble x 107 then 67 else 0))
          else
            (bif Nat.ble x 110 then (bif Nat.ble x 109 then 37 else 0) else 111))))))

private lemma inv112_sound : InvSound 112 inv112 :=
  invSound_of_check 112 inv112 (by decide +kernel)

private def inv102 (x : Nat) : Nat :=
  (bif Nat.ble x 50 then
    (bif Nat.ble x 25 then
      (bif Nat.ble x 12 then
        (bif Nat.ble x 6 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 0))
          else
            (bif Nat.ble x 5 then (bif Nat.ble x 4 then 0 else 41) else 0))
        else
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then (bif Nat.ble x 7 then 73 else 0) else 0)
          else
            (bif Nat.ble x 11 then (bif Nat.ble x 10 then 0 else 65) else 0)))
      else
        (bif Nat.ble x 19 then
          (bif Nat.ble x 16 then
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 55 else 0)
            else
              (bif Nat.ble x 15 then 0 else 0))
          else
            (bif Nat.ble x 18 then (bif Nat.ble x 17 then 0 else 0) else 43))
        else
          (bif Nat.ble x 22 then
            (bif Nat.ble x 21 then (bif Nat.ble x 20 then 0 else 0) else 0)
          else
            (bif Nat.ble x 24 then (bif Nat.ble x 23 then 71 else 0) else 49))))
    else
      (bif Nat.ble x 38 then
        (bif Nat.ble x 32 then
          (bif Nat.ble x 29 then
            (bif Nat.ble x 27 then
              (bif Nat.ble x 26 then 0 else 0)
            else
              (bif Nat.ble x 28 then 0 else 95))
          else
            (bif Nat.ble x 31 then (bif Nat.ble x 30 then 0 else 79) else 0))
        else
          (bif Nat.ble x 35 then
            (bif Nat.ble x 34 then (bif Nat.ble x 33 then 0 else 0) else 35)
          else
            (bif Nat.ble x 37 then (bif Nat.ble x 36 then 0 else 91) else 0)))
      else
        (bif Nat.ble x 44 then
          (bif Nat.ble x 41 then
            (bif Nat.ble x 40 then (bif Nat.ble x 39 then 0 else 0) else 5)
          else
            (bif Nat.ble x 43 then (bif Nat.ble x 42 then 0 else 19) else 0))
        else
          (bif Nat.ble x 47 then
            (bif Nat.ble x 46 then (bif Nat.ble x 45 then 0 else 0) else 89)
          else
            (bif Nat.ble x 49 then (bif Nat.ble x 48 then 0 else 25) else 0)))))
  else
    (bif Nat.ble x 76 then
      (bif Nat.ble x 63 then
        (bif Nat.ble x 57 then
          (bif Nat.ble x 54 then
            (bif Nat.ble x 52 then
              (bif Nat.ble x 51 then 0 else 0)
            else
              (bif Nat.ble x 53 then 77 else 0))
          else
            (bif Nat.ble x 56 then (bif Nat.ble x 55 then 13 else 0) else 0))
        else
          (bif Nat.ble x 60 then
            (bif Nat.ble x 59 then (bif Nat.ble x 58 then 0 else 83) else 0)
          else
            (bif Nat.ble x 62 then (bif Nat.ble x 61 then 97 else 0) else 0)))
      else
        (bif Nat.ble x 70 then
          (bif Nat.ble x 67 then
            (bif Nat.ble x 65 then
              (bif Nat.ble x 64 then 0 else 11)
            else
              (bif Nat.ble x 66 then 0 else 67))
          else
            (bif Nat.ble x 69 then (bif Nat.ble x 68 then 0 else 0) else 0))
        else
          (bif Nat.ble x 73 then
            (bif Nat.ble x 72 then (bif Nat.ble x 71 then 23 else 0) else 7)
          else
            (bif Nat.ble x 75 then (bif Nat.ble x 74 then 0 else 0) else 0))))
    else
      (bif Nat.ble x 89 then
        (bif Nat.ble x 83 then
          (bif Nat.ble x 80 then
            (bif Nat.ble x 78 then
              (bif Nat.ble x 77 then 53 else 0)
            else
              (bif Nat.ble x 79 then 31 else 0))
          else
            (bif Nat.ble x 82 then (bif Nat.ble x 81 then 0 else 0) else 59))
        else
          (bif Nat.ble x 86 then
            (bif Nat.ble x 85 then (bif Nat.ble x 84 then 0 else 0) else 0)
          else
            (bif Nat.ble x 88 then (bif Nat.ble x 87 then 0 else 0) else 47)))
      else
        (bif Nat.ble x 95 then
          (bif Nat.ble x 92 then
            (bif Nat.ble x 91 then (bif Nat.ble x 90 then 0 else 37) else 0)
          else
            (bif Nat.ble x 94 then (bif Nat.ble x 93 then 0 else 0) else 29))
        else
          (bif Nat.ble x 98 then
            (bif Nat.ble x 97 then (bif Nat.ble x 96 then 0 else 61) else 0)
          else
            (bif Nat.ble x 100 then (bif Nat.ble x 99 then 0 else 0) else 101))))))

private lemma inv102_sound : InvSound 102 inv102 :=
  invSound_of_check 102 inv102 (by decide +kernel)


/-- 1-step pure `(1,1)` closures of the `3` non-unit non-`3+3` residual cases at `d = 60`. -/
private lemma fermat_d60_nonunit_three_survivors_closed :
    ClosesToPure33ByTwoPairSteps 1 60 ![3, 4, 15, 51, 52, 55] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![3, 4, 25, 45, 51, 52] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![4, 16, 25, 28, 52, 55] := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨![4, 6, 15, 48, 52, 55], ![3, 51, 12, 54], 12, 54, by decide +kernel,
      ⟨{0, 1, 4}, by decide +kernel⟩⟩
  · exact ⟨![4, 6, 25, 45, 48, 52], ![3, 51, 12, 54], 12, 54, by decide +kernel,
      ⟨{0, 1, 5}, by decide +kernel⟩⟩
  · exact ⟨![2, 16, 25, 30, 52, 55], ![4, 28, 30, 58], 30, 58, by decide +kernel,
      ⟨{0, 1, 4}, by decide +kernel⟩⟩

private lemma prim_closed_d3 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 3 α → (∀ i j : Fin 6, α i + α j ≠ 3) →
      tupleGcd 3 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 3 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2]
  let gs : List ℕ := [1]
  let ps : List ℕ := [3]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 3 U :=
    unitsHalfSound_of_check 3 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 3 ∧ Nat.Coprime t 3 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 3 :=
    uallCoprime_of_check 3 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 3 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 3 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 1) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 2) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d4 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 4 α → (∀ i j : Fin 6, α i + α j ≠ 4) →
      tupleGcd 4 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 4 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 4 U :=
    unitsHalfSound_of_check 4 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 4 ∧ Nat.Coprime t 4 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 4 :=
    uallCoprime_of_check 4 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 4 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 4 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 1) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d5 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 5 α → (∀ i j : Fin 6, α i + α j ≠ 5) →
      tupleGcd 5 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 5 α := by
  let U : List ℕ := [2]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2, 3, 4]
  let gs : List ℕ := [1]
  let ps : List ℕ := [5]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 5 U :=
    unitsHalfSound_of_check 5 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 5 ∧ Nat.Coprime t 5 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 5 :=
    uallCoprime_of_check 5 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 5 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 5 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 2) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d6 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 6 α → (∀ i j : Fin 6, α i + α j ≠ 6) →
      tupleGcd 6 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 6 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 5]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 3]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 6 U :=
    unitsHalfSound_of_check 6 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 6 ∧ Nat.Coprime t 6 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 6 :=
    uallCoprime_of_check 6 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 6 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 6 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 1) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d7 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 7 α → (∀ i j : Fin 6, α i + α j ≠ 7) →
      tupleGcd 7 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 7 α := by
  let U : List ℕ := [2, 3]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6]
  let gs : List ℕ := [1]
  let ps : List ℕ := [7]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 7 U :=
    unitsHalfSound_of_check 7 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 7 ∧ Nat.Coprime t 7 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 7 :=
    uallCoprime_of_check 7 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 7 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 7 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 2) (t2 := 3) (t3 := 1)
    (t4 := 1) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d8 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 8 α → (∀ i j : Fin 6, α i + α j ≠ 8) →
      tupleGcd 8 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 8 α := by
  let U : List ℕ := [3]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 7]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 8 U :=
    unitsHalfSound_of_check 8 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 8 ∧ Nat.Coprime t 8 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 8 :=
    uallCoprime_of_check 8 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 8 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 8 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d10 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 10 α → (∀ i j : Fin 6, α i + α j ≠ 10) →
      tupleGcd 10 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 10 α := by
  let U : List ℕ := [3]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 7, 9]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 5]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 10 U :=
    unitsHalfSound_of_check 10 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 10 ∧ Nat.Coprime t 10 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 10 :=
    uallCoprime_of_check 10 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 10 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 10 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d12 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 12 α → (∀ i j : Fin 6, α i + α j ≠ 12) →
      tupleGcd 12 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 12 α := by
  let U : List ℕ := [5]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 5, 7, 11]
  let gs : List ℕ := [1, 2, 3]
  let ps : List ℕ := [2, 3]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 12 U :=
    unitsHalfSound_of_check 12 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 12 ∧ Nat.Coprime t 12 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 12 :=
    uallCoprime_of_check 12 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 12 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 12 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 5) (t2 := 1) (t3 := 1)
    (t4 := 1) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d13 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 13 α → (∀ i j : Fin 6, α i + α j ≠ 13) →
      tupleGcd 13 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 13 α := by
  let U : List ℕ := [2, 3, 4, 5, 6]
  let Urest : List ℕ := [6]
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let gs : List ℕ := [1]
  let ps : List ℕ := [13]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 13 U :=
    unitsHalfSound_of_check 13 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 13 ∧ Nat.Coprime t 13 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 13 :=
    uallCoprime_of_check 13 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 13 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 13 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 2) (t2 := 3) (t3 := 4)
    (t4 := 5) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d14 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 14 α → (∀ i j : Fin 6, α i + α j ≠ 14) →
      tupleGcd 14 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 14 α := by
  let U : List ℕ := [3, 5]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 9, 11, 13]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 7]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 14 U :=
    unitsHalfSound_of_check 14 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 14 ∧ Nat.Coprime t 14 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 14 :=
    uallCoprime_of_check 14 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 14 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 14 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 1)
    (t4 := 1) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d15 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 15 α → (∀ i j : Fin 6, α i + α j ≠ 15) →
      tupleGcd 15 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 15 α := by
  let U : List ℕ := [2, 4, 7]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2, 4, 7, 8, 11, 13, 14]
  let gs : List ℕ := [1, 3]
  let ps : List ℕ := [3, 5]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 15 U :=
    unitsHalfSound_of_check 15 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 15 ∧ Nat.Coprime t 15 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 15 :=
    uallCoprime_of_check 15 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 15 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 15 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 2) (t2 := 4) (t3 := 7)
    (t4 := 1) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d16 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 16 α → (∀ i j : Fin 6, α i + α j ≠ 16) →
      tupleGcd 16 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 16 α := by
  let U : List ℕ := [3, 5, 7]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 16 U :=
    unitsHalfSound_of_check 16 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 16 ∧ Nat.Coprime t 16 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 16 :=
    uallCoprime_of_check 16 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 16 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 16 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 7)
    (t4 := 1) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d17 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 17 α → (∀ i j : Fin 6, α i + α j ≠ 17) →
      tupleGcd 17 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 17 α := by
  let U : List ℕ := [2, 3, 4, 5, 6, 7, 8]
  let Urest : List ℕ := [6, 7, 8]
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  let gs : List ℕ := [1]
  let ps : List ℕ := [17]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 17 U :=
    unitsHalfSound_of_check 17 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 17 ∧ Nat.Coprime t 17 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 17 :=
    uallCoprime_of_check 17 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 17 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 17 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 2) (t2 := 3) (t3 := 4)
    (t4 := 5) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d20 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 20 α → (∀ i j : Fin 6, α i + α j ≠ 20) →
      tupleGcd 20 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 20 α := by
  let U : List ℕ := [3, 7, 9]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 7, 9, 11, 13, 17, 19]
  let gs : List ℕ := [1, 2, 4]
  let ps : List ℕ := [2, 5]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 20 U :=
    unitsHalfSound_of_check 20 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 20 ∧ Nat.Coprime t 20 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 20 :=
    uallCoprime_of_check 20 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 20 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 20 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 7) (t3 := 9)
    (t4 := 1) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d26 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 26 α → (∀ i j : Fin 6, α i + α j ≠ 26) →
      tupleGcd 26 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 26 α := by
  let U : List ℕ := [3, 5, 7, 9, 11]
  let Urest : List ℕ := [11]
  let Uall : List ℕ := [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 13]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 26 U :=
    unitsHalfSound_of_check 26 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 26 ∧ Nat.Coprime t 26 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 26 :=
    uallCoprime_of_check 26 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 26 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 26 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 7)
    (t4 := 9) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d28 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 28 α → (∀ i j : Fin 6, α i + α j ≠ 28) →
      tupleGcd 28 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 28 α := by
  let U : List ℕ := [3, 5, 9, 11, 13]
  let Urest : List ℕ := [13]
  let Uall : List ℕ := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27]
  let gs : List ℕ := [1, 2, 4]
  let ps : List ℕ := [2, 7]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 28 U :=
    unitsHalfSound_of_check 28 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 28 ∧ Nat.Coprime t 28 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 28 :=
    uallCoprime_of_check 28 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 28 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 28 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 9)
    (t4 := 11) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d30 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 30 α → (∀ i j : Fin 6, α i + α j ≠ 30) →
      tupleGcd 30 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 30 α := by
  let U : List ℕ := [7, 11, 13]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]
  let gs : List ℕ := [1, 2, 3, 5, 6]
  let ps : List ℕ := [2, 3, 5]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 30 U :=
    unitsHalfSound_of_check 30 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 30 ∧ Nat.Coprime t 30 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 30 :=
    uallCoprime_of_check 30 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 30 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 30 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 7) (t2 := 11) (t3 := 13)
    (t4 := 1) (mode := 2) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d34 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 34 α → (∀ i j : Fin 6, α i + α j ≠ 34) →
      tupleGcd 34 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 34 α := by
  let U : List ℕ := [3, 5, 7, 9, 11, 13, 15]
  let Urest : List ℕ := [11, 13, 15]
  let Uall : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 17]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 34 U :=
    unitsHalfSound_of_check 34 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 34 ∧ Nat.Coprime t 34 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 34 :=
    uallCoprime_of_check 34 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 34 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 34 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 7)
    (t4 := 9) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d51 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 51 α → (∀ i j : Fin 6, α i + α j ≠ 51) →
      tupleGcd 51 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 51 α := by
  let U : List ℕ := [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 20, 22, 23, 25]
  let Urest : List ℕ := [8, 10, 11, 13, 14, 16, 19, 20, 22, 23, 25]
  let Uall : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 20, 22, 23, 25, 26, 28, 29,
                        31, 32, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49,
                        50]
  let gs : List ℕ := [1, 3]
  let ps : List ℕ := [3, 17]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 51 U :=
    unitsHalfSound_of_check 51 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 51 ∧ Nat.Coprime t 51 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 51 :=
    uallCoprime_of_check 51 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 51 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 51 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact primitive_universal_of_fastAll (t1 := 2) (t2 := 4) (t3 := 5)
    (t4 := 7) (mode := 0) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d52 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 52 α → (∀ i j : Fin 6, α i + α j ≠ 52) →
      tupleGcd 52 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 52 α := by
  let U : List ℕ := [3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25]
  let Urest : List ℕ := [11, 15, 17, 19, 21, 23, 25]
  let Uall : List ℕ := [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 41,
                        43, 45, 47, 49, 51]
  let gs : List ℕ := [1, 2, 4]
  let ps : List ℕ := [2, 13]
  let W : List Tuple6 := [
      (1, 14, 27, 30, 40, 44)]
  have hU : UnitsHalfSound 52 U :=
    unitsHalfSound_of_check 52 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 52 ∧ Nat.Coprime t 52 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 52 :=
    uallCoprime_of_check 52 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 52 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 52 (toFin6 w) :=
    fun w hw ↦ by
    simp only [W, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, fermat_d104_complete_two_witness_closure.1⟩
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 7)
    (t4 := 9) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d56 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 56 α → (∀ i j : Fin 6, α i + α j ≠ 56) →
      tupleGcd 56 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 56 α := by
  let U : List ℕ := [3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27]
  let Urest : List ℕ := [13, 15, 17, 19, 23, 25, 27]
  let Uall : List ℕ := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43,
                        45, 47, 51, 53, 55]
  let gs : List ℕ := [1, 2, 4, 7]
  let ps : List ℕ := [2, 7]
  let W : List Tuple6 := [
      (1, 9, 29, 37, 42, 50),
      (1, 10, 29, 36, 42, 50),
      (1, 15, 29, 32, 43, 48),
      (1, 15, 29, 36, 43, 44),
      (1, 18, 21, 29, 49, 50),
      (1, 18, 29, 34, 42, 44),
      (2, 10, 21, 34, 49, 52)]
  have hU : UnitsHalfSound 56 U :=
    unitsHalfSound_of_check 56 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 56 ∧ Nat.Coprime t 56 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 56 :=
    uallCoprime_of_check 56 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 56 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 56 (toFin6 w) :=
    fun w hw ↦ by
    rcases fermat_d112_complete_eight_witness_closure with
      ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, le_rfl, h1⟩
    · exact ⟨1, le_rfl, h2⟩
    · exact ⟨1, le_rfl, h3⟩
    · exact ⟨1, le_rfl, h4⟩
    · exact ⟨1, le_rfl, h5⟩
    · exact ⟨1, le_rfl, h6⟩
    · exact ⟨1, le_rfl, h7⟩
  exact primitive_universal_of_fastAll (t1 := 3) (t2 := 5) (t3 := 9)
    (t4 := 11) (mode := 1) (W := W) (U := U) (Urest := Urest) (Uall := Uall)
    (gs := gs) (ps := ps) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private def uHalf60 : List ℕ := [7, 11, 13, 17, 19, 23, 29]
private def uRest60 : List ℕ := [19, 23, 29]
private def uAll60 : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59]
private def ps60 : List ℕ := [2, 3, 5]
private def gs60 : List ℕ := [1, 2, 3, 4, 5, 6, 10, 12]
private def wList60 : List Tuple6 := [
    (1, 3, 32, 44, 49, 51),
    (1, 7, 32, 41, 47, 52),
    (1, 8, 9, 49, 56, 57),
    (1, 13, 16, 41, 53, 56),
    (1, 16, 25, 31, 52, 55),
    (1, 17, 27, 31, 47, 57),
    (3, 4, 15, 51, 52, 55),
    (3, 4, 25, 45, 51, 52),
    (4, 16, 25, 28, 52, 55)]

private lemma chk_d60_g1 :
    (genRange 60 1 7 11 13 17 1 1 35 true false inv60
      [] [] uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g2 :
    (genRange 60 2 7 11 13 17 1 2 35 false true
      (fun _ ↦ 0) [2, 3, 5] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g3 :
    (genRange 60 3 7 11 13 17 1 3 35 false true
      (fun _ ↦ 0) [3, 4, 5] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g4 :
    (genRange 60 4 7 11 13 17 1 4 35 false true
      (fun _ ↦ 0) [4, 5, 6] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g5 :
    (genRange 60 5 7 11 13 17 1 5 35 false true
      (fun _ ↦ 0) [5, 6] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g6 :
    (genRange 60 6 7 11 13 17 1 6 34 false true
      (fun _ ↦ 0) [6, 10, 15] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g10 :
    (genRange 60 10 7 11 13 17 1 10 34 false true
      (fun _ ↦ 0) [10, 12, 15] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma chk_d60_g12 :
    (genRange 60 12 7 11 13 17 1 12 33 false true
      (fun _ ↦ 0) [12, 15, 20] ps60 uHalf60 uRest60).all
      (checkClosedBool 60 wList60 (1 :: uHalf60) uAll60) = true := by
  decide +kernel

private lemma prim_closed_d60 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 60 α → (∀ i j : Fin 6, α i + α j ≠ 60) →
      tupleGcd 60 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 60 α := by
  have hU : UnitsHalfSound 60 uHalf60 :=
    unitsHalfSound_of_check 60 uHalf60 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest60, 1 ≤ t ∧ t < 60 ∧ Nat.Coprime t 60 := by decide +kernel
  have hUall : ∀ t ∈ uAll60, Nat.Coprime t 60 :=
    uallCoprime_of_check 60 uAll60 (by decide +kernel)
  have hps : ∀ p ∈ ps60, 2 ≤ p ∧ p ∣ 60 := by decide +kernel
  have hW : ∀ w ∈ wList60, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 60 (toFin6 w) :=
    fun w hw ↦ by
    rcases fermat_d60_all_six_survivors_closed_one_hop_400_of_400 with
      ⟨h1, h2, h3, h4, h5, h6⟩
    rcases fermat_d60_nonunit_three_survivors_closed with ⟨h7, h8, h9⟩
    simp only [wList60, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, le_rfl, h1⟩
    · exact ⟨1, le_rfl, h2⟩
    · exact ⟨1, le_rfl, h3⟩
    · exact ⟨1, le_rfl, h4⟩
    · exact ⟨1, le_rfl, h5⟩
    · exact ⟨1, le_rfl, h6⟩
    · exact ⟨1, le_rfl, h7⟩
    · exact ⟨1, le_rfl, h8⟩
    · exact ⟨1, le_rfl, h9⟩
  refine primitive_universal_closure_of_split (W := wList60) (U := uHalf60)
    (Uall := uAll60) (gs := gs60) (ps := ps60) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs60, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0 | hg0 | hg0 | hg0 | hg0
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun _ ↦ ⟨rfl, inv60_sound⟩)
      (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d60_g1
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 2 [2, 3, 5] :=
      divsSound_of_check 60 2 [2, 3, 5] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 3 [3, 4, 5] :=
      divsSound_of_check 60 3 [3, 4, 5] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g3
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 4 [4, 5, 6] :=
      divsSound_of_check 60 4 [4, 5, 6] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g4
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 5 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 5 [5, 6] :=
      divsSound_of_check 60 5 [5, 6] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g5
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 6 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 6 [6, 10, 15] :=
      divsSound_of_check 60 6 [6, 10, 15] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g6
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 10 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 10 [10, 12, 15] :=
      divsSound_of_check 60 10 [10, 12, 15] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g10
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 12 ≤ Nat.gcd (α i) 60 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 60 12 [12, 15, 20] :=
      divsSound_of_check 60 12 [12, 15, 20] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d60_g12
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def uHalf104 : List ℕ := [3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37,
                               41, 43, 45, 47, 49, 51]
private def uRest104 : List ℕ := [11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 41, 43, 45,
                               47, 49, 51]
private def uAll104 : List ℕ := [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37,
                              41, 43, 45, 47, 49, 51, 53, 55, 57,
                              59, 61, 63, 67, 69, 71, 73, 75, 77,
                              79, 81, 83, 85, 87, 89, 93, 95, 97,
                              99, 101, 103]
private def ps104 : List ℕ := [2, 13]
private def gs104 : List ℕ := [1, 2, 4, 8]
private def wList104 : List Tuple6 := [
    (1, 27, 53, 56, 79, 96)]

private lemma chk_d104_g1_lo :
    (genRange 104 1 3 5 7 9 1 1 17 true false inv104
      [] [] uHalf104 uRest104).all
      (checkClosedBool 104 wList104 (1 :: uHalf104) uAll104) = true := by
  decide +kernel

private lemma chk_d104_g1_hi :
    (genRange 104 1 3 5 7 9 1 18 62 true false
      inv104 [] [] uHalf104 uRest104).all
      (checkClosedBool 104 wList104 (1 :: uHalf104) uAll104) = true := by
  decide +kernel

private lemma chk_d104_g2 :
    (genRange 104 2 3 5 7 9 1 2 62 false true
      (fun _ ↦ 0) [2, 13] ps104 uHalf104 uRest104).all
      (checkClosedBool 104 wList104 (1 :: uHalf104) uAll104) = true := by
  decide +kernel

private lemma chk_d104_g4 :
    (genRange 104 4 3 5 7 9 1 4 61 false true
      (fun _ ↦ 0) [4, 13] ps104 uHalf104 uRest104).all
      (checkClosedBool 104 wList104 (1 :: uHalf104) uAll104) = true := by
  decide +kernel

private lemma chk_d104_g8 :
    (genRange 104 8 3 5 7 9 1 8 60 false true
      (fun _ ↦ 0) [8, 13] ps104 uHalf104 uRest104).all
      (checkClosedBool 104 wList104 (1 :: uHalf104) uAll104) = true := by
  decide +kernel

private lemma prim_closed_d104 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 104 α → (∀ i j : Fin 6, α i + α j ≠ 104) →
      tupleGcd 104 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 104 α := by
  have hU : UnitsHalfSound 104 uHalf104 :=
    unitsHalfSound_of_check 104 uHalf104 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest104, 1 ≤ t ∧ t < 104 ∧ Nat.Coprime t 104 := by decide +kernel
  have hUall : ∀ t ∈ uAll104, Nat.Coprime t 104 :=
    uallCoprime_of_check 104 uAll104 (by decide +kernel)
  have hps : ∀ p ∈ ps104, 2 ≤ p ∧ p ∣ 104 := by decide +kernel
  have hW : ∀ w ∈ wList104, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 104 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList104, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, fermat_d104_complete_two_witness_closure.2⟩
  refine primitive_universal_closure_of_split (W := wList104) (U := uHalf104)
    (Uall := uAll104) (gs := gs104) (ps := ps104) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs104, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 104 := fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hmid : α 1 ≤ 17
    · exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
        (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun _ ↦ ⟨rfl, inv104_sound⟩)
        (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d104_g1_lo
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hmid
    · exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
        (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun _ ↦ ⟨rfl, inv104_sound⟩)
        (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d104_g1_hi
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 104 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 104 2 [2, 13] :=
      divsSound_of_check 104 2 [2, 13] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d104_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 104 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 104 4 [4, 13] :=
      divsSound_of_check 104 4 [4, 13] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d104_g4
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 8 ≤ Nat.gcd (α i) 104 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 104 8 [8, 13] :=
      divsSound_of_check 104 8 [8, 13] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d104_g8
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def uHalf112 : List ℕ := [3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41,
                               43, 45, 47, 51, 53, 55]
private def uRest112 : List ℕ := [13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47,
                               51, 53, 55]
private def uAll112 : List ℕ := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39,
                              41, 43, 45, 47, 51, 53, 55, 57, 59,
                              61, 65, 67, 69, 71, 73, 75, 79, 81,
                              83, 85, 87, 89, 93, 95, 97, 99, 101,
                              103, 107, 109, 111]
private def ps112 : List ℕ := [2, 7]
private def gs112 : List ℕ := [1, 2, 4, 7]
private def wList112 : List Tuple6 := [
    (1, 29, 57, 60, 85, 104)]

private lemma chk_d112_g1_lo :
    (genRange 112 1 3 5 9 11 1 1 17 true false inv112
      [] [] uHalf112 uRest112).all
      (checkClosedBool 112 wList112 (1 :: uHalf112) uAll112) = true := by
  decide +kernel

private lemma chk_d112_g1_hi :
    (genRange 112 1 3 5 9 11 1 18 67 true false
      inv112 [] [] uHalf112 uRest112).all
      (checkClosedBool 112 wList112 (1 :: uHalf112) uAll112) = true := by
  decide +kernel

private lemma chk_d112_g2 :
    (genRange 112 2 3 5 9 11 1 2 66 false true
      (fun _ ↦ 0) [2, 7] ps112 uHalf112 uRest112).all
      (checkClosedBool 112 wList112 (1 :: uHalf112) uAll112) = true := by
  decide +kernel

private lemma chk_d112_g4 :
    (genRange 112 4 3 5 9 11 1 4 66 false true
      (fun _ ↦ 0) [4, 7] ps112 uHalf112 uRest112).all
      (checkClosedBool 112 wList112 (1 :: uHalf112) uAll112) = true := by
  decide +kernel

private lemma chk_d112_g7 :
    (genRange 112 7 3 5 9 11 1 7 65 false true
      (fun _ ↦ 0) [7, 8] ps112 uHalf112 uRest112).all
      (checkClosedBool 112 wList112 (1 :: uHalf112) uAll112) = true := by
  decide +kernel

private lemma prim_closed_d112 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 112 α → (∀ i j : Fin 6, α i + α j ≠ 112) →
      tupleGcd 112 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 112 α := by
  have hU : UnitsHalfSound 112 uHalf112 :=
    unitsHalfSound_of_check 112 uHalf112 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest112, 1 ≤ t ∧ t < 112 ∧ Nat.Coprime t 112 := by decide +kernel
  have hUall : ∀ t ∈ uAll112, Nat.Coprime t 112 :=
    uallCoprime_of_check 112 uAll112 (by decide +kernel)
  have hps : ∀ p ∈ ps112, 2 ≤ p ∧ p ∣ 112 := by decide +kernel
  have hW : ∀ w ∈ wList112, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 112 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList112, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, fermat_d112_complete_eight_witness_closure.2.2.2.2.2.2.2⟩
  refine primitive_universal_closure_of_split (W := wList112) (U := uHalf112)
    (Uall := uAll112) (gs := gs112) (ps := ps112) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs112, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 112 := fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hmid : α 1 ≤ 17
    · exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
        (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun _ ↦ ⟨rfl, inv112_sound⟩)
        (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d112_g1_lo
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hmid
    · exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
        (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun _ ↦ ⟨rfl, inv112_sound⟩)
        (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d112_g1_hi
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 112 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 112 2 [2, 7] :=
      divsSound_of_check 112 2 [2, 7] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d112_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 112 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 112 4 [4, 7] :=
      divsSound_of_check 112 4 [4, 7] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d112_g4
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 7 ≤ Nat.gcd (α i) 112 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 112 7 [7, 8] :=
      divsSound_of_check 112 7 [7, 8] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d112_g7
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def uHalf102 : List ℕ := [5, 7, 11, 13, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49]
private def uRest102 : List ℕ := [19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49]
private def uAll102 : List ℕ := [1, 5, 7, 11, 13, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53,
                              55, 59, 61, 65, 67, 71, 73, 77, 79,
                              83, 89, 91, 95, 97, 101]
private def ps102 : List ℕ := [2, 3, 17]
private def gs102 : List ℕ := [1, 2, 3, 6]
private def wList102 : List Tuple6 := [
    (1, 6, 16, 84, 99, 100),
    (1, 8, 54, 59, 84, 100),
    (1, 13, 36, 77, 83, 96),
    (1, 14, 16, 82, 93, 100),
    (1, 15, 52, 70, 72, 96),
    (1, 16, 27, 78, 84, 100),
    (1, 16, 28, 62, 99, 100),
    (1, 16, 36, 70, 84, 99),
    (1, 16, 42, 54, 93, 100),
    (1, 16, 54, 66, 69, 100),
    (1, 16, 54, 69, 70, 96),
    (1, 18, 52, 69, 70, 96),
    (1, 32, 35, 54, 84, 100),
    (1, 35, 36, 52, 86, 96),
    (1, 35, 36, 54, 84, 96),
    (1, 36, 48, 52, 70, 99),
    (1, 36, 52, 57, 70, 90),
    (1, 40, 52, 69, 70, 74),
    (1, 46, 52, 57, 70, 80),
    (2, 15, 48, 70, 72, 99),
    (2, 15, 57, 64, 70, 98),
    (2, 15, 57, 70, 72, 90),
    (2, 18, 48, 69, 70, 99),
    (2, 18, 57, 69, 70, 90),
    (2, 40, 51, 69, 70, 74)]

private lemma chk_d102_g1_lo :
    (genRange 102 1 5 7 11 13 2 1 16 true false inv102
      [] [] uHalf102 uRest102).all
      (checkClosedBool 102 wList102 (1 :: uHalf102) uAll102) = true := by
  decide +kernel

private lemma chk_d102_g1_hi :
    (genRange 102 1 5 7 11 13 2 17 61 true false
      inv102 [] [] uHalf102 uRest102).all
      (checkClosedBool 102 wList102 (1 :: uHalf102) uAll102) = true := by
  decide +kernel

private lemma chk_d102_g2 :
    (genRange 102 2 5 7 11 13 2 2 60 false true
      (fun _ ↦ 0) [2, 3, 17] ps102 uHalf102 uRest102).all
      (checkClosedBool 102 wList102 (1 :: uHalf102) uAll102) = true := by
  decide +kernel

private lemma chk_d102_g3 :
    (genRange 102 3 5 7 11 13 2 3 60 false true
      (fun _ ↦ 0) [3, 17] ps102 uHalf102 uRest102).all
      (checkClosedBool 102 wList102 (1 :: uHalf102) uAll102) = true := by
  decide +kernel

private lemma chk_d102_g6 :
    (genRange 102 6 5 7 11 13 2 6 60 false true
      (fun _ ↦ 0) [6, 17] ps102 uHalf102 uRest102).all
      (checkClosedBool 102 wList102 (1 :: uHalf102) uAll102) = true := by
  decide +kernel

private lemma prim_closed_d102 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 102 α → (∀ i j : Fin 6, α i + α j ≠ 102) →
      tupleGcd 102 α = 1 → ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 102 α := by
  have hU : UnitsHalfSound 102 uHalf102 :=
    unitsHalfSound_of_check 102 uHalf102 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest102, 1 ≤ t ∧ t < 102 ∧ Nat.Coprime t 102 := by decide +kernel
  have hUall : ∀ t ∈ uAll102, Nat.Coprime t 102 :=
    uallCoprime_of_check 102 uAll102 (by decide +kernel)
  have hps : ∀ p ∈ ps102, 2 ≤ p ∧ p ∣ 102 := by decide +kernel
  have hW : ∀ w ∈ wList102, ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 102 (toFin6 w) :=
    fun w hw ↦ by
    rcases fermat_d102_complete_twentyfive_witness_closure with
      ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩,
       ⟨h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩⟩
    simp only [wList102, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact ⟨1, by decide, h1⟩
    · exact ⟨1, by decide, h2⟩
    · exact ⟨1, by decide, h3⟩
    · exact ⟨2, le_rfl, h4⟩
    · exact ⟨1, by decide, h5⟩
    · exact ⟨1, by decide, h6⟩
    · exact ⟨2, le_rfl, h7⟩
    · exact ⟨1, by decide, h8⟩
    · exact ⟨1, by decide, h9⟩
    · exact ⟨1, by decide, h10⟩
    · exact ⟨1, by decide, h11⟩
    · exact ⟨1, by decide, h12⟩
    · exact ⟨1, by decide, h13⟩
    · exact ⟨1, by decide, h14⟩
    · exact ⟨1, by decide, h15⟩
    · exact ⟨1, by decide, h16⟩
    · exact ⟨1, by decide, h17⟩
    · exact ⟨2, le_rfl, h18⟩
    · exact ⟨2, le_rfl, h19⟩
    · exact ⟨1, by decide, h20⟩
    · exact ⟨1, by decide, h21⟩
    · exact ⟨1, by decide, h22⟩
    · exact ⟨1, by decide, h23⟩
    · exact ⟨1, by decide, h24⟩
    · exact ⟨1, by decide, h25⟩
  refine primitive_universal_closure_of_split (W := wList102) (U := uHalf102)
    (Uall := uAll102) (gs := gs102) (ps := ps102) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs102, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 102 := fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hmid : α 1 ≤ 16
    · exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
        (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) (fun _ ↦ ⟨rfl, inv102_sound⟩)
        (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d102_g1_lo
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hmid
    · exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
        (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) (fun _ ↦ ⟨rfl, inv102_sound⟩)
        (fun h ↦ by cases h) (fun _ h ↦ by cases h) hU.1 hUrest chk_d102_g1_hi
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 102 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 102 2 [2, 3, 17] :=
      divsSound_of_check 102 2 [2, 3, 17] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d102_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 102 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 102 3 [3, 17] :=
      divsSound_of_check 102 3 [3, 17] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d102_g3
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 6 ≤ Nat.gcd (α i) 102 := fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 102 6 [6, 17] :=
      divsSound_of_check 102 6 [6, 17] (by decide +kernel)
    exact genRange_all_closed_hit (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d102_g6
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2


/-- **`d = 60` UNIT OPPOSITE-PAIR-FREE UNIVERSAL EXHAUSTIVENESS THEOREM (`400/400`)
(`fermat_d60_unit_exhaustive_universal_closure`)**:
At degree `d = 60`, **EVERY** opposite-pair-free Shioda–Hodge 6-tuple (`∀ α : Fin 6 → ℕ`)
carrying at least one unit coordinate (`∃ i, Nat.Coprime (α i) 60`) closes to
`HasShioda33SurfaceJoin` in `≤ 1` pure `(1,1)` two-pair cone-join step in the Lean 4 kernel
with zero dependency on Python (`∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 60 α`)! -/
theorem fermat_d60_unit_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 60 α → (∀ i j : Fin 6, α i + α j ≠ 60) →
      (∃ i : Fin 6, Nat.Coprime (α i) 60) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 60 α := by
  intro α hα hopp ⟨i0, hi0⟩
  have hprim : tupleGcd 60 α = 1 :=
    Nat.eq_one_of_dvd_one (hi0 ▸ Nat.dvd_gcd (tupleGcd_dvd_apply 60 α i0) (tupleGcd_dvd_d 60 α))
  exact prim_closed_d60 α hα hopp hprim

/-- **`X₆₀⁴` ALL `10` DIVISORS (`{3, 4, 5, 6, 10, 12, 15, 20, 30, 60}`) UNIVERSAL COMPLETENESS THEOREM
(`fermat_X60_all_divisors_exhaustive_universal_closure`)**:
**EVERY** antipodal-pair-free Shioda–Hodge 6-tuple on `X₆₀⁴` (`∀ α : Fin 6 → ℕ`, WITHOUT primitivity or
unit assumptions — all `738/738` orbits!) closes to `HasShioda33SurfaceJoin` in `≤ 1` pure `(1,1)`
two-pair cone-join step! -/
theorem fermat_X60_all_divisors_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 60 α → (∀ i j : Fin 6, α i + α j ≠ 60) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 60 α := by
  refine full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([3, 4, 5, 6, 10, 12, 15, 20, 30, 60] : List ℕ) :=
    mem_divisors_of_check 60 [3, 4, 5, 6, 10, 12, 15, 20, 30, 60] (by decide +kernel) hm3 hmd
      (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d3 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d5 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d6 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d10 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d12 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d15 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d20 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d30 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d60 α' hsh' hopp' hprim'

/-- **`X₁₀₄⁴` ALL `6` DIVISORS (`{4, 8, 13, 26, 52, 104}`) UNIVERSAL COMPLETENESS THEOREM
(`fermat_X104_exhaustive_universal_closure`)**:
**EVERY** antipodal-pair-free Shioda–Hodge 6-tuple on **`X₁₀₄⁴`** (`104 = 2³·13`), above Rinaldi's
(September 2026) `m ≤ 100` threshold (`∀ α : Fin 6 → ℕ`, all divisors and all `76/76` orbits!),
closes to `HasShioda33SurfaceJoin` in `≤ 1` pure `(1,1)` two-pair cone-join step in the Lean 4
kernel with zero dependency on Python! -/
theorem fermat_X104_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 104 α → (∀ i j : Fin 6, α i + α j ≠ 104) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 104 α := by
  refine full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([4, 8, 13, 26, 52, 104] : List ℕ) :=
    mem_divisors_of_check 104 [4, 8, 13, 26, 52, 104] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d8 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d13 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d26 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d52 α' hsh' hopp' hprim'
  · exact prim_closed_d104 α' hsh' hopp' hprim'

/-- **`X₁₁₂⁴` ALL `8` DIVISORS (`{4, 7, 8, 14, 16, 28, 56, 112}`) UNIVERSAL COMPLETENESS THEOREM
(`fermat_X112_exhaustive_universal_closure`)**:
**EVERY** antipodal-pair-free Shioda–Hodge 6-tuple on **`X₁₁₂⁴`** (`112 = 2⁴·7`), above Rinaldi's
(September 2026) `m ≤ 100` threshold (`∀ α : Fin 6 → ℕ`, all divisors and all `128/128` orbits!),
closes to `HasShioda33SurfaceJoin` in `≤ 1` pure `(1,1)` two-pair cone-join step in the Lean 4
kernel with zero dependency on Python! -/
theorem fermat_X112_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 112 α → (∀ i j : Fin 6, α i + α j ≠ 112) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 112 α := by
  refine full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([4, 7, 8, 14, 16, 28, 56, 112] : List ℕ) :=
    mem_divisors_of_check 112 [4, 7, 8, 14, 16, 28, 56, 112] (by decide +kernel) hm3 hmd
      (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d7 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d8 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d14 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d16 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d28 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d56 α' hsh' hopp' hprim'
  · exact prim_closed_d112 α' hsh' hopp' hprim'

/-- **`X₁₀₂⁴` ALL `6` DIVISORS (`{3, 6, 17, 34, 51, 102}`) UNIVERSAL COMPLETENESS THEOREM
(`fermat_X102_exhaustive_universal_closure`)**:
**EVERY** antipodal-pair-free Shioda–Hodge 6-tuple on **`X₁₀₂⁴`** (`102 = 2·3·17`) with 3 distinct
primes, above Rinaldi's (September 2026) `m ≤ 100` threshold (`∀ α : Fin 6 → ℕ`, all unit and
non-unit `95/95` orbits across all divisors!), closes to `HasShioda33SurfaceJoin` in `≤ 2` pure
`(1,1)` two-pair cone-join steps in the Lean 4 kernel with zero dependency on Python! -/
theorem fermat_X102_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 102 α → (∀ i j : Fin 6, α i + α j ≠ 102) →
      ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 102 α := by
  refine full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([3, 6, 17, 34, 51, 102] : List ℕ) :=
    mem_divisors_of_check 102 [3, 6, 17, 34, 51, 102] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d3 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d6 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d17 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d34 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d51 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d102 α' hsh' hopp' hprim'

/-- **MASTER UNIVERSAL COMPLETENESS SYNTHESIS**
(`fermat_exhaustive_universal_completeness_master_synthesis`):
Unifies in a single theorem that all antipodal-pair-free Shioda–Hodge 6-tuples on the Fermat
4-folds `X₆₀⁴`, `X₁₀₄⁴`, `X₁₁₂⁴`, and `X₁₀₂⁴` (`∀ α : Fin 6 → ℕ`, including all divisors!)
close to `HasShioda33SurfaceJoin` via pure `(1,1)` two-pair cone-join with zero dependency on Python! -/
theorem fermat_exhaustive_universal_completeness_master_synthesis :
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 60 α → (∀ i j : Fin 6, α i + α j ≠ 60) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 60 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 104 α → (∀ i j : Fin 6, α i + α j ≠ 104) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 104 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 112 α → (∀ i j : Fin 6, α i + α j ≠ 112) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 112 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 102 α → (∀ i j : Fin 6, α i + α j ≠ 102) →
      ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 102 α) :=
  ⟨fermat_X60_all_divisors_exhaustive_universal_closure,
   fermat_X104_exhaustive_universal_closure,
   fermat_X112_exhaustive_universal_closure,
   fermat_X102_exhaustive_universal_closure⟩

end UniversalFermatFourfoldCompleteness

end HodgeConjecture.Research
