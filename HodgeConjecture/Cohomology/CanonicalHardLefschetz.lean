/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.RationalFundamentalClass
public import HodgeConjecture.Foundations.PolarizedHodge
public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# Phase 25A: Unconditional Hard Lefschetz, Primitive Decomposition, Weil Star Formula,
# and Hodge–Riemann Bilinear Relations (Polarized Hodge Structures)

This module proves the complete classical Kähler–Hodge package **unconditionally** and with
**ZERO free fields** and **ZERO Legacy dependencies**, targeting exclusively the official
zero-free-field Clay statement `HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`:

1. **Pointwise & Global `[Λ, L] = (n - k) • id` and `[Λ, L^r]` Commutators**:
   - Proves the Euler degree identity `∑_a θ_a ∧ ι_{e_a} α = k • α` on `ℂ^n`.
   - Proves `[Λ, L] = (n - k) • id` and the iterated commutator `[Λ, L^r]` for every real
     Kähler-positive `(1, 1)`-form `ω₀` and globally on `CInfDifferentialForm n M k`.
2. **Unconditional Analytic Hard Lefschetz & Primitive Decomposition**:
   - Proves by elementary `L²`-norm recursion and strong induction on `k ≤ n` that
     `L^{n - k} : ℋ^k_{C^∞}(M, g) → ℋ^{2n - k}_{C^∞}(M, g)` is bijective on every compact
     Hausdorff Kähler manifold `(M, g)` with finite-dimensional harmonic spaces.
   - Proves the analytic primitive decomposition `ℋ^k = P^k ⊕ L(ℋ^{k - 2})` and the exact
     characterization `P^k = ker(Λ) = ker(L^{n - k + 1})`.
3. **Unconditional Rational Hard Lefschetz on Every Smooth Projective Variety `X / Spec ℂ`**:
   - Proves `smoothProjective_hardLefschetz_bijective`, `smoothProjective_hardLefschetzEquiv`,
     `smoothProjective_hardLefschetz_hodgeClasses_bijective`,
     `smoothProjective_rationalPrimitiveHodgeSubstructure`,
     `smoothProjective_rationalLefschetz_isCompl`, and
     `satisfiesClayHodgeConjectureAt_of_hardLefschetz_transfer`.
4. **Weil Primitive Hodge-Star Formula & Hodge–Riemann Bilinear Relations** (Sections 4–5).
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum TensorProduct
open CategoryTheory AlgebraicGeometry MeasureTheory Set HodgeConjecture.Cycles
  HodgeConjecture.Statement

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Pointwise and Global sl₂ Commutators ([Λ, L] = (n - k)·id and [Λ, L^r]) ===

section Sl2Commutators

/-- Helper: `altDomCast` composition of two degree equalities. -/
private lemma altDomCast_comp_eq {n a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altDomCast h2 (altDomCast h1 α) = altDomCast (h1.trans h2) α := by
  ext v; rfl

/-- Helper: `altWedge` associativity for two `1`-forms on the left:
`(θ₁ ∧ θ₂) ∧ α = θ₁ ∧ (θ₂ ∧ α)`. -/
private lemma altWedge_two_oneForms_left {n k : ℕ}
    (θ₁ θ₂ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 + k = k + 2) (altWedge (altWedge θ₁ θ₂) α) =
      altDomCast (by omega : 1 + (k + 1) = k + 2)
        (altWedge θ₁ (altDomCast (by omega : 1 + k = k + 1) (altWedge θ₂ α))) := by
  have ha := altWedge_assoc θ₁ θ₂ α
  ext v
  have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (1 + (1 + k))]→L[ℝ] ℂ ↦
      f (v ∘ finCongr (by omega : 1 + (1 + k) = k + 2))) ha
  simp only [altDomCast_apply] at h1 ⊢
  have hl : (v ∘ finCongr (by omega : 1 + (1 + k) = k + 2)) ∘ finCongr (Nat.add_assoc 1 1 k) =
      v ∘ finCongr (by omega : 2 + k = k + 2) := by funext i; rfl
  rw [hl] at h1
  rw [h1]
  have hden : (((1 : ℕ).factorial * (k + 1).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 1) (Nat.factorial_ne_zero (k + 1))
  apply mul_left_cancel₀ hden
  have hfac : (((1 : ℕ).factorial * (1 + k).factorial : ℕ) : ℂ) =
      (((1 : ℕ).factorial * (k + 1).factorial : ℕ) : ℂ) := by
    have hk' : 1 + k = k + 1 := by omega
    rw [hk']
  rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
  refine Fintype.sum_equiv (Equiv.permCongr
      (finCongr (by omega : 1 + (1 + k) = 1 + (k + 1)))) _ _ fun τ ↦ ?_
  rw [Equiv.Perm.sign_permCongr]
  congr 1

/-- **Euler Degree Operator Identity on `ℂ^n`**:
for every `(k + 1)`-form `α` on `ℂ^n`, `∑_{a : Fin (2n)} e^a ∧ ι_{e_a} α = (k + 1) • α`. -/
theorem altEuler_stdRealBasis {n k : ℕ} (α : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    ∑ a : Fin (2 * n),
      altDomCast (by omega : 1 + k = k + 1)
        (altWedge (realCoordOneForm a) (altContract (stdRealBasis n a) α)) =
      ((k + 1 : ℕ) : ℂ) • α := by
  ext v
  rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp_rw [altWedge_one_left, altContract_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin (k + 1),
      (∑ a : Fin (2 * n),
        ((-1 : ℂ) ^ i.val) * realCoordOneForm a ![v i] *
          α (Fin.cons (stdRealBasis n a) (i.removeNth v))) = α v := by
    intro i
    have hpull :
        (∑ a : Fin (2 * n),
          ((-1 : ℂ) ^ i.val) * realCoordOneForm a ![v i] *
            α (Fin.cons (stdRealBasis n a) (i.removeNth v))) =
        ((-1 : ℂ) ^ i.val) *
          ∑ a : Fin (2 * n),
            (((stdRealBasis n).repr (v i) a : ℝ) : ℂ) *
              α (Fin.cons (stdRealBasis n a) (i.removeNth v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrc : realCoordOneForm a ![v i] = (((stdRealBasis n).repr (v i) a : ℝ) : ℂ) := rfl
      rw [hrc, mul_assoc]
    rw [hpull]
    let L : (Fin n → ℂ) →ₗ[ℝ] ℂ :=
      α.toAlternatingMap.toMultilinearMap.toLinearMap (Fin.cons (v i) (i.removeNth v)) 0
    have hL_apply : ∀ u : Fin n → ℂ, L u = α (Fin.cons u (i.removeNth v)) := by
      intro u
      change α (Function.update (Fin.cons (v i) (i.removeNth v)) 0 u) = _
      congr 1
      funext m
      refine Fin.cases ?_ (fun r ↦ ?_) m <;> simp
    have hsum_L :
        (∑ a : Fin (2 * n),
          (((stdRealBasis n).repr (v i) a : ℝ) : ℂ) *
            α (Fin.cons (stdRealBasis n a) (i.removeNth v))) =
          α (Fin.cons (v i) (i.removeNth v)) := by
      have h1 := congrArg L ((stdRealBasis n).sum_repr (v i))
      rw [map_sum] at h1
      simp_rw [map_smul, Complex.real_smul, hL_apply] at h1
      exact h1
    rw [hsum_L]
    have hperm_arg : Fin.cons (v i) (i.removeNth v) = v ∘ i.cycleRange.symm := by
      funext m
      refine Fin.cases ?_ (fun r ↦ ?_) m
      · simp [Fin.cycleRange_symm_zero]
      · have hcr : i.cycleRange.symm r.succ = i.succAbove r := by
          apply i.cycleRange.injective; simp [Fin.cycleRange_succAbove]
        simp [hcr, Fin.removeNth]
    rw [hperm_arg]
    have hp := α.toAlternatingMap.map_perm v i.cycleRange.symm
    change ((-1 : ℂ) ^ i.val) * α.toAlternatingMap (v ∘ i.cycleRange.symm) = α v
    have hsymm : i.cycleRange.symm = i.cycleRange⁻¹ := rfl
    rw [hp, hsymm, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
    simp only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hsq : (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℂ) ^ i.val * ((-1 : ℂ) ^ i.val * α v)
        = ((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val) * α v := by ring
      _ = α v := by rw [hsq, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Helper: `altWedge` distributes over negation in its right argument. -/
private lemma altWedge_neg_right {n p q : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge α (-β) = -altWedge α β := by
  rw [← neg_one_smul ℂ β, altWedge_smul_right, neg_one_smul]

/-- Helper: `altWedge` distributes over subtraction in its right argument. -/
private lemma altWedge_sub_right {n p q : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (β₁ β₂ : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge α (β₁ - β₂) = altWedge α β₁ - altWedge α β₂ := by
  rw [sub_eq_add_neg, altWedge_add_right, altWedge_neg_right, ← sub_eq_add_neg]

/-- Helper: `altWedge` distributes over finite sums in its left argument. -/
private lemma altWedge_sum_left {n p q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (α : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge (∑ i ∈ s, f i) α = ∑ i ∈ s, altWedge (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_left, ih]

/-- Helper: `altWedge` distributes over finite sums in its right argument. -/
private lemma altWedge_sum_right {n p q : ℕ} {ι : Type*} (α : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
    (s : Finset ι) (f : ι → (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge α (∑ i ∈ s, f i) = ∑ i ∈ s, altWedge α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_right, ih]

/-- Helper: standard coordinate pairing between `realCoordOneForm` and `stdRealBasis` on even/odd
indices. -/
private lemma realCoordOneForm_even_even {n : ℕ} (m r : Fin n) :
    realCoordOneForm (n := n) ⟨2 * m.val, by omega⟩
      ![stdRealBasis n ⟨2 * r.val, by omega⟩] = if m = r then 1 else 0 := by
  rw [realCoordOneForm_stdRealBasis]
  by_cases h : m = r
  · subst h; simp
  · have hne : (⟨2 * m.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val, by omega⟩ := by
      intro heq; apply h; ext; have := congrArg Fin.val heq; dsimp at this; omega
    simp [h, hne]

private lemma realCoordOneForm_odd_odd {n : ℕ} (m r : Fin n) :
    realCoordOneForm (n := n) ⟨2 * m.val + 1, by omega⟩
      ![stdRealBasis n ⟨2 * r.val + 1, by omega⟩] = if m = r then 1 else 0 := by
  rw [realCoordOneForm_stdRealBasis]
  by_cases h : m = r
  · subst h; simp
  · have hne : (⟨2 * m.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
      intro heq; apply h; ext; have := congrArg Fin.val heq; dsimp at this; omega
    simp [h, hne]

private lemma realCoordOneForm_even_odd {n : ℕ} (m r : Fin n) :
    realCoordOneForm (n := n) ⟨2 * m.val, by omega⟩
      ![stdRealBasis n ⟨2 * r.val + 1, by omega⟩] = 0 := by
  rw [realCoordOneForm_stdRealBasis]
  have hne : (⟨2 * m.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  simp [hne]

private lemma realCoordOneForm_odd_even {n : ℕ} (m r : Fin n) :
    realCoordOneForm (n := n) ⟨2 * m.val + 1, by omega⟩
      ![stdRealBasis n ⟨2 * r.val, by omega⟩] = 0 := by
  rw [realCoordOneForm_stdRealBasis]
  have hne : (⟨2 * m.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  simp [hne]

/-- **Standard Pointwise `[Λ, L]` Identity (degree `0`)**: `Λ_std (L_std α) = n • α`. -/
theorem altDualLefschetz_altLefschetz_stdKahler_zero {n : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) 0 (altLefschetz (stdKahlerAltForm n) 0 α) =
      (n : ℂ) • α := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, altLefschetz_apply,
    stdKahlerAltForm_eq_sum_wedge n, altWedge_sum_left, map_sum]
  simp_rw [map_sum]
  have hinner : ∀ r : Fin n,
      (∑ m : Fin n,
        altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩)
          (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩)
            (altDomCast (by omega : 2 + 0 = 0 + 2)
              (altWedge (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
                (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)) α)))) = α := by
    intro r
    rw [Finset.sum_eq_single r]
    · rw [altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
        realCoordOneForm_even_even, altContract_altWedge_one_left_zero, realCoordOneForm_odd_even]
      simp only [↓reduceIte, one_smul, zero_smul, altWedge_zero_right_form, map_zero, sub_zero]
      rw [altContract_altWedge_one_left_zero, realCoordOneForm_odd_odd]
      simp only [↓reduceIte, one_smul]
    · intro m _ hmr
      rw [altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
        realCoordOneForm_even_even, altContract_altWedge_one_left_zero, realCoordOneForm_odd_even]
      simp only [hmr, ↓reduceIte, zero_smul, altWedge_zero_right_form, map_zero, sub_zero]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **Standard Pointwise `[Λ, L]` Identity (degree `1`)**: `Λ_std (L_std α) = (n - 1) • α`. -/
theorem altDualLefschetz_altLefschetz_stdKahler_one {n : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) 1 (altLefschetz (stdKahlerAltForm n) 1 α) =
      ((n : ℂ) - 1) • α := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, altLefschetz_apply,
    stdKahlerAltForm_eq_sum_wedge n, altWedge_sum_left, map_sum]
  simp_rw [map_sum]
  have hinner : ∀ r : Fin n,
      (∑ m : Fin n,
        altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩)
          (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩)
            (altDomCast (by omega : 2 + 1 = 1 + 2)
              (altWedge (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
                (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)) α)))) =
      α -
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm ⟨2 * r.val, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) α)) -
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm ⟨2 * r.val + 1, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩) α)) := by
    intro r
    rw [Finset.sum_eq_single r]
    · rw [altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
        realCoordOneForm_even_even, altContract_altWedge_one_left_succ, realCoordOneForm_odd_even]
      simp only [↓reduceIte, one_smul, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, sub_neg_eq_add, map_add,
        altContract_altWedge_one_left_succ, realCoordOneForm_odd_odd,
        altContract_altWedge_one_left_succ, realCoordOneForm_even_odd,
        altContract_altWedge_one_left_zero, realCoordOneForm_odd_odd]
      simp only [↓reduceIte, one_smul, zero_smul, zero_sub]
      abel
    · intro m _ hmr
      rw [altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
        realCoordOneForm_even_even, altContract_altWedge_one_left_succ, realCoordOneForm_odd_even]
      simp only [hmr, ↓reduceIte, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, map_neg, map_neg, neg_neg,
        altContract_altWedge_one_left_succ, realCoordOneForm_even_odd,
        altContract_altWedge_one_left_zero, realCoordOneForm_odd_odd]
      simp only [hmr, ↓reduceIte, zero_smul, zero_sub, altWedge_zero_right_form, map_zero, neg_zero]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  have heuler := altEuler_stdRealBasis (n := n) (k := 0) α
  have hsplit :
      (∑ a : Fin (2 * n),
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm a) (altContract (stdRealBasis n a) α))) =
      (∑ r : Fin n,
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm ⟨2 * r.val, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) α))) +
      (∑ r : Fin n,
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm ⟨2 * r.val + 1, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩) α))) := by
    rw [← Fintype.sum_equiv (finTwoMulEquiv n).symm
      (fun p : Fin n × Fin 2 ↦
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm ⟨2 * p.1.val + p.2.val, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩) α))) _
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one]
    exact Finset.sum_add_distrib
  rw [sub_sub, ← hsplit, heuler]
  simp only [Nat.zero_add, Nat.cast_one, one_smul, sub_smul]

/-- **Standard Pointwise `[Λ, L]` Identity (degree `k + 2`)**:
`Λ_std (L_std α) - L_std (Λ_std α) = (n - (k + 2)) • α`. -/
theorem altDualLefschetz_altLefschetz_stdKahler_add_two {n k : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) (k + 2) (altLefschetz (stdKahlerAltForm n) (k + 2) α) -
        altLefschetz (stdKahlerAltForm n) k (altDualLefschetz (stdKahlerAltForm n) k α) =
      ((n : ℂ) - ((k + 2 : ℕ) : ℂ)) • α := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, altDualLefschetz_stdKahler_eq_sum_contract,
    altLefschetz_apply, altLefschetz_apply, stdKahlerAltForm_eq_sum_wedge n,
    altWedge_sum_left, map_sum, altWedge_sum_left, map_sum]
  simp_rw [altWedge_sum_right, map_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ r : Fin n,
      (∑ m : Fin n,
        altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩)
          (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩)
            (altDomCast (by omega : 2 + (k + 2) = (k + 2) + 2)
              (altWedge (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
                (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)) α)))) -
      (∑ m : Fin n,
        altDomCast (by omega : 2 + k = k + 2)
          (altWedge (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
            (realCoordOneForm ⟨2 * m.val + 1, by omega⟩))
            (altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩)
              (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) α)))) =
      α -
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm ⟨2 * r.val, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) α)) -
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm ⟨2 * r.val + 1, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩) α)) := by
    intro r
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
    · rw [altWedge_two_oneForms_left, altWedge_two_oneForms_left,
        altContract_altWedge_one_left_succ, realCoordOneForm_even_even,
        altContract_altWedge_one_left_succ, realCoordOneForm_odd_even]
      simp only [↓reduceIte, one_smul, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, sub_neg_eq_add, map_add,
        altContract_altWedge_one_left_succ, realCoordOneForm_odd_odd,
        altContract_altWedge_one_left_succ, realCoordOneForm_even_odd,
        altContract_altWedge_one_left_succ, realCoordOneForm_odd_odd]
      simp only [↓reduceIte, one_smul, zero_smul, zero_sub]
      rw [altWedge_sub_right, map_sub]
      abel
    · intro m _ hmr
      rw [altWedge_two_oneForms_left, altWedge_two_oneForms_left,
        altContract_altWedge_one_left_succ, realCoordOneForm_even_even,
        altContract_altWedge_one_left_succ, realCoordOneForm_odd_even]
      simp only [hmr, ↓reduceIte, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, map_neg, map_neg, neg_neg,
        altContract_altWedge_one_left_succ, realCoordOneForm_even_odd,
        altContract_altWedge_one_left_succ, realCoordOneForm_odd_odd]
      simp only [hmr, ↓reduceIte, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, neg_neg, sub_self]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  have heuler := altEuler_stdRealBasis (n := n) (k := k + 1) α
  have hsplit :
      (∑ a : Fin (2 * n),
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm a) (altContract (stdRealBasis n a) α))) =
      (∑ r : Fin n,
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm ⟨2 * r.val, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) α))) +
      (∑ r : Fin n,
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm ⟨2 * r.val + 1, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩) α))) := by
    rw [← Fintype.sum_equiv (finTwoMulEquiv n).symm
      (fun p : Fin n × Fin 2 ↦
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm ⟨2 * p.1.val + p.2.val, by omega⟩)
            (altContract (stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩) α))) _
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one]
    exact Finset.sum_add_distrib
  rw [sub_sub, ← hsplit, heuler, sub_smul]

/-- Naturality of pointwise `altLefschetz` under any real continuous linear map `L`. -/
lemma altLefschetz_compCLM {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altLefschetz (ω₀.compContinuousLinearMap L) k (α.compContinuousLinearMap L) =
      (altLefschetz ω₀ k α).compContinuousLinearMap L := by
  rw [altLefschetz_apply, altLefschetz_apply, ← altWedge_compContinuousLinearMap,
    ← altDomCast_compCLM]

/-- Helper: cancelling pullback by an invertible `ℂ`-linear equivalence `T`. -/
private lemma alt_eq_of_compCLM_equiv {n k : ℕ} (T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    {α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : α.compContinuousLinearMap (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap =
      β.compContinuousLinearMap (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap) :
    α = β := by
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let TRinv : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (T.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  ext v
  have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ f (TRinv ∘ v)) h
  have hcomp : TR ∘ (TRinv ∘ v) = v := by funext i; exact T.apply_symm_apply (v i)
  have hcomp2 : (T : (Fin n → ℂ) → (Fin n → ℂ)) ∘ (TRinv ∘ v) = v := hcomp
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp, hcomp2] using h1

/-- **General Pointwise `[Λ, L]` Identity (degree `0`)** for ANY real Kähler-positive `ω₀`. -/
theorem altDualLefschetz_altLefschetz_zero {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ 0 (altLefschetz ω₀ 0 α) = (n : ℂ) • α := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := by
    intro h0
    have h1 := congrArg LinearMap.det (T.restrictScalars ℝ).comp_symm
    change LinearMap.det (TR.toLinearMap.comp (T.symm.restrictScalars ℝ).toLinearMap) =
      LinearMap.det LinearMap.id at h1
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  apply alt_eq_of_compCLM_equiv T
  rw [← altDualLefschetz_compCLM ω₀ hG₀ TR hI hTR_det, ← altLefschetz_compCLM, hT,
    altDualLefschetz_altLefschetz_stdKahler_zero]
  ext v; rfl

/-- **General Pointwise `[Λ, L]` Identity (degree `1`)** for ANY real Kähler-positive `ω₀`. -/
theorem altDualLefschetz_altLefschetz_one {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ 1 (altLefschetz ω₀ 1 α) = ((n : ℂ) - 1) • α := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := by
    intro h0
    have h1 := congrArg LinearMap.det (T.restrictScalars ℝ).comp_symm
    change LinearMap.det (TR.toLinearMap.comp (T.symm.restrictScalars ℝ).toLinearMap) =
      LinearMap.det LinearMap.id at h1
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  apply alt_eq_of_compCLM_equiv T
  rw [← altDualLefschetz_compCLM ω₀ hG₀ TR hI hTR_det, ← altLefschetz_compCLM, hT,
    altDualLefschetz_altLefschetz_stdKahler_one]
  ext v; rfl

/-- **General Pointwise `[Λ, L]` Identity (degree `k + 2`)** for ANY real Kähler-positive `ω₀`. -/
theorem altDualLefschetz_altLefschetz_add_two {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ (k + 2) (altLefschetz ω₀ (k + 2) α) -
        altLefschetz ω₀ k (altDualLefschetz ω₀ k α) =
      ((n : ℂ) - ((k + 2 : ℕ) : ℂ)) • α := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := by
    intro h0
    have h1 := congrArg LinearMap.det (T.restrictScalars ℝ).comp_symm
    change LinearMap.det (TR.toLinearMap.comp (T.symm.restrictScalars ℝ).toLinearMap) =
      LinearMap.det LinearMap.id at h1
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  apply alt_eq_of_compCLM_equiv T
  have hsub :
      (altDualLefschetz ω₀ (k + 2) (altLefschetz ω₀ (k + 2) α) -
          altLefschetz ω₀ k (altDualLefschetz ω₀ k α)).compContinuousLinearMap TR =
        (altDualLefschetz ω₀ (k + 2) (altLefschetz ω₀ (k + 2) α)).compContinuousLinearMap TR -
          (altLefschetz ω₀ k (altDualLefschetz ω₀ k α)).compContinuousLinearMap TR := by
    ext v; rfl
  rw [hsub, ← altDualLefschetz_compCLM ω₀ hG₀ TR hI hTR_det, ← altLefschetz_compCLM,
    ← altLefschetz_compCLM, ← altDualLefschetz_compCLM ω₀ hG₀ TR hI hTR_det, hT,
    altDualLefschetz_altLefschetz_stdKahler_add_two]
  ext v; rfl

/-- **Iterated Pointwise Lefschetz Operator `L^r : Ω^k(ℂ^n) →ₗ[ℂ] Ω^{k + 2r}(ℂ^n)`**. -/
def altLefschetzPow {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    (r : ℕ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin (k + 2 * r)]→L[ℝ] ℂ)
  | 0 => LinearMap.id
  | r + 1 => (altLefschetz ω₀ (k + 2 * r)).comp (altLefschetzPow ω₀ k r)

@[simp]
lemma altLefschetzPow_zero {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altLefschetzPow ω₀ k 0 α = α :=
  rfl

@[simp]
lemma altLefschetzPow_succ {n k r : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altLefschetzPow ω₀ k (r + 1) α = altLefschetz ω₀ (k + 2 * r) (altLefschetzPow ω₀ k r α) :=
  rfl

lemma altLefschetzPow_compCLM {n k r : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altLefschetzPow (ω₀.compContinuousLinearMap L) k r (α.compContinuousLinearMap L) =
      (altLefschetzPow ω₀ k r α).compContinuousLinearMap L := by
  induction r with
  | zero => rfl
  | succ r ih => rw [altLefschetzPow_succ, altLefschetzPow_succ, ih, altLefschetz_compCLM]

lemma altLefschetzPow_conj {n k r : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0) (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altLefschetzPow ω₀ k r (conjAltForm α) = conjAltForm (altLefschetzPow ω₀ k r α) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [altLefschetzPow_succ, altLefschetzPow_succ, ih]
    ext v
    rw [altLefschetz_apply, conjAltForm_apply, altLefschetz_apply, altDomCast_apply,
      altDomCast_apply, ← conjAltForm_apply, conjAltForm_altWedge,
      conjAltForm_eq_self_of_real ω₀ hreal]

/-- Helper: `L` commutes with `altDomCast`. -/
lemma altLefschetz_altDomCast {n a b : ℕ} (hab : a = b)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altLefschetz ω₀ b (altDomCast hab α) =
      altDomCast (by omega : a + 2 = b + 2) (altLefschetz ω₀ a α) := by
  subst hab; ext v; rfl

/-- Helper: `L^r` commutes with `altDomCast`. -/
lemma altLefschetzPow_altDomCast {n a b r : ℕ} (hab : a = b)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altLefschetzPow ω₀ b r (altDomCast hab α) =
      altDomCast (by omega : a + 2 * r = b + 2 * r) (altLefschetzPow ω₀ a r α) := by
  subst hab; ext v; rfl

/-- Helper: `L^r (L α) = L^{r + 1} α` up to `altDomCast`. -/
lemma altLefschetzPow_lefschetz {n k r : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDomCast (by omega : (k + 2) + 2 * r = k + 2 * (r + 1))
        (altLefschetzPow ω₀ (k + 2) r (altLefschetz ω₀ k α)) =
      altLefschetzPow ω₀ k (r + 1) α := by
  induction r with
  | zero => ext v; rfl
  | succ r ih =>
    rw [altLefschetzPow_succ, altLefschetzPow_succ, ← ih,
      altLefschetz_altDomCast (by omega : (k + 2) + 2 * r = k + 2 * (r + 1))]

/-- **Pointwise Iterated `[Λ, L^{r + 1}]` Identity (degree `0`)**:
`Λ (L^{r + 1} α) = ((r + 1) * (n - r)) • L^r α`. -/
theorem altDualLefschetz_altLefschetzPow_zero {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (r : ℕ) (α : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ (0 + 2 * r) (altLefschetzPow ω₀ 0 (r + 1) α) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (r : ℂ))) • altLefschetzPow ω₀ 0 r α := by
  induction r with
  | zero =>
    simpa [altLefschetzPow] using altDualLefschetz_altLefschetz_zero ω₀ hreal hJ hpos α
  | succ r ih =>
    have hstep := altDualLefschetz_altLefschetz_add_two (k := 0 + 2 * r) ω₀ hreal hJ hpos
      (altLefschetzPow ω₀ 0 (r + 1) α)
    have h1 := eq_add_of_sub_eq hstep
    change altDualLefschetz ω₀ (0 + 2 * r + 2)
        (altLefschetz ω₀ (0 + 2 * r + 2) (altLefschetzPow ω₀ 0 (r + 1) α)) = _
    rw [h1, ih, map_smul, ← altLefschetzPow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- **Pointwise Iterated `[Λ, L^{r + 1}]` Identity (degree `1`)**:
`Λ (L^{r + 1} α) = ((r + 1) * (n - 1 - r)) • L^r α`. -/
theorem altDualLefschetz_altLefschetzPow_one {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (r : ℕ) (α : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ (1 + 2 * r) (altLefschetzPow ω₀ 1 (r + 1) α) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - 1 - (r : ℂ))) • altLefschetzPow ω₀ 1 r α := by
  induction r with
  | zero =>
    simpa [altLefschetzPow] using altDualLefschetz_altLefschetz_one ω₀ hreal hJ hpos α
  | succ r ih =>
    have hstep := altDualLefschetz_altLefschetz_add_two (k := 1 + 2 * r) ω₀ hreal hJ hpos
      (altLefschetzPow ω₀ 1 (r + 1) α)
    have h1 := eq_add_of_sub_eq hstep
    change altDualLefschetz ω₀ (1 + 2 * r + 2)
        (altLefschetz ω₀ (1 + 2 * r + 2) (altLefschetzPow ω₀ 1 (r + 1) α)) = _
    rw [h1, ih, map_smul, ← altLefschetzPow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- **Pointwise Iterated `[Λ, L^{r + 1}]` Identity (degree `k + 2`)**:
`Λ (L^{r + 1} α) - L^{r + 1} (Λ α) = ((r + 1) * (n - (k + 2) - r)) • L^r α`. -/
theorem altDualLefschetz_altLefschetzPow_add_two {n k : ℕ}
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (r : ℕ) (α : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ ((k + 2) + 2 * r) (altLefschetzPow ω₀ (k + 2) (r + 1) α) -
        altDomCast (by omega : k + 2 * (r + 1) = (k + 2) + 2 * r)
          (altLefschetzPow ω₀ k (r + 1) (altDualLefschetz ω₀ k α)) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - ((k + 2 : ℕ) : ℂ) - (r : ℂ))) •
        altLefschetzPow ω₀ (k + 2) r α := by
  induction r with
  | zero =>
    have h := altDualLefschetz_altLefschetz_add_two (k := k) ω₀ hreal hJ hpos α
    have hcast :
        altDomCast (by omega : k + 2 * 1 = (k + 2) + 2 * 0)
          (altLefschetzPow ω₀ k 1 (altDualLefschetz ω₀ k α)) =
        altLefschetz ω₀ k (altDualLefschetz ω₀ k α) := by ext v; rfl
    rw [hcast]
    simpa [altLefschetzPow] using h
  | succ r ih =>
    have hstep := altDualLefschetz_altLefschetz_add_two (k := (k + 2) + 2 * r) ω₀ hreal hJ hpos
      (altLefschetzPow ω₀ (k + 2) (r + 1) α)
    have h1 := eq_add_of_sub_eq hstep
    have hih := eq_add_of_sub_eq ih
    change altDualLefschetz ω₀ ((k + 2) + 2 * r + 2)
        (altLefschetz ω₀ ((k + 2) + 2 * r + 2) (altLefschetzPow ω₀ (k + 2) (r + 1) α)) -
        altDomCast (by omega : k + 2 * (r + 2) = (k + 2) + 2 * r + 2)
          (altLefschetzPow ω₀ k (r + 2) (altDualLefschetz ω₀ k α)) = _
    rw [h1, hih, map_add, map_smul, ← altLefschetzPow_succ]
    have hcast_L :
        altLefschetz ω₀ ((k + 2) + 2 * r)
          (altDomCast (by omega : k + 2 * (r + 1) = (k + 2) + 2 * r)
            (altLefschetzPow ω₀ k (r + 1) (altDualLefschetz ω₀ k α))) =
        altDomCast (by omega : k + 2 * (r + 2) = (k + 2) + 2 * r + 2)
          (altLefschetzPow ω₀ k (r + 2) (altDualLefschetz ω₀ k α)) := by
      rw [altLefschetz_altDomCast (by omega : k + 2 * (r + 1) = (k + 2) + 2 * r)]
      ext v; rfl
    rw [hcast_L]
    have hcancel : ∀ x y z : (Fin n → ℂ) [⋀^Fin ((k + 2) + 2 * r + 2)]→L[ℝ] ℂ,
        x + (y + z) - z = x + y := fun _ _ _ ↦ by abel
    rw [hcancel, ← add_smul]
    congr 1
    push_cast
    ring

/-- **Pointwise Primitive Vanishing `L^{n - k + 1} α = 0`** for any primitive `k`-form `α` on `ℂ^n`
(`k ≤ n`), proved in 10 lines via `altInner_lefschetz_left`! -/
theorem altLefschetzPow_eq_zero_of_primitive {n k : ℕ} (hk : k ≤ n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (hprim : ∀ k', (heq : k = k' + 2) → altDualLefschetz ω₀ k' (altDomCast heq α) = 0) :
    altLefschetzPow ω₀ k (n - k + 1) α = 0 := by
  have hzero_inner :
      altInner ω₀ (k + 2 * (n - k) + 2)
        (altLefschetz ω₀ (k + 2 * (n - k)) (altLefschetzPow ω₀ k (n - k) α))
        (conjAltForm (altLefschetzPow ω₀ k (n - k + 1) α)) = 0 := by
    rw [altInner_lefschetz_left ω₀ hreal hJ hpos, altDualLefschetz_conj ω₀ hreal]
    have hlam : altDualLefschetz ω₀ (k + 2 * (n - k)) (altLefschetzPow ω₀ k (n - k + 1) α) = 0 := by
      cases k with
      | zero =>
        rw [altDualLefschetz_altLefschetzPow_zero ω₀ hreal hJ hpos]
        simp
      | succ k1 =>
        cases k1 with
        | zero =>
          rw [altDualLefschetz_altLefschetzPow_one ω₀ hreal hJ hpos]
          have hsub : (n : ℂ) - 1 - ((n - 1 : ℕ) : ℂ) = 0 := by
            have hn : 1 ≤ n := by omega
            have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
            have hc : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast this
            linear_combination -hc
          rw [hsub, mul_zero, zero_smul]
        | succ k' =>
          have hcomm := altDualLefschetz_altLefschetzPow_add_two (k := k') ω₀ hreal hJ hpos
            (n - (k' + 2)) α
          have hpr : altDualLefschetz ω₀ k' α = 0 := by
            simpa [altDomCast_rfl] using hprim k' rfl
          rw [hpr, map_zero, map_zero, sub_zero] at hcomm
          have hsub : (n : ℂ) - ((k' + 2 : ℕ) : ℂ) - ((n - (k' + 2) : ℕ) : ℂ) = 0 := by
            have : (n - (k' + 2) : ℕ) + (k' + 2) = n := Nat.sub_add_cancel hk
            have hc : ((n - (k' + 2) : ℕ) : ℂ) + ((k' + 2 : ℕ) : ℂ) = (n : ℂ) := by
              exact_mod_cast this
            linear_combination -hc
          rw [hsub, mul_zero, zero_smul] at hcomm
          exact hcomm
    rw [hlam, map_zero]
    simp [altInner]
  by_contra hne
  have hgt := (altInner_self_nonneg_and_pos ω₀ hreal hJ hpos _).2.2 hne
  change 0 < (altInner ω₀ (k + 2 * (n - k) + 2)
      (altLefschetz ω₀ (k + 2 * (n - k)) (altLefschetzPow ω₀ k (n - k) α))
      (conjAltForm (altLefschetzPow ω₀ k (n - k + 1) α))).re at hgt
  rw [hzero_inner, Complex.zero_re] at hgt
  exact lt_irrefl 0 hgt

/-- **Pointwise Injectivity of `L` in degree `k ≤ n - 1`** (`L : Ω^k(ℂ^n) → Ω^{k + 2}(ℂ^n)`):
if `k + 1 ≤ n` and `L α = 0`, then `α = 0`! -/
theorem altLefschetz_injective_of_le {n k : ℕ} (hk : k + 1 ≤ n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    Function.Injective (altLefschetz ω₀ k) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have h0' : altInner ω₀ k α (conjAltForm (altDualLefschetz ω₀ k (altLefschetz ω₀ k α))) = 0 := by
    rw [← altDualLefschetz_conj ω₀ hreal, ← altInner_lefschetz_left ω₀ hreal hJ hpos,
      hα, map_zero]
    simp [altInner]
  have hinner_add : ∀ {d : ℕ} (u v₁ v₂ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
      altInner ω₀ d u (v₁ + v₂) = altInner ω₀ d u v₁ + altInner ω₀ d u v₂ := by
    intro d u v₁ v₂
    dsimp only [altInner]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp only [ContinuousAlternatingMap.add_apply]; ring
  have hinner_smul : ∀ {d : ℕ} (c : ℂ) (u v : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
      altInner ω₀ d u (c • v) = c * altInner ω₀ d u v := by
    intro d c u v
    dsimp only [altInner]
    rw [← mul_assoc, mul_comm c ((d.factorial : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  cases k with
  | zero =>
    rw [altDualLefschetz_altLefschetz_zero ω₀ hreal hJ hpos, conjAltForm_smul_complex,
      hinner_smul] at h0'
    have hn : star (n : ℂ) ≠ 0 := by
      simp only [star_natCast, Nat.cast_ne_zero]; omega
    have hα0 := (mul_eq_zero.mp h0').resolve_left hn
    by_contra hne
    have hgt := (altInner_self_nonneg_and_pos ω₀ hreal hJ hpos α).2.2 hne
    rw [hα0, Complex.zero_re] at hgt; exact lt_irrefl 0 hgt
  | succ k1 =>
    cases k1 with
    | zero =>
      rw [altDualLefschetz_altLefschetz_one ω₀ hreal hJ hpos, conjAltForm_smul_complex,
        hinner_smul] at h0'
      have hn : star ((n : ℂ) - 1) ≠ 0 := by
        rw [star_sub, star_natCast, star_one]
        intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
        have : (n : ℝ) ≥ 2 := by exact_mod_cast hk
        linarith
      have hα0 := (mul_eq_zero.mp h0').resolve_left hn
      by_contra hne
      have hgt := (altInner_self_nonneg_and_pos ω₀ hreal hJ hpos α).2.2 hne
      rw [hα0, Complex.zero_re] at hgt; exact lt_irrefl 0 hgt
    | succ k' =>
      have hcomm := eq_add_of_sub_eq (altDualLefschetz_altLefschetz_add_two (k := k') ω₀
        hreal hJ hpos α)
      rw [hcomm, map_add, conjAltForm_smul_complex, hinner_add, hinner_smul] at h0'
      have hL_adj :
          altInner ω₀ (k' + 2) α (conjAltForm (altLefschetz ω₀ k' (altDualLefschetz ω₀ k' α))) =
            altInner ω₀ k' (altDualLefschetz ω₀ k' α)
              (conjAltForm (altDualLefschetz ω₀ k' α)) := by
        have hconjL : conjAltForm (altLefschetz ω₀ k' (altDualLefschetz ω₀ k' α)) =
            altLefschetz ω₀ k' (conjAltForm (altDualLefschetz ω₀ k' α)) :=
          (altLefschetzPow_conj (r := 1) ω₀ hreal (altDualLefschetz ω₀ k' α)).symm
        rw [altInner_symm ω₀ hreal hJ hpos, hconjL,
          altInner_lefschetz_left ω₀ hreal hJ hpos, altInner_symm ω₀ hreal hJ hpos]
      rw [hL_adj] at h0'
      have hre0 := congrArg Complex.re h0'
      rw [Complex.zero_re, Complex.add_re] at hre0
      have hc_real : star ((n : ℂ) - ((k' + 2 : ℕ) : ℂ)) =
          (((n : ℝ) - ((k' + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        simp
      rw [hc_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre0
      have hge1 : 0 ≤ (altInner ω₀ k' (altDualLefschetz ω₀ k' α)
          (conjAltForm (altDualLefschetz ω₀ k' α))).re :=
        (altInner_self_nonneg_and_pos ω₀ hreal hJ hpos _).2.1
      have hcoef : (0 : ℝ) < (n : ℝ) - ((k' + 2 : ℕ) : ℝ) := by
        have : ((k' + 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hk
        linarith
      by_contra hne
      have hgt := (altInner_self_nonneg_and_pos ω₀ hreal hJ hpos α).2.2 hne
      nlinarith

-- === Global C^∞ Iterated Lefschetz Operator & Commutators ===

/-- **Global Iterated `C^∞` Lefschetz Operator `L^r : Ω^k_{C^∞}(M) →ₗ[ℂ] Ω^{k + 2r}_{C^∞}(M)`**. -/
def cinfLefschetzPow {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    (r : ℕ) → CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M (k + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => (cinfLefschetz g (k + 2 * r)).comp (cinfLefschetzPow g k r)

@[simp]
lemma cinfLefschetzPow_zero {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLefschetzPow g k 0 α = α :=
  rfl

@[simp]
lemma cinfLefschetzPow_succ {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLefschetzPow g k (r + 1) α = cinfLefschetz g (k + 2 * r) (cinfLefschetzPow g k r α) :=
  rfl

lemma cinfLefschetzPow_inChart {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (cinfLefschetzPow g k r α).inChart e he w =
      altLefschetzPow (g.kahlerForm.inChart e he w) k r (α.inChart e he w) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [cinfLefschetzPow_succ, cinfLefschetz_inChart, ih, altLefschetzPow_succ]

lemma cinfLefschetzPow_conj {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLefschetzPow g k r (cinfConjForm n M k α) =
      cinfConjForm n M (k + 2 * r) (cinfLefschetzPow g k r α) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cinfLefschetzPow_succ, cinfLefschetzPow_succ, ih, cinfLefschetz_conj]
    rfl

lemma cinfLefschetzPow_mem_bidegreeForms {n k p r : ℕ} (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfBidegreeForms n M k p) :
    cinfLefschetzPow g k r α ∈ CInfBidegreeForms n M (k + 2 * r) (p + r) := by
  induction r with
  | zero => exact hα
  | succ r ih =>
    rw [cinfLefschetzPow_succ]
    exact cinfLefschetz_mem_bidegreeForms (by omega : p + r ≤ k + 2 * r) g ih

lemma cinfLefschetzPow_mem_cinfHarmonicDeRham {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfLefschetzPow g k r α ∈ CInfHarmonicForms g (k + 2 * r) := by
  induction r with
  | zero => exact hα
  | succ r ih => exact cinfLefschetz_mem_cinfHarmonicDeRham g ih

lemma cinfLefschetzPow_lefschetz {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    CInfDifferentialForm.castDeg (by omega : (k + 2) + 2 * r = k + 2 * (r + 1))
        (cinfLefschetzPow g (k + 2) r (cinfLefschetz g k α)) =
      cinfLefschetzPow g k (r + 1) α := by
  apply CInfDifferentialForm.ext; intro e he w
  rw [CInfDifferentialForm.inChart_castDeg, cinfLefschetzPow_inChart, cinfLefschetz_inChart,
    cinfLefschetzPow_inChart]
  exact altLefschetzPow_lefschetz (g.kahlerForm.inChart e he w) (α.inChart e he w)

/-- **Global `C^∞` Iterated `[Λ, L^{r + 1}]` Identity (degree `0`)**. -/
theorem cinfDualLefschetz_cinfLefschetzPow_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (r : ℕ) (α : CInfDifferentialForm n M 0) :
    cinfDualLefschetz g (0 + 2 * r) (cinfLefschetzPow g 0 (r + 1) α) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (r : ℂ))) • cinfLefschetzPow g 0 r α := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfLefschetzPow_inChart,
      CInfDifferentialForm.inChart_smul, cinfLefschetzPow_inChart]
    exact altDualLefschetz_altLefschetzPow_zero _ (g.real e he w) (g.oneOne e he w)
      (g.pos e he hw) r (α.inChart e he w)
  · rw [(cinfDualLefschetz g (0 + 2 * r) _).zero_outside e he w hw,
      CInfDifferentialForm.inChart_smul, (cinfLefschetzPow g 0 r α).zero_outside e he w hw,
      smul_zero]

/-- **Global `C^∞` Iterated `[Λ, L^{r + 1}]` Identity (degree `1`)**. -/
theorem cinfDualLefschetz_cinfLefschetzPow_one {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (r : ℕ) (α : CInfDifferentialForm n M 1) :
    cinfDualLefschetz g (1 + 2 * r) (cinfLefschetzPow g 1 (r + 1) α) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - 1 - (r : ℂ))) • cinfLefschetzPow g 1 r α := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfLefschetzPow_inChart,
      CInfDifferentialForm.inChart_smul, cinfLefschetzPow_inChart]
    exact altDualLefschetz_altLefschetzPow_one _ (g.real e he w) (g.oneOne e he w)
      (g.pos e he hw) r (α.inChart e he w)
  · rw [(cinfDualLefschetz g (1 + 2 * r) _).zero_outside e he w hw,
      CInfDifferentialForm.inChart_smul, (cinfLefschetzPow g 1 r α).zero_outside e he w hw,
      smul_zero]

/-- **Global `C^∞` Iterated `[Λ, L^{r + 1}]` Identity (degree `k + 2`)**. -/
theorem cinfDualLefschetz_cinfLefschetzPow_add_two {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (r : ℕ) (α : CInfDifferentialForm n M (k + 2)) :
    cinfDualLefschetz g ((k + 2) + 2 * r) (cinfLefschetzPow g (k + 2) (r + 1) α) -
        CInfDifferentialForm.castDeg (by omega : k + 2 * (r + 1) = (k + 2) + 2 * r)
          (cinfLefschetzPow g k (r + 1) (cinfDualLefschetz g k α)) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - ((k + 2 : ℕ) : ℂ) - (r : ℂ))) •
        cinfLefschetzPow g (k + 2) r α := by
  apply CInfDifferentialForm.ext; intro e he w
  change (cinfDualLefschetz g ((k + 2) + 2 * r)
      (cinfLefschetzPow g (k + 2) (r + 1) α)).inChart e he w -
      (CInfDifferentialForm.castDeg (by omega : k + 2 * (r + 1) = (k + 2) + 2 * r)
        (cinfLefschetzPow g k (r + 1) (cinfDualLefschetz g k α))).inChart e he w = _
  by_cases hw : w ∈ e.target
  · rw [cinfDualLefschetz_inChart_of_mem g _ e he hw,
      cinfLefschetzPow_inChart, CInfDifferentialForm.inChart_castDeg, cinfLefschetzPow_inChart,
      cinfDualLefschetz_inChart_of_mem g α e he hw, CInfDifferentialForm.inChart_smul,
      cinfLefschetzPow_inChart]
    exact altDualLefschetz_altLefschetzPow_add_two (k := k) _ (g.real e he w) (g.oneOne e he w)
      (g.pos e he hw) r (α.inChart e he w)
  · rw [(cinfDualLefschetz g ((k + 2) + 2 * r) _).zero_outside e he w hw,
      (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw, sub_self,
      CInfDifferentialForm.inChart_smul,
      (cinfLefschetzPow g (k + 2) r α).zero_outside e he w hw, smul_zero]

end Sl2Commutators

-- === SECTION 2: Analytic Hard Lefschetz & Primitive Decomposition on Compact Kähler Manifolds ===

section AnalyticHardLefschetz

/-- Restriction of `cinfLefschetz` to `C^∞` harmonic forms. -/
def cinfHarmonicLefschetz {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfHarmonicForms g k →ₗ[ℂ] CInfHarmonicForms g (k + 2) where
  toFun α := ⟨cinfLefschetz g k α.val, cinfLefschetz_mem_cinfHarmonicDeRham g α.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Restriction of `cinfLefschetzPow` to `C^∞` harmonic forms. -/
def cinfHarmonicLefschetzPow {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k r : ℕ) :
    CInfHarmonicForms g k →ₗ[ℂ] CInfHarmonicForms g (k + 2 * r) where
  toFun α := ⟨cinfLefschetzPow g k r α.val, cinfLefschetzPow_mem_cinfHarmonicDeRham g α.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Restriction of `cinfDualLefschetz` to `C^∞` harmonic forms. -/
def cinfHarmonicDualLefschetz {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfHarmonicForms g (k + 2) →ₗ[ℂ] CInfHarmonicForms g k where
  toFun α := ⟨cinfDualLefschetz g k α.val, cinfDualLefschetz_mem_cinfHarmonicDeRham g α.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- **Space of Primitive Harmonic `k`-Forms `P^k_{C^∞}(M, g) ≤ ℋ^k_{C^∞}(M, g)`**:
equals `⊤` for `k = 0, 1`, and `ker(Λ)` for `k = k' + 2`. -/
def CInfHarmonicPrimitive {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → Submodule ℂ (CInfHarmonicForms g k)
  | 0 => ⊤
  | 1 => ⊤
  | k' + 2 => LinearMap.ker (cinfHarmonicDualLefschetz g k')

lemma mem_cinfHarmonicPrimitive_add_two {n k' : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfHarmonicForms g (k' + 2)) :
    α ∈ CInfHarmonicPrimitive g (k' + 2) ↔ cinfDualLefschetz g k' α.val = 0 := by
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

/-- Exact commutator formula for primitive harmonic forms:
`Λ(L^{r + 1} α) = ((r + 1) * (n - k - r)) • L^r α`. -/
lemma cinfDualLefschetz_cinfLefschetzPow_of_primitive {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfHarmonicForms g k}
    (hprim : α ∈ CInfHarmonicPrimitive g k) :
    cinfDualLefschetz g (k + 2 * r) (cinfLefschetzPow g k (r + 1) α.val) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (k : ℂ) - (r : ℂ))) •
        cinfLefschetzPow g k r α.val := by
  cases k with
  | zero =>
    simpa using cinfDualLefschetz_cinfLefschetzPow_zero g r α.val
  | succ k1 =>
    cases k1 with
    | zero =>
      simpa using cinfDualLefschetz_cinfLefschetzPow_one g r α.val
    | succ k' =>
      have hpr : cinfDualLefschetz g k' α.val = 0 :=
        (mem_cinfHarmonicPrimitive_add_two g α).mp hprim
      have hcomm := cinfDualLefschetz_cinfLefschetzPow_add_two (k := k') g r α.val
      rw [hpr, map_zero, map_zero, sub_zero] at hcomm
      exact hcomm

/-- **`L²`-Norm Recursion for Powers of `L` on Primitive Harmonic Forms**:
`‖L^{r + 1} α‖² = ((r + 1) * (n - k - r)) * ‖L^r α‖²`! -/
theorem cinfFormL2Inner_lefschetzPow_of_primitive {n k r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfHarmonicForms g k}
    (hprim : α ∈ CInfHarmonicPrimitive g k) :
    cinfFormL2Inner g (k + 2 * (r + 1))
        (cinfLefschetzPow g k (r + 1) α.val) (cinfLefschetzPow g k (r + 1) α.val) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (k : ℂ) - (r : ℂ))) *
        cinfFormL2Inner g (k + 2 * r)
          (cinfLefschetzPow g k r α.val) (cinfLefschetzPow g k r α.val) := by
  change cinfFormL2Inner g (k + 2 * r + 2)
      (cinfLefschetz g (k + 2 * r) (cinfLefschetzPow g k r α.val))
      (cinfLefschetzPow g k (r + 1) α.val) = _
  rw [cinfFormL2Inner_lefschetz_left,
    cinfDualLefschetz_cinfLefschetzPow_of_primitive g hprim,
    cinfFormL2Inner_smul_right]
  have hst : star (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (k : ℂ) - (r : ℂ))) =
      (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (k : ℂ) - (r : ℂ))) := by
    simp
  rw [hst]

/-- For every primitive harmonic `k`-form `α` with `k ≤ n`, `L^{n - k + 1} α = 0`! -/
theorem cinfHarmonicLefschetzPow_eq_zero_of_primitive {n k : ℕ} (hk : k ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfHarmonicForms g k}
    (hprim : α ∈ CInfHarmonicPrimitive g k) :
    cinfHarmonicLefschetzPow g k (n - k + 1) α = 0 := by
  apply Subtype.ext
  apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
  change cinfFormL2Inner g (k + 2 * (n - k + 1))
      (cinfLefschetzPow g k (n - k + 1) α.val) (cinfLefschetzPow g k (n - k + 1) α.val) = 0
  rw [cinfFormL2Inner_lefschetzPow_of_primitive g hprim]
  have hsub : (n : ℂ) - (k : ℂ) - ((n - k : ℕ) : ℂ) = 0 := by
    have : (n - k : ℕ) + k = n := Nat.sub_add_cancel hk
    have hc : ((n - k : ℕ) : ℂ) + (k : ℂ) = (n : ℂ) := by exact_mod_cast this
    linear_combination -hc
  rw [hsub, mul_zero, zero_mul]

/-- For every primitive harmonic `k`-form `α` with `k ≤ n` and `r ≤ n - k`,
`L^r α = 0 → α = 0`! -/
lemma eq_zero_of_primitive_lefschetzPow_eq_zero {n k : ℕ} (hk : k ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfHarmonicForms g k}
    (hprim : α ∈ CInfHarmonicPrimitive g k) :
    ∀ {r : ℕ}, r ≤ n - k → cinfHarmonicLefschetzPow g k r α = 0 → α = 0 := by
  intro r
  induction r with
  | zero => intro _ h0; exact h0
  | succ r ih =>
    intro hr h0
    apply ih (by omega)
    apply Subtype.ext
    apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
    have h1 := cinfFormL2Inner_lefschetzPow_of_primitive (r := r) g hprim
    have hv0 : cinfLefschetzPow g k (r + 1) α.val = 0 := congrArg Subtype.val h0
    rw [hv0, cinfFormL2Inner_zero_left] at h1
    have hc_ne : (((r + 1 : ℕ) : ℂ) * ((n : ℂ) - (k : ℂ) - (r : ℂ))) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast Nat.succ_ne_zero r
      · intro hsub
        have hre := congrArg Complex.re hsub
        simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
        have hlt : (k : ℝ) + (r : ℝ) < (n : ℝ) := by
          have : k + r < n := by omega
          exact_mod_cast this
        linarith
    exact (mul_eq_zero.mp h1.symm).resolve_left hc_ne

/-- **UNCONDITIONAL ANALYTIC HARD LEFSCHETZ INJECTIVITY**:
On EVERY compact Hausdorff Kähler manifold `(M, g)` and EVERY `k ≤ n`,
`L^{n - k} : ℋ^k_{C^∞}(M, g) → ℋ^{k + 2(n - k)}_{C^∞}(M, g)` is **INJECTIVE**! -/
theorem cinfHarmonicLefschetzPow_injective {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    ∀ k ≤ n, Function.Injective (cinfHarmonicLefschetzPow g k (n - k)) := by
  intro k
  refine Nat.strongRecOn k fun k ih hk ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hprim : α ∈ CInfHarmonicPrimitive g k := by
    cases k with
    | zero => trivial
    | succ k1 =>
      cases k1 with
      | zero => trivial
      | succ k' =>
        rw [mem_cinfHarmonicPrimitive_add_two]
        have hval0 : cinfLefschetzPow g (k' + 2) (n - (k' + 2)) α.val = 0 :=
          congrArg Subtype.val hα
        have hL1 : cinfLefschetzPow g (k' + 2) (n - (k' + 2) + 1) α.val = 0 := by
          rw [cinfLefschetzPow_succ, hval0, map_zero]
        have hcomm := cinfDualLefschetz_cinfLefschetzPow_add_two (k := k') g (n - (k' + 2)) α.val
        rw [hL1, hval0, map_zero, smul_zero, zero_sub, neg_eq_zero] at hcomm
        have hcast0 :
            cinfLefschetzPow g k' (n - (k' + 2) + 1) (cinfDualLefschetz g k' α.val) = 0 := by
          have := congrArg (CInfDifferentialForm.castDeg
            (by omega : (k' + 2) + 2 * (n - (k' + 2)) = k' + 2 * (n - (k' + 2) + 1))) hcomm
          rw [map_zero] at this
          convert this using 1
          apply CInfDifferentialForm.ext; intro e he w; ext v; rfl
        have hL2 :
            cinfLefschetzPow g k' (n - (k' + 2) + 2) (cinfDualLefschetz g k' α.val) = 0 := by
          rw [cinfLefschetzPow_succ, hcast0, map_zero]
        have heq_exp : n - (k' + 2) + 2 = n - k' := by omega
        have hharm_lam : cinfHarmonicLefschetzPow g k' (n - k')
            (cinfHarmonicDualLefschetz g k' α) = 0 := by
          apply Subtype.ext
          change cinfLefschetzPow g k' (n - k') (cinfDualLefschetz g k' α.val) = 0
          rw [← heq_exp]
          exact hL2
        have hlam0 := (injective_iff_map_eq_zero _).mp (ih k' (by omega) (by omega)) _ hharm_lam
        exact congrArg Subtype.val hlam0
  exact eq_zero_of_primitive_lefschetzPow_eq_zero hk g hprim le_rfl hα

/-- **`C^∞` Harmonic Hodge-Star Isomorphism `ℋ^k_{C^∞}(M, g) ≃ₗ[ℂ] ℋ^{2n - k}_{C^∞}(M, g)`**
for every `k ≤ 2 * n`. -/
def cinfHarmonicHodgeStarEquiv {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    CInfHarmonicForms g k ≃ₗ[ℂ] CInfHarmonicForms g (2 * n - k) :=
  let fwd : CInfHarmonicForms g k →ₗ[ℂ] CInfHarmonicForms g (2 * n - k) :=
    { toFun := fun α ↦ ⟨cinfHodgeStar g k α.val, by
        rw [CInfHarmonicForms, LinearMap.mem_ker, ← cinfHodgeStar_laplacianDeRham hk g α.val,
          show cinfLaplacianDeRham g k α.val = 0 from α.prop, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let bwd : CInfHarmonicForms g (2 * n - k) →ₗ[ℂ] CInfHarmonicForms g k :=
    { toFun := fun β ↦
        ⟨((-1 : ℂ) ^ k) • CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)
            (cinfHodgeStar g (2 * n - k) β.val), by
          refine Submodule.smul_mem _ _ ?_
          rw [CInfHarmonicForms, LinearMap.mem_ker,
            cinfLaplacianDeRham_castDeg g (by omega : 2 * n - (2 * n - k) = k),
            ← cinfHodgeStar_laplacianDeRham (Nat.sub_le (2 * n) k) g β.val,
            show cinfLaplacianDeRham g (2 * n - k) β.val = 0 from β.prop, map_zero, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add, smul_add])
      map_smul' := fun c β ↦ Subtype.ext (by simp [map_smul, smul_comm ((-1 : ℂ) ^ k) c]) }
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext; intro β; apply Subtype.ext
      change cinfHodgeStar g k (((-1 : ℂ) ^ k) •
          CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)
            (cinfHodgeStar g (2 * n - k) β.val)) = β.val
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · rw [map_smul, CInfDifferentialForm.inChart_smul,
          cinfHodgeStar_inChart_of_mem hk g _ e he hw, CInfDifferentialForm.inChart_castDeg,
          cinfHodgeStar_inChart_of_mem (Nat.sub_le (2 * n) k) g _ e he hw]
        have h1 := altHodgeStar_hodgeStar (Nat.sub_le (2 * n) k) (g.kahlerForm.inChart e he w)
          (g.real e he w) (g.oneOne e he w) (g.pos e he hw) (β.val.inChart e he w)
        have hstar_cast :
            altHodgeStar hk (g.kahlerForm.inChart e he w)
                (altDomCast (by omega : 2 * n - (2 * n - k) = k)
                  (altHodgeStar (Nat.sub_le (2 * n) k) (g.kahlerForm.inChart e he w)
                    (β.val.inChart e he w))) =
              ((-1 : ℂ) ^ (2 * n - k)) • β.val.inChart e he w := by
          have h2 : ∀ {a b : ℕ} (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) (hab : a = b)
              (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
              altHodgeStar hb (g.kahlerForm.inChart e he w) (altDomCast hab η) =
                altDomCast (by omega : 2 * n - a = 2 * n - b)
                  (altHodgeStar ha (g.kahlerForm.inChart e he w) η) := by
            rintro a _ ha hb rfl η; ext v; rfl
          rw [h2 (by omega : 2 * n - (2 * n - k) ≤ 2 * n) hk
            (by omega : 2 * n - (2 * n - k) = k)]
          exact h1
        rw [hstar_cast, smul_smul, ← pow_add]
        have hev : Even (k + (2 * n - k)) := ⟨n, by omega⟩
        rw [hev.neg_one_pow, one_smul]
      · rw [map_smul, CInfDifferentialForm.inChart_smul,
          (cinfHodgeStar g k _).zero_outside e he w hw, β.val.zero_outside e he w hw, smul_zero])
    (by
      apply LinearMap.ext; intro α; apply Subtype.ext
      change ((-1 : ℂ) ^ k) • CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)
          (cinfHodgeStar g (2 * n - k) (cinfHodgeStar g k α.val)) = α.val
      rw [cinfHodgeStar_hodgeStar hk g α.val, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num)

/-- **UNCONDITIONAL ANALYTIC HARD LEFSCHETZ BIJECTIVITY**:
On EVERY compact Hausdorff Kähler manifold `(M, g)` with finite-dimensional `ℋ^k_{C^∞}(M, g)`,
`L^{n - k} : ℋ^k_{C^∞}(M, g) → ℋ^{k + 2(n - k)}_{C^∞}(M, g)` is **BIJECTIVE** for `k ≤ n`! -/
theorem cinfHarmonicLefschetzPow_bijective {n k : ℕ} (hk : k ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    [Module.Finite ℂ (CInfHarmonicForms g k)] :
    Function.Bijective (cinfHarmonicLefschetzPow g k (n - k)) := by
  have hinj := cinfHarmonicLefschetzPow_injective g k hk
  have hcast_eq : k + 2 * (n - k) = 2 * n - k := by omega
  let eStar : CInfHarmonicForms g k ≃ₗ[ℂ] CInfHarmonicForms g (k + 2 * (n - k)) :=
    (cinfHarmonicHodgeStarEquiv (by omega : k ≤ 2 * n) g).trans
      { toFun := fun β ↦ ⟨CInfDifferentialForm.castDeg hcast_eq.symm β.val, by
          rw [CInfHarmonicForms, LinearMap.mem_ker, cinfLaplacianDeRham_castDeg,
            show cinfLaplacianDeRham g (2 * n - k) β.val = 0 from β.prop, map_zero]⟩
        invFun := fun β ↦ ⟨CInfDifferentialForm.castDeg hcast_eq β.val, by
          rw [CInfHarmonicForms, LinearMap.mem_ker, cinfLaplacianDeRham_castDeg,
            show cinfLaplacianDeRham g (k + 2 * (n - k)) β.val = 0 from β.prop, map_zero]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        left_inv := fun β ↦ Subtype.ext (by
          apply CInfDifferentialForm.ext; intro e he w; ext v; rfl)
        right_inv := fun β ↦ Subtype.ext (by
          apply CInfDifferentialForm.ext; intro e he w; ext v; rfl) }
  have : Module.Finite ℂ (CInfHarmonicForms g (k + 2 * (n - k))) :=
    Module.Finite.equiv eStar
  have hfr : Module.finrank ℂ (CInfHarmonicForms g k) =
      Module.finrank ℂ (CInfHarmonicForms g (k + 2 * (n - k))) :=
    eStar.finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- Helper: `L^r (L α) = L^s α` whenever `r + 1 = s`. -/
lemma cinfLefschetzPow_lefschetz_eq {n k r s : ℕ} (hrs : r + 1 = s) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    CInfDifferentialForm.castDeg (by omega : (k + 2) + 2 * r = k + 2 * s)
        (cinfLefschetzPow g (k + 2) r (cinfLefschetz g k α)) =
      cinfLefschetzPow g k s α := by
  subst hrs
  exact cinfLefschetzPow_lefschetz g α

/-- **Injectivity of Single-Step `L : ℋ^k → ℋ^{k + 2}` for `k + 1 ≤ n`**. -/
theorem cinfHarmonicLefschetz_injective {n k : ℕ} (hk : k + 1 ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    Function.Injective (cinfHarmonicLefschetz g k) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hinj := cinfHarmonicLefschetzPow_injective g k (by omega)
  apply (injective_iff_map_eq_zero _).mp hinj
  apply Subtype.ext
  change cinfLefschetzPow g k (n - k) α.val = 0
  have hL0 : cinfLefschetz g k α.val = 0 := congrArg Subtype.val hα
  rw [← cinfLefschetzPow_lefschetz_eq (r := n - k - 1) (s := n - k) (by omega) g α.val,
    hL0, map_zero, map_zero]

/-- **Analytic Primitive Decomposition (`ℋ^{k + 2} = P^{k + 2} ⊕ L(ℋ^k)`)** for `k + 2 ≤ n`! -/
theorem cinfHarmonic_primitive_isCompl {n k : ℕ} (hk : k + 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    [Module.Finite ℂ (CInfHarmonicForms g k)] :
    IsCompl (CInfHarmonicPrimitive g (k + 2))
      (LinearMap.range (cinfHarmonicLefschetz g k)) := by
  let compLL : CInfHarmonicForms g k →ₗ[ℂ] CInfHarmonicForms g k :=
    (cinfHarmonicDualLefschetz g k).comp (cinfHarmonicLefschetz g k)
  have hcomp_inj : Function.Injective compLL := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    have hL_inj := cinfHarmonicLefschetz_injective (by omega : k + 1 ≤ n) g
    apply (injective_iff_map_eq_zero _).mp hL_inj
    apply Subtype.ext
    apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
    change cinfFormL2Inner g (k + 2) (cinfLefschetz g k β.val) (cinfLefschetz g k β.val) = 0
    rw [cinfFormL2Inner_lefschetz_left]
    have hv : cinfDualLefschetz g k (cinfLefschetz g k β.val) = 0 := congrArg Subtype.val hβ
    rw [hv, cinfFormL2Inner_zero_right]
  have hcomp_surj : Function.Surjective compLL :=
    (LinearMap.injective_iff_surjective.mp hcomp_inj)
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ hprim ⟨β, rfl⟩
    have h0 : compLL β = 0 := hprim
    have hβ0 : β = 0 := (injective_iff_map_eq_zero _).mp hcomp_inj β h0
    rw [hβ0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro α _
    obtain ⟨β, hβ⟩ := hcomp_surj (cinfHarmonicDualLefschetz g k α)
    have hdecomp : α = (α - cinfHarmonicLefschetz g k β) + cinfHarmonicLefschetz g k β := by abel
    rw [hdecomp]
    refine Submodule.add_mem_sup ?_ ⟨β, rfl⟩
    rw [CInfHarmonicPrimitive, LinearMap.mem_ker, map_sub]
    change cinfHarmonicDualLefschetz g k α - compLL β = 0
    rw [hβ, sub_self]

/-- **Exact Characterization `P^k = ker(Λ) = ker(L^{n - k + 1})`** on `ℋ^k_{C^∞}(M, g)` for
`k ≤ n`! -/
theorem cinfHarmonicPrimitive_eq_ker_lefschetzPow {n k : ℕ} (hk : k ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    [∀ j, Module.Finite ℂ (CInfHarmonicForms g j)] :
    CInfHarmonicPrimitive g k = LinearMap.ker (cinfHarmonicLefschetzPow g k (n - k + 1)) := by
  refine le_antisymm ?_ ?_
  · intro α hα
    exact cinfHarmonicLefschetzPow_eq_zero_of_primitive hk g hα
  · intro α hα
    cases k with
    | zero => trivial
    | succ k1 =>
      cases k1 with
      | zero => trivial
      | succ k' =>
        have hcomp := cinfHarmonic_primitive_isCompl (k := k') hk g
        have hmem : α ∈ CInfHarmonicPrimitive g (k' + 2) ⊔
            LinearMap.range (cinfHarmonicLefschetz g k') := by
          rw [hcomp.codisjoint.eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨α₀, hα₀, _, ⟨β, rfl⟩, rfl⟩
        have h0_α₀ := cinfHarmonicLefschetzPow_eq_zero_of_primitive hk g hα₀
        rw [LinearMap.mem_ker, map_add, h0_α₀, zero_add] at hα
        have hβ_pow : cinfHarmonicLefschetzPow g k' (n - k') β = 0 := by
          apply Subtype.ext
          have hv : cinfLefschetzPow g (k' + 2) (n - (k' + 2) + 1) (cinfLefschetz g k' β.val) = 0 :=
            congrArg Subtype.val hα
          have hshift := cinfLefschetzPow_lefschetz (r := n - (k' + 2) + 1) g β.val
          rw [hv, map_zero] at hshift
          have heq : n - (k' + 2) + 1 + 1 = n - k' := by omega
          change cinfLefschetzPow g k' (n - k') β.val = 0
          rw [← heq]
          exact hshift.symm
        have hβ0 : β = 0 :=
          (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetzPow_injective g k' (by omega))
            β hβ_pow
        rw [hβ0, map_zero, add_zero]
        exact hα₀

end AnalyticHardLefschetz

-- === SECTION 3: Unconditional Rational Hard Lefschetz on Every Smooth Projective Variety ===

end HodgeConjecture.Cohomology

namespace HodgeConjecture.Cycles

open HodgeConjecture.Cohomology

/-- Degree-equality `ℚ`-linear equivalence on `RationalSingularCohomology`. -/
def cohomCastEquiv {T : TopCat.{u}} {m n : ℕ} (h : m = n) :
    RationalSingularCohomology T m ≃ₗ[ℚ] RationalSingularCohomology T n := by
  subst h
  exact LinearEquiv.refl ℚ _

@[simp]
lemma cohomCastEquiv_apply {T : TopCat.{u}} {m n : ℕ} (h : m = n)
    (x : RationalSingularCohomology T m) :
    cohomCastEquiv h x = cohomCast h x := by
  subst h; rfl

/-- Composition of two `cohomCast` maps. -/
lemma cohomCast_comp {T : TopCat.{u}} {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : RationalSingularCohomology T a) :
    cohomCast h2 (cohomCast h1 x) = cohomCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

/-- General-degree canonical rational Lefschetz operator
`L_e : H^k_sing(X(ℂ), ℚ) →ₗ[ℚ] H^{k + 2}_sing(X(ℂ), ℚ)` (`α ↦ α ⌣ e.hyperplaneClass`). -/
def ProjectiveEmbedding.canonicalLefschetzOpGeneral
    {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (k + 2) :=
  (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k 2).flip e.hyperplaneClass

/-- Iterated general-degree canonical rational Lefschetz operator
`L_e^r : H^k_sing(X(ℂ), ℚ) →ₗ[ℚ] H^{k + 2r}_sing(X(ℂ), ℚ)`. -/
def ProjectiveEmbedding.canonicalLefschetzPowGeneral
    {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    (r : ℕ) → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (k + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => (e.canonicalLefschetzOpGeneral (k + 2 * r)).comp (e.canonicalLefschetzPowGeneral k r)

@[simp]
lemma ProjectiveEmbedding.canonicalLefschetzPowGeneral_zero
    {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :
    e.canonicalLefschetzPowGeneral k 0 α = α :=
  rfl

@[simp]
lemma ProjectiveEmbedding.canonicalLefschetzPowGeneral_succ
    {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k r : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :
    e.canonicalLefschetzPowGeneral k (r + 1) α =
      e.canonicalLefschetzOpGeneral (k + 2 * r) (e.canonicalLefschetzPowGeneral k r α) :=
  rfl

/-- Agreement between `e.canonicalLefschetzPowGeneral (2 * p) r` and `e.canonicalLefschetzPow p r`
on even degrees! -/
lemma ProjectiveEmbedding.canonicalLefschetzPowGeneral_even
    {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (p r : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :
    cohomCast (by omega : 2 * p + 2 * r = 2 * (p + r))
        (e.canonicalLefschetzPowGeneral (2 * p) r α) =
      e.canonicalLefschetzPow p r α := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cohomCast (by omega : 2 * p + 2 * (r + 1) = 2 * (p + (r + 1)))
        (e.canonicalLefschetzOpGeneral (2 * p + 2 * r)
          (e.canonicalLefschetzPowGeneral (2 * p) r α)) =
      e.canonicalLefschetzStep (p + r) (e.canonicalLefschetzPow p r α)
    rw [← ih]
    have hstep : ∀ {a b : ℕ} (hab : a = b)
        (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a),
        cohomCast (by omega : a + 2 = b + 2) (e.canonicalLefschetzOpGeneral a β) =
          e.canonicalLefschetzOpGeneral b (cohomCast hab β) := by
      rintro a _ rfl β; rfl
    exact hstep (by omega : 2 * p + 2 * r = 2 * (p + r))
      (e.canonicalLefschetzPowGeneral (2 * p) r α)

end HodgeConjecture.Cycles

namespace HodgeConjecture.Cohomology

section RationalHardLefschetz

/-- Canonical `ℂ`-linear isomorphism `ℋ^k(X(ℂ), g_e) ≃ₗ[ℂ] ℂ ⊗_ℚ H^k_sing(X(ℂ), ℚ)` for a
chosen projective embedding `e : ProjectiveEmbedding toSpecC`. -/
def smoothProjective_harmonicEquivOfEmbedding
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    CInfHarmonicForms (e.holomorphicImmersion (d := d)).inducedKahlerMetric k ≃ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  cinfHarmonicToComplexSingularEquiv ge k
    (cinfHarmonicToCInfDeRham_surjective ge k)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)

/-- Helper: `smoothProjective_harmonicEquivOfEmbedding` sends `cinfHarmonicLefschetz g_e k` to
`π • (1 ⊗ L_e)`! -/
theorem smoothProjective_harmonicEquiv_lefschetz
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∀ α : CInfHarmonicForms (e.holomorphicImmersion (d := d)).inducedKahlerMetric k,
      smoothProjective_harmonicEquivOfEmbedding (d := d) e (k + 2)
          (cinfHarmonicLefschetz (e.holomorphicImmersion (d := d)).inducedKahlerMetric k α) =
        (Real.pi : ℂ) • LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k)
          (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  intro α
  have hSing_k2 :=
    smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (k + 2)
  have hSing_k :=
    smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k
  have hω_cl : cinfExtDeriv d M 2 (SmoothDifferentialForm.toCInf 2 ge.kahlerForm) = 0 := by
    rw [← toCInf_globalExtDeriv, ge.closed, map_zero]
  have hcomm_form : cinfLefschetz ge k α.val =
      cinfWedge d M k 2 α.val (SmoothDifferentialForm.toCInf 2 ge.kahlerForm) := by
    have hc := cinfWedge_comm α.val (SmoothDifferentialForm.toCInf 2 ge.kahlerForm)
    have hev : Even (k * 2) := ⟨k, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hc
    exact hc
  apply hSing_k2.1
  have hLHS :
      singularToSmoothSingular d M (k + 2)
          (smoothProjective_harmonicEquivOfEmbedding (d := d) e (k + 2)
            (cinfHarmonicLefschetz ge k α)) =
        cinfDeRhamToSmoothSingular d M (k + 2)
          (cinfDeRhamWedge d M k 2
            (cinfHarmonicToCInfDeRham ge k α)
            (cinfDeRhamClass (SmoothDifferentialForm.toCInf 2 ge.kahlerForm) hω_cl)) := by
    have h1 := (LinearEquiv.ofBijective (singularToSmoothSingular d M (k + 2))
      hSing_k2).apply_symm_apply
      (cinfDeRhamToSmoothSingular d M (k + 2)
        (cinfHarmonicToCInfDeRham ge (k + 2) (cinfHarmonicLefschetz ge k α)))
    change (LinearEquiv.ofBijective (singularToSmoothSingular d M (k + 2)) hSing_k2)
        ((LinearEquiv.ofBijective (singularToSmoothSingular d M (k + 2)) hSing_k2).symm
          (cinfDeRhamToSmoothSingular d M (k + 2)
            (cinfHarmonicToCInfDeRham ge (k + 2) (cinfHarmonicLefschetz ge k α)))) = _
    rw [h1]
    congr 1
    change (Submodule.Quotient.mk _ : CInfDeRhamCohomology d M (k + 2)) = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext hcomm_form
  rw [hLHS, cinfDeRhamToSmoothSingular_wedge_eq_cup]
  have hα_img : cinfDeRhamToSmoothSingular d M k (cinfHarmonicToCInfDeRham ge k α) =
      singularToSmoothSingular d M k
        (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α) :=
    ((LinearEquiv.ofBijective (singularToSmoothSingular d M k) hSing_k).apply_symm_apply _).symm
  have hω_img : cinfDeRhamToSmoothSingular d M 2
        (cinfDeRhamClass (SmoothDifferentialForm.toCInf 2 ge.kahlerForm) hω_cl) =
      (Real.pi : ℂ) • singularToSmoothSingular d M 2 (complexificationMap _ e.hyperplaneClass) :=
    smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := d) e
  rw [hα_img, hω_img, map_smul, ← singularToSmoothSingular_complexCup, map_smul]
  congr 1
  congr 1
  induction smoothProjective_harmonicEquivOfEmbedding (d := d) e k α using
      TensorProduct.inductionOn with
  | tmul c x =>
    have htm : c ⊗ₜ[ℚ] x = c • complexificationMap _ x := by
      change c ⊗ₜ[ℚ] x = c • ((1 : ℂ) ⊗ₜ[ℚ] x)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htm, map_smul, LinearMap.smul_apply, map_smul,
      complexSingularCupProduct_complexificationMap]
    rfl
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hy]

/-- Iterated version: `hE (k + 2r) (L_{g_e}^r α) = π^r • (1 ⊗ L_e^r) (hE k α)`. -/
theorem smoothProjective_harmonicEquiv_lefschetzPow
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k r : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∀ α : CInfHarmonicForms (e.holomorphicImmersion (d := d)).inducedKahlerMetric k,
      smoothProjective_harmonicEquivOfEmbedding (d := d) e (k + 2 * r)
          (cinfHarmonicLefschetzPow (e.holomorphicImmersion (d := d)).inducedKahlerMetric k r α) =
        ((Real.pi : ℂ) ^ r) •
          LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k r)
            (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  intro α
  induction r with
  | zero =>
    rw [pow_zero, one_smul]
    change smoothProjective_harmonicEquivOfEmbedding (d := d) e k α =
      LinearMap.baseChange ℂ LinearMap.id
        (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α)
    rw [LinearMap.baseChange_id]; rfl
  | succ r ih =>
    have hstep := smoothProjective_harmonicEquiv_lefschetz (d := d) e (k + 2 * r)
      (cinfHarmonicLefschetzPow ge k r α)
    change smoothProjective_harmonicEquivOfEmbedding (d := d) e (k + 2 * r + 2)
        (cinfHarmonicLefschetz ge (k + 2 * r) (cinfHarmonicLefschetzPow ge k r α)) = _
    rw [hstep, ih, map_smul, smul_smul, pow_succ']
    congr 1
    rw [ProjectiveEmbedding.canonicalLefschetzPowGeneral, LinearMap.baseChange_comp]
    rfl

/-- **UNCONDITIONAL HARD LEFSCHETZ THEOREM (BIJECTIVITY OVER `ℚ`)**:
For **EVERY** smooth complex projective variety `X / Spec ℂ` of dimension `d`, **EVERY** projective
embedding `e : ProjectiveEmbedding toSpecC`, and **EVERY** degree `k ≤ d`, the iterated rational
Lefschetz operator `L_e^{d - k} : H^k_sing(X(ℂ), ℚ) → H^{k + 2(d - k)}_sing(X(ℂ), ℚ)` is
**BIJECTIVE**! -/
theorem smoothProjective_hardLefschetz_bijective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k ≤ d) :
    Function.Bijective (e.canonicalLefschetzPowGeneral k (d - k)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
  have hinj : Function.Injective (e.canonicalLefschetzPowGeneral k (d - k)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let α := (hE k).symm (complexificationMap _ x)
    have hα_img : hE k α = complexificationMap _ x := (hE k).apply_symm_apply _
    have hpow := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e k (d - k) α
    have hbc0 : LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k))
        (complexificationMap _ x) = 0 := by
      change (1 : ℂ) ⊗ₜ[ℚ] (e.canonicalLefschetzPowGeneral k (d - k) x) = 0
      rw [hx, TensorProduct.tmul_zero]
    change hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) α) =
      ((Real.pi : ℂ) ^ (d - k)) •
        LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k)) (hE k α) at hpow
    rw [hα_img, hbc0, smul_zero] at hpow
    have hLα0 : cinfHarmonicLefschetzPow ge k (d - k) α = 0 :=
      (hE (k + 2 * (d - k))).injective (hpow.trans (hE (k + 2 * (d - k))).map_zero.symm)
    have hα0 : α = 0 :=
      (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetzPow_injective ge k hk) α hLα0
    have hcx0 : complexificationMap _ x = 0 := by rw [← hα_img, hα0, (hE k).map_zero]
    exact complexificationMap_injective _ (hcx0.trans (map_zero _).symm)
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC)
    (k + 2 * (d - k))
  have hfr :
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) =
      Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (k + 2 * (d - k))) := by
    have heq : k + 2 * (d - k) = 2 * d - k := by omega
    rw [heq]
    exact smoothProjective_betti_symmetry (d := d) (toSpecC := toSpecC) (by omega : k ≤ 2 * d)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- **UNCONDITIONAL HARD LEFSCHETZ `ℚ`-LINEAR ISOMORPHISM**:
`H^k_sing(X(ℂ), ℚ) ≃ₗ[ℚ] H^{2d - k}_sing(X(ℂ), ℚ)` for EVERY smooth projective `X / Spec ℂ`
and EVERY `k ≤ d`! -/
def smoothProjective_hardLefschetzEquiv
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k ≤ d) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k) :=
  (LinearEquiv.ofBijective (e.canonicalLefschetzPowGeneral k (d - k))
      (smoothProjective_hardLefschetz_bijective (d := d) e hk)).trans
    (cohomCastEquiv (by omega : k + 2 * (d - k) = 2 * d - k))

/-- **Single-Step Rational Lefschetz Injectivity**: for `k + 1 ≤ d`,
`L_e : H^k_sing(X(ℂ), ℚ) → H^{k + 2}_sing(X(ℂ), ℚ)` is injective! -/
theorem smoothProjective_lefschetzOp_injective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k + 1 ≤ d) :
    Function.Injective (e.canonicalLefschetzOpGeneral k) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
  rw [injective_iff_map_eq_zero]
  intro x hx
  let α := (hE k).symm (complexificationMap _ x)
  have hα_img : hE k α = complexificationMap _ x := (hE k).apply_symm_apply _
  have hstep := smoothProjective_harmonicEquiv_lefschetz (d := d) e k α
  have hbc0 : LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k)
      (complexificationMap _ x) = 0 := by
    change (1 : ℂ) ⊗ₜ[ℚ] (e.canonicalLefschetzOpGeneral k x) = 0
    rw [hx, TensorProduct.tmul_zero]
  change hE (k + 2) (cinfHarmonicLefschetz ge k α) =
    (Real.pi : ℂ) • LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k) (hE k α) at hstep
  rw [hα_img, hbc0, smul_zero] at hstep
  have hLα0 : cinfHarmonicLefschetz ge k α = 0 :=
    (hE (k + 2)).injective (hstep.trans (hE (k + 2)).map_zero.symm)
  have hα0 : α = 0 :=
    (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetz_injective hk ge) α hLα0
  have hcx0 : complexificationMap _ x = 0 := by rw [← hα_img, hα0, (hE k).map_zero]
  exact complexificationMap_injective _ (hcx0.trans (map_zero _).symm)

/-- **Hard Lefschetz Compatibility with Hodge Bidegree Decomposition**:
for `k ≤ d` and `r : ℤ`, `x ∈ H^{r, k - r} ↔ L_e^{d - k}(x) ∈ H^{r + d - k, d - r}`! -/
theorem smoothProjective_hardLefschetz_mem_hodgePiece_iff
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k ≤ d) (r : ℤ)
    (x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k)) :
    x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
        k).hodgePiece r ↔
      LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k)) x ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
          (k + 2 * (d - k))).hodgePiece (r + ((d - k : ℕ) : ℤ)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let g0 := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
  let hDR := fun m ↦ smoothProjective_cinfDeRhamToSmoothSingular_bijective
    (d := d) (toSpecC := toSpecC) m
  let hSing := fun m ↦ smoothProjective_singularToSmoothSingular_bijective
    (d := d) (toSpecC := toSpecC) m
  let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
  have hmet1 := canonicalHodgePieceOfCInfHarmonics_eq_of_metrics g0 ge (hDR k) (hSing k) r
  have hmet2 := canonicalHodgePieceOfCInfHarmonics_eq_of_metrics g0 ge
    (hDR (k + 2 * (d - k))) (hSing (k + 2 * (d - k))) (r + ((d - k : ℕ) : ℤ))
  change x ∈ canonicalHodgePieceOfCInfHarmonics g0 k _ (hDR k) (hSing k) r ↔
    LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k)) x ∈
      canonicalHodgePieceOfCInfHarmonics g0 (k + 2 * (d - k)) _
        (hDR (k + 2 * (d - k))) (hSing (k + 2 * (d - k))) (r + ((d - k : ℕ) : ℤ))
  rw [hmet1, hmet2]
  let α := (hE k).symm x
  have hx : x = hE k α := ((hE k).apply_symm_apply x).symm
  have hpow := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e k (d - k) α
  have hpi : ((Real.pi : ℂ) ^ (d - k)) ≠ 0 :=
    pow_ne_zero (d - k) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hbc : LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k)) x =
      (((Real.pi : ℂ) ^ (d - k))⁻¹) •
        hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) α) := by
    rw [hx, hpow, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  rw [hbc]
  have hscale : ∀ (S : Submodule ℂ _),
      ((((Real.pi : ℂ) ^ (d - k))⁻¹) •
          hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) α)) ∈ S ↔
        hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) α) ∈ S := by
    intro S
    constructor
    · intro h; simpa [smul_smul, mul_inv_cancel₀ hpi] using S.smul_mem ((Real.pi : ℂ) ^ (d - k)) h
    · intro h; exact S.smul_mem _ h
  rw [hscale, hx]
  constructor
  · intro hmem
    by_cases hr : 0 ≤ r
    · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hmem ⊢
      simp only [hr, ↓reduceIte, Submodule.mem_map] at hmem
      obtain ⟨β, hβ, hβe⟩ := hmem
      have hβα : β = α := (hE k).injective hβe
      subst hβα
      have hr2 : 0 ≤ r + ((d - k : ℕ) : ℤ) := by omega
      simp only [hr2, ↓reduceIte, Submodule.mem_map]
      refine ⟨cinfHarmonicLefschetzPow ge k (d - k) α, ?_, rfl⟩
      by_cases hrk : r.toNat ≤ k
      · have hbi := cinfLefschetzPow_mem_bidegreeForms (r := d - k) hrk ge hβ
        have hidx : (r + ((d - k : ℕ) : ℤ)).toNat = r.toNat + (d - k) := by omega
        rw [CInfHarmonicBidegree, Submodule.mem_comap, Submodule.coe_subtype, hidx]
        exact hbi
      · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M) (by omega : k < r.toNat)
        have hα0 : α.val = 0 := by
          have : α.val ∈ CInfBidegreeForms d M k r.toNat := hβ
          rwa [hbot, Submodule.mem_bot] at this
        have hαsub : α = 0 := Subtype.ext hα0
        rw [hαsub, map_zero]; exact Submodule.zero_mem _
    · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hmem
      simp only [hr, ↓reduceIte, Submodule.mem_bot] at hmem
      have hα0 : α = 0 := (hE k).injective (hmem.trans (hE k).map_zero.symm)
      rw [hα0, map_zero, (hE (k + 2 * (d - k))).map_zero]; exact Submodule.zero_mem _
  · intro hmem
    by_cases hr : 0 ≤ r
    · by_cases hrk : r.toNat ≤ k
      · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hmem ⊢
        have hr2 : 0 ≤ r + ((d - k : ℕ) : ℤ) := by omega
        simp only [hr, hr2, ↓reduceIte, Submodule.mem_map] at hmem ⊢
        obtain ⟨γ, hγ, hγe⟩ := hmem
        have hEq : γ = cinfHarmonicLefschetzPow ge k (d - k) α :=
          (hE (k + 2 * (d - k))).injective hγe
        rw [hEq] at hγ
        refine ⟨α, ?_, rfl⟩
        let αp : CInfHarmonicForms ge k :=
          ⟨cinfBidegreeProj d M k r.toNat α.val, cinfBidegreeProj_mem_cinfHarmonicForms ge α.prop⟩
        have hL_eq : cinfHarmonicLefschetzPow ge k (d - k) α =
            cinfHarmonicLefschetzPow ge k (d - k) αp := by
          apply Subtype.ext
          change cinfLefschetzPow ge k (d - k) α.val = cinfLefschetzPow ge k (d - k) αp.val
          have hsum := sum_cinfBidegreeProj α.val
          have hLsum : cinfLefschetzPow ge k (d - k) α.val =
              ∑ p ∈ Finset.range (k + 1),
                cinfLefschetzPow ge k (d - k) (cinfBidegreeProj d M k p α.val) := by
            conv_lhs => rw [← hsum]
            rw [map_sum]
          have hidx : (r + ((d - k : ℕ) : ℤ)).toNat = r.toNat + (d - k) := by omega
          have hfix : cinfBidegreeProj d M (k + 2 * (d - k)) (r.toNat + (d - k))
              (cinfLefschetzPow ge k (d - k) α.val) = cinfLefschetzPow ge k (d - k) α.val := by
            rw [← hidx]
            exact mem_cinfBidegreeForms_iff_proj_eq.mp hγ
          rw [← hfix, hLsum, map_sum, Finset.sum_eq_single r.toNat]
          · exact mem_cinfBidegreeForms_iff_proj_eq.mp
              (cinfLefschetzPow_mem_bidegreeForms (r := d - k) hrk ge ⟨α.val, rfl⟩)
          · intro p hp hpr
            have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hbi := cinfLefschetzPow_mem_bidegreeForms (r := d - k) hpk ge
              (show cinfBidegreeProj d M k p α.val ∈ CInfBidegreeForms d M k p from ⟨α.val, rfl⟩)
            rw [← mem_cinfBidegreeForms_iff_proj_eq.mp hbi, cinfBidegreeProj_comp]
            have hne : r.toNat ≠ p := hpr.symm
            simp [hne]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        have hα_eq : α = αp := cinfHarmonicLefschetzPow_injective ge k hk hL_eq
        rw [hα_eq]
        exact ⟨α.val, rfl⟩
      · have hidx : (r + ((d - k : ℕ) : ℤ)).toNat = r.toNat + (d - k) := by omega
        dsimp only [canonicalHodgePieceOfCInfHarmonics] at hmem
        have hr2 : 0 ≤ r + ((d - k : ℕ) : ℤ) := by omega
        simp only [hr2, ↓reduceIte, Submodule.mem_map] at hmem
        obtain ⟨γ, hγ, hγe⟩ := hmem
        have hEq : γ = cinfHarmonicLefschetzPow ge k (d - k) α :=
          (hE (k + 2 * (d - k))).injective hγe
        rw [hEq] at hγ
        have hsum := sum_cinfBidegreeProj α.val
        have hL0 : cinfLefschetzPow ge k (d - k) α.val = 0 := by
          have hfix : cinfBidegreeProj d M (k + 2 * (d - k)) (r.toNat + (d - k))
              (cinfLefschetzPow ge k (d - k) α.val) = cinfLefschetzPow ge k (d - k) α.val := by
            rw [← hidx]; exact mem_cinfBidegreeForms_iff_proj_eq.mp hγ
          rw [← hfix, ← hsum, map_sum, map_sum]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have hbi := cinfLefschetzPow_mem_bidegreeForms (r := d - k) hpk ge
            (show cinfBidegreeProj d M k p α.val ∈ CInfBidegreeForms d M k p from ⟨α.val, rfl⟩)
          rw [← mem_cinfBidegreeForms_iff_proj_eq.mp hbi, cinfBidegreeProj_comp]
          have hne : r.toNat ≠ p := by omega
          simp [hne]
        have hα0 : α = 0 :=
          (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetzPow_injective ge k hk) α
            (Subtype.ext hL0)
        rw [hα0, (hE k).map_zero]; exact Submodule.zero_mem _
    · by_cases hr2 : 0 ≤ r + ((d - k : ℕ) : ℤ)
      · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hmem
        simp only [hr2, ↓reduceIte, Submodule.mem_map] at hmem
        obtain ⟨γ, hγ, hγe⟩ := hmem
        have hEq : γ = cinfHarmonicLefschetzPow ge k (d - k) α :=
          (hE (k + 2 * (d - k))).injective hγe
        rw [hEq] at hγ
        have hsum := sum_cinfBidegreeProj α.val
        have hL0 : cinfLefschetzPow ge k (d - k) α.val = 0 := by
          have hfix : cinfBidegreeProj d M (k + 2 * (d - k)) (r + ((d - k : ℕ) : ℤ)).toNat
              (cinfLefschetzPow ge k (d - k) α.val) = cinfLefschetzPow ge k (d - k) α.val :=
            mem_cinfBidegreeForms_iff_proj_eq.mp hγ
          rw [← hfix, ← hsum, map_sum, map_sum]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have hbi := cinfLefschetzPow_mem_bidegreeForms (r := d - k) hpk ge
            (show cinfBidegreeProj d M k p α.val ∈ CInfBidegreeForms d M k p from ⟨α.val, rfl⟩)
          rw [← mem_cinfBidegreeForms_iff_proj_eq.mp hbi, cinfBidegreeProj_comp]
          have hne : (r + ((d - k : ℕ) : ℤ)).toNat ≠ p + (d - k) := by omega
          simp [hne]
        have hα0 : α = 0 :=
          (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetzPow_injective ge k hk) α
            (Subtype.ext hL0)
        rw [hα0, (hE k).map_zero]; exact Submodule.zero_mem _
      · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hmem
        simp only [hr2, ↓reduceIte, Submodule.mem_bot] at hmem
        have hL0 : cinfHarmonicLefschetzPow ge k (d - k) α = 0 :=
          (hE (k + 2 * (d - k))).injective (hmem.trans (hE (k + 2 * (d - k))).map_zero.symm)
        have hα0 : α = 0 :=
          (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetzPow_injective ge k hk) α hL0
        rw [hα0, (hE k).map_zero]; exact Submodule.zero_mem _

/-- **UNCONDITIONAL HARD LEFSCHETZ BIJECTIVITY ON RATIONAL HODGE CLASSES**:
for EVERY smooth projective `X / Spec ℂ` of dimension `d`, EVERY projective embedding `e`, and
EVERY `p` with `2 * p ≤ d`, `L_e^{d - 2p}` restricts to a **`ℚ`-linear bijection**
`Hdg^p(X) ≃ₗ[ℚ] Hdg^{d - p}(X)`! -/
theorem smoothProjective_hardLefschetz_hodgeClasses_bijective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {p : ℕ} (hp : 2 * p ≤ d) :
    Function.Bijective
      (LinearMap.restrict
        ((cohomCast (by omega : 2 * (p + (d - 2 * p)) = 2 * (d - p))).comp
          (e.canonicalLefschetzPow p (d - 2 * p)))
        (p := (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p).hodgeClasses)
        (q := (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          (d - p)).hodgeClasses)
        (fun x hx ↦ by
          have hmem := smoothProjective_canonicalLefschetzPow_mem_hodgePiece (d := d) e p
            (d - 2 * p) hx
          have hcast_h : ∀ {a b : ℕ} (hab : a = b)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * a)),
              complexificationMap _ y ∈
                (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
                  (2 * a)).hodgePiece (a : ℤ) →
              complexificationMap _ (cohomCast (by omega : 2 * a = 2 * b) y) ∈
                (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
                  (2 * b)).hodgePiece (b : ℤ) := by
            rintro a _ rfl y hy; exact hy
          exact hcast_h (by omega : p + (d - 2 * p) = d - p) _ hmem)) := by
  have hbij := smoothProjective_hardLefschetz_bijective (d := d) e (k := 2 * p) hp
  have hcast_eq : ∀ x,
      cohomCast (by omega : 2 * (p + (d - 2 * p)) = 2 * (d - p))
        (e.canonicalLefschetzPow p (d - 2 * p) x) =
      cohomCast (by omega : 2 * p + 2 * (d - 2 * p) = 2 * (d - p))
        (e.canonicalLefschetzPowGeneral (2 * p) (d - 2 * p) x) := by
    intro x
    rw [← ProjectiveEmbedding.canonicalLefschetzPowGeneral_even]
    exact cohomCast_comp _ _ _
  constructor
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
    apply Subtype.ext
    have hval :
        cohomCast (by omega : 2 * (p + (d - 2 * p)) = 2 * (d - p))
            (e.canonicalLefschetzPow p (d - 2 * p) x₁) =
          cohomCast (by omega : 2 * (p + (d - 2 * p)) = 2 * (d - p))
            (e.canonicalLefschetzPow p (d - 2 * p) x₂) :=
      congrArg Subtype.val hEq
    rw [hcast_eq, hcast_eq, ← cohomCastEquiv_apply, ← cohomCastEquiv_apply] at hval
    exact hbij.1 ((cohomCastEquiv _).injective hval)
  · rintro ⟨y, hy⟩
    let y' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
        (2 * p + 2 * (d - 2 * p)) :=
      cohomCast (by omega : 2 * (d - p) = 2 * p + 2 * (d - 2 * p)) y
    obtain ⟨x, hx⟩ := hbij.2 y'
    have hx_mem : x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses := by
      change complexificationMap _ x ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
          (2 * p)).hodgePiece (p : ℤ)
      rw [smoothProjective_hardLefschetz_mem_hodgePiece_iff (d := d) e hp (p : ℤ)]
      have hbc : LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral (2 * p) (d - 2 * p))
          (complexificationMap _ x) = complexificationMap _ y' := by
        change (1 : ℂ) ⊗ₜ[ℚ] (e.canonicalLefschetzPowGeneral (2 * p) (d - 2 * p) x) = _
        rw [hx]; rfl
      rw [hbc]
      have hidx : (p : ℤ) + ((d - 2 * p : ℕ) : ℤ) = ((d - p : ℕ) : ℤ) := by omega
      rw [hidx]
      have hcast_back : ∀ {N₁ N₂ : ℕ} (hN : N₁ = N₂)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) N₁),
          complexificationMap _ u ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
              N₁).hodgePiece ((d - p : ℕ) : ℤ) →
          complexificationMap _ (cohomCast hN u) ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
              N₂).hodgePiece ((d - p : ℕ) : ℤ) := by
        rintro N₁ _ rfl u hu; exact hu
      exact hcast_back (by omega : 2 * (d - p) = 2 * p + 2 * (d - 2 * p)) y hy
    refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩
    change cohomCast (by omega : 2 * (p + (d - 2 * p)) = 2 * (d - p))
        (e.canonicalLefschetzPow p (d - 2 * p) x) = y
    rw [hcast_eq, hx]
    exact cohomCast_comp _ _ y

/-- **Zero-Free-Field Hard Lefschetz Transfer Criterion for `SatisfiesClayHodgeConjectureAt`**:
If `2 * p ≤ d`, `SatisfiesClayHodgeConjectureAt d toSpecC p` holds, and `L_e^{d - 2p}` preserves
canonical algebraic cycle classes (`im(cl_p) → im(cl_{d - p})`), then
`SatisfiesClayHodgeConjectureAt d toSpecC (d - p)` holds! -/
theorem satisfiesClayHodgeConjectureAt_of_hardLefschetz_transfer
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {p : ℕ} (hp : 2 * p ≤ d)
    (hHodge_p : SatisfiesClayHodgeConjectureAt d toSpecC p)
    (halg : ∀ z : RationalCodimCycle X p,
      ∃ z' : RationalCodimCycle X (d - p),
        smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) (d - p) z' =
          cohomCast (by omega : 2 * (p + (d - 2 * p)) = 2 * (d - p))
            (e.canonicalLefschetzPow p (d - 2 * p)
              (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z))) :
    SatisfiesClayHodgeConjectureAt d toSpecC (d - p) := by
  intro β hβ
  have hsurj := (smoothProjective_hardLefschetz_hodgeClasses_bijective (d := d) e hp).2
  obtain ⟨⟨α, hα⟩, hEq⟩ := hsurj ⟨β, hβ⟩
  obtain ⟨z, hz⟩ := hHodge_p α hα
  obtain ⟨z', hz'⟩ := halg z
  refine ⟨z', ?_⟩
  rw [hz', hz]
  exact congrArg Subtype.val hEq

/-- **Canonical Rational Primitive Subspace `P^k(X, ℚ) ≤ H^k_sing(X(ℂ), ℚ)`** (`k ≤ d`):
defined canonically as `ker(L_e^{d - k + 1})`, with ZERO free fields! -/
def smoothProjective_rationalPrimitiveSubspace
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (_ : k ≤ d) :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :=
  LinearMap.ker (e.canonicalLefschetzPowGeneral k (d - k + 1))

/-- Exact identification of the complexified rational primitive subspace `P^k(X, ℚ)_ℂ` with the
image of analytic primitive harmonic forms `P^k_{C^∞}(X(ℂ), g_e)`! -/
theorem complexifySubmodule_rationalPrimitive_eq_harmonicPrimitive
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k ≤ d) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    complexifySubmodule (smoothProjective_rationalPrimitiveSubspace (d := d) e hk) =
      (CInfHarmonicPrimitive (e.holomorphicImmersion (d := d)).inducedKahlerMetric k).map
        (smoothProjective_harmonicEquivOfEmbedding (d := d) e k).toLinearMap := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
  have : ∀ m, Module.Finite ℂ (CInfHarmonicForms ge m) := fun m ↦ by
    have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) m
    exact Module.Finite.equiv (hE m).symm
  have hker_eq :
      (CInfHarmonicPrimitive ge k).map (hE k).toLinearMap =
        LinearMap.ker (LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k + 1))) := by
    rw [cinfHarmonicPrimitive_eq_ker_lefschetzPow hk ge]
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
    have hpi : ((Real.pi : ℂ) ^ (d - k + 1)) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hpow := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e k (d - k + 1) α
      change hE (k + 2 * (d - k + 1)) (cinfHarmonicLefschetzPow ge k (d - k + 1) α) =
        ((Real.pi : ℂ) ^ (d - k + 1)) •
          LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k + 1)) (hE k α) at hpow
      rw [hα, (hE (k + 2 * (d - k + 1))).map_zero] at hpow
      exact (smul_eq_zero.mp hpow.symm).resolve_left hpi
    · intro hx
      refine ⟨(hE k).symm x, ?_, (hE k).apply_symm_apply x⟩
      have hpow := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e k (d - k + 1)
        ((hE k).symm x)
      change hE (k + 2 * (d - k + 1)) (cinfHarmonicLefschetzPow ge k (d - k + 1) ((hE k).symm x)) =
        ((Real.pi : ℂ) ^ (d - k + 1)) •
          LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k + 1))
            (hE k ((hE k).symm x)) at hpow
      rw [(hE k).apply_symm_apply x, hx, smul_zero] at hpow
      exact (hE (k + 2 * (d - k + 1))).injective
        (hpow.trans (hE (k + 2 * (d - k + 1))).map_zero.symm)
  change complexifySubmodule (smoothProjective_rationalPrimitiveSubspace (d := d) e hk) =
    (CInfHarmonicPrimitive ge k).map (hE k).toLinearMap
  rw [hker_eq]
  ext x
  rw [mem_complexifySubmodule_iff_forall_retract, LinearMap.mem_ker]
  have hretract_comm : ∀ (π : ℂ →ₗ[ℚ] ℚ)
      (y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k)),
      e.canonicalLefschetzPowGeneral k (d - k + 1) (complexificationRetract π y) =
        complexificationRetract π
          (LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k + 1)) y) := by
    intro π y
    induction y using TensorProduct.inductionOn with
    | tmul c v => simp [map_smul]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  constructor
  · intro h
    have hbot : LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k + 1)) x ∈
        complexifySubmodule (⊥ : Submodule ℚ _) := by
      rw [mem_complexifySubmodule_iff_forall_retract]
      intro π
      rw [Submodule.mem_bot, ← hretract_comm]
      exact h π
    have hcb : complexifySubmodule
        (⊥ : Submodule ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
            (k + 2 * (d - k + 1)))) = ⊥ := by
      rw [eq_bot_iff, complexifySubmodule, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hv ⊢
      subst hv; simp
    rwa [hcb, Submodule.mem_bot] at hbot
  · intro hx π
    rw [smoothProjective_rationalPrimitiveSubspace, LinearMap.mem_ker, hretract_comm, hx, map_zero]

/-- **Canonical Rational Primitive Hodge Substructure**:
for EVERY smooth projective `X / Spec ℂ` and EVERY `k ≤ d`, `P^k(X, ℚ)` is a genuine
`HodgeSubstructure` of `H^k_sing(X(ℂ), ℚ)`! -/
def smoothProjective_rationalPrimitiveHodgeSubstructure
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k ≤ d) :
    HodgeSubstructure
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k) where
  toSubmodule := smoothProjective_rationalPrimitiveSubspace (d := d) e hk
  hodge_decomp := by
    let _ := smoothProjectiveChartedSpace d toSpecC
    let _ := smoothProjectiveIsManifold d toSpecC
    let M := ComplexPoints toSpecC
    let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
    let g0 := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
    let hDR := smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k
    let hSing := smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k
    let hE := smoothProjective_harmonicEquivOfEmbedding (d := d) e k
    intro x hx p
    let x' : Complexification (RationalSingularCohomology (TopCat.of M) k) := x
    have hx' : x' ∈
        complexifySubmodule (smoothProjective_rationalPrimitiveSubspace (d := d) e hk) :=
      hx
    rw [complexifySubmodule_rationalPrimitive_eq_harmonicPrimitive (d := d) e hk] at hx'
    obtain ⟨α, hα, hxα⟩ := hx'
    let H := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k
    let y : Complexification H.carrier := hE α
    have hxy : x = y := hxα.symm
    change (((DirectSum.decompose H.hodgePiece x) p).val :
        Complexification (RationalSingularCohomology (TopCat.of M) k)) ∈
      complexifySubmodule (smoothProjective_rationalPrimitiveSubspace (d := d) e hk)
    rw [hxy, complexifySubmodule_rationalPrimitive_eq_harmonicPrimitive (d := d) e hk]
    by_cases hp : 0 ≤ p
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = (m : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp).symm⟩
      let αp : CInfHarmonicForms ge k :=
        ⟨cinfBidegreeProj d M k m α.val, cinfBidegreeProj_mem_cinfHarmonicForms ge α.prop⟩
      have hαp_prim : αp ∈ CInfHarmonicPrimitive ge k := by
        cases k with
        | zero => trivial
        | succ k1 =>
          cases k1 with
          | zero => trivial
          | succ k' =>
            change α ∈ CInfHarmonicPrimitive ge (k' + 2) at hα
            rw [mem_cinfHarmonicPrimitive_add_two] at hα ⊢
            by_cases hm : m ≤ k' + 2
            · have hbi := cinfDualLefschetz_mem_bidegreeForms (p := m) hm ge
                (show αp.val ∈ CInfBidegreeForms d M (k' + 2) m from ⟨α.val, rfl⟩)
              rcases Nat.eq_zero_or_pos m with h0 | hpos
              · exact hbi.1 h0
              · by_cases htop : m = k' + 2
                · exact hbi.2.1 htop
                · have hfix := mem_cinfBidegreeForms_iff_proj_eq.mp
                    (hbi.2.2 hpos (by omega))
                  rw [← hfix]
                  have hsum := sum_cinfBidegreeProj α.val
                  have h0_proj : cinfBidegreeProj d M k' (m - 1)
                      (cinfDualLefschetz ge k' α.val) = 0 := by
                    rw [hα, map_zero]
                  rw [← hsum, map_sum, map_sum] at h0_proj
                  rw [Finset.sum_eq_single m] at h0_proj
                  · exact h0_proj
                  · intro j hj hjp
                    have hjk : j ≤ k' + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                    have hjbi := cinfDualLefschetz_mem_bidegreeForms (p := j) hjk ge
                      (show cinfBidegreeProj d M (k' + 2) j α.val ∈
                        CInfBidegreeForms d M (k' + 2) j from ⟨α.val, rfl⟩)
                    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
                    · rw [hjbi.1 hj0, map_zero]
                    · by_cases hjtop : j = k' + 2
                      · rw [hjbi.2.1 hjtop, map_zero]
                      · rw [← mem_cinfBidegreeForms_iff_proj_eq.mp (hjbi.2.2 hjpos (by omega)),
                          cinfBidegreeProj_comp]
                        have hne : m - 1 ≠ j - 1 := by omega
                        simp [hne]
                  · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
            · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M)
                (by omega : k' + 2 < m)
              have h0 : αp.val = 0 := by
                have : αp.val ∈ CInfBidegreeForms d M (k' + 2) m := ⟨α.val, rfl⟩
                rwa [hbot, Submodule.mem_bot] at this
              rw [h0, map_zero]
      have hdecomp_eq : (((DirectSum.decompose H.hodgePiece y) (m : ℤ)).val :
          Complexification (RationalSingularCohomology (TopCat.of M) k)) = hE αp := by
        let comp : ℕ → CInfHarmonicForms ge k := fun j ↦
          ⟨cinfBidegreeProj d M k j α.val, cinfBidegreeProj_mem_cinfHarmonicForms ge α.prop⟩
        let fj : ℕ → Complexification H.carrier := fun j ↦ hE (comp j)
        have hsum_α : α = ∑ j ∈ Finset.range (k + 1), comp j := by
          apply Subtype.ext
          have hval : (∑ j ∈ Finset.range (k + 1), comp j).val =
              ∑ j ∈ Finset.range (k + 1), cinfBidegreeProj d M k j α.val :=
            map_sum (CInfHarmonicForms ge k).subtype comp (Finset.range (k + 1))
          rw [hval]
          exact (sum_cinfBidegreeProj α.val).symm
        have hmem_piece : ∀ j : ℕ, fj j ∈ H.hodgePiece (j : ℤ) := by
          intro j
          change hE (comp j) ∈ canonicalHodgePieceOfCInfHarmonics g0 k _ hDR hSing (j : ℤ)
          rw [canonicalHodgePieceOfCInfHarmonics_eq_of_metrics g0 ge hDR hSing (j : ℤ)]
          exact cinfHarmonicBidegree_mem_canonicalHodgePiece ge _ hDR hSing ⟨α.val, rfl⟩
        have hsum_y : y = ∑ j ∈ Finset.range (k + 1), fj j := by
          change hE α = ∑ j ∈ Finset.range (k + 1), hE (comp j)
          conv_lhs => rw [hsum_α]
          exact map_sum hE.toLinearMap comp (Finset.range (k + 1))
        have hdec_sum : DirectSum.decompose H.hodgePiece y =
            ∑ j ∈ Finset.range (k + 1),
              DirectSum.of (fun r ↦ H.hodgePiece r) (j : ℤ) ⟨fj j, hmem_piece j⟩ := by
          change DirectSum.decomposeLinearEquiv H.hodgePiece y = _
          rw [hsum_y, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact DirectSum.decompose_of_mem H.hodgePiece (hmem_piece j)
        rw [hdec_sum]
        have hsum_app :
            ((∑ j ∈ Finset.range (k + 1),
              DirectSum.of (fun r ↦ H.hodgePiece r) (j : ℤ) ⟨fj j, hmem_piece j⟩) (m : ℤ)).val =
            ∑ j ∈ Finset.range (k + 1),
              ((DirectSum.of (fun r ↦ H.hodgePiece r) (j : ℤ)
                ⟨fj j, hmem_piece j⟩) (m : ℤ)).val := by
          have h1 : (∑ j ∈ Finset.range (k + 1),
              DirectSum.of (fun r ↦ H.hodgePiece r) (j : ℤ) ⟨fj j, hmem_piece j⟩) (m : ℤ) =
              ∑ j ∈ Finset.range (k + 1),
                (DirectSum.of (fun r ↦ H.hodgePiece r) (j : ℤ) ⟨fj j, hmem_piece j⟩) (m : ℤ) := by
            change (DirectSum.component ℂ ℤ (fun r ↦ H.hodgePiece r) (m : ℤ))
                (∑ j ∈ Finset.range (k + 1),
                  DirectSum.of (fun r ↦ H.hodgePiece r) (j : ℤ) ⟨fj j, hmem_piece j⟩) = _
            exact map_sum (DirectSum.component ℂ ℤ (fun r ↦ H.hodgePiece r) (m : ℤ)) _ _
          rw [h1]
          exact map_sum (H.hodgePiece (m : ℤ)).subtype _ _
        rw [hsum_app]
        by_cases hpk : m ≤ k
        · rw [Finset.sum_eq_single m]
          · rw [DirectSum.of_eq_same]
          · intro j _ hjp
            have hne : (m : ℤ) ≠ (j : ℤ) := by omega
            rw [DirectSum.of_eq_of_ne _ _ _ hne]; rfl
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M) (by omega : k < m)
          have hαp0 : αp = 0 := Subtype.ext (by
            have : αp.val ∈ CInfBidegreeForms d M k m := ⟨α.val, rfl⟩
            rwa [hbot, Submodule.mem_bot] at this)
          rw [hαp0, hE.map_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : (m : ℤ) ≠ (j : ℤ) := by omega
          rw [DirectSum.of_eq_of_ne _ _ _ hne]; rfl
      rw [hdecomp_eq]
      exact ⟨αp, hαp_prim, rfl⟩
    · have hbot : H.hodgePiece p = ⊥ := by
        change canonicalHodgePieceOfCInfHarmonics g0 k _ hDR hSing p = ⊥
        simp [canonicalHodgePieceOfCInfHarmonics, hp]
      let v : Complexification H.carrier := ((DirectSum.decompose H.hodgePiece y) p).val
      have hv : v ∈ H.hodgePiece p := ((DirectSum.decompose H.hodgePiece y) p).prop
      rw [hbot, Submodule.mem_bot] at hv
      have h0 : (v : Complexification (RationalSingularCohomology (TopCat.of M) k)) = 0 := hv
      change (v : Complexification (RationalSingularCohomology (TopCat.of M) k)) ∈ _
      rw [h0]
      exact Submodule.zero_mem _

/-- **UNCONDITIONAL RATIONAL LEFSCHETZ DECOMPOSITION STEP (`H^{k+2}(X, ℚ) = P^{k+2} ⊕ L_e(H^k)`)**:
for EVERY smooth projective `X / Spec ℂ` of dimension `d`, EVERY projective embedding `e`, and
EVERY `k` with `k + 2 ≤ d`! -/
theorem smoothProjective_rationalLefschetz_isCompl
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k + 2 ≤ d) :
    IsCompl (smoothProjective_rationalPrimitiveSubspace (d := d) e hk)
      (LinearMap.range (e.canonicalLefschetzOpGeneral k)) := by
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) (k + 2)
  have hdisj : Disjoint (smoothProjective_rationalPrimitiveSubspace (d := d) e hk)
      (LinearMap.range (e.canonicalLefschetzOpGeneral k)) := by
    rw [Submodule.disjoint_def]
    rintro _ hprim ⟨y, rfl⟩
    rw [smoothProjective_rationalPrimitiveSubspace, LinearMap.mem_ker] at hprim
    have hpow_y : e.canonicalLefschetzPowGeneral k (d - k) y = 0 := by
      let _ := smoothProjectiveChartedSpace d toSpecC
      let _ := smoothProjectiveIsManifold d toSpecC
      let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
      let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
      let β := (hE k).symm (complexificationMap _ y)
      have hβ : hE k β = complexificationMap _ y := (hE k).apply_symm_apply _
      have hLβ := smoothProjective_harmonicEquiv_lefschetz (d := d) e k β
      change hE (k + 2) (cinfHarmonicLefschetz ge k β) =
        (Real.pi : ℂ) • LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k) (hE k β) at hLβ
      rw [hβ] at hLβ
      have hLy_eq : hE (k + 2) (cinfHarmonicLefschetz ge k β) =
          (Real.pi : ℂ) • complexificationMap _ (e.canonicalLefschetzOpGeneral k y) := hLβ
      have hpow_step := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e (k + 2)
        (d - (k + 2) + 1) (cinfHarmonicLefschetz ge k β)
      change hE ((k + 2) + 2 * (d - (k + 2) + 1))
          (cinfHarmonicLefschetzPow ge (k + 2) (d - (k + 2) + 1) (cinfHarmonicLefschetz ge k β)) =
        ((Real.pi : ℂ) ^ (d - (k + 2) + 1)) •
          LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1))
            (hE (k + 2) (cinfHarmonicLefschetz ge k β)) at hpow_step
      have hbc0 : LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1))
          (hE (k + 2) (cinfHarmonicLefschetz ge k β)) = 0 := by
        rw [hLy_eq, map_smul]
        change (Real.pi : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ]
          (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1)
            (e.canonicalLefschetzOpGeneral k y))) = 0
        rw [hprim, TensorProduct.tmul_zero, smul_zero]
      rw [hbc0, smul_zero] at hpow_step
      have hharm0 : cinfHarmonicLefschetzPow ge (k + 2) (d - (k + 2) + 1)
          (cinfHarmonicLefschetz ge k β) = 0 :=
        (hE _).injective (hpow_step.trans (hE _).map_zero.symm)
      have hharm0_val :
          cinfLefschetzPow ge (k + 2) (d - (k + 2) + 1) (cinfLefschetz ge k β.val) = 0 :=
        congrArg Subtype.val hharm0
      have hshift := cinfLefschetzPow_lefschetz_eq (r := d - (k + 2) + 1) (s := d - k)
        (by omega) ge β.val
      rw [hharm0_val, map_zero] at hshift
      have hβ0 : β = 0 :=
        (injective_iff_map_eq_zero _).mp (cinfHarmonicLefschetzPow_injective ge k (by omega))
          β (Subtype.ext hshift.symm)
      have hy0 : y = 0 := by
        apply complexificationMap_injective _
        rw [map_zero, ← hβ, hβ0, (hE k).map_zero]
      rw [hy0, map_zero]
    have hy0 : y = 0 :=
      (injective_iff_map_eq_zero _).mp
        (smoothProjective_hardLefschetz_bijective (d := d) e (by omega : k ≤ d)).1 y hpow_y
    rw [hy0, map_zero]
  have hsurj_pow :
      Function.Surjective (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1)) := by
    let _ := smoothProjectiveChartedSpace d toSpecC
    let _ := smoothProjectiveIsManifold d toSpecC
    let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
    let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
    intro z
    have hbij_k := smoothProjective_hardLefschetz_bijective (d := d) e (by omega : k ≤ d)
    let z' := cohomCast (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k)) z
    obtain ⟨y, hy⟩ := hbij_k.2 z'
    refine ⟨e.canonicalLefschetzOpGeneral k y, ?_⟩
    apply complexificationMap_injective _
    let β := (hE k).symm (complexificationMap _ y)
    have hβ : hE k β = complexificationMap _ y := (hE k).apply_symm_apply _
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hL1 := smoothProjective_harmonicEquiv_lefschetz (d := d) e k β
    change hE (k + 2) (cinfHarmonicLefschetz ge k β) =
      (Real.pi : ℂ) • LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k) (hE k β) at hL1
    rw [hβ] at hL1
    have hL2 := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e (k + 2) (d - (k + 2) + 1)
      (cinfHarmonicLefschetz ge k β)
    change hE ((k + 2) + 2 * (d - (k + 2) + 1))
        (cinfHarmonicLefschetzPow ge (k + 2) (d - (k + 2) + 1) (cinfHarmonicLefschetz ge k β)) =
      ((Real.pi : ℂ) ^ (d - (k + 2) + 1)) •
        LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1))
          (hE (k + 2) (cinfHarmonicLefschetz ge k β)) at hL2
    have hLfull := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e k (d - k) β
    change hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) β) =
      ((Real.pi : ℂ) ^ (d - k)) •
        LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k)) (hE k β) at hLfull
    rw [hβ] at hLfull
    have hcast_hE : ∀ {a b : ℕ} (hab : a = b) (u : CInfHarmonicForms ge a),
        hE b ⟨CInfDifferentialForm.castDeg hab u.val, by
          rw [CInfHarmonicForms, LinearMap.mem_ker, cinfLaplacianDeRham_castDeg,
            show cinfLaplacianDeRham ge a u.val = 0 from u.prop, map_zero]⟩ =
        LinearMap.baseChange ℂ (cohomCast hab) (hE a u) := by
      rintro a _ rfl u
      change hE a ⟨CInfDifferentialForm.castDeg rfl u.val, _⟩ =
        LinearMap.baseChange ℂ LinearMap.id (hE a u)
      rw [LinearMap.baseChange_id]
      exact congrArg (hE a)
        (Subtype.ext (by apply CInfDifferentialForm.ext; intro c hc w; ext v; rfl))
    have hshift := cinfLefschetzPow_lefschetz_eq (r := d - (k + 2) + 1) (s := d - k)
      (by omega) ge β.val
    have hcast_eq :
        LinearMap.baseChange ℂ
          (cohomCast (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k)))
          (hE ((k + 2) + 2 * (d - (k + 2) + 1))
            (cinfHarmonicLefschetzPow ge (k + 2) (d - (k + 2) + 1)
              (cinfHarmonicLefschetz ge k β))) =
        hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) β) := by
      rw [← hcast_hE (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k))]
      exact congrArg (hE (k + 2 * (d - k))) (Subtype.ext hshift)
    rw [hL2, hL1, map_smul, map_smul, map_smul, smul_smul, ← pow_succ, hLfull] at hcast_eq
    have hpow_ne : ((Real.pi : ℂ) ^ (d - k)) ≠ 0 := pow_ne_zero _ hpi
    have hpow_eq : (Real.pi : ℂ) ^ (d - (k + 2) + 1 + 1) = (Real.pi : ℂ) ^ (d - k) := by
      congr 1; omega
    rw [hpow_eq] at hcast_eq
    have hcancel := smul_right_injective _ hpow_ne hcast_eq
    have hbc_lhs :
        LinearMap.baseChange ℂ
            (cohomCast (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k)))
            (LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1))
              (LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k)
                (complexificationMap _ y))) =
          complexificationMap _
            (cohomCast (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k))
              (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1)
                (e.canonicalLefschetzOpGeneral k y))) := rfl
    have hbc_rhs :
        LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k))
            (complexificationMap _ y) =
          complexificationMap _ z' := by
      change (1 : ℂ) ⊗ₜ[ℚ] (e.canonicalLefschetzPowGeneral k (d - k) y) = _
      rw [hy]; rfl
    rw [hbc_lhs, hbc_rhs] at hcancel
    have hrat := complexificationMap_injective _ hcancel
    have hrat' :
        cohomCastEquiv (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k))
            (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1)
              (e.canonicalLefschetzOpGeneral k y)) =
          cohomCastEquiv (by omega : (k + 2) + 2 * (d - (k + 2) + 1) = k + 2 * (d - k)) z := by
      rw [cohomCastEquiv_apply, cohomCastEquiv_apply]
      exact hrat
    have hz_eq := (cohomCastEquiv _).injective hrat'
    rw [hz_eq]
  have hI_range : Module.finrank ℚ (LinearMap.range (e.canonicalLefschetzOpGeneral k)) =
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :=
    LinearMap.finrank_range_of_inj (smoothProjective_lefschetzOp_injective (d := d) e (by omega))
  have hI_pow :
      Module.finrank ℚ
          (LinearMap.range (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1))) +
        Module.finrank ℚ (smoothProjective_rationalPrimitiveSubspace (d := d) e hk) =
      Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (k + 2)) :=
    LinearMap.finrank_range_add_finrank_ker _
  have hrange_top :
      Module.finrank ℚ
          (LinearMap.range (e.canonicalLefschetzPowGeneral (k + 2) (d - (k + 2) + 1))) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) := by
    rw [LinearMap.range_eq_top.mpr hsurj_pow, finrank_top]
    have heq : (k + 2) + 2 * (d - (k + 2) + 1) = 2 * d - k := by omega
    rw [heq]
    exact (smoothProjective_betti_symmetry (d := d) (toSpecC := toSpecC)
      (by omega : k ≤ 2 * d)).symm
  have hsup_fr :
      Module.finrank ℚ
        ((smoothProjective_rationalPrimitiveSubspace (d := d) e hk ⊔
            LinearMap.range (e.canonicalLefschetzOpGeneral k) : Submodule ℚ _)) =
      Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (k + 2)) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (smoothProjective_rationalPrimitiveSubspace (d := d) e hk)
      (LinearMap.range (e.canonicalLefschetzOpGeneral k))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    omega
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsup_fr)⟩

end RationalHardLefschetz

-- === SECTION 4: Weil Primitive Hodge-Star Formula (Induction on Dimension n) ===

section WeilPrimitiveStarFormula

/-- Real-linear projection `ℂ^{n + 1} →L[ℝ] ℂ^n` dropping the last coordinate. -/
private def projInit (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin n ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) j.castSucc

/-- Real-linear inclusion `ℂ^n →L[ℝ] ℂ^{n + 1}` appending `0` in the last coordinate. -/
private def inclInit (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin (n + 1) ↦
    Fin.lastCases (0 : (Fin n → ℂ) →L[ℝ] ℂ)
      (fun i : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i) j

@[simp]
private lemma projInit_apply (n : ℕ) (v : Fin (n + 1) → ℂ) (j : Fin n) :
    projInit n v j = v j.castSucc :=
  rfl

private lemma projInit_smul_complex (n : ℕ) (z : ℂ) (v : Fin (n + 1) → ℂ) :
    projInit n (z • v) = z • projInit n v := by
  ext j; rfl

private lemma inclInit_castSucc (n : ℕ) (u : Fin n → ℂ) (i : Fin n) :
    inclInit n u i.castSucc = u i := by
  simp [inclInit]

private lemma inclInit_last (n : ℕ) (u : Fin n → ℂ) :
    inclInit n u (Fin.last n) = 0 := by
  simp [inclInit]

private lemma inclInit_smul_complex (n : ℕ) (z : ℂ) (u : Fin n → ℂ) :
    inclInit n (z • u) = z • inclInit n u := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [inclInit_last]
  · simp [inclInit_castSucc]

private lemma projInit_comp_inclInit (n : ℕ) (u : Fin n → ℂ) :
    projInit n (inclInit n u) = u := by
  ext j; exact inclInit_castSucc n u j

private lemma projInit_stdRealBasis_lt (n : ℕ) (a : Fin (2 * n)) :
    projInit n (stdRealBasis (n + 1) ⟨a.val, by omega⟩) = stdRealBasis n a := by
  ext j
  change stdRealBasis (n + 1) ⟨a.val, by omega⟩ j.castSucc = stdRealBasis n a j
  rw [stdRealBasis_eq_realCoordEquiv_single, stdRealBasis_eq_realCoordEquiv_single]
  dsimp [realCoordEquiv]
  by_cases ha : a.val % 2 = 0
  · have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * (n + 1))) = ⟨a.val, by omega⟩ ↔
        (⟨2 * j.val, by omega⟩ : Fin (2 * n)) = a := by
      simp [Fin.ext_iff]
    have h2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨a.val, by omega⟩ ↔
        (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) = a := by
      simp [Fin.ext_iff]
    simp only [Pi.single_apply, h1, h2]
  · have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * (n + 1))) = ⟨a.val, by omega⟩ ↔
        (⟨2 * j.val, by omega⟩ : Fin (2 * n)) = a := by
      simp [Fin.ext_iff]
    have h2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨a.val, by omega⟩ ↔
        (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) = a := by
      simp [Fin.ext_iff]
    simp only [Pi.single_apply, h1, h2]

private lemma inclInit_stdRealBasis (n : ℕ) (a : Fin (2 * n)) :
    inclInit n (stdRealBasis n a) = stdRealBasis (n + 1) ⟨a.val, by omega⟩ := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [inclInit_last, stdRealBasis_eq_realCoordEquiv_single]
    dsimp [realCoordEquiv]
    have h1 : 2 * n ≠ a.val := by omega
    have h2 : 2 * n + 1 ≠ a.val := by omega
    simp [h1, h2]
  · rw [inclInit_castSucc]
    have h := congrFun (projInit_stdRealBasis_lt n a) i
    exact h.symm

private lemma projInit_stdRealBasis_last0 (n : ℕ) :
    projInit n (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) = 0 := by
  ext j
  change stdRealBasis (n + 1) ⟨2 * n, by omega⟩ j.castSucc = 0
  rw [stdRealBasis_eq_realCoordEquiv_single]
  dsimp [realCoordEquiv]
  have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [h1, h2]

private lemma projInit_stdRealBasis_last1 (n : ℕ) :
    projInit n (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) = 0 := by
  ext j
  change stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩ j.castSucc = 0
  rw [stdRealBasis_eq_realCoordEquiv_single]
  dsimp [realCoordEquiv]
  have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [h1, h2]

/-- Pullback of a `k`-form from `ℂ^n` to `ℂ^{n + 1}` via `projInit n`. -/
private def liftForm (n k : ℕ) :
    ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin (n + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ) where
  toFun η := η.compContinuousLinearMap (projInit n)
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

/-- Restriction of a `k`-form from `ℂ^{n + 1}` to `ℂ^n` via `inclInit n`. -/
private def restForm (n k : ℕ) :
    ((Fin (n + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) where
  toFun β := β.compContinuousLinearMap (inclInit n)
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

private lemma restForm_liftForm {n k : ℕ} (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    restForm n k (liftForm n k η) = η := by
  ext v
  change η (fun i ↦ projInit n (inclInit n (v i))) = η v
  simp_rw [projInit_comp_inclInit]

private lemma liftForm_altWedge {n p q : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    liftForm n (p + q) (altWedge α β) = altWedge (liftForm n p α) (liftForm n q β) :=
  altWedge_compContinuousLinearMap α β (projInit n)

private lemma liftForm_altDomCast {n a b : ℕ} (hab : a = b)
    (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    liftForm n b (altDomCast hab η) = altDomCast hab (liftForm n a η) := by
  ext v; rfl

private lemma altContract_last0_liftForm {n k : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) (liftForm n (k + 1) η) = 0 := by
  ext v
  rw [altContract_apply]
  change η (projInit n ∘ Fin.cons (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) v) = 0
  exact η.map_coord_zero (i := 0) (by simpa using projInit_stdRealBasis_last0 n)

private lemma altContract_last1_liftForm {n k : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n (k + 1) η) = 0 := by
  ext v
  rw [altContract_apply]
  change η (projInit n ∘ Fin.cons (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) v) = 0
  exact η.map_coord_zero (i := 0) (by simpa using projInit_stdRealBasis_last1 n)

/-- If a form `β` on `ℂ^{n + 1}` is annihilated by both `ι_{e_{2n}}` and `ι_{e_{2n+1}}`,
then `β` is the pullback `liftForm n k (restForm n k β)` from `ℂ^n`! -/
private lemma eq_liftForm_restForm_of_contract_zero {n k : ℕ}
    (β : (Fin (n + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (h0 : ∀ k', (heq : k = k' + 1) →
      altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) (altDomCast heq β) = 0)
    (h1 : ∀ k', (heq : k = k' + 1) →
      altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) (altDomCast heq β) = 0) :
    β = liftForm n k (restForm n k β) := by
  apply alt_ext_on_stdRealBasis
  intro I
  by_cases hall : ∀ r : Fin k, (I r).val < 2 * n
  · change β (stdRealBasis (n + 1) ∘ I) =
      β (fun r ↦ inclInit n (projInit n (stdRealBasis (n + 1) (I r))))
    congr 1; funext r
    change stdRealBasis (n + 1) (I r) = _
    have hr := hall r
    have hEq : stdRealBasis (n + 1) (I r) =
        stdRealBasis (n + 1) ⟨(⟨(I r).val, hr⟩ : Fin (2 * n)).val, by omega⟩ := rfl
    rw [hEq, projInit_stdRealBasis_lt, inclInit_stdRealBasis]
  · push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    cases k with
    | zero => exact r₀.elim0
    | succ k' =>
      have hlast : I r₀ = ⟨2 * n, by omega⟩ ∨ I r₀ = ⟨2 * n + 1, by omega⟩ := by
        have hlt := (I r₀).isLt
        by_cases he : (I r₀).val = 2 * n
        · left; exact Fin.ext he
        · right; apply Fin.ext; dsimp; omega
      have hRHS0 : (liftForm n (k' + 1) (restForm n (k' + 1) β))
          (stdRealBasis (n + 1) ∘ I) = 0 := by
        change restForm n (k' + 1) β (projInit n ∘ (stdRealBasis (n + 1) ∘ I)) = 0
        refine (restForm n (k' + 1) β).map_coord_zero (i := r₀) ?_
        change projInit n (stdRealBasis (n + 1) (I r₀)) = 0
        rcases hlast with h | h
        · rw [h]; exact projInit_stdRealBasis_last0 n
        · rw [h]; exact projInit_stdRealBasis_last1 n
      rw [hRHS0]
      -- Swap `r₀` to index `0` via `r₀.cycleRange.symm` to apply `h0` / `h1`!
      have hperm_eq : stdRealBasis (n + 1) ∘ I =
          (Fin.cons (α := fun _ ↦ Fin (n + 1) → ℂ) (stdRealBasis (n + 1) (I r₀))
            (r₀.removeNth (stdRealBasis (n + 1) ∘ I))) ∘
            r₀.cycleRange := by
        funext m
        have hcr : ∀ j : Fin (k' + 1),
            Fin.cons (α := fun _ ↦ Fin (n + 1) → ℂ) (stdRealBasis (n + 1) (I r₀))
              (r₀.removeNth (stdRealBasis (n + 1) ∘ I))
              (r₀.cycleRange j) = stdRealBasis (n + 1) (I j) := by
          intro j
          have h1 : Fin.cons (α := fun _ ↦ Fin (n + 1) → ℂ) (stdRealBasis (n + 1) (I r₀))
                (r₀.removeNth (stdRealBasis (n + 1) ∘ I)) =
              (stdRealBasis (n + 1) ∘ I) ∘ r₀.cycleRange.symm := by
            funext a
            refine Fin.cases ?_ (fun b ↦ ?_) a
            · simp [Fin.cycleRange_symm_zero]
            · have hc : r₀.cycleRange.symm b.succ = r₀.succAbove b := by
                apply r₀.cycleRange.injective; simp [Fin.cycleRange_succAbove]
              simp [hc, Fin.removeNth]
          rw [h1]; simp
        exact (hcr m).symm
      rw [hperm_eq]
      change β.toAlternatingMap _ = 0
      rw [β.toAlternatingMap.map_perm]
      have hval0 : β (Fin.cons (stdRealBasis (n + 1) (I r₀))
          (r₀.removeNth (stdRealBasis (n + 1) ∘ I))) = 0 := by
        rcases hlast with h | h
        · rw [h]
          have hc0 := congrArg (fun f ↦ f (r₀.removeNth (stdRealBasis (n + 1) ∘ I))) (h0 k' rfl)
          simpa [altDomCast_rfl] using hc0
        · rw [h]
          have hc1 := congrArg (fun f ↦ f (r₀.removeNth (stdRealBasis (n + 1) ∘ I))) (h1 k' rfl)
          simpa [altDomCast_rfl] using hc1
      change Equiv.Perm.sign r₀.cycleRange • β _ = 0
      rw [hval0, smul_zero]

/-- Last-coordinate real Kähler 2-form `ω_last = dx_n ∧ dy_n` on `ℂ^{n + 1}`. -/
private def lastKahlerTwoForm (n : ℕ) : (Fin (n + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
    (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)

/-- Decomposition `ω_{std, n+1} = liftForm(ω_{std, n}) + ω_last`. -/
private lemma stdKahlerAltForm_succ_eq (n : ℕ) :
    stdKahlerAltForm (n + 1) =
      liftForm n 2 (stdKahlerAltForm n) + lastKahlerTwoForm n := by
  rw [stdKahlerAltForm_eq_sum_wedge (n + 1), Fin.sum_univ_castSucc]
  congr 1
  rw [stdKahlerAltForm_eq_sum_wedge n, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change _ = liftForm n (1 + 1) _
  rw [liftForm_altWedge]
  have hrc : ∀ (a : Fin (2 * n)),
      realCoordOneForm (n := n + 1) ⟨a.val, by omega⟩ =
        liftForm n 1 (realCoordOneForm (n := n) a) := fun a ↦ by
    ext v
    change realCoordOneForm _ ![v 0] = realCoordOneForm _ ![projInit n (v 0)]
    rw [realCoordOneForm_apply, realCoordOneForm_apply]
    rfl
  exact congrArg₂ altWedge (hrc ⟨2 * m.val, by omega⟩) (hrc ⟨2 * m.val + 1, by omega⟩)

/-- Pullback compatibility of `altDualLefschetz`: `Λ_{n+1}(liftForm η) = liftForm(Λ_n η)`. -/
private lemma altDualLefschetz_liftForm {n k : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm (n + 1)) k (liftForm n (k + 2) η) =
      liftForm n k (altDualLefschetz (stdKahlerAltForm n) k η) := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, altDualLefschetz_stdKahler_eq_sum_contract,
    Fin.sum_univ_castSucc, map_sum]
  have hlast :
      altContract (stdRealBasis (n + 1) ⟨2 * (Fin.last n).val + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * (Fin.last n).val, by omega⟩)
          (liftForm n (k + 2) η)) = 0 := by
    have h0 := altContract_last0_liftForm (k := k + 1) η
    change altContract _ (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
      (liftForm n (k + 2) η)) = 0
    rw [h0, map_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ext v
  simp only [altContract_apply, liftForm, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  refine Fin.cases ?_ (fun s ↦ ?_) r
  · simp only [Function.comp_apply, Fin.cons_zero]
    exact projInit_stdRealBasis_lt n ⟨2 * m.val, by omega⟩
  · refine Fin.cases ?_ (fun t ↦ ?_) s
    · simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
      exact projInit_stdRealBasis_lt n ⟨2 * m.val + 1, by omega⟩
    · simp only [Function.comp_apply, Fin.cons_succ]

/-- Commutation of `Λ_{n+1}` with `dz_n ∧ liftForm ·` and `dz̄_n ∧ liftForm ·`! -/
private lemma altDualLefschetz_wedge_lastOneForm_liftForm {n k : ℕ}
    (θ : (Fin (n + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (hθ : ∀ a : Fin (2 * n), θ ![stdRealBasis (n + 1) ⟨a.val, by omega⟩] = 0)
    (η : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm (n + 1)) k
        (altDomCast (by omega : 1 + (k + 1) = k + 2) (altWedge θ (liftForm n (k + 1) η))) =
      match k with
      | 0 => 0
      | k' + 1 =>
        altDomCast (by omega : 1 + k' = k' + 1)
          (altWedge θ (liftForm n k' (altDualLefschetz (stdKahlerAltForm n) k' η))) := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, Fin.sum_univ_castSucc]
  have hlast :
      altContract (stdRealBasis (n + 1) ⟨2 * (Fin.last n).val + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * (Fin.last n).val, by omega⟩)
          (altDomCast (by omega : 1 + (k + 1) = k + 2)
            (altWedge θ (liftForm n (k + 1) η)))) = 0 := by
    change altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
          (altDomCast (by omega : 1 + (k + 1) = (k + 1) + 1)
            (altWedge θ (liftForm n (k + 1) η)))) = 0
    rw [altContract_altWedge_one_left_succ, altContract_last0_liftForm, altWedge_zero_right_form,
      map_zero, sub_zero, map_smul, altContract_last1_liftForm, smul_zero]
  rw [hlast, add_zero]
  cases k with
  | zero =>
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    change altContract (stdRealBasis (n + 1) ⟨2 * m.val + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * m.val, by omega⟩)
          (altDomCast (by omega : 1 + 1 = 1 + 1) (altWedge θ (liftForm n 1 η)))) = 0
    rw [altContract_altWedge_one_left_succ, hθ ⟨2 * m.val, by omega⟩, zero_smul, zero_sub,
      map_neg, altContract_altWedge_one_left_zero, hθ ⟨2 * m.val + 1, by omega⟩, zero_smul,
      neg_zero]
  | succ k' =>
    dsimp only
    rw [altDualLefschetz_stdKahler_eq_sum_contract, map_sum, altWedge_sum_right, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change altContract (stdRealBasis (n + 1) ⟨2 * m.val + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * m.val, by omega⟩)
          (altDomCast (by omega : 1 + (k' + 2) = (k' + 2) + 1)
            (altWedge θ (liftForm n (k' + 2) η)))) = _
    rw [altContract_altWedge_one_left_succ, hθ ⟨2 * m.val, by omega⟩, zero_smul, zero_sub,
      map_neg, altContract_altWedge_one_left_succ, hθ ⟨2 * m.val + 1, by omega⟩, zero_smul,
      zero_sub, neg_neg]
    congr 2
    ext v
    simp only [altContract_apply, liftForm, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext r
    refine Fin.cases ?_ (fun s ↦ ?_) r
    · simp only [Function.comp_apply, Fin.cons_zero]
      exact projInit_stdRealBasis_lt n ⟨2 * m.val, by omega⟩
    · refine Fin.cases ?_ (fun t ↦ ?_) s
      · simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
        exact projInit_stdRealBasis_lt n ⟨2 * m.val + 1, by omega⟩
      · simp only [Function.comp_apply, Fin.cons_succ]

/-- Action of `Λ_{n+1}` on `ω_last ∧ liftForm η`: equals `liftForm η + ω_last ∧ liftForm(Λ_n η)`! -/
private lemma altDualLefschetz_wedge_lastKahler_liftForm {n k : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm (n + 1)) k
        (altDomCast (by omega : 2 + k = k + 2) (altWedge (lastKahlerTwoForm n) (liftForm n k η))) =
      liftForm n k η +
        match k with
        | 0 => 0
        | 1 => 0
        | k' + 2 =>
          altDomCast (by omega : 2 + k' = k' + 2)
            (altWedge (lastKahlerTwoForm n)
              (liftForm n k' (altDualLefschetz (stdKahlerAltForm n) k' η))) := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, Fin.sum_univ_castSucc]
  rw [add_comm (∑ i : Fin n, _)]
  have hlast :
      altContract (stdRealBasis (n + 1) ⟨2 * (Fin.last n).val + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * (Fin.last n).val, by omega⟩)
          (altDomCast (by omega : 2 + k = k + 2)
            (altWedge (lastKahlerTwoForm n) (liftForm n k η)))) = liftForm n k η := by
    rw [lastKahlerTwoForm, altWedge_two_oneForms_left]
    change altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
          (altDomCast (by omega : 1 + (k + 1) = (k + 1) + 1)
            (altWedge (realCoordOneForm ⟨2 * n, by omega⟩)
              (altDomCast (by omega : 1 + k = k + 1)
                (altWedge (realCoordOneForm ⟨2 * n + 1, by omega⟩) (liftForm n k η)))))) = _
    rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    cases k with
    | zero =>
      rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]
      simp only [↓reduceIte, hne, one_smul, zero_smul, altWedge_zero_right_form, map_zero, sub_zero]
      rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]
      simp
    | succ k1 =>
      rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_last0_liftForm]
      simp only [↓reduceIte, hne, one_smul, zero_smul, altWedge_zero_right_form, map_zero, sub_zero]
      rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_last1_liftForm]
      simp
  rw [hlast]
  congr 1
  cases k with
  | zero =>
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [lastKahlerTwoForm, altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
      realCoordOneForm_stdRealBasis, altContract_altWedge_one_left_zero,
      realCoordOneForm_stdRealBasis]
    have hn0 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hn1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hn0, hn1]
  | succ k1 =>
    cases k1 with
    | zero =>
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [lastKahlerTwoForm, altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
        realCoordOneForm_stdRealBasis, altContract_altWedge_one_left_succ,
        realCoordOneForm_stdRealBasis]
      have hn0 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hn1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hn2 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hn3 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [Fin.val_castSucc, hn0, hn1, ↓reduceIte, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, map_neg, map_neg, neg_neg,
        altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]
      simp [hn2, hn3]
    | succ k' =>
      dsimp only
      rw [altDualLefschetz_stdKahler_eq_sum_contract, map_sum, altWedge_sum_right, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [lastKahlerTwoForm, altWedge_two_oneForms_left, altWedge_two_oneForms_left,
        altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis]
      have hn0 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hn1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hn2 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hn3 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * m.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [Fin.val_castSucc, hn0, hn1, ↓reduceIte, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, map_neg, map_neg, neg_neg,
        altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis]
      simp only [hn2, hn3, ↓reduceIte, zero_smul, zero_sub]
      rw [altWedge_neg_right, map_neg, neg_neg]
      congr 4
      ext v
      simp only [altContract_apply, liftForm, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext r
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · simp only [Function.comp_apply, Fin.cons_zero]
        exact projInit_stdRealBasis_lt n ⟨2 * m.val, by omega⟩
      · refine Fin.cases ?_ (fun t ↦ ?_) s
        · simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
          exact projInit_stdRealBasis_lt n ⟨2 * m.val + 1, by omega⟩
        · simp only [Function.comp_apply, Fin.cons_succ]

/-- **Core Hodge-Star Identity for `liftForm`**:
for `d ≤ 2 * n` and `η : Ω^d(ℂ^n)`, `⋆_{n+1}(liftForm η) = ω_last ∧ liftForm(⋆_n η)`! -/
private lemma altHodgeStar_stdKahler_liftForm {n d : ℕ} (hd : d ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altHodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) (liftForm n d η) =
      altDomCast (by omega : 2 + (2 * n - d) = 2 * (n + 1) - d)
        (altWedge (lastKahlerTwoForm n)
          (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) := by
  have hstd_real : ∀ m u v, (stdKahlerAltForm m ![u, v]).im = 0 := fun m u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ m u v, stdKahlerAltForm m ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm m ![u, v] := fun m u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ m (u : Fin m → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm m ![u, Complex.I • u]).re := fun m u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin m, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  -- Prove by checking the defining inner-product / wedge identity against every `ξ` on `ℂ^{n+1}`!
  -- Even faster: use `alt_ext_on_stdRealBasis` via `altHodgeStar_stdKahler_apply` and `volForm`!
  -- Check `volForm (stdKahlerAltForm (n + 1)) = liftForm (volForm n) ∧ ω_last`:
  have hvol_split :
      altDomCast (by omega : 2 * n + 2 = 2 * (n + 1))
        (altWedge (liftForm n (2 * n) (volForm (stdKahlerAltForm n))) (lastKahlerTwoForm n)) =
      volForm (stdKahlerAltForm (n + 1)) := by
    apply topAlt_ext_stdRealBasis
    rw [volForm_stdKahler_basis]
    -- Compute `(liftForm(vol_n) ∧ ω_last)(stdRealBasis (n+1)) = 1`:
    have hcomm := altWedge_comm (liftForm n (2 * n) (volForm (stdKahlerAltForm n)))
      (lastKahlerTwoForm n)
    have hev : Even (2 * n * 2) := ⟨2 * n, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have hsw : altDomCast (by omega : 2 * n + 2 = 2 * (n + 1))
        (altWedge (liftForm n (2 * n) (volForm (stdKahlerAltForm n))) (lastKahlerTwoForm n)) =
      altDomCast (by omega : 2 + 2 * n = 2 * (n + 1))
        (altWedge (lastKahlerTwoForm n) (liftForm n (2 * n) (volForm (stdKahlerAltForm n)))) := by
      rw [← hcomm]; ext v; rfl
    rw [hsw, lastKahlerTwoForm, altWedge_two_oneForms_left]
    change altDomCast (by omega : 1 + (2 * n + 1) = (2 * n + 1) + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
          (altDomCast (by omega : 1 + 2 * n = 2 * n + 1)
            (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
              (liftForm n (2 * n) (volForm (stdKahlerAltForm n))))))
        (stdRealBasis (n + 1)) = 1
    rw [altWedge_one_left]
    rw [Finset.sum_eq_single ⟨2 * n, by omega⟩]
    · rw [realCoordOneForm_stdRealBasis]
      simp only [↓reduceIte, mul_one, altWedge_one_left]
      have hev2n : (-1 : ℂ) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
      rw [hev2n, one_mul]
      let rem0 := (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))).removeNth (stdRealBasis (n + 1))
      rw [Finset.sum_eq_single (⟨2 * n, by omega⟩ : Fin (2 * n + 1))]
      · have hrem0_val :
            rem0 ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ =
              stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩ := by
          dsimp [rem0, Fin.removeNth, Fin.succAbove]
          simp
        change ((-1 : ℂ) ^ (2 * n)) *
            realCoordOneForm ⟨2 * n + 1, by omega⟩ ![rem0 ⟨2 * n, Nat.lt_succ_self (2 * n)⟩] *
            liftForm n (2 * n) (volForm (stdKahlerAltForm n))
              ((⟨2 * n, by omega⟩ : Fin (2 * n + 1)).removeNth rem0) = 1
        rw [hrem0_val, realCoordOneForm_stdRealBasis]
        simp only [↓reduceIte, mul_one, hev2n, one_mul]
        have hrem1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)).removeNth rem0 =
            fun a : Fin (2 * n) ↦ stdRealBasis (n + 1) ⟨a.val, by omega⟩ := by
          funext a
          dsimp [rem0, Fin.removeNth, Fin.succAbove]
          have hlt1 : a.castSucc < (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) := by
            simp [Fin.lt_def, a.isLt]
          have hlt2 : a.castSucc.castSucc < (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) := by
            simp [Fin.lt_def, a.isLt]
          simp only [hlt1, hlt2, ↓reduceIte]
          exact congrArg (stdRealBasis (n + 1)) (Fin.ext rfl)
        rw [hrem1]
        change volForm (stdKahlerAltForm n)
          (fun a : Fin (2 * n) ↦ projInit n (stdRealBasis (n + 1) ⟨a.val, by omega⟩)) = 1
        simp_rw [projInit_stdRealBasis_lt]
        exact volForm_stdKahler_basis n
      · intro j _ hj
        have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠
            ((⟨2 * n, by omega⟩ : Fin (2 * (n + 1))).succAbove j) := by
          dsimp [Fin.succAbove]
          split_ifs with hlt
          · intro h
            have h1 : 2 * n + 1 = j.val := by
              simpa [Fin.val_castSucc] using congrArg Fin.val h
            have h2 : j.val < 2 * n := Fin.lt_def.mp hlt
            omega
          · intro h; apply hj; apply Fin.ext
            have h1 : 2 * n + 1 = j.val + 1 := by
              simpa [Fin.val_succ] using congrArg Fin.val h
            dsimp; omega
        change ((-1 : ℂ) ^ j.val) *
            realCoordOneForm ⟨2 * n + 1, by omega⟩
              ![stdRealBasis (n + 1) ((⟨2 * n, by omega⟩ : Fin (2 * (n + 1))).succAbove j)] * _ = 0
        rw [realCoordOneForm_stdRealBasis, ite_eq_right (fun h ↦ (hne h).elim)]
        simp
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro i _ hi
      rw [realCoordOneForm_stdRealBasis, ite_eq_right (fun h ↦ (hi h.symm).elim)]
      simp
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hRHS_eq :
      altDomCast (by omega : 2 + (2 * n - d) = 2 * (n + 1) - d)
        (altWedge (lastKahlerTwoForm n)
          (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) =
      altDomCast (by omega : (2 * n - d) + 2 = 2 * (n + 1) - d)
        (altWedge (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
          (lastKahlerTwoForm n)) := by
    have hc := altWedge_comm (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
      (lastKahlerTwoForm n)
    have hev : Even ((2 * n - d) * 2) := ⟨2 * n - d, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hc
    rw [← hc]; ext v; rfl
  rw [hRHS_eq]
  -- Prove `X = Y` by showing `∀ ξ, ξ ∧ X = ξ ∧ Y`, then taking `ξ = ⋆(conj (X - Y))`!
  let X := altHodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) (liftForm n d η)
  let Y := altDomCast (by omega : (2 * n - d) + 2 = 2 * (n + 1) - d)
    (altWedge (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
      (lastKahlerTwoForm n))
  have hwedge_all : ∀ ξ : (Fin (n + 1) → ℂ) [⋀^Fin d]→L[ℝ] ℂ,
      altDomCast (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1)) (altWedge ξ X) =
      altDomCast (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1)) (altWedge ξ Y) := by
    intro ξ
    rw [altWedge_hodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
      (hstd_real _) (hstd_J _) (hstd_pos _)]
    -- Compute `altInner (stdKahlerAltForm (n + 1)) d ξ (liftForm n d η)`:
    have hinner_eq : altInner (stdKahlerAltForm (n + 1)) d ξ (liftForm n d η) =
        altInner (stdKahlerAltForm n) d (restForm n d ξ) η := by
      rw [altInner_stdKahler, altInner_stdKahler]
      congr 1
      let emb : (Fin d → Fin (2 * n)) → (Fin d → Fin (2 * (n + 1))) :=
        fun I r ↦ ⟨(I r).val, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro I₁ I₂ h; funext r; ext; have := congrArg Fin.val (congrFun h r); exact this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        have h1 : stdRealBasis (n + 1) ∘ emb I = inclInit n ∘ (stdRealBasis n ∘ I) := by
          funext r; exact (inclInit_stdRealBasis n (I r)).symm
        change ξ (stdRealBasis (n + 1) ∘ emb I) *
            η (projInit n ∘ (stdRealBasis (n + 1) ∘ emb I)) =
          ξ (inclInit n ∘ (stdRealBasis n ∘ I)) * η (stdRealBasis n ∘ I)
        rw [h1]
        congr 2; funext r; exact projInit_comp_inclInit n _
      · intro I _ hnot
        have hex : ∃ r : Fin d, 2 * n ≤ (I r).val := by
          by_contra hall; push Not at hall
          apply hnot
          refine Finset.mem_image.mpr ⟨fun r ↦ ⟨(I r).val, hall r⟩, Finset.mem_univ _, ?_⟩
          funext r; ext; rfl
        obtain ⟨r, hr⟩ := hex
        have hlast : I r = ⟨2 * n, by omega⟩ ∨ I r = ⟨2 * n + 1, by omega⟩ := by
          have := (I r).isLt
          by_cases he : (I r).val = 2 * n
          · left; exact Fin.ext he
          · right; exact Fin.ext (by dsimp; omega)
        have h0 : liftForm n d η (stdRealBasis (n + 1) ∘ I) = 0 := by
          change η (projInit n ∘ (stdRealBasis (n + 1) ∘ I)) = 0
          refine η.map_coord_zero (i := r) ?_
          change projInit n (stdRealBasis (n + 1) (I r)) = 0
          rcases hlast with h | h
          · rw [h]; exact projInit_stdRealBasis_last0 n
          · rw [h]; exact projInit_stdRealBasis_last1 n
        rw [h0, mul_zero]
    rw [hinner_eq, ← hvol_split, ← altDomCast_smul_complex, ← altWedge_smul_left]
    -- Compare `(liftForm (restForm ξ) ∧ liftForm (⋆_n η)) ∧ ω_last` with `ξ ∧ Y`:
    rw [← map_smul, ← altWedge_hodgeStar hd (stdKahlerAltForm n)
        (hstd_real _) (hstd_J _) (hstd_pos _),
      liftForm_altDomCast, liftForm_altWedge]
    -- Reassociate RHS to `(ξ ∧ liftForm (⋆_n η)) ∧ ω_last`:
    have hassoc :
        altDomCast (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1)) (altWedge ξ Y) =
        altDomCast (by omega : 2 * n + 2 = 2 * (n + 1))
          (altWedge (altDomCast (by omega : d + (2 * n - d) = 2 * n)
            (altWedge ξ (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))))
            (lastKahlerTwoForm n)) := by
      have ha := altWedge_assoc ξ
        (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η)) (lastKahlerTwoForm n)
      ext v
      have h1 := congrArg (fun f : (Fin (n + 1) → ℂ) [⋀^Fin (d + ((2 * n - d) + 2))]→L[ℝ] ℂ ↦
          f (v ∘ finCongr (by omega : d + ((2 * n - d) + 2) = 2 * (n + 1)))) ha
      simp only [altDomCast_apply] at h1 ⊢
      have hden : ((d.factorial * (2 * (n + 1) - d).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero d)
          (Nat.factorial_ne_zero (2 * (n + 1) - d))
      have hLHS_eq :
          altWedge ξ Y (v ∘ finCongr (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1))) =
          altWedge ξ (altWedge (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
            (lastKahlerTwoForm n))
            (v ∘ finCongr (by omega : d + ((2 * n - d) + 2) = 2 * (n + 1))) := by
        apply mul_left_cancel₀ hden
        have hfac : ((d.factorial * ((2 * n - d) + 2).factorial : ℕ) : ℂ) =
            ((d.factorial * (2 * (n + 1) - d).factorial : ℕ) : ℂ) := by
          have : (2 * n - d) + 2 = 2 * (n + 1) - d := by omega
          rw [this]
        rw [altWedge_eq_perm_sum, ← hfac, altWedge_eq_perm_sum]
        refine Fintype.sum_equiv (Equiv.permCongr
            (finCongr (by omega : d + (2 * (n + 1) - d) = d + ((2 * n - d) + 2)))) _ _ fun τ ↦ ?_
        rw [Equiv.Perm.sign_permCongr]; congr 1
      have hRHS_eq' :
          altWedge (altDomCast (by omega : d + (2 * n - d) = 2 * n)
            (altWedge ξ (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))))
            (lastKahlerTwoForm n)
            (v ∘ finCongr (by omega : 2 * n + 2 = 2 * (n + 1))) =
          altWedge (altWedge ξ (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η)))
            (lastKahlerTwoForm n)
            ((v ∘ finCongr (by omega : d + ((2 * n - d) + 2) = 2 * (n + 1))) ∘
              finCongr (Nat.add_assoc d (2 * n - d) 2)) := by
        have hden2 : (((2 * n).factorial * (2 : ℕ).factorial : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero (2 * n)) (Nat.factorial_ne_zero 2)
        apply mul_left_cancel₀ hden2
        have hfac2 : (((d + (2 * n - d)).factorial * (2 : ℕ).factorial : ℕ) : ℂ) =
            (((2 * n).factorial * (2 : ℕ).factorial : ℕ) : ℂ) := by
          have : d + (2 * n - d) = 2 * n := by omega
          rw [this]
        rw [altWedge_eq_perm_sum, ← hfac2, altWedge_eq_perm_sum]
        refine Fintype.sum_equiv (Equiv.permCongr
            (finCongr (by omega : 2 * n + 2 = d + (2 * n - d) + 2))) _ _ fun τ ↦ ?_
        rw [Equiv.Perm.sign_permCongr]
        refine congrArg ((Equiv.Perm.sign τ : ℤ) • ·) (congrArg₂ (· * ·) ?_ ?_)
        · rw [altDomCast_apply]
          exact congrArg _ (funext fun i ↦ congrArg v (Fin.ext (by
            simpa [Equiv.permCongr_apply] using
              congrArg (fun j : Fin (2 * n + 2) ↦ (τ j).val) (Fin.ext (by simp)))))
        · exact congrArg _ (funext fun j ↦ congrArg v (Fin.ext (by
            simp [Equiv.permCongr_apply])))
      rw [hLHS_eq, hRHS_eq', h1]
    rw [hassoc]
    -- Show `∀ μ₁ μ₂ : Ω^{2n}(ℂ^{n+1}), restForm μ₁ = restForm μ₂ → μ₁ ∧ ω_last = μ₂ ∧ ω_last`!
    have hwedge_last_eq : ∀ μ₁ μ₂ : (Fin (n + 1) → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ,
        restForm n (2 * n) μ₁ = restForm n (2 * n) μ₂ →
        altDomCast (by omega : 2 * n + 2 = 2 * (n + 1)) (altWedge μ₁ (lastKahlerTwoForm n)) =
        altDomCast (by omega : 2 * n + 2 = 2 * (n + 1)) (altWedge μ₂ (lastKahlerTwoForm n)) := by
      intro μ₁ μ₂ hrest
      apply topAlt_ext_stdRealBasis
      have hswap : ∀ μ : (Fin (n + 1) → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ,
          altDomCast (by omega : 2 * n + 2 = 2 * (n + 1)) (altWedge μ (lastKahlerTwoForm n))
            (stdRealBasis (n + 1)) = restForm n (2 * n) μ (stdRealBasis n) := by
        intro μ
        have hc := altWedge_comm μ (lastKahlerTwoForm n)
        have hev : Even (2 * n * 2) := ⟨2 * n, by ring⟩
        rw [hev.neg_one_pow, one_smul] at hc
        have hsw : altDomCast (by omega : 2 * n + 2 = 2 * (n + 1))
            (altWedge μ (lastKahlerTwoForm n)) =
          altDomCast (by omega : 2 + 2 * n = 2 * (n + 1))
            (altWedge (lastKahlerTwoForm n) μ) := by rw [← hc]; ext v; rfl
        rw [hsw, lastKahlerTwoForm, altWedge_two_oneForms_left]
        change altDomCast (by omega : 1 + (2 * n + 1) = (2 * n + 1) + 1)
            (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
              (altDomCast (by omega : 1 + 2 * n = 2 * n + 1)
                (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) μ)))
            (stdRealBasis (n + 1)) = restForm n (2 * n) μ (stdRealBasis n)
        rw [altWedge_one_left]
        rw [Finset.sum_eq_single ⟨2 * n, by omega⟩]
        · rw [realCoordOneForm_stdRealBasis]
          simp only [↓reduceIte, mul_one, altWedge_one_left]
          have hev2n : (-1 : ℂ) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
          rw [hev2n, one_mul]
          let rem0 := (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))).removeNth (stdRealBasis (n + 1))
          rw [Finset.sum_eq_single (⟨2 * n, by omega⟩ : Fin (2 * n + 1))]
          · have hrem0_val : rem0 ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ =
                stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩ := by
              dsimp [rem0, Fin.removeNth, Fin.succAbove]
              simp
            change ((-1 : ℂ) ^ (2 * n)) *
                realCoordOneForm ⟨2 * n + 1, by omega⟩ ![rem0 ⟨2 * n, Nat.lt_succ_self (2 * n)⟩] *
                μ ((⟨2 * n, by omega⟩ : Fin (2 * n + 1)).removeNth rem0) =
              restForm n (2 * n) μ (stdRealBasis n)
            rw [hrem0_val, realCoordOneForm_stdRealBasis]
            simp only [↓reduceIte, mul_one, hev2n, one_mul]
            have hrem1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)).removeNth rem0 =
                fun a : Fin (2 * n) ↦ inclInit n (stdRealBasis n a) := by
              funext a
              rw [inclInit_stdRealBasis]
              dsimp [rem0, Fin.removeNth, Fin.succAbove]
              have hlt1 : a.castSucc < (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) := by
                simp [Fin.lt_def, a.isLt]
              have hlt2 : a.castSucc.castSucc < (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) := by
                simp [Fin.lt_def, a.isLt]
              simp only [hlt1, hlt2, ↓reduceIte]
              exact congrArg (stdRealBasis (n + 1)) (Fin.ext rfl)
            rw [hrem1]; rfl
          · intro j _ hj
            have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠
                ((⟨2 * n, by omega⟩ : Fin (2 * (n + 1))).succAbove j) := by
              dsimp [Fin.succAbove]
              split_ifs with hlt
              · intro h
                have h1 : 2 * n + 1 = j.val := by
                  simpa [Fin.val_castSucc] using congrArg Fin.val h
                have h2 : j.val < 2 * n := Fin.lt_def.mp hlt
                omega
              · intro h; apply hj; apply Fin.ext
                have h1 : 2 * n + 1 = j.val + 1 := by
                  simpa [Fin.val_succ] using congrArg Fin.val h
                dsimp; omega
            change ((-1 : ℂ) ^ j.val) *
                realCoordOneForm ⟨2 * n + 1, by omega⟩
                  ![stdRealBasis (n + 1) ((⟨2 * n, by omega⟩ : Fin (2 * (n + 1))).succAbove j)] *
                _ = 0
            rw [realCoordOneForm_stdRealBasis, ite_eq_right (fun h ↦ (hne h).elim)]; simp
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · intro i _ hi
          rw [realCoordOneForm_stdRealBasis, ite_eq_right (fun h ↦ (hi h.symm).elim)]; simp
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hswap μ₁, hswap μ₂, hrest]
    apply hwedge_last_eq
    have hrest_cast : ∀ {a b : ℕ} (hab : a = b) (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
        restForm n b (altDomCast hab μ) = altDomCast hab (restForm n a μ) := by
      rintro a _ rfl μ; ext v; rfl
    have hrest_wedge : ∀ {p q : ℕ} (α : (Fin (n + 1) → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
        (β : (Fin (n + 1) → ℂ) [⋀^Fin q]→L[ℝ] ℂ),
        restForm n (p + q) (altWedge α β) = altWedge (restForm n p α) (restForm n q β) :=
      fun α β ↦ altWedge_compContinuousLinearMap α β (inclInit n)
    rw [hrest_cast, hrest_cast, hrest_wedge, hrest_wedge, restForm_liftForm]
  -- Conclude `X = Y` from `∀ ξ, ξ ∧ X = ξ ∧ Y` by plugging `ξ = ⋆(conj (X - Y))`!
  let δ := X - Y
  have hδ0 : altInner (stdKahlerAltForm (n + 1)) (2 * (n + 1) - d) δ (conjAltForm δ) = 0 := by
    let ξ := altDomCast (by omega : 2 * (n + 1) - (2 * (n + 1) - d) = d)
      (altHodgeStar (Nat.sub_le (2 * (n + 1)) d) (stdKahlerAltForm (n + 1)) (conjAltForm δ))
    have hξ_wedge : altDomCast (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1))
        (altWedge ξ δ) = 0 := by
      dsimp only [δ]
      rw [altWedge_sub_right, map_sub, hwedge_all ξ, sub_self]
    have hstar_ξ : altHodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) ξ =
        ((-1 : ℂ) ^ (2 * (n + 1) - d)) • conjAltForm δ := by
      have hcast_star : ∀ {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hab : a = b)
          (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
          altHodgeStar hb (stdKahlerAltForm (n + 1)) (altDomCast hab μ) =
            altDomCast (by omega : 2 * (n + 1) - a = 2 * (n + 1) - b)
              (altHodgeStar ha (stdKahlerAltForm (n + 1)) μ) := by
        rintro a _ ha hb rfl μ; ext v; rfl
      rw [hcast_star (by omega) (by omega) (by omega : 2 * (n + 1) - (2 * (n + 1) - d) = d)]
      exact altHodgeStar_hodgeStar (Nat.sub_le (2 * (n + 1)) d) (stdKahlerAltForm (n + 1))
        (hstd_real _) (hstd_J _) (hstd_pos _) (conjAltForm δ)
    -- Commute `ξ ∧ δ = (-1)^{d*(2n+2-d)} δ ∧ ξ`, and `δ ∧ ⋆(conj δ) = ⟨δ, conj δ⟩ vol`!
    have hcomm := altWedge_comm δ ξ
    have hcomm2 : altDomCast (by omega : (2 * (n + 1) - d) + d = 2 * (n + 1))
        (altWedge δ ξ) = 0 := by
      have h1 : altDomCast (by omega : (2 * (n + 1) - d) + d = 2 * (n + 1))
          (altWedge δ ξ) =
          ((-1 : ℂ) ^ (d * (2 * (n + 1) - d))) •
            altDomCast (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1)) (altWedge ξ δ) := by
        have h2 := altWedge_comm ξ δ
        have h3 := congrArg (altDomCast (by omega : d + (2 * (n + 1) - d) = 2 * (n + 1))) h2
        rw [altDomCast_smul_complex] at h3
        convert h3 using 1; ext v; rfl
      rw [h1, hξ_wedge, smul_zero]
    -- Wait: `ξ = ⋆(conj δ)` (up to `altDomCast`), so `δ ∧ ξ = ⟨δ, conj δ⟩ • vol`!
    have hvol := altWedge_hodgeStar (Nat.sub_le (2 * (n + 1)) d) (stdKahlerAltForm (n + 1))
      (hstd_real _) (hstd_J _) (hstd_pos _) δ (conjAltForm δ)
    have hvol_eq : altDomCast (by omega : (2 * (n + 1) - d) + d = 2 * (n + 1)) (altWedge δ ξ) =
        altInner (stdKahlerAltForm (n + 1)) (2 * (n + 1) - d) δ (conjAltForm δ) •
          volForm (stdKahlerAltForm (n + 1)) := by
      rw [← hvol]
      ext v
      simp only [altDomCast_apply]
      have hden : (((2 * (n + 1) - d).factorial * d.factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hden
      have hfac : (((2 * (n + 1) - d).factorial * (2 * (n + 1) - (2 * (n + 1) - d)).factorial :
          ℕ) : ℂ) = (((2 * (n + 1) - d).factorial * d.factorial : ℕ) : ℂ) := by
        have : 2 * (n + 1) - (2 * (n + 1) - d) = d := by omega
        rw [this]
      rw [altWedge_eq_perm_sum, ← hfac, altWedge_eq_perm_sum]
      refine Fintype.sum_equiv (Equiv.permCongr
          (finCongr (by omega : (2 * (n + 1) - d) + d =
            (2 * (n + 1) - d) + (2 * (n + 1) - (2 * (n + 1) - d))))) _ _ fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]; congr 1
    rw [hcomm2] at hvol_eq
    have hev := congrArg (fun f : (Fin (n + 1) → ℂ) [⋀^Fin (2 * (n + 1))]→L[ℝ] ℂ ↦
        f (stdRealBasis (n + 1))) hvol_eq
    simpa [volForm_stdKahler_basis] using hev.symm
  by_contra hne
  have hδne : δ ≠ 0 := sub_ne_zero.mpr hne
  have hgt := (altInner_self_nonneg_and_pos (stdKahlerAltForm (n + 1))
    (hstd_real _) (hstd_J _) (hstd_pos _) δ).2.2 hδne
  rw [hδ0, Complex.zero_re] at hgt
  exact lt_irrefl 0 hgt

/-- **3-Line Hodge-Star Formula on `θ_last0 ∧ liftForm η`**:
`⋆_{n+1}(dx_n ∧ liftForm η) = (-1)^d • (dy_n ∧ liftForm(⋆_n η))`! -/
private lemma altHodgeStar_stdKahler_last0_wedge_liftForm {n d : ℕ} (hd : d ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altHodgeStar (by omega : d + 1 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n d η))) =
      ((-1 : ℂ) ^ d) •
        altDomCast (by omega : 1 + (2 * n - d) = 2 * (n + 1) - (d + 1))
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
            (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) := by
  have hstd_real : ∀ u v, (stdKahlerAltForm (n + 1) ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm (n + 1) ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm (n + 1) ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ (u : Fin (n + 1) → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm (n + 1) ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin (n + 1), u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  let γ := altHodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) (liftForm n d η)
  have hcd := altContractDual_eq_hodgeStar (k := 2 * n - d + 1)
    (by omega : (2 * n - d + 1) + 1 ≤ 2 * (n + 1))
    (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
    (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ)
  have hdual : altContractDual (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
      (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) =
      altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
        (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) := by
    rw [altContractDual_apply, Finset.sum_eq_single ⟨2 * n, by omega⟩]
    · rw [realCoordOneForm_stdRealBasis]; simp
    · intro b _ hb
      rw [realCoordOneForm_stdRealBasis, ite_eq_right (fun h ↦ (hb h.symm).elim), zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hdual] at hcd
  -- Compute LHS of `hcd` using `altHodgeStar_stdKahler_liftForm`:
  have hLHS_cd : altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
      (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) =
      altDomCast (by omega : 1 + (2 * n - d) = 2 * n - d + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
          (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) := by
    have hγ : altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ =
        altDomCast (by omega : 1 + (2 * n - d + 1) = (2 * n - d + 1) + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
            (altDomCast (by omega : 1 + (2 * n - d) = 2 * n - d + 1)
              (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
                (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))))) := by
      dsimp only [γ]
      rw [altHodgeStar_stdKahler_liftForm hd η, lastKahlerTwoForm]
      have ha := altWedge_two_oneForms_left
        (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
        (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
        (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
      have h1 := congrArg (altDomCast (by omega : (2 * n - d) + 2 = (2 * n - d + 1) + 1)) ha
      convert h1 using 1 <;> (ext v; rfl)
    rw [hγ, altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hzero_gen : ∀ (m : ℕ) (μ : (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
        altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
          (altDomCast (by omega : 1 + m = m + 1)
            (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
              (liftForm n m μ))) = 0 := by
      intro m μ
      cases m with
      | zero =>
        rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]; simp [hne]
      | succ m' =>
        rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
          altContract_last0_liftForm]; simp [hne]
    rw [hzero_gen (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η),
      altWedge_zero_right_form, map_zero, sub_zero]; simp
  -- Compute RHS of `hcd` using `⋆² = (-1)^d`:
  have hstar_γ : altHodgeStar (by omega : (2 * n - d + 1) + 1 ≤ 2 * (n + 1))
      (stdKahlerAltForm (n + 1))
      (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) =
      ((-1 : ℂ) ^ d) • altDomCast (by omega : d = 2 * (n + 1) - ((2 * n - d + 1) + 1))
        (liftForm n d η) := by
    have hinv := altHodgeStar_hodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
      hstd_real hstd_J hstd_pos (liftForm n d η)
    have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hab : a = b)
        (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
        altHodgeStar hb (stdKahlerAltForm (n + 1)) (altDomCast hab μ) =
          altDomCast (by omega : 2 * (n + 1) - a = 2 * (n + 1) - b)
            (altHodgeStar ha (stdKahlerAltForm (n + 1)) μ) := by
      rintro a _ ha hb rfl μ; ext v; rfl
    rw [hcast_s (by omega) (by omega) (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1)]
    have h1 := congrArg (altDomCast (by omega : d = 2 * (n + 1) - ((2 * n - d + 1) + 1))) hinv
    rw [altDomCast_smul_complex] at h1
    convert h1 using 1; ext v; rfl
  rw [hLHS_cd, hstar_γ, altWedge_smul_right, altDomCast_smul_complex, map_smul,
    altDomCast_smul_complex] at hcd
  -- Multiply both sides of `hcd` by `(-1)^d` and cast to `2 * (n + 1) - (d + 1)`:
  have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfin := congrArg (fun f ↦
      ((-1 : ℂ) ^ d) • altDomCast (by omega : 2 * n - d + 1 = 2 * (n + 1) - (d + 1)) f) hcd
  simp only [altDomCast_smul_complex, smul_smul, hsq, one_smul, altDomCast_comp_eq] at hfin
  have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hab : a = b)
      (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
      altHodgeStar hb (stdKahlerAltForm (n + 1)) (altDomCast hab μ) =
        altDomCast (by omega : 2 * (n + 1) - a = 2 * (n + 1) - b)
          (altHodgeStar ha (stdKahlerAltForm (n + 1)) μ) := by
    rintro a _ ha hb rfl μ; ext v; rfl
  have hinner_eq :
      altDomCast (by omega : 1 + (2 * (n + 1) - ((2 * n - d + 1) + 1)) =
          2 * (n + 1) - (2 * n - d + 1))
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
          (altDomCast (by omega : d = 2 * (n + 1) - ((2 * n - d + 1) + 1)) (liftForm n d η))) =
      altDomCast (by omega : d + 1 = 2 * (n + 1) - (2 * n - d + 1))
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n d η))) := by
    have haux : ∀ {m : ℕ} (hm : d = m) (μ : (Fin (n + 1) → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
        altDomCast (by omega : 1 + m = 2 * (n + 1) - (2 * n - d + 1))
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (altDomCast hm μ)) =
        altDomCast (by omega : d + 1 = 2 * (n + 1) - (2 * n - d + 1))
          (altDomCast (by omega : 1 + d = d + 1)
            (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) μ)) := by
      rintro _ rfl μ; ext v; rfl
    exact haux _ (liftForm n d η)
  rw [hinner_eq, hcast_s (by omega : d + 1 ≤ 2 * (n + 1)) (by omega)
    (by omega : d + 1 = 2 * (n + 1) - (2 * n - d + 1)), altDomCast_comp_eq, altDomCast_rfl] at hfin
  exact hfin.symm

/-- **3-Line Hodge-Star Formula on `θ_last1 ∧ liftForm η`**:
`⋆_{n+1}(dy_n ∧ liftForm η) = -((-1)^d) • (dx_n ∧ liftForm(⋆_n η))`! -/
private lemma altHodgeStar_stdKahler_last1_wedge_liftForm {n d : ℕ} (hd : d ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altHodgeStar (by omega : d + 1 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d η))) =
      (-((-1 : ℂ) ^ d)) •
        altDomCast (by omega : 1 + (2 * n - d) = 2 * (n + 1) - (d + 1))
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
            (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) := by
  have hstd_real : ∀ u v, (stdKahlerAltForm (n + 1) ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm (n + 1) ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm (n + 1) ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ (u : Fin (n + 1) → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm (n + 1) ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin (n + 1), u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  let γ := altHodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) (liftForm n d η)
  have hcd := altContractDual_eq_hodgeStar (k := 2 * n - d + 1)
    (by omega : (2 * n - d + 1) + 1 ≤ 2 * (n + 1))
    (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
    (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ)
  have hdual : altContractDual (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
      (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) =
      altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) := by
    rw [altContractDual_apply, Finset.sum_eq_single ⟨2 * n + 1, by omega⟩]
    · rw [realCoordOneForm_stdRealBasis]; simp
    · intro b _ hb
      rw [realCoordOneForm_stdRealBasis, ite_eq_right (fun h ↦ (hb h.symm).elim), zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hdual] at hcd
  have hLHS_cd : altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
      (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) =
      -(altDomCast (by omega : 1 + (2 * n - d) = 2 * n - d + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
          (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η)))) := by
    have hγ : altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ =
        altDomCast (by omega : 1 + (2 * n - d + 1) = (2 * n - d + 1) + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
            (altDomCast (by omega : 1 + (2 * n - d) = 2 * n - d + 1)
              (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
                (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))))) := by
      dsimp only [γ]
      rw [altHodgeStar_stdKahler_liftForm hd η, lastKahlerTwoForm]
      have ha := altWedge_two_oneForms_left
        (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
        (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
        (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
      have h1 := congrArg (altDomCast (by omega : (2 * n - d) + 2 = (2 * n - d + 1) + 1)) ha
      convert h1 using 1 <;> (ext v; rfl)
    rw [hγ, altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte, zero_smul, zero_sub]
    congr 2
    have hself_gen : ∀ (m : ℕ) (μ : (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
        altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
          (altDomCast (by omega : 1 + m = m + 1)
            (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n m μ))) =
          liftForm n m μ := by
      intro m μ
      cases m with
      | zero => rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]; simp
      | succ m' =>
        rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
          altContract_last1_liftForm]; simp
    rw [hself_gen (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η)]
  have hstar_γ : altHodgeStar (by omega : (2 * n - d + 1) + 1 ≤ 2 * (n + 1))
      (stdKahlerAltForm (n + 1))
      (altDomCast (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1) γ) =
      ((-1 : ℂ) ^ d) • altDomCast (by omega : d = 2 * (n + 1) - ((2 * n - d + 1) + 1))
        (liftForm n d η) := by
    have hinv := altHodgeStar_hodgeStar (by omega : d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
      hstd_real hstd_J hstd_pos (liftForm n d η)
    have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hab : a = b)
        (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
        altHodgeStar hb (stdKahlerAltForm (n + 1)) (altDomCast hab μ) =
          altDomCast (by omega : 2 * (n + 1) - a = 2 * (n + 1) - b)
            (altHodgeStar ha (stdKahlerAltForm (n + 1)) μ) := by
      rintro a _ ha hb rfl μ; ext v; rfl
    rw [hcast_s (by omega) (by omega) (by omega : 2 * (n + 1) - d = (2 * n - d + 1) + 1)]
    have h1 := congrArg (altDomCast (by omega : d = 2 * (n + 1) - ((2 * n - d + 1) + 1))) hinv
    rw [altDomCast_smul_complex] at h1
    convert h1 using 1; ext v; rfl
  rw [hLHS_cd, hstar_γ, altWedge_smul_right, altDomCast_smul_complex, map_smul,
    altDomCast_smul_complex] at hcd
  have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfin := congrArg (fun f ↦
      ((-1 : ℂ) ^ d) • altDomCast (by omega : 2 * n - d + 1 = 2 * (n + 1) - (d + 1)) f) hcd
  simp only [map_neg, smul_neg, altDomCast_smul_complex, smul_smul, hsq, one_smul,
    altDomCast_comp_eq, ← neg_smul] at hfin
  have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hab : a = b)
      (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
      altHodgeStar hb (stdKahlerAltForm (n + 1)) (altDomCast hab μ) =
        altDomCast (by omega : 2 * (n + 1) - a = 2 * (n + 1) - b)
          (altHodgeStar ha (stdKahlerAltForm (n + 1)) μ) := by
    rintro a _ ha hb rfl μ; ext v; rfl
  have hinner_eq :
      altDomCast (by omega : 1 + (2 * (n + 1) - ((2 * n - d + 1) + 1)) =
          2 * (n + 1) - (2 * n - d + 1))
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
          (altDomCast (by omega : d = 2 * (n + 1) - ((2 * n - d + 1) + 1)) (liftForm n d η))) =
      altDomCast (by omega : d + 1 = 2 * (n + 1) - (2 * n - d + 1))
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d η))) := by
    have haux : ∀ {m : ℕ} (hm : d = m) (μ : (Fin (n + 1) → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
        altDomCast (by omega : 1 + m = 2 * (n + 1) - (2 * n - d + 1))
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (altDomCast hm μ)) =
        altDomCast (by omega : d + 1 = 2 * (n + 1) - (2 * n - d + 1))
          (altDomCast (by omega : 1 + d = d + 1)
            (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) μ)) := by
      rintro _ rfl μ; ext v; rfl
    exact haux _ (liftForm n d η)
  rw [hinner_eq, hcast_s (by omega : d + 1 ≤ 2 * (n + 1)) (by omega)
    (by omega : d + 1 = 2 * (n + 1) - (2 * n - d + 1)), altDomCast_comp_eq, altDomCast_rfl] at hfin
  exact hfin.symm

/-- **Hodge Star on `dz_n ∧ liftForm η`**:
`⋆_{n+1}(dz_n ∧ liftForm η) = ((-1)^d * (-i)) • (dz_n ∧ liftForm(⋆_n η))`! -/
private lemma altHodgeStar_stdKahler_dzLast_wedge_liftForm {n d : ℕ} (hd : d ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altHodgeStar (by omega : d + 1 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      ((-1 : ℂ) ^ d * (-Complex.I)) •
        altDomCast (by omega : 1 + (2 * n - d) = 2 * (n + 1) - (d + 1))
          (altWedge (dzForm (n + 1) (Fin.last n))
            (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) := by
  have hdz : dzForm (n + 1) (Fin.last n) =
      realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩ +
      Complex.I • realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩ := by
    apply alt_ext_on_stdRealBasis
    intro I
    have hI : stdRealBasis (n + 1) ∘ I = ![stdRealBasis (n + 1) (I 0)] := by
      funext r; fin_cases r; rfl
    rw [hI, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis, dzForm_apply,
      Matrix.cons_val_zero]
    rw [stdRealBasis_eq_realCoordEquiv_single]
    dsimp [realCoordEquiv]
    by_cases h0 : I 0 = ⟨2 * n, by omega⟩
    · simp [h0]
    · by_cases h1 : I 0 = ⟨2 * n + 1, by omega⟩
      · simp [h1]
      · simp [Ne.symm h0, Ne.symm h1]
  rw [hdz, altWedge_add_left, altWedge_smul_left, map_add, altDomCast_smul_complex, map_add,
    map_smul, altHodgeStar_stdKahler_last0_wedge_liftForm hd η,
    altHodgeStar_stdKahler_last1_wedge_liftForm hd η,
    altWedge_add_left, altWedge_smul_left, map_add, altDomCast_smul_complex, smul_add,
    smul_smul, smul_smul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : Complex.I * -(-1 : ℂ) ^ d = (-1 : ℂ) ^ d * -Complex.I := by ring
  have h2 : (-1 : ℂ) ^ d * -Complex.I * Complex.I = (-1 : ℂ) ^ d := by
    calc
      (-1 : ℂ) ^ d * -Complex.I * Complex.I
        = -((-1 : ℂ) ^ d * (Complex.I * Complex.I)) := by ring
      _ = (-1 : ℂ) ^ d := by rw [hI2]; ring
  rw [h1, h2]; abel

/-- **Hodge Star on `dz̄_n ∧ liftForm η`**:
`⋆_{n+1}(dz̄_n ∧ liftForm η) = ((-1)^d * i) • (dz̄_n ∧ liftForm(⋆_n η))`! -/
private lemma altHodgeStar_stdKahler_dzBarLast_wedge_liftForm {n d : ℕ} (hd : d ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altHodgeStar (by omega : d + 1 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      ((-1 : ℂ) ^ d * Complex.I) •
        altDomCast (by omega : 1 + (2 * n - d) = 2 * (n + 1) - (d + 1))
          (altWedge (dzBarForm (n + 1) (Fin.last n))
            (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))) := by
  have hdzb : dzBarForm (n + 1) (Fin.last n) =
      realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩ -
      Complex.I • realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩ := by
    apply alt_ext_on_stdRealBasis
    intro I
    have hI : stdRealBasis (n + 1) ∘ I = ![stdRealBasis (n + 1) (I 0)] := by
      funext r; fin_cases r; rfl
    rw [hI, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis, dzBarForm_apply,
      Matrix.cons_val_zero]
    rw [stdRealBasis_eq_realCoordEquiv_single]
    dsimp [realCoordEquiv]
    by_cases h0 : I 0 = ⟨2 * n, by omega⟩
    · simp [h0]
    · by_cases h1 : I 0 = ⟨2 * n + 1, by omega⟩
      · simp [h1]
      · simp [Ne.symm h0, Ne.symm h1]
  have hsub_w : ∀ (a b : (Fin (n + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) {m : ℕ}
      (μ : (Fin (n + 1) → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
      altWedge (a - b) μ = altWedge a μ - altWedge b μ := fun a b _ μ ↦ by
    rw [sub_eq_add_neg, altWedge_add_left, ← neg_one_smul ℂ b, altWedge_smul_left, neg_one_smul,
      ← sub_eq_add_neg]
  rw [hdzb, hsub_w, altWedge_smul_left, map_sub, altDomCast_smul_complex, map_sub, map_smul,
    altHodgeStar_stdKahler_last0_wedge_liftForm hd η,
    altHodgeStar_stdKahler_last1_wedge_liftForm hd η,
    hsub_w, altWedge_smul_left, map_sub, altDomCast_smul_complex, smul_sub,
    smul_smul, smul_smul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : Complex.I * -(-1 : ℂ) ^ d = -((-1 : ℂ) ^ d * Complex.I) := by ring
  have h2 : (-1 : ℂ) ^ d * Complex.I * Complex.I = -(-1 : ℂ) ^ d := by
    calc
      (-1 : ℂ) ^ d * Complex.I * Complex.I
        = (-1 : ℂ) ^ d * (Complex.I * Complex.I) := by ring
      _ = -(-1 : ℂ) ^ d := by rw [hI2]; ring
  rw [h1, h2, neg_smul, sub_neg_eq_add, neg_smul, sub_neg_eq_add]; abel

/-- **3-Line Hodge-Star Formula on `ω_last ∧ liftForm η`**:
`⋆_{n+1}(ω_last ∧ liftForm η) = liftForm(⋆_n η)`! -/
private lemma altHodgeStar_stdKahler_lastKahler_wedge_liftForm {n d : ℕ} (hd : d ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
        (altDomCast (by omega : 2 + d = d + 2) (altWedge (lastKahlerTwoForm n) (liftForm n d η))) =
      altDomCast (by omega : 2 * n - d = 2 * (n + 1) - (d + 2))
        (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η)) := by
  have hstd_real : ∀ u v, (stdKahlerAltForm (n + 1) ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm (n + 1) ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm (n + 1) ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ (u : Fin (n + 1) → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm (n + 1) ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin (n + 1), u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  -- Apply `⋆_{n+1}` to `⋆_{n+1}(liftForm(⋆_n η)) = (-1)^d (ω_last ∧ liftForm η)`!
  have h1 := altHodgeStar_stdKahler_liftForm (Nat.sub_le (2 * n) d)
    (altHodgeStar hd (stdKahlerAltForm n) η)
  have hinv_n := altHodgeStar_hodgeStar hd (stdKahlerAltForm n)
    (fun u v ↦ by rw [stdKahlerAltForm_apply]; simp)
    (fun u v ↦ by
      rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
        stdHermitianInner_smul_right]; simp)
    (fun u hu ↦ by
      rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
      simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        zero_add, Complex.re_sum, Complex.ofReal_re]
      have hex : ∃ j : Fin n, u j ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
        (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))) η
  have hinv_n1 := altHodgeStar_hodgeStar (by omega : 2 * n - d ≤ 2 * (n + 1))
    (stdKahlerAltForm (n + 1)) hstd_real hstd_J hstd_pos
    (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η))
  -- Substitute `h1` into `hinv_n1`!
  have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hab : a = b)
      (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
      altHodgeStar hb (stdKahlerAltForm (n + 1)) (altDomCast hab μ) =
        altDomCast (by omega : 2 * (n + 1) - a = 2 * (n + 1) - b)
          (altHodgeStar ha (stdKahlerAltForm (n + 1)) μ) := by
    rintro a _ ha hb rfl μ; ext v; rfl
  have h1_simp : altHodgeStar (by omega : 2 * n - d ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
      (liftForm n (2 * n - d) (altHodgeStar hd (stdKahlerAltForm n) η)) =
      ((-1 : ℂ) ^ d) • altDomCast (by omega : d + 2 = 2 * (n + 1) - (2 * n - d))
        (altDomCast (by omega : 2 + d = d + 2)
          (altWedge (lastKahlerTwoForm n) (liftForm n d η))) := by
    rw [h1]
    have hl : liftForm n (2 * n - (2 * n - d))
        (altHodgeStar (Nat.sub_le (2 * n) d) (stdKahlerAltForm n)
          (altHodgeStar hd (stdKahlerAltForm n) η)) =
        altDomCast (by omega : d = 2 * n - (2 * n - d)) (((-1 : ℂ) ^ d) • liftForm n d η) := by
      have h2 := congrArg (liftForm n d) hinv_n
      rw [liftForm_altDomCast, map_smul] at h2
      have h3 := congrArg (altDomCast (by omega : d = 2 * n - (2 * n - d))) h2
      convert h3 using 1; ext v; rfl
    rw [hl, altDomCast_smul_complex, altWedge_smul_right, altDomCast_smul_complex]
    congr 1
    ext v
    simp only [altDomCast_apply]
    have hden : (((2 : ℕ).factorial * d.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 2) (Nat.factorial_ne_zero d)
    apply mul_left_cancel₀ hden
    have hfac : (((2 : ℕ).factorial * (2 * n - (2 * n - d)).factorial : ℕ) : ℂ) =
        (((2 : ℕ).factorial * d.factorial : ℕ) : ℂ) := by
      have : 2 * n - (2 * n - d) = d := by omega
      rw [this]
    rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
    refine Fintype.sum_equiv (Equiv.permCongr
        (finCongr (by omega : 2 + (2 * n - (2 * n - d)) = 2 + d))) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]; congr 1
  rw [h1_simp, map_smul, hcast_s (by omega : d + 2 ≤ 2 * (n + 1)) (by omega)
    (by omega : d + 2 = 2 * (n + 1) - (2 * n - d)), altDomCast_smul_complex] at hinv_n1
  have hpow_eq : (-1 : ℂ) ^ (2 * n - d) = (-1 : ℂ) ^ d := by
    have hev : Even (2 * n - d + d) := ⟨n, by omega⟩
    have h1' : (-1 : ℂ) ^ (2 * n - d) * (-1 : ℂ) ^ d = 1 := by
      rw [← pow_add]; exact hev.neg_one_pow
    have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℂ) ^ (2 * n - d) = (-1 : ℂ) ^ (2 * n - d) * ((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) := by
        rw [hsq, mul_one]
      _ = ((-1 : ℂ) ^ (2 * n - d) * (-1 : ℂ) ^ d) * (-1 : ℂ) ^ d := by ring
      _ = (-1 : ℂ) ^ d := by rw [h1', one_mul]
  rw [hpow_eq] at hinv_n1
  have hne_pow : (-1 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hcancel := smul_right_injective _ hne_pow hinv_n1
  have hfin := congrArg (altDomCast (by omega : 2 * n - d = 2 * (n + 1) - (d + 2))) hcancel
  convert hfin using 1; ext v; rfl

/-- **Exact 3-Line Identity `⋆(L γ) = Λ(⋆ γ)`** on `ℂ^n` for `k + 2 ≤ 2 * n`! -/
private lemma altHodgeStar_altLefschetz_eq_dualLefschetz_star {n k : ℕ} (hk : k + 2 ≤ 2 * n)
    (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altHodgeStar hk (stdKahlerAltForm n) (altLefschetz (stdKahlerAltForm n) k η) =
      altDualLefschetz (stdKahlerAltForm n) (2 * n - (k + 2))
        (altDomCast (by omega : 2 * n - k = (2 * n - (k + 2)) + 2)
          (altHodgeStar (by omega : k ≤ 2 * n) (stdKahlerAltForm n) η)) := by
  rw [altDualLefschetz_of_le (by omega : (2 * n - (k + 2)) + 2 ≤ 2 * n)]
  have hstd_real : ∀ u v, (stdKahlerAltForm n ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm n ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm n ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ (u : Fin n → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm n ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) (hab : a = b)
      (μ : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
      altHodgeStar hb (stdKahlerAltForm n) (altDomCast hab μ) =
        altDomCast (by omega : 2 * n - a = 2 * n - b)
          (altHodgeStar ha (stdKahlerAltForm n) μ) := by
    rintro a _ ha hb rfl μ; ext v; rfl
  have hinv := altHodgeStar_hodgeStar (by omega : k ≤ 2 * n) (stdKahlerAltForm n)
    hstd_real hstd_J hstd_pos η
  have hstar_inner :
      altHodgeStar (by omega : (2 * n - (k + 2)) + 2 ≤ 2 * n) (stdKahlerAltForm n)
        (altDomCast (by omega : 2 * n - k = (2 * n - (k + 2)) + 2)
          (altHodgeStar (by omega : k ≤ 2 * n) (stdKahlerAltForm n) η)) =
      ((-1 : ℂ) ^ k) • altDomCast (by omega : k = 2 * n - ((2 * n - (k + 2)) + 2)) η := by
    rw [hcast_s (by omega) (by omega) (by omega : 2 * n - k = (2 * n - (k + 2)) + 2)]
    have h1 := congrArg (altDomCast (by omega : k = 2 * n - ((2 * n - (k + 2)) + 2))) hinv
    rw [altDomCast_smul_complex] at h1
    convert h1 using 1; ext v; rfl
  rw [hstar_inner, altWedge_smul_right, altDomCast_smul_complex, map_smul,
    altDomCast_smul_complex, smul_smul, ← pow_add]
  have hev : Even (2 * n - (k + 2) + k) := ⟨n - 1, by omega⟩
  rw [hev.neg_one_pow, one_smul]
  have hinner_w :
      altDomCast (by omega : 2 + (2 * n - ((2 * n - (k + 2)) + 2)) = 2 * n - (2 * n - (k + 2)))
        (altWedge (stdKahlerAltForm n)
          (altDomCast (by omega : k = 2 * n - ((2 * n - (k + 2)) + 2)) η)) =
      altDomCast (by omega : k + 2 = 2 * n - (2 * n - (k + 2)))
        (altLefschetz (stdKahlerAltForm n) k η) := by
    ext v
    simp only [altDomCast_apply, altLefschetz_apply]
    have hden : (((2 : ℕ).factorial * k.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 2) (Nat.factorial_ne_zero k)
    apply mul_left_cancel₀ hden
    have hfac : (((2 : ℕ).factorial * (2 * n - ((2 * n - (k + 2)) + 2)).factorial : ℕ) : ℂ) =
        (((2 : ℕ).factorial * k.factorial : ℕ) : ℂ) := by
      have : 2 * n - ((2 * n - (k + 2)) + 2) = k := by omega
      rw [this]
    rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
    refine Fintype.sum_equiv (Equiv.permCongr
        (finCongr (by omega : 2 + (2 * n - ((2 * n - (k + 2)) + 2)) = 2 + k))) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]; congr 1
  rw [hinner_w, hcast_s hk (by omega) (by omega : k + 2 = 2 * n - (2 * n - (k + 2)))]
  ext v; rfl

/-- Helper: any `1`-form wedges with itself to `0`. -/
private lemma altWedge_self_oneForm {n : ℕ} (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    altWedge θ θ = 0 := by
  have hc := altWedge_comm θ θ
  simp only [mul_one, pow_one, neg_smul, one_smul, altDomCast_rfl] at hc
  have h2 : (2 : ℂ) • altWedge θ θ = 0 := by
    calc
      (2 : ℂ) • altWedge θ θ = altWedge θ θ + altWedge θ θ := two_smul ℂ _
      _ = altWedge θ θ + -altWedge θ θ := by conv_lhs => arg 2; rw [hc]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Helper: `dz_n = dx_n + i • dy_n` on `ℂ^{n + 1}`. -/
private lemma dzLast_eq (n : ℕ) :
    dzForm (n + 1) (Fin.last n) =
      realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩ +
      Complex.I • realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩ := by
  apply alt_ext_on_stdRealBasis; intro I
  have hI : stdRealBasis (n + 1) ∘ I = ![stdRealBasis (n + 1) (I 0)] := by
    funext r; fin_cases r; rfl
  rw [hI, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis, dzForm_apply,
    Matrix.cons_val_zero, stdRealBasis_eq_realCoordEquiv_single]
  dsimp [realCoordEquiv]
  by_cases h0 : I 0 = ⟨2 * n, by omega⟩
  · simp [h0]
  · by_cases h1 : I 0 = ⟨2 * n + 1, by omega⟩
    · simp [h1]
    · simp [Ne.symm h0, Ne.symm h1]

/-- Helper: `dz̄_n = dx_n - i • dy_n` on `ℂ^{n + 1}`. -/
private lemma dzBarLast_eq (n : ℕ) :
    dzBarForm (n + 1) (Fin.last n) =
      realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩ -
      Complex.I • realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩ := by
  apply alt_ext_on_stdRealBasis; intro I
  have hI : stdRealBasis (n + 1) ∘ I = ![stdRealBasis (n + 1) (I 0)] := by
    funext r; fin_cases r; rfl
  rw [hI, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis, dzBarForm_apply,
    Matrix.cons_val_zero, stdRealBasis_eq_realCoordEquiv_single]
  dsimp [realCoordEquiv]
  by_cases h0 : I 0 = ⟨2 * n, by omega⟩
  · simp [h0]
  · by_cases h1 : I 0 = ⟨2 * n + 1, by omega⟩
    · simp [h1]
    · simp [Ne.symm h0, Ne.symm h1]

/-- Helper: `dx_n ∧ ω_last = 0`. -/
private lemma altWedge_last0_lastKahler (n : ℕ) :
    altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (lastKahlerTwoForm n) = 0 := by
  rw [lastKahlerTwoForm, ← altWedge_assoc, altWedge_self_oneForm, altWedge_zero_left_form, map_zero]

/-- Helper: `dy_n ∧ ω_last = 0`. -/
private lemma altWedge_last1_lastKahler (n : ℕ) :
    altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (lastKahlerTwoForm n) = 0 := by
  have hc := altWedge_comm (lastKahlerTwoForm n)
    (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
  have hev : Even (2 * 1) := ⟨1, rfl⟩
  rw [hev.neg_one_pow, one_smul] at hc
  have h0 : altWedge (lastKahlerTwoForm n)
      (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) = 0 := by
    have ha := altWedge_assoc (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
      (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
      (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
    rw [altWedge_self_oneForm, altWedge_zero_right_form] at ha
    have h1 := congrArg (altDomCast (by omega : 1 + (1 + 1) = (1 + 1) + 1)) ha
    rw [map_zero, altDomCast_comp_eq, altDomCast_rfl] at h1
    exact h1
  rw [h0] at hc
  have h1 := congrArg (altDomCast (by omega : 2 + 1 = 1 + 2)) hc
  rw [map_zero, altDomCast_comp_eq, altDomCast_rfl] at h1
  exact h1

/-- Helper: `ω_last ∧ ω_last = 0`. -/
private lemma altWedge_lastKahler_self (n : ℕ) :
    altWedge (lastKahlerTwoForm n) (lastKahlerTwoForm n) = 0 := by
  have ha := altWedge_assoc (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
    (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (lastKahlerTwoForm n)
  rw [altWedge_last1_lastKahler, altWedge_zero_right_form] at ha
  have h1 := congrArg (altDomCast (by omega : 1 + (1 + 2) = (1 + 1) + 2)) ha
  rw [map_zero, altDomCast_comp_eq, altDomCast_rfl] at h1
  exact h1

/-- Helper: `dz_n ∧ ω_last = 0`. -/
private lemma altWedge_dzLast_lastKahler (n : ℕ) :
    altWedge (dzForm (n + 1) (Fin.last n)) (lastKahlerTwoForm n) = 0 := by
  rw [dzLast_eq, altWedge_add_left, altWedge_smul_left, altWedge_last0_lastKahler,
    altWedge_last1_lastKahler, smul_zero, add_zero]

/-- Helper: `dz̄_n ∧ ω_last = 0`. -/
private lemma altWedge_dzBarLast_lastKahler (n : ℕ) :
    altWedge (dzBarForm (n + 1) (Fin.last n)) (lastKahlerTwoForm n) = 0 := by
  rw [dzBarLast_eq, sub_eq_add_neg, altWedge_add_left, ← neg_one_smul ℂ _,
    altWedge_smul_left, altWedge_smul_left, altWedge_last0_lastKahler,
    altWedge_last1_lastKahler, smul_zero, smul_zero, add_zero]

/-- Helper: swapping a `2`-form `μ` past an `a`-form `α` inside `μ ∧ (α ∧ β) = α ∧ (μ ∧ β)`. -/
private lemma altWedge_two_swap {n a b : ℕ}
    (μ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ)
    (β : (Fin n → ℂ) [⋀^Fin b]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 + (a + b) = a + (b + 2)) (altWedge μ (altWedge α β)) =
      altWedge α (altDomCast (by omega : 2 + b = b + 2) (altWedge μ β)) := by
  have ha1 := altWedge_assoc μ α β
  have ha2 := altWedge_assoc α μ β
  have hc := altWedge_comm α μ
  have hev : Even (a * 2) := ⟨a, by ring⟩
  rw [hev.neg_one_pow, one_smul] at hc
  have hcast_r : ∀ {c₁ c₂ : ℕ} (h : c₁ = c₂) (γ : (Fin n → ℂ) [⋀^Fin c₁]→L[ℝ] ℂ),
      altWedge α (altDomCast h γ) = altDomCast (by omega : a + c₁ = a + c₂) (altWedge α γ) := by
    rintro c₁ _ rfl γ; ext v; rfl
  have hcast_l : ∀ {c₁ c₂ : ℕ} (h : c₁ = c₂) (γ : (Fin n → ℂ) [⋀^Fin c₁]→L[ℝ] ℂ),
      altWedge (altDomCast h γ) β = altDomCast (by omega : c₁ + b = c₂ + b) (altWedge γ β) := by
    rintro c₁ _ rfl γ; ext v; rfl
  rw [hcast_r (by omega : 2 + b = b + 2), ← ha2]
  have h2 : altWedge (altWedge α μ) β =
      altDomCast (by omega : (2 + a) + b = (a + 2) + b) (altWedge (altWedge μ α) β) := by
    rw [← hc, hcast_l (Nat.add_comm 2 a)]
  rw [h2, ← ha1]
  ext v; rfl

/-- Helper: if `α ∧ μ = 0` for a `2`-form `μ`, then `μ ∧ (α ∧ β) = 0`! -/
private lemma altWedge_two_zero_of_wedge_zero {n a b : ℕ}
    (μ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ)
    (β : (Fin n → ℂ) [⋀^Fin b]→L[ℝ] ℂ)
    (h : altWedge α μ = 0) :
    altWedge μ (altWedge α β) = 0 := by
  have ha := altWedge_assoc μ α β
  have hc := altWedge_comm α μ
  have hev : Even (a * 2) := ⟨a, by ring⟩
  rw [hev.neg_one_pow, one_smul, h] at hc
  have hμa : altWedge μ α = 0 := by
    have h1 := congrArg (altDomCast (Nat.add_comm a 2)) hc
    rw [map_zero, altDomCast_comp_eq, altDomCast_rfl] at h1
    exact h1
  rw [hμa, altWedge_zero_left_form, map_zero] at ha
  exact ha.symm

/-- Helper: `altWedge` commutes with `altDomCast` in the right slot. -/
private lemma altWedge_altDomCast_right {n a b c : ℕ} (h : b = c)
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin b]→L[ℝ] ℂ) :
    altWedge α (altDomCast h β) = altDomCast (by omega : a + b = a + c) (altWedge α β) := by
  subst h; ext v; rfl

/-- Action of `L_{n+1}^r` on `ω_last ∧ liftForm η`:
`L_{n+1}^r(ω_last ∧ liftForm η) = ω_last ∧ liftForm(L_n^r η)`. -/
private lemma altLefschetzPow_succ_lastKahler {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    ∀ r : ℕ,
      altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) r
          (altDomCast (by omega : 2 + d = d + 2)
            (altWedge (lastKahlerTwoForm n) (liftForm n d η))) =
        altDomCast (by omega : 2 + (d + 2 * r) = (d + 2) + 2 * r)
          (altWedge (lastKahlerTwoForm n)
            (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))) := by
  intro r
  induction r with
  | zero => ext v; rfl
  | succ r ih =>
    rw [altLefschetzPow_succ, ih, altLefschetz_apply, stdKahlerAltForm_succ_eq,
      altWedge_add_left, map_add, altWedge_altDomCast_right, altWedge_altDomCast_right]
    have h0 := altWedge_two_zero_of_wedge_zero (lastKahlerTwoForm n) (lastKahlerTwoForm n)
      (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))
      (altWedge_lastKahler_self n)
    rw [h0, map_zero, map_zero, add_zero]
    have hsw := altWedge_two_swap (liftForm n 2 (stdKahlerAltForm n)) (lastKahlerTwoForm n)
      (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))
    have hstep := congrArg (altDomCast (by omega : 2 + ((d + 2 * r) + 2) = (d + 2) + 2 * (r + 1)))
      hsw
    rw [altDomCast_comp_eq] at hstep
    have hLHS :
        altDomCast (by omega : 2 + ((d + 2) + 2 * r) = (d + 2) + 2 * (r + 1))
          (altDomCast (by omega : 2 + (2 + (d + 2 * r)) = 2 + ((d + 2) + 2 * r))
            (altWedge (liftForm n 2 (stdKahlerAltForm n))
              (altWedge (lastKahlerTwoForm n)
                (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))))) =
        altDomCast (by omega : 2 + (2 + (d + 2 * r)) = (d + 2) + 2 * (r + 1))
          (altWedge (liftForm n 2 (stdKahlerAltForm n))
            (altWedge (lastKahlerTwoForm n)
              (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η)))) :=
      altDomCast_comp_eq _ _ _
    rw [hLHS, hstep, ← liftForm_altWedge, ← liftForm_altDomCast]
    rfl

/-- Action of `L_{n+1}^r` on `θ ∧ liftForm η` when `θ ∧ ω_last = 0` (`θ = dz_n` or `dz̄_n`):
`L_{n+1}^r(θ ∧ liftForm η) = θ ∧ liftForm(L_n^r η)`. -/
private lemma altLefschetzPow_succ_lastOneForm {n d : ℕ}
    (θ : (Fin (n + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (hθ : altWedge θ (lastKahlerTwoForm n) = 0)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    ∀ r : ℕ,
      altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 1) r
          (altDomCast (by omega : 1 + d = d + 1) (altWedge θ (liftForm n d η))) =
        altDomCast (by omega : 1 + (d + 2 * r) = (d + 1) + 2 * r)
          (altWedge θ (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))) := by
  intro r
  induction r with
  | zero => ext v; rfl
  | succ r ih =>
    rw [altLefschetzPow_succ, ih, altLefschetz_apply, stdKahlerAltForm_succ_eq,
      altWedge_add_left, map_add, altWedge_altDomCast_right, altWedge_altDomCast_right]
    have h0 := altWedge_two_zero_of_wedge_zero (lastKahlerTwoForm n) θ
      (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η)) hθ
    rw [h0, map_zero, map_zero, add_zero]
    have hsw := altWedge_two_swap (liftForm n 2 (stdKahlerAltForm n)) θ
      (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))
    have hstep := congrArg (altDomCast (by omega : 1 + ((d + 2 * r) + 2) = (d + 1) + 2 * (r + 1)))
      hsw
    rw [altDomCast_comp_eq] at hstep
    rw [altDomCast_comp_eq, hstep, ← liftForm_altWedge, ← liftForm_altDomCast]
    rfl

/-- Binomial expansion of `L_{n+1}^r` on `liftForm η`:
`L_{n+1}^r(liftForm η) = liftForm(L_n^r η) + r • (ω_last ∧ liftForm(L_n^{r-1} η))`! -/
private lemma altLefschetzPow_succ_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    ∀ r : ℕ,
      altLefschetzPow (stdKahlerAltForm (n + 1)) d r (liftForm n d η) =
        liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η) +
          match r with
          | 0 => 0
          | r' + 1 =>
            ((r' + 1 : ℕ) : ℂ) •
              altDomCast (by omega : 2 + (d + 2 * r') = d + 2 * (r' + 1))
                (altWedge (lastKahlerTwoForm n)
                  (liftForm n (d + 2 * r') (altLefschetzPow (stdKahlerAltForm n) d r' η))) := by
  intro r
  induction r with
  | zero => simp [altLefschetzPow]
  | succ r ih =>
    rw [altLefschetzPow_succ, ih, map_add]
    have hfirst :
        altLefschetz (stdKahlerAltForm (n + 1)) (d + 2 * r)
            (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η)) =
          liftForm n (d + 2 * (r + 1)) (altLefschetzPow (stdKahlerAltForm n) d (r + 1) η) +
          altDomCast (by omega : 2 + (d + 2 * r) = d + 2 * (r + 1))
            (altWedge (lastKahlerTwoForm n)
              (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r η))) := by
      rw [altLefschetz_apply, stdKahlerAltForm_succ_eq, altWedge_add_left, map_add,
        ← liftForm_altWedge, ← liftForm_altDomCast]
      rfl
    rw [hfirst]
    cases r with
    | zero => simp
    | succ r' =>
      dsimp only
      rw [map_smul]
      have hsecond :
          altLefschetz (stdKahlerAltForm (n + 1)) (d + 2 * (r' + 1))
              (altDomCast (by omega : 2 + (d + 2 * r') = d + 2 * (r' + 1))
                (altWedge (lastKahlerTwoForm n)
                  (liftForm n (d + 2 * r') (altLefschetzPow (stdKahlerAltForm n) d r' η)))) =
            altDomCast (by omega : 2 + (d + 2 * (r' + 1)) = d + 2 * (r' + 1 + 1))
              (altWedge (lastKahlerTwoForm n)
                (liftForm n (d + 2 * (r' + 1))
                  (altLefschetzPow (stdKahlerAltForm n) d (r' + 1) η))) := by
        rw [altLefschetz_apply, stdKahlerAltForm_succ_eq, altWedge_add_left, map_add,
          altWedge_altDomCast_right, altWedge_altDomCast_right]
        have h0 := altWedge_two_zero_of_wedge_zero (lastKahlerTwoForm n) (lastKahlerTwoForm n)
          (liftForm n (d + 2 * r') (altLefschetzPow (stdKahlerAltForm n) d r' η))
          (altWedge_lastKahler_self n)
        rw [h0, map_zero, map_zero, add_zero, altDomCast_comp_eq]
        have hsw := altWedge_two_swap (liftForm n 2 (stdKahlerAltForm n)) (lastKahlerTwoForm n)
          (liftForm n (d + 2 * r') (altLefschetzPow (stdKahlerAltForm n) d r' η))
        have hstep := congrArg
          (altDomCast (by omega : 2 + ((d + 2 * r') + 2) = d + 2 * (r' + 1 + 1))) hsw
        rw [altDomCast_comp_eq] at hstep
        rw [hstep, ← liftForm_altWedge, ← liftForm_altDomCast]
        rfl
      rw [hsecond]
      have hcoef : (1 : ℂ) + ((r' + 1 : ℕ) : ℂ) = ((r' + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
      set A := liftForm n (d + 2 * (r' + 1 + 1))
        (altLefschetzPow (stdKahlerAltForm n) d (r' + 1 + 1) η)
      set B := altDomCast (by omega : 2 + (d + 2 * (r' + 1)) = d + 2 * (r' + 1 + 1))
        (altWedge (lastKahlerTwoForm n)
          (liftForm n (d + 2 * (r' + 1)) (altLefschetzPow (stdKahlerAltForm n) d (r' + 1) η)))
      calc A + B + ((r' + 1 : ℕ) : ℂ) • B
          = A + ((1 : ℂ) • B + ((r' + 1 : ℕ) : ℂ) • B) := by rw [one_smul]; abel
        _ = A + ((r' + 1 + 1 : ℕ) : ℂ) • B := by rw [← add_smul, hcoef]

-- === Bidegree & 4-Way Decomposition Helpers on ℂ^{n + 1} ===

/-- Helper: `altWedge` preserves `ℂ^×`-weights! -/
private lemma altWedge_z_smul {n a b p₁ p₂ : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin b]→L[ℝ] ℂ)
    (hα : ∀ (z : ℂ) (v : Fin a → Fin n → ℂ),
      α (fun j ↦ z • v j) = z ^ p₁ * (star z) ^ (a - p₁) * α v)
    (hβ : ∀ (z : ℂ) (v : Fin b → Fin n → ℂ),
      β (fun j ↦ z • v j) = z ^ p₂ * (star z) ^ (b - p₂) * β v)
    (hp₁ : p₁ ≤ a) (hp₂ : p₂ ≤ b) (z : ℂ) (v : Fin (a + b) → Fin n → ℂ) :
    altWedge α β (fun j ↦ z • v j) =
      z ^ (p₁ + p₂) * (star z) ^ (a + b - (p₁ + p₂)) * altWedge α β v := by
  have hden : ((a.factorial * b.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)
  apply mul_left_cancel₀ hden
  rw [altWedge_eq_perm_sum, ← mul_assoc, mul_comm (((a.factorial * b.factorial : ℕ) : ℂ)),
    mul_assoc, altWedge_eq_perm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h1 : (fun j : Fin a ↦ (fun r ↦ z • v r) (σ (Fin.castAdd b j))) =
      fun j ↦ z • v (σ (Fin.castAdd b j)) := rfl
  have h2 : (fun j : Fin b ↦ (fun r ↦ z • v r) (σ (Fin.natAdd a j))) =
      fun j ↦ z • v (σ (Fin.natAdd a j)) := rfl
  rw [h1, h2, hα, hβ]
  have hsub : a + b - (p₁ + p₂) = (a - p₁) + (b - p₂) := by omega
  rw [hsub, pow_add, pow_add]
  ring

/-- Helper: `dz_n` has pure bidegree `(1, 0)`. -/
private lemma dzLast_z_smul (n : ℕ) (z : ℂ) (v : Fin 1 → Fin (n + 1) → ℂ) :
    dzForm (n + 1) (Fin.last n) (fun j ↦ z • v j) =
      z ^ 1 * (star z) ^ 0 * dzForm (n + 1) (Fin.last n) v := by
  have hv : (fun j : Fin 1 ↦ z • v j) = ![z • v 0] := by funext j; fin_cases j; rfl
  have hv0 : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv, dzForm_apply, hv0, dzForm_apply]; simp

/-- Helper: `dz̄_n` has pure bidegree `(0, 1)`. -/
private lemma dzBarLast_z_smul (n : ℕ) (z : ℂ) (v : Fin 1 → Fin (n + 1) → ℂ) :
    dzBarForm (n + 1) (Fin.last n) (fun j ↦ z • v j) =
      z ^ 0 * (star z) ^ 1 * dzBarForm (n + 1) (Fin.last n) v := by
  have hv : (fun j : Fin 1 ↦ z • v j) = ![z • v 0] := by funext j; fin_cases j; rfl
  have hv0 : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv, dzBarForm_apply, hv0, dzBarForm_apply]; simp

/-- Helper: `ω_last` has pure bidegree `(1, 1)`. -/
private lemma lastKahlerTwoForm_z_smul (n : ℕ) (z : ℂ) (v : Fin 2 → Fin (n + 1) → ℂ) :
    lastKahlerTwoForm n (fun j ↦ z • v j) =
      z ^ 1 * (star z) ^ 1 * lastKahlerTwoForm n v := by
  rw [lastKahlerTwoForm]
  have h1 : altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
      (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) =
      (Complex.I / 2) •
        altWedge (dzForm (n + 1) (Fin.last n)) (dzBarForm (n + 1) (Fin.last n)) := by
    rw [dzLast_eq, dzBarLast_eq, altWedge_add_left, altWedge_smul_left,
      sub_eq_add_neg, altWedge_add_right, altWedge_add_right,
      altWedge_self_oneForm, zero_add, ← neg_one_smul ℂ _,
      altWedge_smul_right, altWedge_smul_right, altWedge_smul_right, altWedge_smul_right,
      altWedge_self_oneForm, smul_zero, smul_zero, add_zero]
    have hcomm := altWedge_comm (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩)
      (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
    simp only [mul_one, pow_one, neg_smul, one_smul, altDomCast_rfl] at hcomm
    rw [hcomm, smul_neg, smul_add, smul_neg, smul_smul, smul_smul, smul_smul, ← sub_eq_add_neg,
      ← sub_smul]
    have hc : Complex.I / 2 * -1 * Complex.I - Complex.I / 2 * Complex.I = 1 := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -hI2
    rw [hc, one_smul]
  rw [h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smul_eq_mul, altWedge_z_smul _ _ (dzLast_z_smul n) (dzBarLast_z_smul n) le_rfl (by omega)]
  ring

/-- Helper: `pointwiseBidegreeProj` commutes with `liftForm`. -/
private lemma pointwiseBidegreeProj_liftForm {n k p : ℕ} (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    pointwiseBidegreeProj (n + 1) k p (liftForm n k η) =
      liftForm n k (pointwiseBidegreeProj n k p η) :=
  (pointwiseBidegreeProj_compCLM η (projInit n) (projInit_smul_complex n Complex.I)).symm

/-- Helper: `pointwiseBidegreeProj` of `dz_n ∧ liftForm η`. -/
private lemma pointwiseBidegreeProj_dzLast_wedge_liftForm {n d p : ℕ} (hp : p ≤ d + 1)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    pointwiseBidegreeProj (n + 1) (d + 1) p
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      if 0 < p then
        altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzForm (n + 1) (Fin.last n))
            (liftForm n d (pointwiseBidegreeProj n d (p - 1) η)))
      else 0 := by
  have hpure : ∀ r ≤ d,
      pointwiseBidegreeProj (n + 1) (d + 1) (r + 1)
          (altDomCast (by omega : 1 + d = d + 1)
            (altWedge (dzForm (n + 1) (Fin.last n))
              (liftForm n d (pointwiseBidegreeProj n d r η)))) =
        altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzForm (n + 1) (Fin.last n))
            (liftForm n d (pointwiseBidegreeProj n d r η))) := fun r hr ↦ by
    rw [pointwiseBidegreeProj_eq_self_iff (by omega : r + 1 ≤ d + 1)]
    intro z v
    simp only [altDomCast_apply]
    have hcomp : ((fun j ↦ z • v j) ∘ finCongr (by omega : 1 + d = d + 1)) =
        fun j ↦ z • (v ∘ finCongr (by omega : 1 + d = d + 1)) j := rfl
    rw [hcomp, altWedge_z_smul _ _ (dzLast_z_smul n)
      (fun z' w ↦ by
        change pointwiseBidegreeProj n d r η (fun j ↦ projInit n (z' • w j)) = _
        simp_rw [projInit_smul_complex]
        exact pointwiseBidegreeProj_z_smul η z' (projInit n ∘ w))
      le_rfl hr]
    have h1 : 1 + r = r + 1 := by omega
    have h2 : 1 + d - (r + 1) = d + 1 - (r + 1) := by omega
    rw [h1, h2]
  conv_lhs => rw [← sum_pointwiseBidegreeProj η]
  rw [map_sum, altWedge_sum_right, map_sum, map_sum]
  split_ifs with hp0
  · rw [Finset.sum_eq_single (p - 1)]
    · have hp1 : p - 1 + 1 = p := by omega
      have h1 := hpure (p - 1) (by omega)
      rwa [hp1] at h1
    · intro r hr hrne
      have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← hpure r hrle, pointwiseBidegreeProj_comp, ite_eq_right (by omega : p ≠ r + 1)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← hpure r hrle, pointwiseBidegreeProj_comp, ite_eq_right (by omega : p ≠ r + 1)]

/-- Helper: `pointwiseBidegreeProj` of `dz̄_n ∧ liftForm η`. -/
private lemma pointwiseBidegreeProj_dzBarLast_wedge_liftForm {n d p : ℕ} (hp : p ≤ d + 1)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    pointwiseBidegreeProj (n + 1) (d + 1) p
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      if p ≤ d then
        altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n))
            (liftForm n d (pointwiseBidegreeProj n d p η)))
      else 0 := by
  have hpure : ∀ r ≤ d,
      pointwiseBidegreeProj (n + 1) (d + 1) r
          (altDomCast (by omega : 1 + d = d + 1)
            (altWedge (dzBarForm (n + 1) (Fin.last n))
              (liftForm n d (pointwiseBidegreeProj n d r η)))) =
        altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n))
            (liftForm n d (pointwiseBidegreeProj n d r η))) := fun r hr ↦ by
    rw [pointwiseBidegreeProj_eq_self_iff (by omega : r ≤ d + 1)]
    intro z v
    simp only [altDomCast_apply]
    have hcomp : ((fun j ↦ z • v j) ∘ finCongr (by omega : 1 + d = d + 1)) =
        fun j ↦ z • (v ∘ finCongr (by omega : 1 + d = d + 1)) j := rfl
    rw [hcomp, altWedge_z_smul _ _ (dzBarLast_z_smul n)
      (fun z' w ↦ by
        change pointwiseBidegreeProj n d r η (fun j ↦ projInit n (z' • w j)) = _
        simp_rw [projInit_smul_complex]
        exact pointwiseBidegreeProj_z_smul η z' (projInit n ∘ w))
      (by omega) hr]
    have h1 : 0 + r = r := zero_add r
    have h2 : 1 + d - r = d + 1 - r := by omega
    rw [h1, h2]
  conv_lhs => rw [← sum_pointwiseBidegreeProj η]
  rw [map_sum, altWedge_sum_right, map_sum, map_sum]
  split_ifs with hpd
  · rw [Finset.sum_eq_single p]
    · exact hpure p hpd
    · intro r hr hrne
      have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← hpure r hrle, pointwiseBidegreeProj_comp, ite_eq_right (Ne.symm hrne)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← hpure r hrle, pointwiseBidegreeProj_comp, ite_eq_right (by omega : p ≠ r)]

/-- Helper: `pointwiseBidegreeProj` of `ω_last ∧ liftForm η`. -/
private lemma pointwiseBidegreeProj_lastKahler_wedge_liftForm {n d p : ℕ} (_hp : p ≤ d + 2)
    (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    pointwiseBidegreeProj (n + 1) (d + 2) p
        (altDomCast (by omega : 2 + d = d + 2)
          (altWedge (lastKahlerTwoForm n) (liftForm n d η))) =
      if 0 < p ∧ p ≤ d + 1 then
        altDomCast (by omega : 2 + d = d + 2)
          (altWedge (lastKahlerTwoForm n)
            (liftForm n d (pointwiseBidegreeProj n d (p - 1) η)))
      else 0 := by
  have hpure : ∀ r ≤ d,
      pointwiseBidegreeProj (n + 1) (d + 2) (r + 1)
          (altDomCast (by omega : 2 + d = d + 2)
            (altWedge (lastKahlerTwoForm n)
              (liftForm n d (pointwiseBidegreeProj n d r η)))) =
        altDomCast (by omega : 2 + d = d + 2)
          (altWedge (lastKahlerTwoForm n)
            (liftForm n d (pointwiseBidegreeProj n d r η))) := fun r hr ↦ by
    rw [pointwiseBidegreeProj_eq_self_iff (by omega : r + 1 ≤ d + 2)]
    intro z v
    simp only [altDomCast_apply]
    have hcomp : ((fun j ↦ z • v j) ∘ finCongr (by omega : 2 + d = d + 2)) =
        fun j ↦ z • (v ∘ finCongr (by omega : 2 + d = d + 2)) j := rfl
    rw [hcomp, altWedge_z_smul _ _ (lastKahlerTwoForm_z_smul n)
      (fun z' w ↦ by
        change pointwiseBidegreeProj n d r η (fun j ↦ projInit n (z' • w j)) = _
        simp_rw [projInit_smul_complex]
        exact pointwiseBidegreeProj_z_smul η z' (projInit n ∘ w))
      (by omega) hr]
    have h1 : 1 + r = r + 1 := by omega
    have h2 : 2 + d - (r + 1) = d + 2 - (r + 1) := by omega
    rw [h1, h2]
  conv_lhs => rw [← sum_pointwiseBidegreeProj η]
  rw [map_sum, altWedge_sum_right, map_sum, map_sum]
  split_ifs with hpr
  · rw [Finset.sum_eq_single (p - 1)]
    · have hp1 : p - 1 + 1 = p := by omega
      have h1 := hpure (p - 1) (by omega)
      rwa [hp1] at h1
    · intro r hr hrne
      have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← hpure r hrle, pointwiseBidegreeProj_comp, ite_eq_right (by omega : p ≠ r + 1)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← hpure r hrle, pointwiseBidegreeProj_comp, ite_eq_right (by omega : p ≠ r + 1)]

/-- Helper: `restForm` kills `θ ∧ liftForm η` whenever `restForm θ = 0`. -/
private lemma restForm_altWedge_zero_left {n a b : ℕ}
    (θ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ)
    (hθ : restForm n a θ = 0)
    (β : (Fin (n + 1) → ℂ) [⋀^Fin b]→L[ℝ] ℂ) :
    restForm n (a + b) (altWedge θ β) = 0 := by
  change (altWedge θ β).compContinuousLinearMap (inclInit n) = 0
  rw [altWedge_compContinuousLinearMap]
  change altWedge (restForm n a θ) _ = 0
  rw [hθ, altWedge_zero_left_form]

private lemma restForm_last0 (n : ℕ) :
    restForm n 1 (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) = 0 := by
  apply alt_ext_on_stdRealBasis; intro I
  change realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩ (inclInit n ∘ (stdRealBasis n ∘ I)) = 0
  have hcomp : inclInit n ∘ (stdRealBasis n ∘ I) =
      ![stdRealBasis (n + 1) ⟨(I 0).val, by omega⟩] := by
    funext r; fin_cases r; exact inclInit_stdRealBasis n (I 0)
  rw [hcomp, realCoordOneForm_stdRealBasis]
  have hne : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨(I 0).val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

private lemma restForm_last1 (n : ℕ) :
    restForm n 1 (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) = 0 := by
  apply alt_ext_on_stdRealBasis; intro I
  change realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩ (inclInit n ∘ (stdRealBasis n ∘ I)) = 0
  have hcomp : inclInit n ∘ (stdRealBasis n ∘ I) =
      ![stdRealBasis (n + 1) ⟨(I 0).val, by omega⟩] := by
    funext r; fin_cases r; exact inclInit_stdRealBasis n (I 0)
  rw [hcomp, realCoordOneForm_stdRealBasis]
  have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨(I 0).val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

private lemma restForm_dzLast (n : ℕ) : restForm n 1 (dzForm (n + 1) (Fin.last n)) = 0 := by
  rw [dzLast_eq, map_add, map_smul, restForm_last0, restForm_last1, smul_zero, add_zero]

private lemma restForm_dzBarLast (n : ℕ) : restForm n 1 (dzBarForm (n + 1) (Fin.last n)) = 0 := by
  rw [dzBarLast_eq, map_sub, map_smul, restForm_last0, restForm_last1, smul_zero, sub_zero]

private lemma restForm_lastKahler (n : ℕ) : restForm n 2 (lastKahlerTwoForm n) = 0 :=
  restForm_altWedge_zero_left _ (restForm_last0 n) _

/-- Helper: `ι_{e_{2n}}(dz_n ∧ liftForm η) = liftForm η`,
`ι_{e_{2n+1}}(dz_n ∧ liftForm η) = i • liftForm η`, and analogously for `dz̄_n`. -/
private lemma altContract_last0_dzLast_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      liftForm n d η := by
  have heval : dzForm (n + 1) (Fin.last n) ![stdRealBasis (n + 1) ⟨2 * n, by omega⟩] = 1 := by
    rw [dzLast_eq, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  cases d with
  | zero => rw [altContract_altWedge_one_left_zero, heval, one_smul]
  | succ m =>
    rw [altContract_altWedge_one_left_succ, heval, one_smul, altContract_last0_liftForm,
      altWedge_zero_right_form, map_zero, sub_zero]

private lemma altContract_last1_dzLast_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      Complex.I • liftForm n d η := by
  have heval : dzForm (n + 1) (Fin.last n) ![stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩] =
      Complex.I := by
    rw [dzLast_eq, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  cases d with
  | zero => rw [altContract_altWedge_one_left_zero, heval]
  | succ m =>
    rw [altContract_altWedge_one_left_succ, heval, altContract_last1_liftForm,
      altWedge_zero_right_form, map_zero, sub_zero]

private lemma altContract_last0_dzBarLast_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      liftForm n d η := by
  have heval : dzBarForm (n + 1) (Fin.last n) ![stdRealBasis (n + 1) ⟨2 * n, by omega⟩] = 1 := by
    rw [dzBarLast_eq, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  cases d with
  | zero => rw [altContract_altWedge_one_left_zero, heval, one_smul]
  | succ m =>
    rw [altContract_altWedge_one_left_succ, heval, one_smul, altContract_last0_liftForm,
      altWedge_zero_right_form, map_zero, sub_zero]

private lemma altContract_last1_dzBarLast_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n d η))) =
      (-Complex.I) • liftForm n d η := by
  have heval : dzBarForm (n + 1) (Fin.last n) ![stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩] =
      -Complex.I := by
    rw [dzBarLast_eq, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  cases d with
  | zero => rw [altContract_altWedge_one_left_zero, heval]
  | succ m =>
    rw [altContract_altWedge_one_left_succ, heval, altContract_last1_liftForm,
      altWedge_zero_right_form, map_zero, sub_zero]

private lemma altContract_last0_lastKahler_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩)
        (altDomCast (by omega : 2 + d = (d + 1) + 1)
          (altWedge (lastKahlerTwoForm n) (liftForm n d η))) =
      altDomCast (by omega : 1 + d = d + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d η)) := by
  rw [lastKahlerTwoForm, altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
    realCoordOneForm_stdRealBasis]
  have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  cases d with
  | zero =>
    rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]; simp [hne]
  | succ m =>
    rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
      altContract_last0_liftForm]; simp [hne]

private lemma altContract_last1_lastKahler_liftForm {n d : ℕ} (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altDomCast (by omega : 2 + d = (d + 1) + 1)
          (altWedge (lastKahlerTwoForm n) (liftForm n d η))) =
      -(altDomCast (by omega : 1 + d = d + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n d η))) := by
  rw [lastKahlerTwoForm, altWedge_two_oneForms_left, altContract_altWedge_one_left_succ,
    realCoordOneForm_stdRealBasis]
  have hne : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  cases d with
  | zero =>
    rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]; simp [hne]
  | succ m =>
    rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
      altContract_last1_liftForm]; simp [hne]

/-- Helper: `ι_v (ι_v α) = 0` and `ι_u (ι_v α) = -ι_v (ι_u α)`. -/
private lemma altContract_self_zero {n k : ℕ} (v : Fin n → ℂ)
    (α : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altContract v (altContract v α) = 0 := by
  ext w
  rw [altContract_apply, altContract_apply]
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
  exact α.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl h01

private lemma altContract_anticomm {n k : ℕ} (u v : Fin n → ℂ)
    (α : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altContract u (altContract v α) = -altContract v (altContract u α) := by
  ext w
  rw [ContinuousAlternatingMap.neg_apply, altContract_apply, altContract_apply,
    altContract_apply, altContract_apply]
  have hsw : Fin.cons v (Fin.cons u w) =
      (Fin.cons u (Fin.cons v w)) ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
    funext r
    refine Fin.cases ?_ (fun s ↦ ?_) r
    · simp [Equiv.swap_apply_left]
    · refine Fin.cases ?_ (fun t ↦ ?_) s
      · simp [Equiv.swap_apply_right]
      · have hne0 : t.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have hne1 : t.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro h
          have hv := congrArg Fin.val h
          have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
          rw [h1] at hv
          simp at hv
        simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  rw [hsw]
  change α.toAlternatingMap _ = _
  rw [α.toAlternatingMap.map_perm, Equiv.Perm.sign_swap (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1)]
  simp

/-- Helper: rewriting `θ₀ ∧ liftForm ax + θ₁ ∧ liftForm ay` in `(dz_n, dz̄_n)` basis. -/
private lemma realLast_wedge_eq_dzLast_wedge {n d : ℕ}
    (ax ay : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    altDomCast (by omega : 1 + d = d + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n d ax)) +
      altDomCast (by omega : 1 + d = d + 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d ay)) =
      altDomCast (by omega : 1 + d = d + 1)
        (altWedge (dzForm (n + 1) (Fin.last n))
          (liftForm n d (((2 : ℂ)⁻¹) • (ax - Complex.I • ay)))) +
      altDomCast (by omega : 1 + d = d + 1)
        (altWedge (dzBarForm (n + 1) (Fin.last n))
          (liftForm n d (((2 : ℂ)⁻¹) • (ax + Complex.I • ay)))) := by
  have hsub_l : ∀ (a b : (Fin (n + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
      (μ : (Fin (n + 1) → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
      altWedge (a - b) μ = altWedge a μ - altWedge b μ := fun a b μ ↦ by
    rw [sub_eq_add_neg, altWedge_add_left, ← neg_one_smul ℂ b, altWedge_smul_left, neg_one_smul,
      ← sub_eq_add_neg]
  rw [dzLast_eq, dzBarLast_eq]
  simp only [map_smul, map_sub, map_add, altWedge_add_left, altWedge_smul_left, hsub_l,
    altWedge_smul_right, altWedge_sub_right, altWedge_add_right, altDomCast_smul_complex,
    smul_add, smul_sub, smul_smul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  have h2 : (2 : ℂ)⁻¹ * Complex.I * Complex.I = -(2 : ℂ)⁻¹ := by
    rw [mul_assoc, hI2]; ring
  set A := altDomCast (by omega : 1 + d = d + 1)
    (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n d ax))
  set B := altDomCast (by omega : 1 + d = d + 1)
    (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n d ay))
  set C := altDomCast (by omega : 1 + d = d + 1)
    (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d ax))
  set D := altDomCast (by omega : 1 + d = d + 1)
    (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d ay))
  rw [h2, neg_smul]
  have hrearr :
      ((2 : ℂ)⁻¹ • A + ((2 : ℂ)⁻¹ * Complex.I) • C -
          (((2 : ℂ)⁻¹ * Complex.I) • B + -((2 : ℂ)⁻¹ • D))) +
        ((2 : ℂ)⁻¹ • A + ((2 : ℂ)⁻¹ * Complex.I) • B -
          (((2 : ℂ)⁻¹ * Complex.I) • C + -((2 : ℂ)⁻¹ • D))) =
      ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • A + ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • D := by
    rw [add_smul, add_smul]
    abel
  rw [hrearr, h1, one_smul, one_smul]

/-- **3-Way Decomposition of any `1`-form on `ℂ^{n + 1}`**. -/
private lemma alt_succ_decomp_one {n : ℕ} (α : (Fin (n + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    ∃ (α₀ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (α₁ α₂ : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
      α = liftForm n 1 α₀ +
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n 0 α₁)) +
        altDomCast (by omega : 1 + 0 = 1)
          (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n 0 α₂)) := by
  let ax := restForm n 0 (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) α)
  let ay := restForm n 0 (altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) α)
  let α₁ := ((2 : ℂ)⁻¹) • (ax - Complex.I • ay)
  let α₂ := ((2 : ℂ)⁻¹) • (ax + Complex.I • ay)
  let rem := α -
    (altDomCast (by omega : 1 + 0 = 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n 0 ax)) +
     altDomCast (by omega : 1 + 0 = 1)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n 0 ay)))
  have hlift0 : ∀ μ : (Fin (n + 1) → ℂ) [⋀^Fin 0]→L[ℝ] ℂ, liftForm n 0 (restForm n 0 μ) = μ := by
    intro μ; ext v; change μ (fun i : Fin 0 ↦ _) = μ v; congr 1; funext i; exact i.elim0
  have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hrem : rem = liftForm n 1 (restForm n 1 rem) := by
    apply eq_liftForm_restForm_of_contract_zero
    · intro k' heq
      have hk0 : k' = 0 := by omega
      subst hk0
      rw [altDomCast_rfl]; dsimp only [rem]
      rw [map_sub, map_add, altContract_altWedge_one_left_zero, altContract_altWedge_one_left_zero,
        realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis]
      simp [hne, ax, hlift0]
    · intro k' heq
      have hk0 : k' = 0 := by omega
      subst hk0
      rw [altDomCast_rfl]; dsimp only [rem]
      rw [map_sub, map_add, altContract_altWedge_one_left_zero, altContract_altWedge_one_left_zero,
        realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis]
      simp [hne.symm, ay, hlift0]
  refine ⟨restForm n 1 rem, α₁, α₂, ?_⟩
  have hα : α = rem +
      (altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n 0 ax)) +
       altDomCast (by omega : 1 + 0 = 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n 0 ay))) := by
    dsimp only [rem]; abel
  conv_lhs => rw [hα, hrem, realLast_wedge_eq_dzLast_wedge]
  rw [add_assoc]

/-- **4-Way Decomposition of any `(d + 2)`-form on `ℂ^{n + 1}`**. -/
private lemma alt_succ_decomp_add_two {n d : ℕ} (α : (Fin (n + 1) → ℂ) [⋀^Fin (d + 2)]→L[ℝ] ℂ) :
    ∃ (α₀ : (Fin n → ℂ) [⋀^Fin (d + 2)]→L[ℝ] ℂ)
      (α₁ α₂ : (Fin n → ℂ) [⋀^Fin (d + 1)]→L[ℝ] ℂ)
      (a₃ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
      α = liftForm n (d + 2) α₀ +
        altDomCast (by omega : 1 + (d + 1) = d + 2)
          (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₁)) +
        altDomCast (by omega : 1 + (d + 1) = d + 2)
          (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₂)) +
        altDomCast (by omega : 2 + d = d + 2)
          (altWedge (lastKahlerTwoForm n) (liftForm n d a₃)) := by
  let e0 := stdRealBasis (n + 1) ⟨2 * n, by omega⟩
  let e1 := stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩
  let a₃ := restForm n d (altContract e1 (altContract e0 α))
  have ha₃_eq : altContract e1 (altContract e0 α) = liftForm n d a₃ := by
    apply eq_liftForm_restForm_of_contract_zero
    · intro k' heq
      cases d with
      | zero => omega
      | succ m =>
        have hk : k' = m := by omega
        subst hk
        rw [altDomCast_rfl]
        change altContract e0 (altContract e1 (altContract e0 α)) = 0
        rw [altContract_anticomm e0 e1, altContract_self_zero, map_zero, neg_zero]
    · intro k' heq
      cases d with
      | zero => omega
      | succ m =>
        have hk : k' = m := by omega
        subst hk
        rw [altDomCast_rfl]
        exact altContract_self_zero e1 (altContract e0 α)
  let rem := α - altDomCast (by omega : 2 + d = d + 2)
    (altWedge (lastKahlerTwoForm n) (liftForm n d a₃))
  have hrem_e1e0 : altContract e1 (altContract e0 rem) = 0 := by
    dsimp only [rem]
    rw [map_sub, map_sub, altContract_last0_lastKahler_liftForm, ha₃_eq]
    cases d with
    | zero =>
      rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]; simp
    | succ m =>
      rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_last1_liftForm]; simp
  let ax := restForm n (d + 1) (altContract e0 rem)
  let ay := restForm n (d + 1) (altContract e1 rem)
  have hax_eq : altContract e0 rem = liftForm n (d + 1) ax := by
    apply eq_liftForm_restForm_of_contract_zero
    · intro k' heq; have hk : k' = d := by omega
      subst hk; rw [altDomCast_rfl]; exact altContract_self_zero e0 rem
    · intro k' heq; have hk : k' = d := by omega
      subst hk; rw [altDomCast_rfl]; exact hrem_e1e0
  have hay_eq : altContract e1 rem = liftForm n (d + 1) ay := by
    apply eq_liftForm_restForm_of_contract_zero
    · intro k' heq; have hk : k' = d := by omega
      subst hk; rw [altDomCast_rfl, altContract_anticomm e0 e1, hrem_e1e0, neg_zero]
    · intro k' heq; have hk : k' = d := by omega
      subst hk; rw [altDomCast_rfl]; exact altContract_self_zero e1 rem
  let rem₂ := rem -
    (altDomCast (by omega : 1 + (d + 1) = d + 2)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n (d + 1) ax)) +
     altDomCast (by omega : 1 + (d + 1) = d + 2)
        (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n (d + 1) ay)))
  have hne : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨2 * n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hrem₂ : rem₂ = liftForm n (d + 2) (restForm n (d + 2) rem₂) := by
    apply eq_liftForm_restForm_of_contract_zero
    · intro k' heq; have hk : k' = d + 1 := by omega
      subst hk; rw [altDomCast_rfl]; dsimp only [rem₂]
      rw [map_sub, map_add, altContract_altWedge_one_left_succ, altContract_altWedge_one_left_succ,
        realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis, altContract_last0_liftForm,
        altContract_last0_liftForm]
      simp only [↓reduceIte, hne, one_smul, zero_smul, altWedge_zero_right_form, map_zero,
        sub_zero, add_zero]
      change altContract e0 rem - liftForm n (d + 1) ax = 0
      rw [hax_eq, sub_self]
    · intro k' heq; have hk : k' = d + 1 := by omega
      subst hk; rw [altDomCast_rfl]; dsimp only [rem₂]
      rw [map_sub, map_add, altContract_altWedge_one_left_succ, altContract_altWedge_one_left_succ,
        realCoordOneForm_stdRealBasis, realCoordOneForm_stdRealBasis, altContract_last1_liftForm,
        altContract_last1_liftForm]
      simp only [↓reduceIte, hne.symm, one_smul, zero_smul, altWedge_zero_right_form, map_zero,
        sub_zero, zero_add]
      change altContract e1 rem - liftForm n (d + 1) ay = 0
      rw [hay_eq, sub_self]
  refine ⟨restForm n (d + 2) rem₂, ((2 : ℂ)⁻¹) • (ax - Complex.I • ay),
    ((2 : ℂ)⁻¹) • (ax + Complex.I • ay), a₃, ?_⟩
  have hα : α = rem₂ +
      (altDomCast (by omega : 1 + (d + 1) = d + 2)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n, by omega⟩) (liftForm n (d + 1) ax)) +
       altDomCast (by omega : 1 + (d + 1) = d + 2)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩)
            (liftForm n (d + 1) ay))) +
      altDomCast (by omega : 2 + d = d + 2)
        (altWedge (lastKahlerTwoForm n) (liftForm n d a₃)) := by
    dsimp only [rem₂, rem]; abel
  conv_lhs => rw [hα, hrem₂, realLast_wedge_eq_dzLast_wedge]
  abel

/-- Uniqueness of the 3-way decomposition in degree `1`. -/
private lemma alt_succ_decomp_one_eq_zero {n : ℕ}
    {α₀ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ} {α₁ α₂ : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ}
    (h : liftForm n 1 α₀ +
      altDomCast (by omega : 1 + 0 = 1)
        (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n 0 α₁)) +
      altDomCast (by omega : 1 + 0 = 1)
        (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n 0 α₂)) = 0) :
    α₀ = 0 ∧ α₁ = 0 ∧ α₂ = 0 := by
  have hrest := congrArg (restForm n 1) h
  have hr1 : restForm n 1 (altDomCast (by omega : 1 + 0 = 1)
      (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n 0 α₁))) = 0 := by
    have := restForm_altWedge_zero_left _ (restForm_dzLast n) (liftForm n 0 α₁)
    simpa [altDomCast_rfl] using this
  have hr2 : restForm n 1 (altDomCast (by omega : 1 + 0 = 1)
      (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n 0 α₂))) = 0 := by
    have := restForm_altWedge_zero_left _ (restForm_dzBarLast n) (liftForm n 0 α₂)
    simpa [altDomCast_rfl] using this
  rw [map_add, map_add, restForm_liftForm, hr1, hr2, add_zero, add_zero, map_zero] at hrest
  subst hrest
  rw [map_zero, zero_add] at h
  have hc0 := congrArg (fun f ↦ restForm n 0
      (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) f)) h
  have hc1 := congrArg (fun f ↦ restForm n 0
      (altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) f)) h
  rw [map_add, altContract_last0_dzLast_liftForm, altContract_last0_dzBarLast_liftForm,
    map_add, restForm_liftForm, restForm_liftForm, map_zero, map_zero] at hc0
  rw [map_add, altContract_last1_dzLast_liftForm, altContract_last1_dzBarLast_liftForm,
    map_add, map_smul, map_smul, restForm_liftForm, restForm_liftForm, map_zero, map_zero] at hc1
  have hdiff : α₁ - α₂ = 0 := by
    have h1 : Complex.I • (α₁ - α₂) = 0 := by
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub] at hc1; exact hc1
    exact (smul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  have h12 : α₁ = α₂ := sub_eq_zero.mp hdiff
  subst h12
  have h2α : (2 : ℂ) • α₁ = 0 := by rw [two_smul]; exact hc0
  have hα0 : α₁ = 0 := (smul_eq_zero.mp h2α).resolve_left two_ne_zero
  exact ⟨rfl, hα0, hα0⟩

/-- Uniqueness of the 4-way decomposition in degree `d + 2`. -/
private lemma alt_succ_decomp_add_two_eq_zero {n d : ℕ}
    {α₀ : (Fin n → ℂ) [⋀^Fin (d + 2)]→L[ℝ] ℂ}
    {α₁ α₂ : (Fin n → ℂ) [⋀^Fin (d + 1)]→L[ℝ] ℂ}
    {a₃ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (h : liftForm n (d + 2) α₀ +
      altDomCast (by omega : 1 + (d + 1) = d + 2)
        (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₁)) +
      altDomCast (by omega : 1 + (d + 1) = d + 2)
        (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₂)) +
      altDomCast (by omega : 2 + d = d + 2)
        (altWedge (lastKahlerTwoForm n) (liftForm n d a₃)) = 0) :
    α₀ = 0 ∧ α₁ = 0 ∧ α₂ = 0 ∧ a₃ = 0 := by
  have hrest_cast : ∀ {a b : ℕ} (hab : a = b) (μ : (Fin (n + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
      restForm n b (altDomCast hab μ) = altDomCast hab (restForm n a μ) := by
    rintro a _ rfl μ; ext v; rfl
  have hrest := congrArg (restForm n (d + 2)) h
  rw [map_add, map_add, map_add, restForm_liftForm, hrest_cast, hrest_cast, hrest_cast,
    restForm_altWedge_zero_left _ (restForm_dzLast n),
    restForm_altWedge_zero_left _ (restForm_dzBarLast n),
    restForm_altWedge_zero_left _ (restForm_lastKahler n),
    map_zero, map_zero, map_zero, add_zero, add_zero, add_zero] at hrest
  subst hrest
  rw [map_zero, zero_add] at h
  have hc10 := congrArg (fun f ↦ restForm n d
      (altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) f))) h
  simp only [map_add, altContract_last0_dzLast_liftForm, altContract_last0_dzBarLast_liftForm,
    altContract_last0_lastKahler_liftForm, altContract_last1_liftForm, map_zero, zero_add] at hc10
  have ha3_eval :
      altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩)
        (altDomCast (by omega : 1 + d = d + 1)
          (altWedge (realCoordOneForm (n := n + 1) ⟨2 * n + 1, by omega⟩) (liftForm n d a₃))) =
      liftForm n d a₃ := by
    cases d with
    | zero => rw [altContract_altWedge_one_left_zero, realCoordOneForm_stdRealBasis]; simp
    | succ m =>
      rw [altContract_altWedge_one_left_succ, realCoordOneForm_stdRealBasis,
        altContract_last1_liftForm]; simp
  rw [ha3_eval, restForm_liftForm] at hc10
  subst hc10
  rw [map_zero, altWedge_zero_right_form, map_zero, add_zero] at h
  have hc0 := congrArg (fun f ↦ restForm n (d + 1)
      (altContract (stdRealBasis (n + 1) ⟨2 * n, by omega⟩) f)) h
  have hc1 := congrArg (fun f ↦ restForm n (d + 1)
      (altContract (stdRealBasis (n + 1) ⟨2 * n + 1, by omega⟩) f)) h
  rw [map_add, altContract_last0_dzLast_liftForm, altContract_last0_dzBarLast_liftForm,
    map_add, restForm_liftForm, restForm_liftForm, map_zero, map_zero] at hc0
  rw [map_add, altContract_last1_dzLast_liftForm, altContract_last1_dzBarLast_liftForm,
    map_add, map_smul, map_smul, restForm_liftForm, restForm_liftForm, map_zero, map_zero] at hc1
  have hdiff : α₁ - α₂ = 0 := by
    have h1 : Complex.I • (α₁ - α₂) = 0 := by
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub] at hc1; exact hc1
    exact (smul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  have h12 : α₁ = α₂ := sub_eq_zero.mp hdiff
  subst h12
  have h2α : (2 : ℂ) • α₁ = 0 := by rw [two_smul]; exact hc0
  have hα0 : α₁ = 0 := (smul_eq_zero.mp h2α).resolve_left two_ne_zero
  exact ⟨rfl, hα0, hα0, rfl⟩

/-- Helper: a form `β` of degree `n + 1` on `ℂ^n` (`n ≥ 1`) annihilated by `Λ_n` is `0`! -/
private lemma eq_zero_of_deg_succ_dim_primitive {n : ℕ}
    (β : (Fin n → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ)
    (hprim : ∀ k', (heq : n + 1 = k' + 2) →
      altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq β) = 0) :
    β = 0 := by
  cases n with
  | zero => exact alt_eq_zero_of_gt_two_mul (by omega) β
  | succ m =>
    have hstd_real : ∀ u v, (stdKahlerAltForm (m + 1) ![u, v]).im = 0 := fun u v ↦ by
      rw [stdKahlerAltForm_apply]; simp
    have hstd_J : ∀ u v, stdKahlerAltForm (m + 1) ![Complex.I • u, Complex.I • v] =
        stdKahlerAltForm (m + 1) ![u, v] := fun u v ↦ by
      rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
        stdHermitianInner_smul_right]; simp
    have hstd_pos : ∀ (u : Fin (m + 1) → ℂ), u ≠ 0 →
        0 < (stdKahlerAltForm (m + 1) ![u, Complex.I • u]).re := fun u hu ↦ by
      rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
      simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        zero_add, Complex.re_sum, Complex.ofReal_re]
      have hex : ∃ j : Fin (m + 1), u j ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
        (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
    -- `η := ⋆ β` has degree `m`, `⋆(L η) = Λ(⋆ η) = 0`, so `L η = 0 ⇒ η = 0 ⇒ β = 0`!
    let η : (Fin (m + 1) → ℂ) [⋀^Fin m]→L[ℝ] ℂ :=
      altDomCast (by omega : 2 * (m + 1) - (m + 2) = m)
        (altHodgeStar (by omega : m + 2 ≤ 2 * (m + 1)) (stdKahlerAltForm (m + 1)) β)
    have hcast_s : ∀ {a b : ℕ} (ha : a ≤ 2 * (m + 1)) (hb : b ≤ 2 * (m + 1)) (hab : a = b)
        (μ : (Fin (m + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
        altHodgeStar hb (stdKahlerAltForm (m + 1)) (altDomCast hab μ) =
          altDomCast (by omega : 2 * (m + 1) - a = 2 * (m + 1) - b)
            (altHodgeStar ha (stdKahlerAltForm (m + 1)) μ) := by
      rintro a _ ha hb rfl μ; ext v; rfl
    have hstar_L : altHodgeStar (by omega : m + 2 ≤ 2 * (m + 1)) (stdKahlerAltForm (m + 1))
        (altLefschetz (stdKahlerAltForm (m + 1)) m η) = 0 := by
      rw [altHodgeStar_altLefschetz_eq_dualLefschetz_star (by omega : m + 2 ≤ 2 * (m + 1)) η]
      have hstar_η : altHodgeStar (by omega : m ≤ 2 * (m + 1)) (stdKahlerAltForm (m + 1)) η =
          ((-1 : ℂ) ^ (m + 2)) •
            altDomCast (by omega : m + 2 = 2 * (m + 1) - m) β := by
        dsimp only [η]
        rw [hcast_s (by omega) (by omega) (by omega : 2 * (m + 1) - (m + 2) = m)]
        have hinv := altHodgeStar_hodgeStar (by omega : m + 2 ≤ 2 * (m + 1))
          (stdKahlerAltForm (m + 1)) hstd_real hstd_J hstd_pos β
        have h1 := congrArg (altDomCast (by omega : m + 2 = 2 * (m + 1) - m)) hinv
        rw [altDomCast_smul_complex] at h1
        convert h1 using 1; ext v; rfl
      rw [hstar_η, altDomCast_smul_complex, map_smul]
      have hpr := hprim m rfl
      have hcast_eq : altDomCast (by omega : 2 * (m + 1) - m = (2 * (m + 1) - (m + 2)) + 2)
          (altDomCast (by omega : m + 2 = 2 * (m + 1) - m) β) =
          altDomCast (by omega : m + 2 = (2 * (m + 1) - (m + 2)) + 2) β :=
        altDomCast_comp_eq _ _ _
      rw [hcast_eq]
      have hsub : 2 * (m + 1) - (m + 2) = m := by omega
      have hdl : ∀ {a b : ℕ} (hab : a = b) (μ : (Fin (m + 1) → ℂ) [⋀^Fin (a + 2)]→L[ℝ] ℂ),
          altDualLefschetz (stdKahlerAltForm (m + 1)) b (altDomCast (by omega : a + 2 = b + 2) μ) =
            altDomCast hab (altDualLefschetz (stdKahlerAltForm (m + 1)) a μ) := by
        rintro a _ rfl μ; ext v; rfl
      have h0 := hdl hsub.symm β
      rw [altDomCast_rfl] at hpr
      rw [h0, hpr, map_zero, smul_zero]
    have hLη0 : altLefschetz (stdKahlerAltForm (m + 1)) m η = 0 := by
      have hinv := altHodgeStar_hodgeStar (by omega : m + 2 ≤ 2 * (m + 1))
        (stdKahlerAltForm (m + 1)) hstd_real hstd_J hstd_pos
        (altLefschetz (stdKahlerAltForm (m + 1)) m η)
      rw [hstar_L, map_zero, map_zero] at hinv
      exact (smul_eq_zero.mp hinv.symm).resolve_left (pow_ne_zero _ (by norm_num))
    have hη0 : η = 0 :=
      (injective_iff_map_eq_zero _).mp
        (altLefschetz_injective_of_le (by omega : m + 1 ≤ m + 1)
          (stdKahlerAltForm (m + 1)) hstd_real hstd_J hstd_pos) η hLη0
    have hstarβ0 :
        altHodgeStar (by omega : m + 2 ≤ 2 * (m + 1)) (stdKahlerAltForm (m + 1)) β = 0 := by
      have h1 := congrArg (altDomCast (by omega : m = 2 * (m + 1) - (m + 2))) hη0
      rw [map_zero, altDomCast_comp_eq, altDomCast_rfl] at h1
      exact h1
    have hinvβ := altHodgeStar_hodgeStar (by omega : m + 2 ≤ 2 * (m + 1))
      (stdKahlerAltForm (m + 1)) hstd_real hstd_J hstd_pos β
    rw [hstarβ0, map_zero, map_zero] at hinvβ
    exact (smul_eq_zero.mp hinvβ.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- Helper: sign recursion identities for the Weil primitive Hodge-star factor
`S(k, p) = (-1)^{k(k+1)/2} * i^{2p - k}`! -/
private lemma weil_sign_step_dz (d p : ℕ) (hp : 1 ≤ p) :
    ((-1 : ℂ) ^ d * (-Complex.I)) *
        ((-1 : ℂ) ^ (d * (d + 1) / 2) * Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ))) =
      (-1 : ℂ) ^ ((d + 1) * (d + 2) / 2) * Complex.I ^ (2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ)) := by
  have htri : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
    have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
  have hexp : 2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ) =
      (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ)) + 1 := by omega
  rw [htri, pow_add, pow_succ, hexp, zpow_add₀ Complex.I_ne_zero, zpow_one]
  ring

private lemma weil_sign_step_dzBar (d p : ℕ) :
    ((-1 : ℂ) ^ d * Complex.I) *
        ((-1 : ℂ) ^ (d * (d + 1) / 2) * Complex.I ^ (2 * (p : ℤ) - (d : ℤ))) =
      (-1 : ℂ) ^ ((d + 1) * (d + 2) / 2) * Complex.I ^ (2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ)) := by
  have htri : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
    have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
  have hexp : 2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ) =
      (2 * (p : ℤ) - (d : ℤ)) + (-1 : ℤ) := by omega
  rw [htri, pow_add, pow_succ, hexp, zpow_add₀ Complex.I_ne_zero, zpow_neg_one, Complex.inv_I]
  ring

private lemma weil_sign_step_add_two (d p : ℕ) (hp : 1 ≤ p) :
    -((-1 : ℂ) ^ (d * (d + 1) / 2) * Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ))) =
      (-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) * Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) := by
  have htri : (d + 2) * (d + 3) / 2 = d * (d + 1) / 2 + (2 * d + 3) := by
    have h1 : (d + 2) * (d + 3) = d * (d + 1) + 2 * (2 * d + 3) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
  have hodd : (-1 : ℂ) ^ (2 * d + 3) = -1 := by
    have h1 : 2 * d + 3 = 2 * (d + 1) + 1 := by omega
    rw [h1, pow_succ, (even_two_mul (d + 1)).neg_one_pow, one_mul]
  have hexp : 2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ) = 2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ) := by omega
  rw [htri, pow_add, hodd, hexp]
  ring

/-- Standalone Piece-4 step for the Weil primitive Hodge-star induction:
verifies Weil's formula on `P₄ = liftForm(L_n γ₀) - (n - d) • (ω_last ∧ liftForm γ₀)` given the
induction hypothesis for `γ₀` on `ℂ^n`! -/
private lemma altHodgeStar_primitive_piece4 {n d p : ℕ}
    (hp1 : 1 ≤ p) (hpd : p ≤ d + 1) (hdn : d + 1 ≤ n)
    (γ₀ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (hγ₀_prim : ∀ k', (heq : d = k' + 2) →
      altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq γ₀) = 0)
    (hih_γ : altHodgeStar (by omega : d ≤ 2 * n) (stdKahlerAltForm n) γ₀ =
      ((-1 : ℂ) ^ (d * (d + 1) / 2) *
        Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ)) *
        (((n - d).factorial : ℂ)⁻¹)) •
        altDomCast (by omega : d + 2 * (n - d) = 2 * n - d)
          (altLefschetzPow (stdKahlerAltForm n) d (n - d) γ₀)) :
    let r := n - (d + 1)
    let P₄ : (Fin (n + 1) → ℂ) [⋀^Fin (d + 2)]→L[ℝ] ℂ :=
      liftForm n (d + 2) (altLefschetz (stdKahlerAltForm n) d γ₀) -
      ((r + 1 : ℕ) : ℂ) • altDomCast (by omega : 2 + d = d + 2)
        (altWedge (lastKahlerTwoForm n) (liftForm n d γ₀))
    altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) P₄ =
      ((-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) *
        Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) *
        ((((n + 1) - (d + 2)).factorial : ℂ)⁻¹)) •
        altDomCast (by omega : (d + 2) + 2 * ((n + 1) - (d + 2)) = 2 * (n + 1) - (d + 2))
          (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) ((n + 1) - (d + 2)) P₄) := by
  have hstd_real : ∀ u v, (stdKahlerAltForm n ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm n ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm n ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ (u : Fin n → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm n ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  intro r P₄
  have hr_sub : (n + 1) - (d + 2) = r := by omega
  have hnd : n - d = r + 1 := by omega
  have hr1_ne : (((r + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hstar_Lγ : altHodgeStar (by omega : d + 2 ≤ 2 * n) (stdKahlerAltForm n)
        (altLefschetz (stdKahlerAltForm n) d γ₀) =
      ((-1 : ℂ) ^ (d * (d + 1) / 2) *
        Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ)) *
        ((r.factorial : ℂ)⁻¹)) •
        altDomCast (by omega : d + 2 * r = 2 * n - (d + 2))
          (altLefschetzPow (stdKahlerAltForm n) d r γ₀) := by
    rw [altHodgeStar_altLefschetz_eq_dualLefschetz_star (by omega : d + 2 ≤ 2 * n) γ₀,
      hih_γ, altDomCast_smul_complex, map_smul, altDomCast_comp_eq]
    have hlam_pow :
        altDualLefschetz (stdKahlerAltForm n) (2 * n - (d + 2))
            (altDomCast (by omega : d + 2 * (n - d) = (2 * n - (d + 2)) + 2)
              (altLefschetzPow (stdKahlerAltForm n) d (n - d) γ₀)) =
          (((r + 1 : ℕ) : ℂ)) •
            altDomCast (by omega : d + 2 * r = 2 * n - (d + 2))
              (altLefschetzPow (stdKahlerAltForm n) d r γ₀) := by
      have hdl_cast : ∀ {a b : ℕ} (hab : a = b)
          (μ : (Fin n → ℂ) [⋀^Fin (a + 2)]→L[ℝ] ℂ),
          altDualLefschetz (stdKahlerAltForm n) b
              (altDomCast (by omega : a + 2 = b + 2) μ) =
            altDomCast hab (altDualLefschetz (stdKahlerAltForm n) a μ) := by
        rintro a _ rfl μ; ext v; rfl
      have hLpow_eq : ∀ {s : ℕ} (hs : s = r + 1),
          altDualLefschetz (stdKahlerAltForm n) (2 * n - (d + 2))
              (altDomCast (by omega : d + 2 * s = (2 * n - (d + 2)) + 2)
                (altLefschetzPow (stdKahlerAltForm n) d s γ₀)) =
            (((r + 1 : ℕ) : ℂ)) •
              altDomCast (by omega : d + 2 * r = 2 * n - (d + 2))
                (altLefschetzPow (stdKahlerAltForm n) d r γ₀) := by
        rintro _ rfl
        rw [hdl_cast (by omega : d + 2 * r = 2 * n - (d + 2))]
        have hcomm_r :
            altDualLefschetz (stdKahlerAltForm n) (d + 2 * r)
              (altLefschetzPow (stdKahlerAltForm n) d (r + 1) γ₀) =
            (((r + 1 : ℕ) : ℂ)) • altLefschetzPow (stdKahlerAltForm n) d r γ₀ := by
          have hsub1 : (n : ℂ) - (d : ℂ) - (r : ℂ) = 1 := by
            have : d + r + 1 = n := by omega
            have hc : (d : ℂ) + (r : ℂ) + 1 = (n : ℂ) := by exact_mod_cast this
            linear_combination -hc
          cases d with
          | zero =>
            rw [altDualLefschetz_altLefschetzPow_zero _ hstd_real hstd_J hstd_pos]
            have : (n : ℂ) - (r : ℂ) = 1 := by simpa using hsub1
            rw [this, mul_one]
          | succ d1 =>
            cases d1 with
            | zero =>
              rw [altDualLefschetz_altLefschetzPow_one _ hstd_real hstd_J hstd_pos]
              have : (n : ℂ) - 1 - (r : ℂ) = 1 := by simpa using hsub1
              rw [this, mul_one]
            | succ d' =>
              have hc := altDualLefschetz_altLefschetzPow_add_two (k := d')
                (stdKahlerAltForm n) hstd_real hstd_J hstd_pos r γ₀
              have hpr0 : altDualLefschetz (stdKahlerAltForm n) d' γ₀ = 0 := by
                simpa [altDomCast_rfl] using hγ₀_prim d' rfl
              rw [hpr0, map_zero, map_zero, sub_zero, hsub1, mul_one] at hc
              exact hc
        rw [hcomm_r, altDomCast_smul_complex]
      exact hLpow_eq hnd
    rw [hlam_pow, smul_smul]
    congr 1
    have hfac : ((n - d).factorial : ℂ) = (((r + 1 : ℕ) : ℂ)) * (r.factorial : ℂ) := by
      rw [hnd, Nat.factorial_succ]; push_cast; ring
    rw [hfac, mul_inv]
    field_simp [hr1_ne]
  let S0 : ℂ := (-1 : ℂ) ^ (d * (d + 1) / 2) *
    Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ)) * ((r.factorial : ℂ)⁻¹)
  have hLHS : altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) P₄ =
      S0 • (altDomCast (by omega : 2 + (d + 2 * r) = 2 * (n + 1) - (d + 2))
          (altWedge (lastKahlerTwoForm n)
            (liftForm n (d + 2 * r) (altLefschetzPow (stdKahlerAltForm n) d r γ₀))) -
        altDomCast (by omega : d + 2 * (r + 1) = 2 * (n + 1) - (d + 2))
          (liftForm n (d + 2 * (r + 1))
            (altLefschetzPow (stdKahlerAltForm n) d (r + 1) γ₀))) := by
    dsimp only [P₄]
    rw [map_sub, map_smul,
      altHodgeStar_stdKahler_liftForm (by omega : d + 2 ≤ 2 * n),
      altHodgeStar_stdKahler_lastKahler_wedge_liftForm (by omega : d ≤ 2 * n),
      hstar_Lγ, hih_γ, map_smul, map_smul, altWedge_smul_right, altDomCast_smul_complex,
      altDomCast_smul_complex, smul_smul, liftForm_altDomCast, liftForm_altDomCast,
      altWedge_altDomCast_right, altDomCast_comp_eq, altDomCast_comp_eq]
    have hfac_eq :
        (((r + 1 : ℕ) : ℂ)) *
          ((-1 : ℂ) ^ (d * (d + 1) / 2) *
            Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ)) *
            (((n - d).factorial : ℂ)⁻¹)) = S0 := by
      dsimp only [S0]
      have hfac : ((n - d).factorial : ℂ) = (((r + 1 : ℕ) : ℂ)) * (r.factorial : ℂ) := by
        rw [hnd, Nat.factorial_succ]; push_cast; ring
      rw [hfac, mul_inv]
      field_simp [hr1_ne]
    rw [hfac_eq, ← smul_sub]
    congr 1; congr 1
    have hEq : ∀ {s : ℕ} (hs : s = r + 1),
        altDomCast (by omega : d + 2 * s = 2 * (n + 1) - (d + 2))
          (liftForm n (d + 2 * s) (altLefschetzPow (stdKahlerAltForm n) d s γ₀)) =
        altDomCast (by omega : d + 2 * (r + 1) = 2 * (n + 1) - (d + 2))
          (liftForm n (d + 2 * (r + 1)) (altLefschetzPow (stdKahlerAltForm n) d (r + 1) γ₀)) := by
      rintro _ rfl; rfl
    exact hEq hnd
  have hRHS_pow :
      altDomCast (by omega : (d + 2) + 2 * ((n + 1) - (d + 2)) = 2 * (n + 1) - (d + 2))
          (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) ((n + 1) - (d + 2)) P₄) =
        altDomCast (by omega : d + 2 * (r + 1) = 2 * (n + 1) - (d + 2))
          (liftForm n (d + 2 * (r + 1))
            (altLefschetzPow (stdKahlerAltForm n) d (r + 1) γ₀)) -
        altDomCast (by omega : 2 + (d + 2 * r) = 2 * (n + 1) - (d + 2))
          (altWedge (lastKahlerTwoForm n)
            (liftForm n (d + 2 * r)
              (altLefschetzPow (stdKahlerAltForm n) d r γ₀))) := by
    have hEq_r : ∀ {s : ℕ} (hs : s = r),
        altDomCast (by omega : (d + 2) + 2 * s = 2 * (n + 1) - (d + 2))
            (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) s P₄) =
          altDomCast (by omega : d + 2 * (r + 1) = 2 * (n + 1) - (d + 2))
            (liftForm n (d + 2 * (r + 1))
              (altLefschetzPow (stdKahlerAltForm n) d (r + 1) γ₀)) -
          altDomCast (by omega : 2 + (d + 2 * r) = 2 * (n + 1) - (d + 2))
            (altWedge (lastKahlerTwoForm n)
              (liftForm n (d + 2 * r)
                (altLefschetzPow (stdKahlerAltForm n) d r γ₀))) := by
      rintro _ rfl
      dsimp only [P₄]
      rw [map_sub, map_smul, map_sub, altDomCast_smul_complex,
        altLefschetzPow_succ_liftForm, altLefschetzPow_succ_lastKahler, map_add,
        altDomCast_comp_eq]
      have hmatch : ∀ (m : ℕ) (hm : (d + 2) + 2 * m = 2 * (n + 1) - (d + 2)),
          altDomCast hm
              (liftForm n ((d + 2) + 2 * m)
                (altLefschetzPow (stdKahlerAltForm n) (d + 2) m
                  (altLefschetz (stdKahlerAltForm n) d γ₀))) +
            altDomCast hm
              (match m with
                | 0 => 0
                | m' + 1 =>
                  ((m' + 1 : ℕ) : ℂ) •
                    altDomCast (by omega : 2 + ((d + 2) + 2 * m') = (d + 2) + 2 * (m' + 1))
                      (altWedge (lastKahlerTwoForm n)
                        (liftForm n ((d + 2) + 2 * m')
                          (altLefschetzPow (stdKahlerAltForm n) (d + 2) m'
                            (altLefschetz (stdKahlerAltForm n) d γ₀))))) -
            ((m + 1 : ℕ) : ℂ) •
              altDomCast (by omega : 2 + (d + 2 * m) = 2 * (n + 1) - (d + 2))
                (altWedge (lastKahlerTwoForm n)
                  (liftForm n (d + 2 * m)
                    (altLefschetzPow (stdKahlerAltForm n) d m γ₀))) =
          altDomCast (by omega : d + 2 * (m + 1) = 2 * (n + 1) - (d + 2))
            (liftForm n (d + 2 * (m + 1))
              (altLefschetzPow (stdKahlerAltForm n) d (m + 1) γ₀)) -
          altDomCast (by omega : 2 + (d + 2 * m) = 2 * (n + 1) - (d + 2))
            (altWedge (lastKahlerTwoForm n)
              (liftForm n (d + 2 * m)
                (altLefschetzPow (stdKahlerAltForm n) d m γ₀))) := by
        intro m hm
        have hshift :
            altDomCast hm
                (liftForm n ((d + 2) + 2 * m)
                  (altLefschetzPow (stdKahlerAltForm n) (d + 2) m
                    (altLefschetz (stdKahlerAltForm n) d γ₀))) =
              altDomCast (by omega : d + 2 * (m + 1) = 2 * (n + 1) - (d + 2))
                (liftForm n (d + 2 * (m + 1))
                  (altLefschetzPow (stdKahlerAltForm n) d (m + 1) γ₀)) := by
          rw [← altLefschetzPow_lefschetz, liftForm_altDomCast, altDomCast_comp_eq]
        rw [hshift]
        cases m with
        | zero => simp
        | succ m' =>
          rw [altDomCast_smul_complex, altDomCast_comp_eq]
          have hshift2 :
              altDomCast (by omega : 2 + ((d + 2) + 2 * m') = 2 * (n + 1) - (d + 2))
                  (altWedge (lastKahlerTwoForm n)
                    (liftForm n ((d + 2) + 2 * m')
                      (altLefschetzPow (stdKahlerAltForm n) (d + 2) m'
                        (altLefschetz (stdKahlerAltForm n) d γ₀)))) =
                altDomCast (by omega : 2 + (d + 2 * (m' + 1)) = 2 * (n + 1) - (d + 2))
                  (altWedge (lastKahlerTwoForm n)
                    (liftForm n (d + 2 * (m' + 1))
                      (altLefschetzPow (stdKahlerAltForm n) d (m' + 1) γ₀))) := by
            rw [← altLefschetzPow_lefschetz, liftForm_altDomCast,
              altWedge_altDomCast_right, altDomCast_comp_eq]
          rw [hshift2]
          have hsub_c : (((m' + 1 : ℕ) : ℂ)) - (((m' + 1 + 1 : ℕ) : ℂ)) = -1 := by
            push_cast; ring
          set U := altDomCast (by omega : d + 2 * (m' + 1 + 1) = 2 * (n + 1) - (d + 2))
            (liftForm n (d + 2 * (m' + 1 + 1))
              (altLefschetzPow (stdKahlerAltForm n) d (m' + 1 + 1) γ₀))
          set V := altDomCast (by omega : 2 + (d + 2 * (m' + 1)) = 2 * (n + 1) - (d + 2))
            (altWedge (lastKahlerTwoForm n)
              (liftForm n (d + 2 * (m' + 1))
                (altLefschetzPow (stdKahlerAltForm n) d (m' + 1) γ₀)))
          calc
            U + ((m' + 1 : ℕ) : ℂ) • V - ((m' + 1 + 1 : ℕ) : ℂ) • V
              = U + (((m' + 1 : ℕ) : ℂ) - ((m' + 1 + 1 : ℕ) : ℂ)) • V := by
                rw [sub_smul]; abel
            _ = U - V := by rw [hsub_c, neg_one_smul, ← sub_eq_add_neg]
      exact hmatch r (by omega)
    exact hEq_r hr_sub
  rw [hLHS, hRHS_pow]
  have hS_eq :
      (-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) *
        Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) *
        ((((n + 1) - (d + 2)).factorial : ℂ)⁻¹) = -S0 := by
    dsimp only [S0]
    rw [hr_sub, ← weil_sign_step_add_two d p hp1]
    ring
  rw [hS_eq, neg_smul, ← smul_neg, neg_sub]

/-- **WEIL PRIMITIVE HODGE-STAR FORMULA (STANDARD KÄHLER FORM ON `ℂ^n`)**:
For EVERY `n : ℕ`, EVERY `p ≤ k ≤ n`, and EVERY primitive `(p, k - p)`-form `α` on `ℂ^n`:
`⋆ α = (-1)^{k(k+1)/2} * i^{2p - k} * ((n - k)!)⁻¹ • L^{n - k} α`! -/
theorem altHodgeStar_primitive_stdKahler :
    ∀ (n k p : ℕ) (_hp : p ≤ k) (hk : k ≤ n)
      (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
        pointwiseBidegreeProj n k p α = α →
        (∀ k', (heq : k = k' + 2) →
          altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq α) = 0) →
        altHodgeStar (by omega : k ≤ 2 * n) (stdKahlerAltForm n) α =
          ((-1 : ℂ) ^ (k * (k + 1) / 2) *
            Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
            (((n - k).factorial : ℂ)⁻¹)) •
            altDomCast (by omega : k + 2 * (n - k) = 2 * n - k)
              (altLefschetzPow (stdKahlerAltForm n) k (n - k) α) := by
  have hstd_real : ∀ m u v, (stdKahlerAltForm m ![u, v]).im = 0 := fun m u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ m u v, stdKahlerAltForm m ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm m ![u, v] := fun m u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ m (u : Fin m → ℂ), u ≠ 0 →
      0 < (stdKahlerAltForm m ![u, Complex.I • u]).re := fun m u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin m, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  intro n
  induction n with
  | zero =>
    intro k p hp hk α _ _
    have hk0 : k = 0 := by omega
    have hp0 : p = 0 := by omega
    subst hk0; subst hp0
    simp only [Nat.mul_zero, CharP.cast_eq_zero, mul_zero, sub_self, zpow_zero, mul_one,
      Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, altDomCast_rfl]
    have hcoeff : (-1 : ℂ) ^ (0 / 2) = 1 := by norm_num
    rw [hcoeff, one_smul]
    ext v
    rw [altHodgeStar_stdKahler_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 0)) = {Fin.elim0} := by
      ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim I Fin.elim0
    rw [huniv, Finset.sum_singleton]
    have hvol : volForm (stdKahlerAltForm 0)
        (Fin.append (stdRealBasis 0 ∘ Fin.elim0) v ∘
          (finCongr (by omega : 2 * 0 = 0 + (2 * 0 - 0))).symm) = 1 := by
      have hv_eq : Fin.append (stdRealBasis 0 ∘ Fin.elim0) v ∘
          (finCongr (by omega : 2 * 0 = 0 + (2 * 0 - 0))).symm = stdRealBasis 0 := by
        funext i; exact i.elim0
      rw [hv_eq, volForm_stdKahler_basis]
    have hα_eq : α (stdRealBasis 0 ∘ Fin.elim0) = α v := by
      congr 1; funext i; exact i.elim0
    rw [hvol, hα_eq, mul_one]; rfl
  | succ n ih =>
    -- Reusable Piece-1, Piece-2, Piece-3 verification lemmas using `ih`:
    have hpiece1 : ∀ {k p : ℕ} (hp : p ≤ k) (hk : k ≤ n)
        (β₀ : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
        pointwiseBidegreeProj n k p β₀ = β₀ →
        (∀ k', (heq : k = k' + 2) →
          altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq β₀) = 0) →
        altHodgeStar (by omega : k ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) (liftForm n k β₀) =
          ((-1 : ℂ) ^ (k * (k + 1) / 2) *
            Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
            ((((n + 1) - k).factorial : ℂ)⁻¹)) •
            altDomCast (by omega : k + 2 * ((n + 1) - k) = 2 * (n + 1) - k)
              (altLefschetzPow (stdKahlerAltForm (n + 1)) k ((n + 1) - k) (liftForm n k β₀)) := by
      intro k p hp hk β₀ hbi hpr
      rw [altHodgeStar_stdKahler_liftForm (by omega : k ≤ 2 * n) β₀,
        ih k p hp hk β₀ hbi hpr, map_smul, altWedge_smul_right, altDomCast_smul_complex]
      have hsub_eq : (n + 1) - k = (n - k) + 1 := by omega
      have hvan : altLefschetzPow (stdKahlerAltForm n) k (n - k + 1) β₀ = 0 :=
        altLefschetzPow_eq_zero_of_primitive hk (stdKahlerAltForm n) (hstd_real n)
          (hstd_J n) (hstd_pos n) β₀ hpr
      have hpow_simp :
          altLefschetzPow (stdKahlerAltForm (n + 1)) k ((n + 1) - k) (liftForm n k β₀) =
          (((n - k + 1 : ℕ) : ℂ)) •
            altDomCast (by omega : 2 + (k + 2 * (n - k)) = k + 2 * ((n + 1) - k))
              (altWedge (lastKahlerTwoForm n)
                (liftForm n (k + 2 * (n - k))
                  (altLefschetzPow (stdKahlerAltForm n) k (n - k) β₀))) := by
        have h2 : ∀ {r : ℕ} (hr : r = n - k + 1),
            altLefschetzPow (stdKahlerAltForm (n + 1)) k r (liftForm n k β₀) =
              (((n - k + 1 : ℕ) : ℂ)) •
                altDomCast (by omega : 2 + (k + 2 * (n - k)) = k + 2 * r)
                  (altWedge (lastKahlerTwoForm n)
                    (liftForm n (k + 2 * (n - k))
                      (altLefschetzPow (stdKahlerAltForm n) k (n - k) β₀))) := by
          rintro _ rfl
          rw [altLefschetzPow_succ_liftForm, hvan, map_zero, zero_add]
        exact h2 hsub_eq
      rw [hpow_simp, altDomCast_smul_complex, smul_smul, altDomCast_comp_eq, liftForm_altDomCast,
        altWedge_altDomCast_right, altDomCast_comp_eq]
      congr 1
      have hfac : (((n + 1) - k).factorial : ℂ) =
          (((n - k + 1 : ℕ) : ℂ)) * (((n - k).factorial : ℂ)) := by
        rw [hsub_eq, Nat.factorial_succ]; push_cast; ring
      have hne1 : (((n - k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n - k)
      rw [hfac, mul_inv]
      field_simp [hne1]
    have hpiece2 : ∀ {d p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d + 1) (hd : d ≤ n)
        (α₁ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
        pointwiseBidegreeProj n d (p - 1) α₁ = α₁ →
        (∀ k', (heq : d = k' + 2) →
          altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq α₁) = 0) →
        altHodgeStar (by omega : d + 1 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
            (altDomCast (by omega : 1 + d = d + 1)
              (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n d α₁))) =
          ((-1 : ℂ) ^ ((d + 1) * (d + 2) / 2) *
            Complex.I ^ (2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ)) *
            ((((n + 1) - (d + 1)).factorial : ℂ)⁻¹)) •
            altDomCast (by omega : (d + 1) + 2 * ((n + 1) - (d + 1)) = 2 * (n + 1) - (d + 1))
              (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 1) ((n + 1) - (d + 1))
                (altDomCast (by omega : 1 + d = d + 1)
                  (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n d α₁)))) := by
      intro d p hp1 hpd hd α₁ hbi hpr
      rw [altHodgeStar_stdKahler_dzLast_wedge_liftForm (by omega : d ≤ 2 * n) α₁,
        ih d (p - 1) (by omega) hd α₁ hbi hpr, map_smul, altWedge_smul_right,
        altDomCast_smul_complex, smul_smul, liftForm_altDomCast, altWedge_altDomCast_right,
        altDomCast_comp_eq,
        altLefschetzPow_succ_lastOneForm _ (altWedge_dzLast_lastKahler n) α₁ ((n + 1) - (d + 1)),
        altDomCast_comp_eq]
      have hsub : (n + 1) - (d + 1) = n - d := Nat.succ_sub_succ n d
      have hcoef :
          ((-1 : ℂ) ^ d * -Complex.I) *
              ((-1 : ℂ) ^ (d * (d + 1) / 2) *
                Complex.I ^ (2 * ((p - 1 : ℕ) : ℤ) - (d : ℤ)) *
                (((n - d).factorial : ℂ)⁻¹)) =
            (-1 : ℂ) ^ ((d + 1) * (d + 2) / 2) *
              Complex.I ^ (2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ)) *
              ((((n + 1) - (d + 1)).factorial : ℂ)⁻¹) := by
        rw [hsub, ← mul_assoc, weil_sign_step_dz d p hp1]
      rw [hcoef]
      congr 1
      have hEq : ∀ {s : ℕ} (hs : s = n - d),
          altDomCast (by omega : 1 + (d + 2 * (n - d)) = 2 * (n + 1) - (d + 1))
            (altWedge (dzForm (n + 1) (Fin.last n))
              (liftForm n (d + 2 * (n - d)) (altLefschetzPow (stdKahlerAltForm n) d (n - d) α₁))) =
          altDomCast (by omega : 1 + (d + 2 * s) = 2 * (n + 1) - (d + 1))
            (altWedge (dzForm (n + 1) (Fin.last n))
              (liftForm n (d + 2 * s) (altLefschetzPow (stdKahlerAltForm n) d s α₁))) := by
        rintro _ rfl; rfl
      exact hEq hsub
    have hpiece3 : ∀ {d p : ℕ} (hp : p ≤ d) (hd : d ≤ n)
        (α₂ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
        pointwiseBidegreeProj n d p α₂ = α₂ →
        (∀ k', (heq : d = k' + 2) →
          altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq α₂) = 0) →
        altHodgeStar (by omega : d + 1 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
            (altDomCast (by omega : 1 + d = d + 1)
              (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n d α₂))) =
          ((-1 : ℂ) ^ ((d + 1) * (d + 2) / 2) *
            Complex.I ^ (2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ)) *
            ((((n + 1) - (d + 1)).factorial : ℂ)⁻¹)) •
            altDomCast (by omega : (d + 1) + 2 * ((n + 1) - (d + 1)) = 2 * (n + 1) - (d + 1))
              (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 1) ((n + 1) - (d + 1))
                (altDomCast (by omega : 1 + d = d + 1)
                  (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n d α₂)))) := by
      intro d p hp hd α₂ hbi hpr
      rw [altHodgeStar_stdKahler_dzBarLast_wedge_liftForm (by omega : d ≤ 2 * n) α₂,
        ih d p hp hd α₂ hbi hpr, map_smul, altWedge_smul_right,
        altDomCast_smul_complex, smul_smul, liftForm_altDomCast, altWedge_altDomCast_right,
        altDomCast_comp_eq,
        altLefschetzPow_succ_lastOneForm _ (altWedge_dzBarLast_lastKahler n) α₂ ((n + 1) - (d + 1)),
        altDomCast_comp_eq]
      have hsub : (n + 1) - (d + 1) = n - d := Nat.succ_sub_succ n d
      have hcoef :
          ((-1 : ℂ) ^ d * Complex.I) *
              ((-1 : ℂ) ^ (d * (d + 1) / 2) *
                Complex.I ^ (2 * (p : ℤ) - (d : ℤ)) *
                (((n - d).factorial : ℂ)⁻¹)) =
            (-1 : ℂ) ^ ((d + 1) * (d + 2) / 2) *
              Complex.I ^ (2 * (p : ℤ) - ((d + 1 : ℕ) : ℤ)) *
              ((((n + 1) - (d + 1)).factorial : ℂ)⁻¹) := by
        rw [hsub, ← mul_assoc, weil_sign_step_dzBar d p]
      rw [hcoef]
      congr 1
      have hEq : ∀ {s : ℕ} (hs : s = n - d),
          altDomCast (by omega : 1 + (d + 2 * (n - d)) = 2 * (n + 1) - (d + 1))
            (altWedge (dzBarForm (n + 1) (Fin.last n))
              (liftForm n (d + 2 * (n - d)) (altLefschetzPow (stdKahlerAltForm n) d (n - d) α₂))) =
          altDomCast (by omega : 1 + (d + 2 * s) = 2 * (n + 1) - (d + 1))
            (altWedge (dzBarForm (n + 1) (Fin.last n))
              (liftForm n (d + 2 * s) (altLefschetzPow (stdKahlerAltForm n) d s α₂))) := by
        rintro _ rfl; rfl
      exact hEq hsub
    intro k p hp hk α hbi hprim
    cases k with
    | zero =>
      have hα : α = liftForm n 0 (restForm n 0 α) := by
        apply eq_liftForm_restForm_of_contract_zero <;> (intro _ h; omega)
      have hbi0 : pointwiseBidegreeProj n 0 p (restForm n 0 α) = restForm n 0 α := by
        have h1 := congrArg (restForm n 0) (hα ▸ hbi)
        rwa [pointwiseBidegreeProj_liftForm, restForm_liftForm, restForm_liftForm] at h1
      rw [hα]
      exact hpiece1 hp (Nat.zero_le n) (restForm n 0 α) hbi0 (fun _ h ↦ by omega)
    | succ k1 =>
      cases k1 with
      | zero =>
        obtain ⟨α₀, α₁, α₂, hdec⟩ := alt_succ_decomp_one α
        have hdec_bi : α =
            liftForm n 1 (pointwiseBidegreeProj n 1 p α₀) +
            (if 0 < p then altDomCast (by omega : 1 + 0 = 1)
              (altWedge (dzForm (n + 1) (Fin.last n))
                (liftForm n 0 (pointwiseBidegreeProj n 0 (p - 1) α₁))) else 0) +
            (if p ≤ 0 then altDomCast (by omega : 1 + 0 = 1)
              (altWedge (dzBarForm (n + 1) (Fin.last n))
                (liftForm n 0 (pointwiseBidegreeProj n 0 p α₂))) else 0) := by
          have h1 := congrArg (pointwiseBidegreeProj (n + 1) 1 p) hdec
          rw [hbi, map_add, map_add, pointwiseBidegreeProj_liftForm,
            pointwiseBidegreeProj_dzLast_wedge_liftForm hp,
            pointwiseBidegreeProj_dzBarLast_wedge_liftForm hp] at h1
          exact h1
        rw [hdec_bi, map_add, map_add, map_add, map_add, map_add, map_add, smul_add, smul_add]
        congr 1
        · congr 1
          · by_cases hn0 : n = 0
            · subst hn0
              have h0 : pointwiseBidegreeProj 0 1 p α₀ = 0 := alt_eq_zero_of_gt_two_mul (by omega) _
              rw [h0, map_zero, map_zero, map_zero, map_zero, smul_zero]
            · exact hpiece1 hp (by omega) (pointwiseBidegreeProj n 1 p α₀)
                (by rw [pointwiseBidegreeProj_comp]; simp) (fun _ h ↦ by omega)
          · by_cases hp0 : 0 < p
            · simp only [hp0, ↓reduceIte]
              exact hpiece2 (d := 0) (by omega) hp (Nat.zero_le n)
                (pointwiseBidegreeProj n 0 (p - 1) α₁)
                (by rw [pointwiseBidegreeProj_comp]; simp) (fun _ h ↦ by omega)
            · simp [hp0]
        · by_cases hp0 : p ≤ 0
          · simp only [hp0, ↓reduceIte]
            exact hpiece3 (d := 0) hp0 (Nat.zero_le n) (pointwiseBidegreeProj n 0 p α₂)
              (by rw [pointwiseBidegreeProj_comp]; simp) (fun _ h ↦ by omega)
          · simp [hp0]
      | succ d =>
        -- Degree `k = d + 2 ≤ n + 1`, so `d + 1 ≤ n` and `n ≥ 1`!
        obtain ⟨α₀_raw, α₁_raw, α₂_raw, a₃_raw, hdec_raw⟩ := alt_succ_decomp_add_two α
        let α₀ := pointwiseBidegreeProj n (d + 2) p α₀_raw
        let α₁ := if 0 < p then pointwiseBidegreeProj n (d + 1) (p - 1) α₁_raw else 0
        let α₂ := if p ≤ d + 1 then pointwiseBidegreeProj n (d + 1) p α₂_raw else 0
        let a₃ := if 0 < p ∧ p ≤ d + 1 then pointwiseBidegreeProj n d (p - 1) a₃_raw else 0
        have hdec : α = liftForm n (d + 2) α₀ +
            altDomCast (by omega : 1 + (d + 1) = d + 2)
              (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₁)) +
            altDomCast (by omega : 1 + (d + 1) = d + 2)
              (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₂)) +
            altDomCast (by omega : 2 + d = d + 2)
              (altWedge (lastKahlerTwoForm n) (liftForm n d a₃)) := by
          have h1 := congrArg (pointwiseBidegreeProj (n + 1) (d + 2) p) hdec_raw
          rw [hbi, map_add, map_add, map_add, pointwiseBidegreeProj_liftForm,
            pointwiseBidegreeProj_dzLast_wedge_liftForm hp,
            pointwiseBidegreeProj_dzBarLast_wedge_liftForm hp,
            pointwiseBidegreeProj_lastKahler_wedge_liftForm hp] at h1
          rw [h1]
          dsimp only [α₀, α₁, α₂, a₃]
          congr 1
          · congr 1
            · congr 1
              split_ifs <;> simp
            · split_ifs <;> simp
          · split_ifs <;> simp
        have hlam0 : altDualLefschetz (stdKahlerAltForm (n + 1)) d α = 0 := by
          simpa [altDomCast_rfl] using hprim d rfl
        have hdz_orth : ∀ a : Fin (2 * n),
            dzForm (n + 1) (Fin.last n) ![stdRealBasis (n + 1) ⟨a.val, by omega⟩] = 0 := by
          intro a
          have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ f ![stdRealBasis n a])
            (restForm_dzLast n)
          have h2 : inclInit n ∘ (![stdRealBasis n a] : Fin 1 → Fin n → ℂ) =
              ![stdRealBasis (n + 1) ⟨a.val, by omega⟩] := by
            funext r; fin_cases r; exact inclInit_stdRealBasis n a
          simpa [restForm, h2] using h1
        have hdzb_orth : ∀ a : Fin (2 * n),
            dzBarForm (n + 1) (Fin.last n) ![stdRealBasis (n + 1) ⟨a.val, by omega⟩] = 0 := by
          intro a
          have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ f ![stdRealBasis n a])
            (restForm_dzBarLast n)
          have h2 : inclInit n ∘ (![stdRealBasis n a] : Fin 1 → Fin n → ℂ) =
              ![stdRealBasis (n + 1) ⟨a.val, by omega⟩] := by
            funext r; fin_cases r; exact inclInit_stdRealBasis n a
          simpa [restForm, h2] using h1
        rw [hdec, map_add, map_add, map_add, altDualLefschetz_liftForm,
          altDualLefschetz_wedge_lastOneForm_liftForm _ hdz_orth,
          altDualLefschetz_wedge_lastOneForm_liftForm _ hdzb_orth,
          altDualLefschetz_wedge_lastKahler_liftForm] at hlam0
        have hpr_all :
            (altDualLefschetz (stdKahlerAltForm n) d α₀ + a₃ = 0) ∧
            (∀ k', (heq : d + 1 = k' + 2) →
              altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq α₁) = 0) ∧
            (∀ k', (heq : d + 1 = k' + 2) →
              altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq α₂) = 0) ∧
            (∀ k', (heq : d = k' + 2) →
              altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq a₃) = 0) := by
          cases d with
          | zero =>
            simp only [add_zero] at hlam0
            have h1 : liftForm n 0 (altDualLefschetz (stdKahlerAltForm n) 0 α₀ + a₃) = 0 := by
              rw [map_add]; exact hlam0
            have h2 := congrArg (restForm n 0) h1
            rw [restForm_liftForm, map_zero] at h2
            exact ⟨h2, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
          | succ d1 =>
            cases d1 with
            | zero =>
              simp only [add_zero] at hlam0
              have h1 : liftForm n 1 (altDualLefschetz (stdKahlerAltForm n) 1 α₀ + a₃) +
                  altDomCast (by omega : 1 + 0 = 1)
                    (altWedge (dzForm (n + 1) (Fin.last n))
                      (liftForm n 0 (altDualLefschetz (stdKahlerAltForm n) 0 α₁))) +
                  altDomCast (by omega : 1 + 0 = 1)
                    (altWedge (dzBarForm (n + 1) (Fin.last n))
                      (liftForm n 0 (altDualLefschetz (stdKahlerAltForm n) 0 α₂))) = 0 := by
                rw [← hlam0, map_add]; abel
              obtain ⟨he0, he1, he2⟩ := alt_succ_decomp_one_eq_zero h1
              refine ⟨he0, ?_, ?_, fun _ h ↦ by omega⟩
              · intro k' heq; have hk0 : k' = 0 := by omega
                subst hk0; simpa [altDomCast_rfl] using he1
              · intro k' heq; have hk0 : k' = 0 := by omega
                subst hk0; simpa [altDomCast_rfl] using he2
            | succ d' =>
              have h1 : liftForm n (d' + 2)
                    (altDualLefschetz (stdKahlerAltForm n) (d' + 2) α₀ + a₃) +
                  altDomCast (by omega : 1 + (d' + 1) = d' + 2)
                    (altWedge (dzForm (n + 1) (Fin.last n))
                      (liftForm n (d' + 1) (altDualLefschetz (stdKahlerAltForm n) (d' + 1) α₁))) +
                  altDomCast (by omega : 1 + (d' + 1) = d' + 2)
                    (altWedge (dzBarForm (n + 1) (Fin.last n))
                      (liftForm n (d' + 1) (altDualLefschetz (stdKahlerAltForm n) (d' + 1) α₂))) +
                  altDomCast (by omega : 2 + d' = d' + 2)
                    (altWedge (lastKahlerTwoForm n)
                      (liftForm n d' (altDualLefschetz (stdKahlerAltForm n) d' a₃))) = 0 := by
                rw [← hlam0, map_add]; abel
              obtain ⟨he0, he1, he2, he3⟩ := alt_succ_decomp_add_two_eq_zero h1
              refine ⟨he0, ?_, ?_, ?_⟩
              · intro k' heq; have hk' : k' = d' + 1 := by omega
                subst hk'; simpa [altDomCast_rfl] using he1
              · intro k' heq; have hk' : k' = d' + 1 := by omega
                subst hk'; simpa [altDomCast_rfl] using he2
              · intro k' heq; have hk' : k' = d' := by omega
                subst hk'; simpa [altDomCast_rfl] using he3
        let r := n - (d + 1)
        have hr1_ne : (((r + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
        let γ₀ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (-(((r + 1 : ℕ) : ℂ)⁻¹)) • a₃
        let β₀ : (Fin n → ℂ) [⋀^Fin (d + 2)]→L[ℝ] ℂ :=
          α₀ - altLefschetz (stdKahlerAltForm n) d γ₀
        have ha₃_eq : a₃ = (-(((r + 1 : ℕ) : ℂ))) • γ₀ := by
          dsimp only [γ₀]
          rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hr1_ne, one_smul]
        have hγ₀_prim : ∀ k', (heq : d = k' + 2) →
            altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq γ₀) = 0 := by
          intro k' heq; dsimp only [γ₀]
          rw [altDomCast_smul_complex, map_smul, hpr_all.2.2.2 k' heq, smul_zero]
        have hβ₀_prim : altDualLefschetz (stdKahlerAltForm n) d β₀ = 0 := by
          dsimp only [β₀]
          rw [map_sub]
          have hLγ : altDualLefschetz (stdKahlerAltForm n) d
              (altLefschetz (stdKahlerAltForm n) d γ₀) = ((r + 1 : ℕ) : ℂ) • γ₀ := by
            have hcoef : (n : ℂ) - (d : ℂ) = ((r + 1 : ℕ) : ℂ) := by
              have : d + (r + 1) = n := by omega
              have hc : (d : ℂ) + ((r + 1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast this
              linear_combination -hc
            cases d with
            | zero =>
              rw [altDualLefschetz_altLefschetz_zero _ (hstd_real n) (hstd_J n) (hstd_pos n)]
              have : (n : ℂ) = ((r + 1 : ℕ) : ℂ) := by simpa using hcoef
              rw [this]
            | succ d1 =>
              cases d1 with
              | zero =>
                rw [altDualLefschetz_altLefschetz_one _ (hstd_real n) (hstd_J n) (hstd_pos n)]
                have : (n : ℂ) - 1 = ((r + 1 : ℕ) : ℂ) := by simpa using hcoef
                rw [this]
              | succ d' =>
                have hcomm := altDualLefschetz_altLefschetz_add_two (k := d')
                  (stdKahlerAltForm n) (hstd_real n) (hstd_J n) (hstd_pos n) γ₀
                have hpr0 : altDualLefschetz (stdKahlerAltForm n) d' γ₀ = 0 := by
                  simpa [altDomCast_rfl] using hγ₀_prim d' rfl
                rw [hpr0, map_zero, sub_zero] at hcomm
                rw [hcomm, hcoef]
          rw [hLγ]
          have h1 : altDualLefschetz (stdKahlerAltForm n) d α₀ = -a₃ :=
            eq_neg_of_add_eq_zero_left hpr_all.1
          rw [h1, ha₃_eq, neg_smul, neg_neg, sub_self]
        let P₄ : (Fin (n + 1) → ℂ) [⋀^Fin (d + 2)]→L[ℝ] ℂ :=
          liftForm n (d + 2) (altLefschetz (stdKahlerAltForm n) d γ₀) -
          ((r + 1 : ℕ) : ℂ) • altDomCast (by omega : 2 + d = d + 2)
            (altWedge (lastKahlerTwoForm n) (liftForm n d γ₀))
        have hdec4 : α = liftForm n (d + 2) β₀ +
            altDomCast (by omega : 1 + (d + 1) = d + 2)
              (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₁)) +
            altDomCast (by omega : 1 + (d + 1) = d + 2)
              (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₂)) + P₄ := by
          rw [hdec]
          have hα0_eq : liftForm n (d + 2) α₀ =
              liftForm n (d + 2) β₀ +
                liftForm n (d + 2) (altLefschetz (stdKahlerAltForm n) d γ₀) := by
            rw [← map_add]; congr 1; dsimp only [β₀]; abel
          have ha3_term : altDomCast (by omega : 2 + d = d + 2)
                (altWedge (lastKahlerTwoForm n) (liftForm n d a₃)) =
              -(((r + 1 : ℕ) : ℂ) • altDomCast (by omega : 2 + d = d + 2)
                (altWedge (lastKahlerTwoForm n) (liftForm n d γ₀))) := by
            rw [ha₃_eq, map_smul, altWedge_smul_right, altDomCast_smul_complex, neg_smul]
          rw [hα0_eq, ha3_term]
          dsimp only [P₄]
          abel
        have hP1 : altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
              (liftForm n (d + 2) β₀) =
            ((-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) *
              Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) *
              ((((n + 1) - (d + 2)).factorial : ℂ)⁻¹)) •
              altDomCast (by omega : (d + 2) + 2 * ((n + 1) - (d + 2)) = 2 * (n + 1) - (d + 2))
                (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) ((n + 1) - (d + 2))
                  (liftForm n (d + 2) β₀)) := by
          by_cases htop : d + 2 = n + 1
          · have hβ0 : β₀ = 0 := by
              have hcast : ∀ {a : ℕ} (ha : a = n + 1)
                  (μ : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
                  (∀ k', (heq : a = k' + 2) →
                    altDualLefschetz (stdKahlerAltForm n) k' (altDomCast heq μ) = 0) →
                  μ = 0 := by
                rintro _ rfl μ hμ
                exact eq_zero_of_deg_succ_dim_primitive μ hμ
              refine hcast htop β₀ fun k' heq ↦ ?_
              have hk' : k' = d := by omega
              subst hk'; simpa [altDomCast_rfl] using hβ₀_prim
            rw [hβ0, map_zero, map_zero, map_zero, map_zero, smul_zero]
          · have hbi_β₀ : pointwiseBidegreeProj n (d + 2) p β₀ = β₀ := by
              dsimp only [β₀]
              rw [map_sub]
              congr 1
              · dsimp only [α₀]; rw [pointwiseBidegreeProj_comp]; simp
              · by_cases hpr : 0 < p ∧ p ≤ d + 1
                · have hbi_γ : pointwiseBidegreeProj n d (p - 1) γ₀ = γ₀ := by
                    dsimp only [γ₀, a₃]; simp only [hpr, and_self, ↓reduceIte]
                    rw [pointwiseBidegreeProj_smul_complex, pointwiseBidegreeProj_comp]; simp
                  rw [pointwiseBidegreeProj_eq_self_iff hp]
                  intro z v
                  rw [altLefschetz_apply, altDomCast_apply]
                  have hωz : ∀ (z' : ℂ) (w : Fin 2 → Fin n → ℂ),
                      stdKahlerAltForm n (fun j ↦ z' • w j) =
                        z' ^ 1 * (star z') ^ 1 * stdKahlerAltForm n w := by
                    intro z' w
                    have hw : (fun j : Fin 2 ↦ z' • w j) = ![z' • w 0, z' • w 1] := by
                      funext j; fin_cases j <;> rfl
                    have hw0 : w = ![w 0, w 1] := by funext j; fin_cases j <;> rfl
                    rw [hw, hw0, stdKahlerAltForm_apply, stdKahlerAltForm_apply,
                      stdHermitianInner_smul_left, stdHermitianInner_smul_right]
                    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                    have hmul : z' * star z' = ((Complex.normSq z' : ℝ) : ℂ) := by
                      rw [Complex.star_def, Complex.mul_conj]
                    have hcomm : star z' * z' = ((Complex.normSq z' : ℝ) : ℂ) := by
                      rw [mul_comm, hmul]
                    rw [← mul_assoc, hcomm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                      zero_mul, add_zero, Complex.ofReal_mul, ← hmul]
                    ring
                  have hγz := (pointwiseBidegreeProj_eq_self_iff (by omega : p - 1 ≤ d) γ₀).mp hbi_γ
                  have hcomp :
                      ((fun j ↦ z • v j) ∘ finCongr (by omega : 2 + d = d + 2)) =
                      fun j ↦ z • (v ∘ finCongr (by omega : 2 + d = d + 2)) j := rfl
                  rw [hcomp, altWedge_z_smul _ _ hωz hγz (by omega) (by omega)]
                  have h1 : 1 + (p - 1) = p := by omega
                  have h2 : 2 + d - p = d + 2 - p := by omega
                  rw [h1, h2]; rfl
                · have hγ0 : γ₀ = 0 := by
                    dsimp only [γ₀, a₃]; simp [hpr]
                  rw [hγ0, map_zero, map_zero]
            exact hpiece1 hp (by omega : d + 2 ≤ n) β₀ hbi_β₀ fun k' heq ↦ by
              have hk' : k' = d := by omega
              subst hk'; simpa [altDomCast_rfl] using hβ₀_prim
        have hP2 : altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
              (altDomCast (by omega : 1 + (d + 1) = d + 2)
                (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₁))) =
            ((-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) *
              Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) *
              ((((n + 1) - (d + 2)).factorial : ℂ)⁻¹)) •
              altDomCast (by omega : (d + 2) + 2 * ((n + 1) - (d + 2)) = 2 * (n + 1) - (d + 2))
                (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) ((n + 1) - (d + 2))
                  (altDomCast (by omega : 1 + (d + 1) = d + 2)
                    (altWedge (dzForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₁)))) := by
          by_cases hp0 : 0 < p
          · exact hpiece2 (by omega) hp (by omega : d + 1 ≤ n) α₁
              (by
                dsimp only [α₁]; simp only [hp0, ↓reduceIte]
                rw [pointwiseBidegreeProj_comp]; simp)
              hpr_all.2.1
          · have hα1 : α₁ = 0 := by dsimp only [α₁]; simp [hp0]
            rw [hα1, map_zero, altWedge_zero_right_form, map_zero, map_zero, map_zero, map_zero,
              smul_zero]
        have hP3 : altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1))
              (altDomCast (by omega : 1 + (d + 1) = d + 2)
                (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₂))) =
            ((-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) *
              Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) *
              ((((n + 1) - (d + 2)).factorial : ℂ)⁻¹)) •
              altDomCast (by omega : (d + 2) + 2 * ((n + 1) - (d + 2)) = 2 * (n + 1) - (d + 2))
                (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) ((n + 1) - (d + 2))
                  (altDomCast (by omega : 1 + (d + 1) = d + 2)
                    (altWedge (dzBarForm (n + 1) (Fin.last n)) (liftForm n (d + 1) α₂)))) := by
          by_cases hpd : p ≤ d + 1
          · exact hpiece3 hpd (by omega : d + 1 ≤ n) α₂
              (by
                dsimp only [α₂]; simp only [hpd, ↓reduceIte]
                rw [pointwiseBidegreeProj_comp]; simp)
              hpr_all.2.2.1
          · have hα2 : α₂ = 0 := by dsimp only [α₂]; simp [hpd]
            rw [hα2, map_zero, altWedge_zero_right_form, map_zero, map_zero, map_zero, map_zero,
              smul_zero]
        have hP4 : altHodgeStar (by omega : d + 2 ≤ 2 * (n + 1)) (stdKahlerAltForm (n + 1)) P₄ =
            ((-1 : ℂ) ^ ((d + 2) * (d + 3) / 2) *
              Complex.I ^ (2 * (p : ℤ) - ((d + 2 : ℕ) : ℤ)) *
              ((((n + 1) - (d + 2)).factorial : ℂ)⁻¹)) •
              altDomCast (by omega : (d + 2) + 2 * ((n + 1) - (d + 2)) = 2 * (n + 1) - (d + 2))
                (altLefschetzPow (stdKahlerAltForm (n + 1)) (d + 2) ((n + 1) - (d + 2)) P₄) := by
          by_cases hpr : 0 < p ∧ p ≤ d + 1
          · have hbi_γ : pointwiseBidegreeProj n d (p - 1) γ₀ = γ₀ := by
              dsimp only [γ₀, a₃]; simp only [hpr, and_self, ↓reduceIte]
              rw [pointwiseBidegreeProj_smul_complex, pointwiseBidegreeProj_comp]; simp
            exact altHodgeStar_primitive_piece4 (by omega) hpr.2 (by omega) γ₀ hγ₀_prim
              (ih d (p - 1) (by omega) (by omega : d ≤ n) γ₀ hbi_γ hγ₀_prim)
          · have hγ0 : γ₀ = 0 := by dsimp only [γ₀, a₃]; simp [hpr]
            have hP4_0 : P₄ = 0 := by
              dsimp only [P₄]; rw [hγ0, map_zero, map_zero, map_zero, altWedge_zero_right_form,
                map_zero, smul_zero, sub_self]
            rw [hP4_0, map_zero, map_zero, map_zero, smul_zero]
        rw [hdec4, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
          smul_add, smul_add, smul_add, hP1, hP2, hP3, hP4]

/-- **GENERAL POINTWISE WEIL PRIMITIVE HODGE-STAR FORMULA**:
For EVERY real Kähler-positive `(1, 1)`-form `ω₀` on `ℂ^n`, EVERY `p ≤ k ≤ n`, and EVERY
primitive `(p, k - p)`-form `α`:
`⋆_{ω₀} α = (-1)^{k(k+1)/2} * i^{2p - k} * ((n - k)!)⁻¹ • L_{ω₀}^{n - k} α`! -/
theorem altHodgeStar_primitive {n k p : ℕ} (hp : p ≤ k) (hk : k ≤ n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (hbi : pointwiseBidegreeProj n k p α = α)
    (hprim : ∀ k', (heq : k = k' + 2) → altDualLefschetz ω₀ k' (altDomCast heq α) = 0) :
    altHodgeStar (by omega : k ≤ 2 * n) ω₀ α =
      ((-1 : ℂ) ^ (k * (k + 1) / 2) *
        Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
        (((n - k).factorial : ℂ)⁻¹)) •
        altDomCast (by omega : k + 2 * (n - k) = 2 * n - k)
          (altLefschetzPow ω₀ k (n - k) α) := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := by
    intro h0
    have h1 := congrArg LinearMap.det (T.restrictScalars ℝ).comp_symm
    change LinearMap.det (TR.toLinearMap.comp (T.symm.restrictScalars ℝ).toLinearMap) =
      LinearMap.det LinearMap.id at h1
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  apply alt_eq_of_compCLM_equiv T
  rw [← altHodgeStar_compCLM (by omega : k ≤ 2 * n) ω₀ hG₀ TR hI hTR_det, hT]
  have hbiT : pointwiseBidegreeProj n k p (α.compContinuousLinearMap TR) =
      α.compContinuousLinearMap TR := by
    rw [← pointwiseBidegreeProj_compCLM α TR hI, hbi]
  have hprimT : ∀ k', (heq : k = k' + 2) →
      altDualLefschetz (stdKahlerAltForm n) k'
        (altDomCast heq (α.compContinuousLinearMap TR)) = 0 := by
    intro k' heq
    rw [← hT, ← altDomCast_compCLM, altDualLefschetz_compCLM ω₀ hG₀ TR hI hTR_det, hprim k' heq]
    ext v; rfl
  rw [altHodgeStar_primitive_stdKahler n k p hp hk _ hbiT hprimT, ← hT, altLefschetzPow_compCLM,
    ← altDomCast_compCLM]
  ext v; rfl

/-- **GLOBAL `C^∞` WEIL PRIMITIVE HODGE-STAR FORMULA**:
On EVERY Kähler manifold `(M, g)` of complex dimension `n`, for EVERY `p ≤ k ≤ n` and EVERY
primitive `(p, k - p)`-form `α ∈ Ω^{p, k - p}_{C^∞}(M)` (`Λ α = 0`):
`⋆ α = (-1)^{k(k+1)/2} * i^{2p - k} * ((n - k)!)⁻¹ • L^{n - k} α`! -/
theorem cinfHodgeStar_primitive {n k p : ℕ} (hp : p ≤ k) (hk : k ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    {α : CInfDifferentialForm n M k}
    (hbi : α ∈ CInfBidegreeForms n M k p)
    (hprim : ∀ k', (heq : k = k' + 2) →
      cinfDualLefschetz g k' (CInfDifferentialForm.castDeg heq α) = 0) :
    cinfHodgeStar g k α =
      ((-1 : ℂ) ^ (k * (k + 1) / 2) *
        Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
        (((n - k).factorial : ℂ)⁻¹)) •
        CInfDifferentialForm.castDeg (by omega : k + 2 * (n - k) = 2 * n - k)
          (cinfLefschetzPow g k (n - k) α) := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfHodgeStar_inChart_of_mem (by omega : k ≤ 2 * n) g α e he hw,
      CInfDifferentialForm.inChart_smul, CInfDifferentialForm.inChart_castDeg,
      cinfLefschetzPow_inChart]
    have hbi_w : pointwiseBidegreeProj n k p (α.inChart e he w) = α.inChart e he w :=
      congrArg (fun f : CInfDifferentialForm n M k ↦ f.inChart e he w)
        (mem_cinfBidegreeForms_iff_proj_eq.mp hbi)
    have hprim_w : ∀ k', (heq : k = k' + 2) →
        altDualLefschetz (g.kahlerForm.inChart e he w) k'
          (altDomCast heq (α.inChart e he w)) = 0 := by
      intro k' heq
      have h1 := congrArg (fun f : CInfDifferentialForm n M k' ↦ f.inChart e he w) (hprim k' heq)
      rwa [cinfDualLefschetz_inChart_of_mem g _ e he hw, CInfDifferentialForm.inChart_castDeg] at h1
    exact altHodgeStar_primitive hp hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
      (α.inChart e he w) hbi_w hprim_w
  · rw [(cinfHodgeStar g k α).zero_outside e he w hw, CInfDifferentialForm.inChart_smul,
      (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw, smul_zero]

end WeilPrimitiveStarFormula

-- === SECTION 5: Hodge–Riemann Bilinear Relations, Polarized Hodge Structures, and Semisimplicity ===

section HodgeRiemannAndPolarization

-- === 5A: Associativity/Graded-Commutativity Laws for Rational Cup Product ===

/-- Associativity of the global `C^∞` wedge product on any complex manifold `M`. -/
lemma cinfWedge_assoc {n p q r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q)
    (γ : CInfDifferentialForm n M r) :
    CInfDifferentialForm.castDeg (Nat.add_assoc p q r)
        (cinfWedge n M (p + q) r (cinfWedge n M p q α β) γ) =
      cinfWedge n M p (q + r) α (cinfWedge n M q r β γ) := by
  apply CInfDifferentialForm.ext; intro e he w
  rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, cinfWedge_inChart,
    cinfWedge_inChart, cinfWedge_inChart]
  exact altWedge_assoc _ _ _

/-- Associativity of the wedge product on `C^∞` de Rham cohomology. -/
theorem cinfDeRhamWedge_assoc {n p q r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (x : CInfDeRhamCohomology n M p) (y : CInfDeRhamCohomology n M q)
    (z : CInfDeRhamCohomology n M r) :
    cinfDeRhamCastDeg (Nat.add_assoc p q r)
        (cinfDeRhamWedge n M (p + q) r (cinfDeRhamWedge n M p q x y) z) =
      cinfDeRhamWedge n M p (q + r) x (cinfDeRhamWedge n M q r y z) := by
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨⟨γ, hγ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hα' : cinfExtDeriv n M p α = 0 := hα
  have hβ' : cinfExtDeriv n M q β = 0 := hβ
  have hγ' : cinfExtDeriv n M r γ = 0 := hγ
  change cinfDeRhamCastDeg (Nat.add_assoc p q r)
      (cinfDeRhamWedge n M (p + q) r
        (cinfDeRhamWedge n M p q (cinfDeRhamClass α hα') (cinfDeRhamClass β hβ'))
        (cinfDeRhamClass γ hγ')) =
    cinfDeRhamWedge n M p (q + r) (cinfDeRhamClass α hα')
      (cinfDeRhamWedge n M q r (cinfDeRhamClass β hβ') (cinfDeRhamClass γ hγ'))
  rw [cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamWedge_cinfDeRhamClass,
    cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamWedge_cinfDeRhamClass,
    cinfDeRhamCastDeg_cinfDeRhamClass]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cinfWedge_assoc α β γ

/-- Helper: `smoothProjective_deRhamIso` commutes with degree casts. -/
lemma smoothProjective_deRhamIso_cast
    {X : Scheme.{u}} {d a b : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (hab : a = b)
    (z : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      CInfDeRhamCohomology d (ComplexPoints toSpecC) a) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) b (cinfDeRhamCastDeg hab z) =
      LinearMap.baseChange ℂ (cohomCast hab)
        (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) a z) := by
  subst hab
  change smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) a z =
    LinearMap.baseChange ℂ LinearMap.id _
  rw [LinearMap.baseChange_id]; rfl

/-- **Graded Commutativity of Rational Singular Cup Product on Smooth Projective Varieties**:
`y ⌣ x = (-1)^{p * q} • (x ⌣ y)`! -/
theorem smoothProjective_cup_comm
    {X : Scheme.{u}} {d p q : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) p)
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) q) :
    cohomCast (Nat.add_comm q p)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) q p y x) =
      ((-1 : ℚ) ^ (p * q)) •
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) p q x y := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  apply complexificationMap_injective
  let ux := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p).symm
    (complexificationMap _ x)
  let uy := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q).symm
    (complexificationMap _ y)
  have hux : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p ux =
      complexificationMap _ x :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p).apply_symm_apply _
  have huy : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q uy =
      complexificationMap _ y :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q).apply_symm_apply _
  have hcomm := congrArg (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (p + q))
    (cinfDeRhamWedge_comm ux uy)
  rw [smoothProjective_deRhamIso_cast (Nat.add_comm q p),
    smoothProjective_deRhamIso_wedge_eq_cup (d := d),
    LinearEquiv.map_smul,
    smoothProjective_deRhamIso_wedge_eq_cup (d := d), hux, huy,
    complexSingularCupProduct_complexificationMap,
    complexSingularCupProduct_complexificationMap] at hcomm
  have hLHS :
      LinearMap.baseChange ℂ (cohomCast (Nat.add_comm q p))
          (complexificationMap _ (rationalSingularCupProduct (TopCat.of M) q p y x)) =
        complexificationMap _
          (cohomCast (Nat.add_comm q p) (rationalSingularCupProduct (TopCat.of M) q p y x)) := rfl
  have hRHS :
      ((-1 : ℂ) ^ (p * q)) •
          complexificationMap _ (rationalSingularCupProduct (TopCat.of M) p q x y) =
        complexificationMap _
          (((-1 : ℚ) ^ (p * q)) • rationalSingularCupProduct (TopCat.of M) p q x y) := by
    change ((-1 : ℂ) ^ (p * q)) • ((1 : ℂ) ⊗ₜ[ℚ] _) = (1 : ℂ) ⊗ₜ[ℚ] (((-1 : ℚ) ^ (p * q)) • _)
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1; simp [Algebra.smul_def]
  rw [← hLHS, ← hRHS]
  exact hcomm

/-- **Associativity of Rational Singular Cup Product on Smooth Projective Varieties**:
`(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)`! -/
theorem smoothProjective_cup_assoc
    {X : Scheme.{u}} {d p q r : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) p)
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) q)
    (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) r) :
    cohomCast (Nat.add_assoc p q r)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (p + q) r
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) p q x y) z) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) p (q + r) x
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) q r y z) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  apply complexificationMap_injective
  let ux := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p).symm
    (complexificationMap _ x)
  let uy := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q).symm
    (complexificationMap _ y)
  let uz := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) r).symm
    (complexificationMap _ z)
  have hux : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p ux =
      complexificationMap _ x :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) p).apply_symm_apply _
  have huy : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q uy =
      complexificationMap _ y :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) q).apply_symm_apply _
  have huz : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) r uz =
      complexificationMap _ z :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) r).apply_symm_apply _
  have hassoc := congrArg
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (p + (q + r)))
    (cinfDeRhamWedge_assoc ux uy uz)
  rw [smoothProjective_deRhamIso_cast (Nat.add_assoc p q r),
    smoothProjective_deRhamIso_wedge_eq_cup (d := d),
    smoothProjective_deRhamIso_wedge_eq_cup (d := d),
    smoothProjective_deRhamIso_wedge_eq_cup (d := d),
    smoothProjective_deRhamIso_wedge_eq_cup (d := d), hux, huy, huz,
    complexSingularCupProduct_complexificationMap,
    complexSingularCupProduct_complexificationMap,
    complexSingularCupProduct_complexificationMap,
    complexSingularCupProduct_complexificationMap] at hassoc
  exact hassoc

/-- Helper: cup product with `cohomCast` on the left. -/
private lemma rationalSingularCupProduct_cohomCast_left {T : TopCat.{u}} {p₁ p₂ q : ℕ}
    (hp : p₁ = p₂) (x : RationalSingularCohomology T p₁)
    (y : RationalSingularCohomology T q) :
    rationalSingularCupProduct T p₂ q (cohomCast hp x) y =
      cohomCast (by omega : p₁ + q = p₂ + q) (rationalSingularCupProduct T p₁ q x y) := by
  subst hp; rfl

/-- Helper: cup product with `cohomCast` on the right. -/
private lemma rationalSingularCupProduct_cohomCast_right {T : TopCat.{u}} {p q₁ q₂ : ℕ}
    (hq : q₁ = q₂) (x : RationalSingularCohomology T p)
    (y : RationalSingularCohomology T q₁) :
    rationalSingularCupProduct T p q₂ x (cohomCast hq y) =
      cohomCast (by omega : p + q₁ = p + q₂) (rationalSingularCupProduct T p q₁ x y) := by
  subst hq; rfl

/-- **Self-Adjointness of `L_e` Under Cup Product**:
`(L_e x) ⌣ y = x ⌣ (L_e y)` (up to `cohomCast`)! -/
lemma smoothProjective_cup_lefschetzOp_symm
    {X : Scheme.{u}} {d p q : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) p)
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) q) :
    cohomCast (by omega : (p + 2) + q = p + (q + 2))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (p + 2) q
          (e.canonicalLefschetzOpGeneral p x) y) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) p (q + 2) x
        (e.canonicalLefschetzOpGeneral q y) := by
  have h1 := smoothProjective_cup_assoc (d := d) (toSpecC := toSpecC) x e.hyperplaneClass y
  have hcomm := smoothProjective_cup_comm (d := d) (toSpecC := toSpecC) y e.hyperplaneClass
  have hev : Even (q * 2) := ⟨q, by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  have hhy : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 2 q
      e.hyperplaneClass y =
      cohomCast (Nat.add_comm q 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) q 2 y
          e.hyperplaneClass) := by
    have h2 := congrArg (cohomCast (Nat.add_comm q 2)) hcomm
    rw [cohomCast_comp] at h2
    exact h2
  have h2 := congrArg (cohomCast (by omega : p + (2 + q) = p + (q + 2))) h1
  rw [cohomCast_comp] at h2
  change cohomCast (by omega : (p + 2) + q = p + (q + 2))
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (p + 2) q
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) p 2 x
          e.hyperplaneClass) y) = _
  rw [h2, hhy, rationalSingularCupProduct_cohomCast_right, cohomCast_comp]
  rfl

/-- **Parity Symmetry of the Iterated Lefschetz Cup Pairing**:
`x ⌣ (L_e^r y) = (-1)^k • (y ⌣ (L_e^r x))` for all `x, y ∈ H^k_sing(X(ℂ), ℚ)`! -/
theorem smoothProjective_cup_lefschetzPow_symm
    {X : Scheme.{u}} {d k r : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC)
    (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k (k + 2 * r) x
        (e.canonicalLefschetzPowGeneral k r y) =
      ((-1 : ℚ) ^ k) •
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k (k + 2 * r) y
          (e.canonicalLefschetzPowGeneral k r x) := by
  have hmove : ∀ (s : ℕ) (a b : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k),
      cohomCast (by omega : (k + 2 * s) + k = k + (k + 2 * s))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (k + 2 * s) k
          (e.canonicalLefschetzPowGeneral k s a) b) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k (k + 2 * s) a
        (e.canonicalLefschetzPowGeneral k s b) := by
    intro s
    induction s with
    | zero => intro a b; rfl
    | succ s ih =>
      intro a b
      change cohomCast (by omega : (k + 2 * s + 2) + k = k + (k + 2 * (s + 1)))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (k + 2 * s + 2) k
            (e.canonicalLefschetzOpGeneral (k + 2 * s)
              (e.canonicalLefschetzPowGeneral k s a)) b) = _
      have hstep := smoothProjective_cup_lefschetzOp_symm (d := d) e
        (e.canonicalLefschetzPowGeneral k s a) b
      have hstep' := congrArg (cohomCast (by omega : (k + 2 * s) + (k + 2) = k + (k + 2 * (s + 1))))
        hstep
      rw [cohomCast_comp] at hstep'
      rw [hstep']
      have hcomm1 := smoothProjective_cup_assoc (d := d) (toSpecC := toSpecC)
        (e.canonicalLefschetzPowGeneral k s a) b e.hyperplaneClass
      have hcomm1' := congrArg
        (cohomCast (by omega : (k + 2 * s) + (k + 2) = k + (k + 2 * (s + 1)))) hcomm1
      change cohomCast (by omega : (k + 2 * s) + (k + 2) = k + (k + 2 * (s + 1)))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (k + 2 * s) (k + 2)
            (e.canonicalLefschetzPowGeneral k s a)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k 2 b
              e.hyperplaneClass)) = _
      rw [← hcomm1', cohomCast_comp]
      have hcast_l := rationalSingularCupProduct_cohomCast_left
        (by omega : (k + 2 * s) + k = k + (k + 2 * s))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (k + 2 * s) k
          (e.canonicalLefschetzPowGeneral k s a) b) e.hyperplaneClass
      have hcast_l' := congrArg
        (cohomCast (by omega : (k + (k + 2 * s)) + 2 = k + (k + 2 * (s + 1)))) hcast_l
      rw [cohomCast_comp] at hcast_l'
      rw [← hcast_l', ih a b]
      have hassoc2 := smoothProjective_cup_assoc (d := d) (toSpecC := toSpecC)
        a (e.canonicalLefschetzPowGeneral k s b) e.hyperplaneClass
      exact hassoc2
  have hc := smoothProjective_cup_comm (d := d) (toSpecC := toSpecC)
    x (e.canonicalLefschetzPowGeneral k r y)
  have hparity : (-1 : ℚ) ^ (k * (k + 2 * r)) = (-1 : ℚ) ^ k := by
    have hev : Even (k * (k + 2 * r) + k) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 2 * r) + m, by ring⟩
      · exact ⟨(2 * m + 1) * (m + r + 1), by ring⟩
    have hprod : (-1 : ℚ) ^ (k * (k + 2 * r)) * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add]; exact hev.neg_one_pow
    have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℚ) ^ (k * (k + 2 * r))
        = (-1 : ℚ) ^ (k * (k + 2 * r)) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [hsq, mul_one]
      _ = ((-1 : ℚ) ^ (k * (k + 2 * r)) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
      _ = (-1 : ℚ) ^ k := by rw [hprod, one_mul]
  rw [hparity] at hc
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hc' := congrArg (fun u ↦ ((-1 : ℚ) ^ k) • u) hc
  rw [smul_smul, hsq, one_smul] at hc'
  rw [← hc', hmove r y x]

/-- **Parity Symmetry of the Top Trace Primitive Form**:
`traceTop (x ⌣ L_e^{d - k} y) = (-1)^k * traceTop (y ⌣ L_e^{d - k} x)` for `k ≤ d`. -/
theorem smoothProjective_traceTop_cup_lefschetzPow_symm
    {X : Scheme.{u}} {d k : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (hk : k ≤ d)
    (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :
    smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
        (cohomCast (by omega : k + (k + 2 * (d - k)) = 2 * d)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k (k + 2 * (d - k)) x
            (e.canonicalLefschetzPowGeneral k (d - k) y))) =
      (-1 : ℚ) ^ k *
        smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
          (cohomCast (by omega : k + (k + 2 * (d - k)) = 2 * d)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k (k + 2 * (d - k)) y
              (e.canonicalLefschetzPowGeneral k (d - k) x))) := by
  rw [smoothProjective_cup_lefschetzPow_symm (d := d) e x y, map_smul, map_smul, smul_eq_mul]

-- === 5B: Pure Hodge Structure of a Hodge Substructure & Polarization Constructors ===

/-- Helper: `LinearMap.baseChange ℂ W.subtype` is injective for any `ℚ`-subspace `W ≤ V`. -/
lemma baseChange_subtype_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) :
    Function.Injective (LinearMap.baseChange ℂ W.subtype) := by
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  intro x y hxy
  have h1 := congrArg (LinearMap.baseChange ℂ r) hxy
  have hcomp : (LinearMap.baseChange ℂ r).comp (LinearMap.baseChange ℂ W.subtype) =
      LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  have hx := LinearMap.congr_fun hcomp x
  have hy := LinearMap.congr_fun hcomp y
  simpa [LinearMap.comp_apply] using hx.symm.trans (h1.trans hy)

/-- Helper: the range of `LinearMap.baseChange ℂ W.subtype` equals `complexifySubmodule W`. -/
lemma range_baseChange_subtype_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) :
    LinearMap.range (LinearMap.baseChange ℂ W.subtype) = complexifySubmodule W := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul z w =>
      change z ⊗ₜ[ℚ] w.val ∈ complexifySubmodule W
      exact tmul_mem_complexifySubmodule z w.prop
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · rw [complexifySubmodule, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] ⟨w, hw⟩, rfl⟩

/-- Helper: `LinearMap.baseChange ℂ f` commutes with `complexificationConj`. -/
lemma baseChange_comm_complexificationConj {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (f : V₁ →ₗ[ℚ] V₂) (u : Complexification V₁) :
    LinearMap.baseChange ℂ f (complexificationConj V₁ u) =
      complexificationConj V₂ (LinearMap.baseChange ℂ f u) := by
  induction u using TensorProduct.inductionOn with
  | tmul z v => rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Every `HodgeSubstructure W` of a pure `ℚ`-Hodge structure `V` of weight `k` inherits a
canonical `PureHodgeStructure k` structure on `W.toSubmodule`! -/
def _root_.HodgeConjecture.HodgeSubstructure.toPureHodgeStructure {k : ℤ} {V : PureHodgeStructure k}
    (W : HodgeSubstructure V) : PureHodgeStructure k where
  carrier := W.toSubmodule
  hodgePiece p := (V.hodgePiece p).comap (LinearMap.baseChange ℂ W.toSubmodule.subtype)
  isInternal := by
    let ι := LinearMap.baseChange ℂ W.toSubmodule.subtype
    have hinj := baseChange_subtype_injective W.toSubmodule
    have hint := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro p
      rw [Submodule.disjoint_def]
      intro u hu1 hu2
      have h1 : ι u ∈ V.hodgePiece p := hu1
      have hle : (⨆ (q : ℤ) (_ : q ≠ p), (V.hodgePiece q).comap ι).map ι ≤
          ⨆ (q : ℤ) (_ : q ≠ p), V.hodgePiece q := by
        rw [Submodule.map_iSup]
        refine iSup_le fun q ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hqp ↦ le_iSup₂_of_le q hqp (Submodule.map_comap_le ι (V.hodgePiece q))
      have h2 : ι u ∈ ⨆ (q : ℤ) (_ : q ≠ p), V.hodgePiece q := hle ⟨u, hu2, rfl⟩
      have h0 : ι u = 0 := (Submodule.disjoint_def.mp (hint.1 p)) (ι u) h1 h2
      exact hinj (h0.trans (map_zero ι).symm)
    · rw [eq_top_iff]
      intro u _
      classical
      have hu_mem : ι u ∈ complexifySubmodule W.toSubmodule := by
        rw [← range_baseChange_subtype_eq]; exact ⟨u, rfl⟩
      let d := DirectSum.decompose V.hodgePiece (ι u)
      have hsum : ι u = ∑ p ∈ d.support, (d p : Complexification V.carrier) :=
        (DirectSum.sum_support_decompose V.hodgePiece (ι u)).symm
      have hpre : ∀ p : ℤ, ∃ u_p : Complexification W.toSubmodule,
          ι u_p = (d p : Complexification V.carrier) ∧ u_p ∈ (V.hodgePiece p).comap ι := by
        intro p
        have hp_mem : (d p : Complexification V.carrier) ∈ LinearMap.range ι := by
          rw [range_baseChange_subtype_eq]; exact W.hodge_decomp (ι u) hu_mem p
        obtain ⟨u_p, hu_p⟩ := hp_mem
        exact ⟨u_p, hu_p, by rw [Submodule.mem_comap, hu_p]; exact (d p).prop⟩
      choose u_p hu_p_eq hu_p_mem using hpre
      have hu_eq : u = ∑ p ∈ d.support, u_p p := by
        apply hinj
        rw [map_sum, hsum]
        exact Finset.sum_congr rfl fun p _ ↦ (hu_p_eq p).symm
      rw [hu_eq]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p (hu_p_mem p)
  hodgeSymmetry := by
    intro p u hu
    rw [Submodule.mem_comap, baseChange_comm_complexificationConj]
    exact V.hodgeSymmetry p _ hu

/-- Inclusion of a `HodgeSubstructure` commutes with the Weil operator `C`. -/
lemma _root_.HodgeConjecture.HodgeSubstructure.baseChange_subtype_weilOperator {k : ℤ}
    {V : PureHodgeStructure k} (W : HodgeSubstructure V) (u : Complexification W.toSubmodule) :
    LinearMap.baseChange ℂ W.toSubmodule.subtype (W.toPureHodgeStructure.weilOperator u) =
      V.weilOperator (LinearMap.baseChange ℂ W.toSubmodule.subtype u) := by
  classical
  have _ : DirectSum.Decomposition W.toPureHodgeStructure.hodgePiece :=
    W.toPureHodgeStructure.instDecomposition
  let ι : Complexification W.toPureHodgeStructure.carrier →ₗ[ℂ] Complexification V.carrier :=
    LinearMap.baseChange ℂ W.toSubmodule.subtype
  let u' : Complexification W.toPureHodgeStructure.carrier := u
  let d := DirectSum.decompose W.toPureHodgeStructure.hodgePiece u'
  have hsum : u' = ∑ p ∈ d.support, (d p : Complexification W.toPureHodgeStructure.carrier) :=
    (DirectSum.sum_support_decompose W.toPureHodgeStructure.hodgePiece u').symm
  change ι (W.toPureHodgeStructure.weilOperator u') = V.weilOperator (ι u')
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : (d p : Complexification W.toPureHodgeStructure.carrier) ∈
      W.toPureHodgeStructure.hodgePiece p := (d p).prop
  rw [W.toPureHodgeStructure.weilOperator_apply_of_mem hp, map_smul,
    V.weilOperator_apply_of_mem
      (show ι (d p : Complexification W.toPureHodgeStructure.carrier) ∈ V.hodgePiece p from hp)]

/-- **Polarization Transfer Across a Hodge-Shifting `ℚ`-Linear Equivalence**:
transports a `Polarization V₁` across `φ : V₁.carrier ≃ₗ[ℚ] V₂.carrier` whenever `k₂ = k₁ + 2s`
and `φ` maps `H^{p, k₁ - p}` into `H^{p + s, k₂ - (p + s)}`! -/
def Polarization.ofHodgeShiftEquiv {k₁ k₂ : ℤ} {V₁ : PureHodgeStructure k₁}
    {V₂ : PureHodgeStructure k₂} (s : ℤ) (hshift : k₂ = k₁ + 2 * s)
    (φ : V₁.carrier ≃ₗ[ℚ] V₂.carrier)
    (hφ : ∀ (p : ℤ) (u : Complexification V₁.carrier),
      u ∈ V₁.hodgePiece p → LinearMap.baseChange ℂ φ.toLinearMap u ∈ V₂.hodgePiece (p + s))
    (P₁ : Polarization V₁) : Polarization V₂ :=
  let Φ : Complexification V₁.carrier ≃ₗ[ℂ] Complexification V₂.carrier :=
    LinearEquiv.baseChange ℚ ℂ V₁.carrier V₂.carrier φ
  have hΦ_symm_piece : ∀ (r : ℤ) (v : Complexification V₂.carrier),
      v ∈ V₂.hodgePiece r → Φ.symm v ∈ V₁.hodgePiece (r - s) := by
    intro r v hv
    classical
    let d := DirectSum.decompose V₁.hodgePiece (Φ.symm v)
    have hsum : Φ.symm v = ∑ p ∈ d.support, (d p : Complexification V₁.carrier) :=
      (DirectSum.sum_support_decompose V₁.hodgePiece (Φ.symm v)).symm
    have hmap_sum : v = ∑ p ∈ d.support, Φ (d p : Complexification V₁.carrier) := by
      have h1 := congrArg Φ hsum
      rwa [Φ.apply_symm_apply, map_sum] at h1
    have hdec_v : ∀ p ∈ d.support, p ≠ r - s → (d p : Complexification V₁.carrier) = 0 := by
      intro p hp hne
      have hpiece : ∀ q : ℤ, Φ (d q : Complexification V₁.carrier) ∈
          V₂.hodgePiece (q + s) := fun q ↦ hφ q _ (d q).prop
      have hdec_eq : DirectSum.decompose V₂.hodgePiece v =
          ∑ q ∈ d.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (q + s)
            ⟨Φ (d q : Complexification V₁.carrier), hpiece q⟩ := by
        change DirectSum.decomposeLinearEquiv V₂.hodgePiece v = _
        rw [hmap_sum, map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ DirectSum.decompose_of_mem V₂.hodgePiece (hpiece q)
      have hdec_r : DirectSum.decompose V₂.hodgePiece v =
          DirectSum.of (fun t ↦ V₂.hodgePiece t) r ⟨v, hv⟩ :=
        DirectSum.decompose_of_mem V₂.hodgePiece hv
      have hcomp := congrArg (fun f ↦ (f (p + s)).val) (hdec_r.symm.trans hdec_eq)
      have hne' : p + s ≠ r := by omega
      rw [DirectSum.of_eq_of_ne _ _ _ hne'] at hcomp
      have hsum_comp :
          ((∑ q ∈ d.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (q + s)
            ⟨Φ (d q : Complexification V₁.carrier), hpiece q⟩) (p + s)).val =
          Φ (d p : Complexification V₁.carrier) := by
        have h1 : (∑ q ∈ d.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (q + s)
            ⟨Φ (d q : Complexification V₁.carrier), hpiece q⟩) (p + s) =
            ∑ q ∈ d.support, (DirectSum.of (fun t ↦ V₂.hodgePiece t) (q + s)
              ⟨Φ (d q : Complexification V₁.carrier), hpiece q⟩) (p + s) := by
          change DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) (p + s) _ = _
          exact map_sum (DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) (p + s)) _ _
        rw [h1, Submodule.coe_sum, Finset.sum_eq_single p]
        · rw [DirectSum.of_eq_same]
        · intro q _ hqp
          have hqne : p + s ≠ q + s := by omega
          rw [DirectSum.of_eq_of_ne _ _ _ hqne]; rfl
        · intro hnot; exact (hnot hp).elim
      rw [hsum_comp] at hcomp
      exact Φ.injective (hcomp.symm.trans Φ.map_zero.symm)
    rw [hsum]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    by_cases heq : p = r - s
    · subst heq; exact (d (r - s)).prop
    · rw [hdec_v p hp heq]; exact Submodule.zero_mem _
  have hΦ_symm_weil : ∀ v : Complexification V₂.carrier,
      Φ.symm (V₂.weilOperator v) = V₁.weilOperator (Φ.symm v) := by
    intro v
    classical
    let d := DirectSum.decompose V₂.hodgePiece v
    have hsum : v = ∑ r ∈ d.support, (d r : Complexification V₂.carrier) :=
      (DirectSum.sum_support_decompose V₂.hodgePiece v).symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [V₂.weilOperator_apply_of_mem (d r).prop, map_smul,
      V₁.weilOperator_apply_of_mem (hΦ_symm_piece r _ (d r).prop)]
    congr 2; omega
  have hΦ_symm_conj : ∀ v : Complexification V₂.carrier,
      Φ.symm (complexificationConj V₂.carrier v) = complexificationConj V₁.carrier (Φ.symm v) :=
    fun v ↦ baseChange_comm_complexificationConj φ.symm.toLinearMap v
  let Q₂ : LinearMap.BilinForm ℚ V₂.carrier := P₁.form.comp φ.symm.toLinearMap φ.symm.toLinearMap
  have hQ₂_C : ∀ u v : Complexification V₂.carrier,
      complexifyBilinForm Q₂ u v = complexifyBilinForm P₁.form (Φ.symm u) (Φ.symm v) := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
    | tmul c₁ x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
      | tmul c₂ y =>
        have hs1 : Φ.symm (c₁ ⊗ₜ[ℚ] x) = c₁ ⊗ₜ[ℚ] φ.symm x := rfl
        have hs2 : Φ.symm (c₂ ⊗ₜ[ℚ] y) = c₂ ⊗ₜ[ℚ] φ.symm y := rfl
        rw [hs1, hs2, complexifyBilinForm_tmul, complexifyBilinForm_tmul]
        rfl
  { form := Q₂
    parity_symm := fun x y ↦ by
      have hp := P₁.parity_symm (φ.symm x) (φ.symm y)
      have hpow : (-1 : ℚ) ^ k₂ = (-1 : ℚ) ^ k₁ := by
        rw [hshift, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul]
        norm_num
      change P₁.form (φ.symm x) (φ.symm y) = (-1 : ℚ) ^ k₂ * P₁.form (φ.symm y) (φ.symm x)
      rw [hpow]; exact hp
    hodgeRiemann_ortho := fun p r hpr u hu v hv ↦ by
      rw [hQ₂_C]
      exact P₁.hodgeRiemann_ortho (p - s) (r - s) (by omega) _ (hΦ_symm_piece p u hu)
        _ (hΦ_symm_piece r v hv)
    hodgeRiemann_pos := fun u hu ↦ by
      rw [hQ₂_C, hΦ_symm_weil, hΦ_symm_conj]
      exact P₁.hodgeRiemann_pos (Φ.symm u) fun h0 ↦
        hu (Φ.symm.injective (h0.trans (map_zero _).symm)) }

/-- **Orthogonal Direct Sum of Polarizations on Complementary Hodge Substructures**:
if `V = W₁ ⊕ W₂` as `HodgeSubstructure`s and `P₁, P₂` polarize `W₁, W₂`, then `P₁ ⊕ P₂`
polarizes `V`! -/
def Polarization.ofIsComplHodgeSubstructures {k : ℤ} {V : PureHodgeStructure k}
    (W₁ W₂ : HodgeSubstructure V) (hcompl : IsCompl W₁.toSubmodule W₂.toSubmodule)
    (P₁ : Polarization W₁.toPureHodgeStructure) (P₂ : Polarization W₂.toPureHodgeStructure) :
    Polarization V :=
  let π₁ : V.carrier →ₗ[ℚ] W₁.toPureHodgeStructure.carrier :=
    Submodule.projectionOnto W₁.toSubmodule W₂.toSubmodule hcompl
  let π₂ : V.carrier →ₗ[ℚ] W₂.toPureHodgeStructure.carrier :=
    Submodule.projectionOnto W₂.toSubmodule W₁.toSubmodule hcompl.symm
  let ι₁ : Complexification W₁.toPureHodgeStructure.carrier →ₗ[ℂ] Complexification V.carrier :=
    LinearMap.baseChange ℂ W₁.toSubmodule.subtype
  let ι₂ : Complexification W₂.toPureHodgeStructure.carrier →ₗ[ℂ] Complexification V.carrier :=
    LinearMap.baseChange ℂ W₂.toSubmodule.subtype
  let pr₁ : Complexification V.carrier →ₗ[ℂ] Complexification W₁.toPureHodgeStructure.carrier :=
    LinearMap.baseChange ℂ π₁
  let pr₂ : Complexification V.carrier →ₗ[ℂ] Complexification W₂.toPureHodgeStructure.carrier :=
    LinearMap.baseChange ℂ π₂
  have hsum_rat : ∀ x : V.carrier,
      (W₁.toSubmodule.subtype (π₁ x)) + (W₂.toSubmodule.subtype (π₂ x)) = x := fun x ↦
    LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hcompl) x
  have hsum_C : ∀ u : Complexification V.carrier, ι₁ (pr₁ u) + ι₂ (pr₂ u) = u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      change c ⊗ₜ[ℚ] (W₁.toSubmodule.subtype (π₁ x)) +
        c ⊗ₜ[ℚ] (W₂.toSubmodule.subtype (π₂ x)) = c ⊗ₜ[ℚ] x
      rw [← TensorProduct.tmul_add, hsum_rat]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add]
      calc ι₁ (pr₁ a) + ι₁ (pr₁ b) + (ι₂ (pr₂ a) + ι₂ (pr₂ b))
          = (ι₁ (pr₁ a) + ι₂ (pr₂ a)) + (ι₁ (pr₁ b) + ι₂ (pr₂ b)) := by abel
        _ = a + b := by rw [ha, hb]
  have hdisj_C : Disjoint (complexifySubmodule W₁.toSubmodule)
      (complexifySubmodule W₂.toSubmodule) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hbot : x ∈ complexifySubmodule (⊥ : Submodule ℚ V.carrier) := by
      rw [mem_complexifySubmodule_iff_forall_retract] at hx1 hx2 ⊢
      intro π
      rw [Submodule.mem_bot]
      exact (Submodule.disjoint_def.mp hcompl.disjoint) _ (hx1 π) (hx2 π)
    have hcb : complexifySubmodule (⊥ : Submodule ℚ V.carrier) = ⊥ := by
      rw [eq_bot_iff, complexifySubmodule, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hv ⊢
      subst hv; simp
    rwa [hcb, Submodule.mem_bot] at hbot
  have hpr_piece : ∀ (p : ℤ) (u : Complexification V.carrier), u ∈ V.hodgePiece p →
      pr₁ u ∈ W₁.toPureHodgeStructure.hodgePiece p ∧
      pr₂ u ∈ W₂.toPureHodgeStructure.hodgePiece p := by
    intro p u hu
    classical
    let d₁ := DirectSum.decompose V.hodgePiece (ι₁ (pr₁ u))
    let d₂ := DirectSum.decompose V.hodgePiece (ι₂ (pr₂ u))
    have h1_mem : ι₁ (pr₁ u) ∈ complexifySubmodule W₁.toSubmodule := by
      rw [← range_baseChange_subtype_eq]; exact ⟨pr₁ u, rfl⟩
    have h2_mem : ι₂ (pr₂ u) ∈ complexifySubmodule W₂.toSubmodule := by
      rw [← range_baseChange_subtype_eq]; exact ⟨pr₂ u, rfl⟩
    have hdec_add : DirectSum.decompose V.hodgePiece u = d₁ + d₂ := by
      conv_lhs => rw [← hsum_C u]
      exact map_add (DirectSum.decomposeLinearEquiv V.hodgePiece) _ _
    have hdec_u : DirectSum.decompose V.hodgePiece u =
        DirectSum.of (fun r ↦ V.hodgePiece r) p ⟨u, hu⟩ :=
      DirectSum.decompose_of_mem V.hodgePiece hu
    have hkill : ∀ r : ℤ, r ≠ p → (d₁ r : Complexification V.carrier) = 0 ∧
        (d₂ r : Complexification V.carrier) = 0 := by
      intro r hr
      have hcomp := congrArg (fun f ↦ (f r).val) (hdec_u.symm.trans hdec_add)
      rw [DirectSum.of_eq_of_ne _ _ _ hr] at hcomp
      have hadd0 : (d₁ r : Complexification V.carrier) + (d₂ r : Complexification V.carrier) = 0 :=
        hcomp.symm
      have hr1 : (d₁ r : Complexification V.carrier) ∈ complexifySubmodule W₁.toSubmodule :=
        W₁.hodge_decomp _ h1_mem r
      have hr2 : (d₂ r : Complexification V.carrier) ∈ complexifySubmodule W₂.toSubmodule :=
        W₂.hodge_decomp _ h2_mem r
      have hr1_in2 : (d₁ r : Complexification V.carrier) ∈ complexifySubmodule W₂.toSubmodule := by
        have hEq : (d₁ r : Complexification V.carrier) = -(d₂ r : Complexification V.carrier) :=
          eq_neg_of_add_eq_zero_left hadd0
        rw [hEq]; exact Submodule.neg_mem _ hr2
      have h01 : (d₁ r : Complexification V.carrier) = 0 :=
        (Submodule.disjoint_def.mp hdisj_C) _ hr1 hr1_in2
      rw [h01, zero_add] at hadd0
      exact ⟨h01, hadd0⟩
    have hu1 : ι₁ (pr₁ u) ∈ V.hodgePiece p := by
      rw [← DirectSum.sum_support_decompose V.hodgePiece (ι₁ (pr₁ u))]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hr : r = p
      · rw [hr]; exact (d₁ p).prop
      · rw [(hkill r hr).1]; exact Submodule.zero_mem _
    have hu2 : ι₂ (pr₂ u) ∈ V.hodgePiece p := by
      rw [← DirectSum.sum_support_decompose V.hodgePiece (ι₂ (pr₂ u))]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hr : r = p
      · rw [hr]; exact (d₂ p).prop
      · rw [(hkill r hr).2]; exact Submodule.zero_mem _
    exact ⟨hu1, hu2⟩
  have hpr₁_weil : ∀ u : Complexification V.carrier,
      pr₁ (V.weilOperator u) = W₁.toPureHodgeStructure.weilOperator (pr₁ u) := by
    intro u
    classical
    let d := DirectSum.decompose V.hodgePiece u
    have hsum : u = ∑ p ∈ d.support, (d p : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece u).symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [V.weilOperator_apply_of_mem (d p).prop, map_smul,
      W₁.toPureHodgeStructure.weilOperator_apply_of_mem (hpr_piece p _ (d p).prop).1]
  have hpr₂_weil : ∀ u : Complexification V.carrier,
      pr₂ (V.weilOperator u) = W₂.toPureHodgeStructure.weilOperator (pr₂ u) := by
    intro u
    classical
    let d := DirectSum.decompose V.hodgePiece u
    have hsum : u = ∑ p ∈ d.support, (d p : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece u).symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [V.weilOperator_apply_of_mem (d p).prop, map_smul,
      W₂.toPureHodgeStructure.weilOperator_apply_of_mem (hpr_piece p _ (d p).prop).2]
  let Q : LinearMap.BilinForm ℚ V.carrier := P₁.form.comp π₁ π₁ + P₂.form.comp π₂ π₂
  have hQ_C : ∀ u v : Complexification V.carrier,
      complexifyBilinForm Q u v =
        complexifyBilinForm P₁.form (pr₁ u) (pr₁ v) +
        complexifyBilinForm P₂.form (pr₂ u) (pr₂ v) := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, LinearMap.add_apply, hu₁, hu₂]; ring
    | tmul c₁ x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [map_add, hv₁, hv₂]; ring
      | tmul c₂ y =>
        have h1 : pr₁ (c₁ ⊗ₜ[ℚ] x) = c₁ ⊗ₜ[ℚ] π₁ x := rfl
        have h2 : pr₁ (c₂ ⊗ₜ[ℚ] y) = c₂ ⊗ₜ[ℚ] π₁ y := rfl
        have h3 : pr₂ (c₁ ⊗ₜ[ℚ] x) = c₁ ⊗ₜ[ℚ] π₂ x := rfl
        have h4 : pr₂ (c₂ ⊗ₜ[ℚ] y) = c₂ ⊗ₜ[ℚ] π₂ y := rfl
        rw [h1, h2, h3, h4, complexifyBilinForm_tmul, complexifyBilinForm_tmul,
          complexifyBilinForm_tmul]
        change ((P₁.form (π₁ x) (π₁ y) + P₂.form (π₂ x) (π₂ y) : ℚ) : ℂ) * (c₁ * c₂) = _
        rw [Rat.cast_add, add_mul]
  { form := Q
    parity_symm := fun x y ↦ by
      change P₁.form (π₁ x) (π₁ y) + P₂.form (π₂ x) (π₂ y) =
        (-1 : ℚ) ^ k * (P₁.form (π₁ y) (π₁ x) + P₂.form (π₂ y) (π₂ x))
      rw [P₁.parity_symm (π₁ x) (π₁ y), P₂.parity_symm (π₂ x) (π₂ y), mul_add]
    hodgeRiemann_ortho := fun p r hpr u hu v hv ↦ by
      rw [hQ_C,
        P₁.hodgeRiemann_ortho p r hpr _ (hpr_piece p u hu).1 _ (hpr_piece r v hv).1,
        P₂.hodgeRiemann_ortho p r hpr _ (hpr_piece p u hu).2 _ (hpr_piece r v hv).2,
        add_zero]
    hodgeRiemann_pos := fun u hu ↦ by
      rw [hQ_C, hpr₁_weil, hpr₂_weil]
      have hc1 : pr₁ (complexificationConj V.carrier u) =
          complexificationConj W₁.toPureHodgeStructure.carrier (pr₁ u) :=
        baseChange_comm_complexificationConj π₁ u
      have hc2 : pr₂ (complexificationConj V.carrier u) =
          complexificationConj W₂.toPureHodgeStructure.carrier (pr₂ u) :=
        baseChange_comm_complexificationConj π₂ u
      rw [hc1, hc2, Complex.add_re]
      have hnn1 : 0 ≤ (complexifyBilinForm P₁.form
          (W₁.toPureHodgeStructure.weilOperator (pr₁ u))
          (complexificationConj W₁.toPureHodgeStructure.carrier (pr₁ u))).re := by
        by_cases h0 : pr₁ u = 0
        · rw [h0, map_zero, map_zero, map_zero, LinearMap.zero_apply, Complex.zero_re]
        · exact le_of_lt (P₁.hodgeRiemann_pos (pr₁ u) h0)
      have hnn2 : 0 ≤ (complexifyBilinForm P₂.form
          (W₂.toPureHodgeStructure.weilOperator (pr₂ u))
          (complexificationConj W₂.toPureHodgeStructure.carrier (pr₂ u))).re := by
        by_cases h0 : pr₂ u = 0
        · rw [h0, map_zero, map_zero, map_zero, LinearMap.zero_apply, Complex.zero_re]
        · exact le_of_lt (P₂.hodgeRiemann_pos (pr₂ u) h0)
      by_cases h1 : pr₁ u = 0
      · have h2 : pr₂ u ≠ 0 := by
          intro h2
          apply hu
          rw [← hsum_C u, h1, h2, map_zero, map_zero, add_zero]
        linarith [P₂.hodgeRiemann_pos (pr₂ u) h2]
      · linarith [P₁.hodgeRiemann_pos (pr₁ u) h1] }

-- === 5C: Primitive Polarization, Universal Polarized Hodge Structure, and Semisimplicity ===

/-- Helper: conjugation compatibility of `smoothProjective_harmonicEquivOfEmbedding`. -/
lemma smoothProjective_harmonicEquivOfEmbedding_conj
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ)
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      CInfHarmonicForms (e.holomorphicImmersion (d := d)).inducedKahlerMetric k) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
    smoothProjective_harmonicEquivOfEmbedding (d := d) e k
        ⟨cinfConjForm d (ComplexPoints toSpecC) k α.val,
          cinfConjForm_mem_cinfHarmonicForms ge α.prop⟩ =
      complexificationConj _ (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let hSing := smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k
  apply hSing.1
  rw [singularToSmoothSingular_conj]
  have h1 : singularToSmoothSingular d M k
      (smoothProjective_harmonicEquivOfEmbedding (d := d) e k
        ⟨cinfConjForm d M k α.val, cinfConjForm_mem_cinfHarmonicForms ge α.prop⟩) =
      cinfDeRhamToSmoothSingular d M k (cinfHarmonicToCInfDeRham ge k
        ⟨cinfConjForm d M k α.val, cinfConjForm_mem_cinfHarmonicForms ge α.prop⟩) :=
    (LinearEquiv.ofBijective (singularToSmoothSingular d M k) hSing).apply_symm_apply _
  have h2 : singularToSmoothSingular d M k
      (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α) =
      cinfDeRhamToSmoothSingular d M k (cinfHarmonicToCInfDeRham ge k α) :=
    (LinearEquiv.ofBijective (singularToSmoothSingular d M k) hSing).apply_symm_apply _
  rw [h1, h2]
  exact cinfDeRhamToSmoothSingular_conj α.val (cinfHarmonicDeRham_closed ge α.prop)

/-- Helper: `smoothProjective_harmonicEquivOfEmbedding` equals `smoothProjective_deRhamIso` on
harmonic forms. -/
lemma smoothProjective_harmonicEquivOfEmbedding_eq_deRhamIso
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ)
    (α : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      CInfHarmonicForms (e.holomorphicImmersion (d := d)).inducedKahlerMetric k) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
    smoothProjective_harmonicEquivOfEmbedding (d := d) e k α =
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k
        (cinfHarmonicToCInfDeRham ge k α) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let hSing := smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k
  apply hSing.1
  have h1 : singularToSmoothSingular d M k
      (smoothProjective_harmonicEquivOfEmbedding (d := d) e k α) =
      cinfDeRhamToSmoothSingular d M k (cinfHarmonicToCInfDeRham ge k α) :=
    (LinearEquiv.ofBijective (singularToSmoothSingular d M k) hSing).apply_symm_apply _
  have h2 : singularToSmoothSingular d M k
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k
        (cinfHarmonicToCInfDeRham ge k α)) =
      cinfDeRhamToSmoothSingular d M k (cinfHarmonicToCInfDeRham ge k α) := by
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover, LinearEquiv.trans_apply]
    let hgc := (exists_goodCover_smoothProjective
      (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d M k)
      (singularToSmoothSingular_bijective_of_goodCover k hgc)).apply_symm_apply _
  exact h1.trans h2.symm

/-- Helper: sign identity for the second Hodge–Riemann relation:
`(-1)^{k(k-1)/2} * (-1)^{k(k+1)/2} * i^{2p - k} * i^{2p - k} = 1`! -/
lemma hodgeRiemann_sign_eq_one (k p : ℕ) :
    (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (k * (k + 1) / 2) *
      Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) = 1 := by
  have hsum_tri : k * (k - 1) / 2 + k * (k + 1) / 2 = k * k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · cases m with
      | zero => rfl
      | succ m' =>
        have h1 : (m' + 1 + (m' + 1)) * (m' + 1 + (m' + 1) - 1) / 2 =
            (m' + 1) * (2 * m' + 1) := by
          have hm : (m' + 1 + (m' + 1)) * (m' + 1 + (m' + 1) - 1) =
              2 * ((m' + 1) * (2 * m' + 1)) := by
            have : m' + 1 + (m' + 1) - 1 = 2 * m' + 1 := by omega
            rw [this]; ring
          rw [hm, Nat.mul_div_cancel_left _ two_pos]
        have h2 : (m' + 1 + (m' + 1)) * (m' + 1 + (m' + 1) + 1) / 2 =
            (m' + 1) * (2 * m' + 3) := by
          have hm : (m' + 1 + (m' + 1)) * (m' + 1 + (m' + 1) + 1) =
              2 * ((m' + 1) * (2 * m' + 3)) := by ring
          rw [hm, Nat.mul_div_cancel_left _ two_pos]
        rw [h1, h2]; ring
    · have h1 : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
        have hm : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
          have : 2 * m + 1 - 1 = 2 * m := by omega
          rw [this]; ring
        rw [hm, Nat.mul_div_cancel_left _ two_pos]
      have h2 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
        have hm : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
        rw [hm, Nat.mul_div_cancel_left _ two_pos]
      rw [h1, h2]; ring
  have hI : Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) =
      (-1 : ℂ) ^ (2 * (p : ℤ) - (k : ℤ)) := by
    rw [← zpow_add₀ Complex.I_ne_zero]
    have h2 : (2 * (p : ℤ) - (k : ℤ)) + (2 * (p : ℤ) - (k : ℤ)) =
        2 * (2 * (p : ℤ) - (k : ℤ)) := by ring
    rw [h2, zpow_mul, zpow_two, Complex.I_mul_I]
  have hneg_I : (-1 : ℂ) ^ (2 * (p : ℤ) - (k : ℤ)) = (-1 : ℂ) ^ k := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two]
    norm_num
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    exact inv_eq_of_mul_eq_one_right hsq
  have hkk : (-1 : ℂ) ^ (k * k) = (-1 : ℂ) ^ k := by
    have hev : Even (k * k + k) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨2 * m * m + m, by ring⟩
      · exact ⟨2 * m * m + 3 * m + 1, by ring⟩
    have hprod : (-1 : ℂ) ^ (k * k) * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add]; exact hev.neg_one_pow
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℂ) ^ (k * k)
        = (-1 : ℂ) ^ (k * k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
      _ = ((-1 : ℂ) ^ (k * k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
      _ = (-1 : ℂ) ^ k := by rw [hprod, one_mul]
  calc (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (k * (k + 1) / 2) *
        Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ))
      = ((-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (k * (k + 1) / 2)) *
        (Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) := by ring
    _ = (-1 : ℂ) ^ (k * k) * (-1 : ℂ) ^ k := by rw [← pow_add, hsum_tri, hI, hneg_I]
    _ = (-1 : ℂ) ^ k * (-1 : ℂ) ^ k := by rw [hkk]
    _ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- Left finite-sum distributivity of `cinfWedge`. -/
lemma cinfWedge_sum_left {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {ι : Type*} (s : Finset ι) (f : ι → CInfDifferentialForm n M p)
    (β : CInfDifferentialForm n M q) :
    cinfWedge n M p q (∑ i ∈ s, f i) β = ∑ i ∈ s, cinfWedge n M p q (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cinfWedge_zero_left]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, cinfWedge_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum distributivity of `cinfWedge`. -/
lemma cinfWedge_sum_right {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {ι : Type*} (s : Finset ι) (α : CInfDifferentialForm n M p)
    (f : ι → CInfDifferentialForm n M q) :
    cinfWedge n M p q α (∑ i ∈ s, f i) = ∑ i ∈ s, cinfWedge n M p q α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cinfWedge_zero_right]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, cinfWedge_add_right, ih, Finset.sum_insert ha]

/-- **UNCONDITIONAL PRIMITIVE HODGE–RIEMANN BILINEAR RELATIONS (`Polarization P^k(X, ℚ)`)**:
For **EVERY** smooth projective variety `X / Spec ℂ` of dimension `d`, **EVERY** projective
embedding `e : ProjectiveEmbedding toSpecC`, and **EVERY** `k ≤ d`, the classical bilinear form
`Q_prim(x, y) = (-1)^{k(k-1)/2} · traceTop(x ⌣ L_e^{d - k} y)` is a genuine `Polarization` on
`P^k(X, ℚ)`! -/
def smoothProjective_primitivePolarization
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) {k : ℕ} (hk : k ≤ d) :
    Polarization
      (smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e hk).toPureHodgeStructure := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let ge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let g0 := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
  let hE := fun m ↦ smoothProjective_harmonicEquivOfEmbedding (d := d) e m
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e hk
  let Vp := W.toPureHodgeStructure
  let subW : Vp.carrier →ₗ[ℚ] RationalSingularCohomology (TopCat.of M) k := W.toSubmodule.subtype
  let ι : Complexification Vp.carrier →ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of M) k) :=
    LinearMap.baseChange ℂ subW
  let Q : LinearMap.BilinForm ℚ Vp.carrier :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            (-1 : ℚ) ^ (k * (k - 1) / 2) *
              smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
                (cohomCast (by omega : k + (k + 2 * (d - k)) = 2 * d)
                  (rationalSingularCupProduct (TopCat.of M) k (k + 2 * (d - k)) (subW x)
                    (e.canonicalLefschetzPowGeneral k (d - k) (subW y))))
          map_add' := fun y₁ y₂ ↦ by
            simp only [map_add, mul_add]
          map_smul' := fun r y ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, mul_add]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  -- Master integral formula for `complexifyBilinForm Q u v`:
  have hQ_int : ∀ u v : Complexification Vp.carrier,
      complexifyBilinForm Q u v =
        ((-1 : ℂ) ^ (k * (k - 1) / 2)) * (((Real.pi : ℂ) ^ (d - k))⁻¹) *
          manifoldIntegral d M
            (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
              (cinfWedge d M k (k + 2 * (d - k))
                ((hE k).symm (ι u)).val
                (cinfLefschetzPow ge k (d - k) ((hE k).symm (ι v)).val))) := by
    intro u v
    have hpi : ((Real.pi : ℂ) ^ (d - k)) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, cinfWedge_add_left, hu₁, hu₂]
      ring
    | tmul c₁ x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [map_add, Submodule.coe_add, cinfWedge_add_right, hv₁, hv₂]
        ring
      | tmul c₂ y =>
        rw [complexifyBilinForm_tmul]
        let α := (hE k).symm (ι (c₁ ⊗ₜ[ℚ] x))
        let β := (hE k).symm (ι (c₂ ⊗ₜ[ℚ] y))
        have hα : hE k α = c₁ ⊗ₜ[ℚ] subW x := (hE k).apply_symm_apply _
        have hβ : hE k β = c₂ ⊗ₜ[ℚ] subW y := (hE k).apply_symm_apply _
        have hLβ := smoothProjective_harmonicEquiv_lefschetzPow (d := d) e k (d - k) β
        change hE (k + 2 * (d - k)) (cinfHarmonicLefschetzPow ge k (d - k) β) =
          ((Real.pi : ℂ) ^ (d - k)) •
            LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral k (d - k)) (hE k β) at hLβ
        rw [hβ] at hLβ
        have hLβ_dR :
            smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (k + 2 * (d - k))
                (cinfHarmonicToCInfDeRham ge (k + 2 * (d - k))
                  (cinfHarmonicLefschetzPow ge k (d - k) β)) =
              ((Real.pi : ℂ) ^ (d - k)) •
                (c₂ ⊗ₜ[ℚ] e.canonicalLefschetzPowGeneral k (d - k) (subW y)) := by
          rw [← smoothProjective_harmonicEquivOfEmbedding_eq_deRhamIso (d := d) e]
          exact hLβ
        have hα_dR :
            smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k
                (cinfHarmonicToCInfDeRham ge k α) = c₁ ⊗ₜ[ℚ] subW x := by
          rw [← smoothProjective_harmonicEquivOfEmbedding_eq_deRhamIso (d := d) e]
          exact hα
        have htop_dR :
            smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)
                (cinfDeRhamCastDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                  (cinfDeRhamWedge d M k (k + 2 * (d - k))
                    (cinfHarmonicToCInfDeRham ge k α)
                    (cinfHarmonicToCInfDeRham ge (k + 2 * (d - k))
                      (cinfHarmonicLefschetzPow ge k (d - k) β)))) =
              (((Real.pi : ℂ) ^ (d - k)) * (c₁ * c₂)) •
                complexificationMap _
                  (cohomCast (by omega : k + (k + 2 * (d - k)) = 2 * d)
                    (rationalSingularCupProduct (TopCat.of M) k (k + 2 * (d - k)) (subW x)
                      (e.canonicalLefschetzPowGeneral k (d - k) (subW y)))) := by
          rw [smoothProjective_deRhamIso_cast (by omega : k + (k + 2 * (d - k)) = 2 * d),
            smoothProjective_deRhamIso_wedge_eq_cup (d := d), hα_dR, hLβ_dR, map_smul, map_smul,
            complexSingularCupProduct_tmul]
          change ((Real.pi : ℂ) ^ (d - k)) • ((c₁ * c₂) ⊗ₜ[ℚ] _) =
            (((Real.pi : ℂ) ^ (d - k)) * (c₁ * c₂)) • ((1 : ℂ) ⊗ₜ[ℚ] _)
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
            mul_one]
        have htr := congrArg
          (smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC)) htop_dR
        rw [map_smul, smul_eq_mul,
          ← smoothProjective_canonicalTraceTop_cast (d := d) (toSpecC := toSpecC)] at htr
        have htr_L :
            smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC)
                (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)
                  (cinfDeRhamCastDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                    (cinfDeRhamWedge d M k (k + 2 * (d - k))
                      (cinfHarmonicToCInfDeRham ge k α)
                      (cinfHarmonicToCInfDeRham ge (k + 2 * (d - k))
                        (cinfHarmonicLefschetzPow ge k (d - k) β))))) =
              manifoldIntegral d M
                (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                  (cinfWedge d M k (k + 2 * (d - k)) α.val
                    (cinfLefschetzPow ge k (d - k) β.val))) := by
          dsimp only [smoothProjective_canonicalTraceTopC]
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
          dsimp only [M]
          have h1 : cinfDeRhamWedge d (ComplexPoints toSpecC) k (k + 2 * (d - k))
              (cinfHarmonicToCInfDeRham ge k α)
              (cinfHarmonicToCInfDeRham ge (k + 2 * (d - k))
                (cinfHarmonicLefschetzPow ge k (d - k) β)) =
              cinfDeRhamClass
                (cinfWedge d (ComplexPoints toSpecC) k (k + 2 * (d - k)) α.val
                  (cinfLefschetzPow ge k (d - k) β.val))
                (cinfWedge_closed (cinfHarmonicDeRham_closed ge α.prop)
                  (cinfHarmonicDeRham_closed ge (cinfHarmonicLefschetzPow ge k (d - k) β).prop)) :=
            cinfDeRhamWedge_cinfDeRhamClass α.val (cinfHarmonicDeRham_closed ge α.prop)
              (cinfLefschetzPow ge k (d - k) β.val)
              (cinfHarmonicDeRham_closed ge (cinfHarmonicLefschetzPow ge k (d - k) β).prop)
          rw [h1, cinfDeRhamCastDeg_cinfDeRhamClass, cinfDeRhamTraceTop_cinfDeRhamClass]
        rw [htr_L] at htr
        change (((-1 : ℚ) ^ (k * (k - 1) / 2) *
            smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) _ : ℚ) : ℂ) *
            (c₁ * c₂) =
          ((-1 : ℂ) ^ (k * (k - 1) / 2)) * (((Real.pi : ℂ) ^ (d - k))⁻¹) *
            manifoldIntegral d M
              (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                (cinfWedge d M k (k + 2 * (d - k)) α.val
                  (cinfLefschetzPow ge k (d - k) β.val)))
        rw [htr, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
        field_simp [hpi]
  refine
    { form := Q
      parity_symm := fun x y ↦ by
        change (-1 : ℚ) ^ (k * (k - 1) / 2) * _ =
          (-1 : ℚ) ^ (k : ℤ) * ((-1 : ℚ) ^ (k * (k - 1) / 2) * _)
        rw [zpow_natCast, smoothProjective_traceTop_cup_lefschetzPow_symm (d := d) e hk
          (subW x) (subW y)]
        ring
      hodgeRiemann_ortho := fun p r hpr u hu v hv ↦ ?_
      hodgeRiemann_pos := fun u hu ↦ ?_ }
  · -- First Hodge–Riemann relation (`p + r ≠ k ⇒ Q_ℂ(u, v) = 0`):
    rw [hQ_int u v]
    let α := (hE k).symm (ι u)
    let β := (hE k).symm (ι v)
    change ((-1 : ℂ) ^ (k * (k - 1) / 2)) * (((Real.pi : ℂ) ^ (d - k))⁻¹) *
      manifoldIntegral d M
        (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
          (cinfWedge d M k (k + 2 * (d - k)) α.val
            (cinfLefschetzPow ge k (d - k) β.val))) = 0
    have hα_mem : hE k α ∈ canonicalHodgePieceOfCInfHarmonics ge k
        (cinfHarmonicToCInfDeRham_surjective ge k)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
        (smoothProjective_singularToSmoothSingular_bijective (d := d)
          (toSpecC := toSpecC) k) p := by
      rw [show hE k α = ι u from (hE k).apply_symm_apply _,
        ← canonicalHodgePieceOfCInfHarmonics_eq_of_metrics g0 ge _ _ p]
      exact hu
    have hβ_mem : hE k β ∈ canonicalHodgePieceOfCInfHarmonics ge k
        (cinfHarmonicToCInfDeRham_surjective ge k)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
        (smoothProjective_singularToSmoothSingular_bijective (d := d)
          (toSpecC := toSpecC) k) r := by
      rw [show hE k β = ι v from (hE k).apply_symm_apply _,
        ← canonicalHodgePieceOfCInfHarmonics_eq_of_metrics g0 ge _ _ r]
      exact hv
    by_cases hp : 0 ≤ p
    · by_cases hr : 0 ≤ r
      · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hα_mem hβ_mem
        simp only [hp, hr, ↓reduceIte, Submodule.mem_map] at hα_mem hβ_mem
        obtain ⟨α', hα', hα_eq⟩ := hα_mem
        obtain ⟨β', hβ', hβ_eq⟩ := hβ_mem
        have hα1 : α' = α := (hE k).injective hα_eq
        have hβ1 : β' = β := (hE k).injective hβ_eq
        subst hα1; subst hβ1
        by_cases hpk : p.toNat ≤ k
        · by_cases hrk : r.toNat ≤ k
          · have hLβ_bi := cinfLefschetzPow_mem_bidegreeForms (r := d - k) hrk ge hβ'
            have hwedge_bi := cinfWedge_mem_bidegreeForms hpk
              (by omega : r.toNat + (d - k) ≤ k + 2 * (d - k)) hα' hLβ_bi
            have hgt : d < p.toNat + (r.toNat + (d - k)) ∨
                d < k + (k + 2 * (d - k)) - (p.toNat + (r.toNat + (d - k))) := by omega
            have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d) (M := M) hgt
            rw [hbot, Submodule.mem_bot] at hwedge_bi
            have hwedge0 : cinfWedge d M k (k + 2 * (d - k)) α.val
                (cinfLefschetzPow ge k (d - k) β.val) = 0 := hwedge_bi
            rw [hwedge0, map_zero, map_zero, mul_zero]
          · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M)
              (by omega : k < r.toNat)
            have hβ0 : β.val = 0 := by
              have : β.val ∈ CInfBidegreeForms d M k r.toNat := hβ'
              rwa [hbot, Submodule.mem_bot] at this
            rw [hβ0, map_zero, cinfWedge_zero_right, map_zero, map_zero, mul_zero]
        · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M)
            (by omega : k < p.toNat)
          have hα0 : α.val = 0 := by
            have : α.val ∈ CInfBidegreeForms d M k p.toNat := hα'
            rwa [hbot, Submodule.mem_bot] at this
          rw [hα0, cinfWedge_zero_left, map_zero, map_zero, mul_zero]
      · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hβ_mem
        simp only [hr, ↓reduceIte, Submodule.mem_bot] at hβ_mem
        have hβ0 : β = 0 := (hE k).injective (hβ_mem.trans (hE k).map_zero.symm)
        rw [hβ0]; simp [cinfWedge_zero_right]
    · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hα_mem
      simp only [hp, ↓reduceIte, Submodule.mem_bot] at hα_mem
      have hα0 : α = 0 := (hE k).injective (hα_mem.trans (hE k).map_zero.symm)
      rw [hα0]; simp [cinfWedge_zero_left]
  · -- Second Hodge–Riemann relation (`u ≠ 0 ⇒ 0 < (Q_ℂ(C u, ū)).re`):
    rw [hQ_int (Vp.weilOperator u) (complexificationConj Vp.carrier u)]
    let α := (hE k).symm (ι u)
    have hα_ne : α ≠ 0 := fun h0 ↦ hu ((baseChange_subtype_injective W.toSubmodule)
      ((hE k).symm.injective (h0.trans (map_zero _).symm) |>.trans (map_zero ι).symm))
    let comp : ℕ → CInfHarmonicForms ge k := fun p ↦
      ⟨cinfBidegreeProj d M k p α.val, cinfBidegreeProj_mem_cinfHarmonicForms ge α.prop⟩
    have hsum_α : α = ∑ p ∈ Finset.range (k + 1), comp p := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact (sum_cinfBidegreeProj α.val).symm
    have hcomp_piece : ∀ p : ℕ, hE k (comp p) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k).hodgePiece
          (p : ℤ) := fun p ↦ by
      change hE k (comp p) ∈ canonicalHodgePieceOfCInfHarmonics g0 k _ _ _ (p : ℤ)
      rw [canonicalHodgePieceOfCInfHarmonics_eq_of_metrics g0 ge _ _ (p : ℤ)]
      exact cinfHarmonicBidegree_mem_canonicalHodgePiece ge _ _ _ ⟨α.val, rfl⟩
    have hE_sum : ∀ (s : Finset ℕ) (f : ℕ → CInfHarmonicForms ge k),
        hE k (∑ i ∈ s, f i) = ∑ i ∈ s, hE k (f i) :=
      fun s f ↦ map_sum (hE k).toLinearMap f s
    let Hk := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k
    let fH : ℕ → Complexification Hk.carrier := fun p ↦ hE k (comp p)
    have hsum_H : (ι u : Complexification Hk.carrier) =
        ∑ p ∈ Finset.range (k + 1), fH p := by
      change ι u = ∑ p ∈ Finset.range (k + 1), hE k (comp p)
      rw [show ι u = hE k α from ((hE k).apply_symm_apply _).symm, hsum_α, hE_sum]
    have hC_eq : (hE k).symm (ι (Vp.weilOperator u)) =
        ∑ p ∈ Finset.range (k + 1), (Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) • comp p := by
      apply (hE k).injective
      rw [(hE k).apply_symm_apply]
      have hW_weil : ι (Vp.weilOperator u) = Hk.weilOperator (ι u) :=
        W.baseChange_subtype_weilOperator u
      rw [hW_weil, hsum_H, map_sum, hE_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change Hk.weilOperator (fH p) = hE k ((Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) • comp p)
      rw [Hk.weilOperator_apply_of_mem (hcomp_piece p), map_smul]; rfl
    let compBar : ℕ → CInfHarmonicForms ge k := fun r ↦
      ⟨cinfConjForm d M k (comp r).val, cinfConjForm_mem_cinfHarmonicForms ge (comp r).prop⟩
    have hBar_eq : (hE k).symm (ι (complexificationConj Vp.carrier u)) =
        ∑ r ∈ Finset.range (k + 1), compBar r := by
      apply (hE k).injective
      rw [(hE k).apply_symm_apply]
      have hW_conj : ι (complexificationConj Vp.carrier u) =
          complexificationConj _ (ι u) :=
        baseChange_comm_complexificationConj subW u
      rw [hW_conj, show ι u = hE k α from ((hE k).apply_symm_apply _).symm, hsum_α,
        hE_sum, hE_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦
        (smoothProjective_harmonicEquivOfEmbedding_conj (d := d) e k (comp r)).symm
    -- Every `compBar r` is primitive (via `W.hodge_decomp` + `complexificationConj`):
    have hcompBar_prim : ∀ r ≤ k, compBar r ∈ CInfHarmonicPrimitive ge k := by
      intro r hr
      have huW : ι u ∈ complexifySubmodule W.toSubmodule := by
        rw [← range_baseChange_subtype_eq]; exact ⟨u, rfl⟩
      have hcomp_in : hE k (comp r) ∈ complexifySubmodule W.toSubmodule := by
        have hdec_u : (((DirectSum.decompose Hk.hodgePiece (ι u)) (r : ℤ)).val :
            Complexification (RationalSingularCohomology (TopCat.of M) k)) = hE k (comp r) := by
          have hdec_of_mem : ∀ {V : PureHodgeStructure (k : ℤ)} {r : ℤ}
              {z : Complexification V.carrier} (hz : z ∈ V.hodgePiece r),
              DirectSum.decompose V.hodgePiece z =
                DirectSum.of (fun t ↦ V.hodgePiece t) r ⟨z, hz⟩ :=
            fun hz ↦ DirectSum.decompose_of_mem _ hz
          have hdec : DirectSum.decompose Hk.hodgePiece (ι u) =
              ∑ j ∈ Finset.range (k + 1),
                DirectSum.of (fun t ↦ Hk.hodgePiece t) (j : ℤ) ⟨fH j, hcomp_piece j⟩ := by
            change DirectSum.decomposeLinearEquiv Hk.hodgePiece
                (ι u : Complexification Hk.carrier) = _
            rw [hsum_H, map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ hdec_of_mem (hcomp_piece j)
          rw [hdec]
          have h1 : (∑ j ∈ Finset.range (k + 1), DirectSum.of (fun t ↦ Hk.hodgePiece t) (j : ℤ)
              ⟨fH j, hcomp_piece j⟩) (r : ℤ) =
              ∑ j ∈ Finset.range (k + 1), (DirectSum.of (fun t ↦ Hk.hodgePiece t) (j : ℤ)
                ⟨fH j, hcomp_piece j⟩) (r : ℤ) := by
            change DirectSum.component ℂ ℤ (fun t ↦ Hk.hodgePiece t) (r : ℤ) _ = _
            exact map_sum (DirectSum.component ℂ ℤ (fun t ↦ Hk.hodgePiece t) (r : ℤ)) _ _
          rw [h1, Submodule.coe_sum, Finset.sum_eq_single r]
          · rw [DirectSum.of_eq_same]
          · intro j _ hjr
            have hne : (r : ℤ) ≠ (j : ℤ) := by omega
            rw [DirectSum.of_eq_of_ne _ _ _ hne]; rfl
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        rw [← hdec_u]
        exact W.hodge_decomp (ι u) huW (r : ℤ)
      have hbar_in : hE k (compBar r) ∈ (CInfHarmonicPrimitive ge k).map (hE k).toLinearMap := by
        rw [← complexifySubmodule_rationalPrimitive_eq_harmonicPrimitive (d := d) e hk,
          smoothProjective_harmonicEquivOfEmbedding_conj (d := d) e k (comp r)]
        exact complexificationConj_mem_complexifySubmodule hcomp_in
      obtain ⟨γ, hγ, hγe⟩ := hbar_in
      rwa [← (hE k).injective hγe]
    -- Expand the double sum and apply `cinfHodgeStar_primitive` to every diagonal term!
    have hval_C : ((hE k).symm (ι (Vp.weilOperator u))).val =
        ∑ p ∈ Finset.range (k + 1), (Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) • (comp p).val := by
      rw [hC_eq, Submodule.coe_sum]
      rfl
    have hval_Bar : ((hE k).symm (ι (complexificationConj Vp.carrier u))).val =
        ∑ r ∈ Finset.range (k + 1), (compBar r).val := by
      rw [hBar_eq, Submodule.coe_sum]
    have hwedge_sum :
        manifoldIntegral d M
            (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
              (cinfWedge d M k (k + 2 * (d - k))
                ((hE k).symm (ι (Vp.weilOperator u))).val
                (cinfLefschetzPow ge k (d - k)
                  ((hE k).symm (ι (complexificationConj Vp.carrier u))).val))) =
          ∑ p ∈ Finset.range (k + 1),
            (Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) *
              manifoldIntegral d M
                (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                  (cinfWedge d M k (k + 2 * (d - k)) (comp p).val
                    (cinfLefschetzPow ge k (d - k) (compBar p).val))) := by
      rw [hval_C, hval_Bar, map_sum, cinfWedge_sum_left, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [cinfWedge_smul_left, map_smul, map_smul, smul_eq_mul]
      congr 1
      rw [cinfWedge_sum_right, map_sum, map_sum, Finset.sum_eq_single p]
      · intro r hr hrp
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hbi_p : (comp p).val ∈ CInfBidegreeForms d M k p := ⟨α.val, rfl⟩
        have hbi_r : (compBar r).val ∈ CInfBidegreeForms d M k (k - r) :=
          cinfConjForm_mem_bidegreeForms hrk ⟨α.val, rfl⟩
        have hbi_Lr := cinfLefschetzPow_mem_bidegreeForms (r := d - k) (Nat.sub_le k r) ge hbi_r
        have hbi_w := cinfWedge_mem_bidegreeForms hpk
          (by omega : (k - r) + (d - k) ≤ k + 2 * (d - k)) hbi_p hbi_Lr
        have hgt : d < p + ((k - r) + (d - k)) ∨
            d < k + (k + 2 * (d - k)) - (p + ((k - r) + (d - k))) := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d) (M := M) hgt
        rw [hbot, Submodule.mem_bot] at hbi_w
        have hbi0 : cinfWedge d M k (k + 2 * (d - k)) (comp p).val
            (cinfLefschetzPow ge k (d - k) (compBar r).val) = 0 := hbi_w
        rw [hbi0, map_zero, map_zero]
      · intro hnot; exact (hnot hp).elim
    -- Evaluate each diagonal term `p` using `cinfHodgeStar_primitive`!
    have hdiag : ∀ p ≤ k,
        ((-1 : ℂ) ^ (k * (k - 1) / 2)) * (((Real.pi : ℂ) ^ (d - k))⁻¹) *
          ((Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) *
            manifoldIntegral d M
              (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                (cinfWedge d M k (k + 2 * (d - k)) (comp p).val
                  (cinfLefschetzPow ge k (d - k) (compBar p).val)))) =
          ((((d - k).factorial : ℝ) / (Real.pi ^ (d - k)) : ℝ) : ℂ) *
            cinfFormL2Inner ge k (comp p).val (comp p).val := by
      intro p hpk
      have hbi_bar : (compBar p).val ∈ CInfBidegreeForms d M k (k - p) :=
        cinfConjForm_mem_bidegreeForms hpk ⟨α.val, rfl⟩
      have hprim_bar : ∀ k', (heq : k = k' + 2) →
          cinfDualLefschetz ge k' (CInfDifferentialForm.castDeg heq (compBar p).val) = 0 := by
        intro k' heq
        have hp_prim := hcompBar_prim p hpk
        have haux : ∀ {a b : ℕ} (hab : a = b) (γ : CInfHarmonicForms ge a),
            γ ∈ CInfHarmonicPrimitive ge a →
            ∀ m, (hbm : b = m + 2) →
              cinfDualLefschetz ge m (CInfDifferentialForm.castDeg (hab.trans hbm) γ.val) = 0 := by
          rintro a _ rfl γ hγ m rfl
          rw [mem_cinfHarmonicPrimitive_add_two] at hγ
          simpa [cinfCastDeg_rfl] using hγ
        exact haux rfl (compBar p) hp_prim k' heq
      have hstar := cinfHodgeStar_primitive (Nat.sub_le k p) hk ge hbi_bar hprim_bar
      -- Invert Weil formula to express `L^{d - k} (compBar p)` via `⋆ (compBar p)`:
      have hinv_c :
          ((-1 : ℂ) ^ (k * (k + 1) / 2) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
              ((d - k).factorial : ℂ)) *
            ((-1 : ℂ) ^ (k * (k + 1) / 2) * Complex.I ^ (2 * ((k - p : ℕ) : ℤ) - (k : ℤ)) *
              (((d - k).factorial : ℂ)⁻¹)) = 1 := by
        have hfac : ((d - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hexp : (2 * (p : ℤ) - (k : ℤ)) + (2 * ((k - p : ℕ) : ℤ) - (k : ℤ)) = 0 := by omega
        have hI : Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
            Complex.I ^ (2 * ((k - p : ℕ) : ℤ) - (k : ℤ)) = 1 := by
          rw [← zpow_add₀ Complex.I_ne_zero, hexp, zpow_zero]
        have hsq : (-1 : ℂ) ^ (k * (k + 1) / 2) * (-1 : ℂ) ^ (k * (k + 1) / 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc _ = ((-1 : ℂ) ^ (k * (k + 1) / 2) * (-1 : ℂ) ^ (k * (k + 1) / 2)) *
              (Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
                Complex.I ^ (2 * ((k - p : ℕ) : ℤ) - (k : ℤ))) *
              (((d - k).factorial : ℂ) * (((d - k).factorial : ℂ)⁻¹)) := by ring
          _ = 1 := by rw [hsq, hI, mul_inv_cancel₀ hfac, mul_one, mul_one]
      have hL_eq :
          CInfDifferentialForm.castDeg (by omega : k + 2 * (d - k) = 2 * d - k)
              (cinfLefschetzPow ge k (d - k) (compBar p).val) =
            ((-1 : ℂ) ^ (k * (k + 1) / 2) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
              ((d - k).factorial : ℂ)) • cinfHodgeStar ge k (compBar p).val := by
        have h1 := congrArg (fun f ↦
            ((-1 : ℂ) ^ (k * (k + 1) / 2) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
              ((d - k).factorial : ℂ)) • f) hstar
        rw [smul_smul, hinv_c, one_smul] at h1
        exact h1.symm
      have hwedge_eq :
          CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
              (cinfWedge d M k (k + 2 * (d - k)) (comp p).val
                (cinfLefschetzPow ge k (d - k) (compBar p).val)) =
            ((-1 : ℂ) ^ (k * (k + 1) / 2) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
              ((d - k).factorial : ℂ)) •
              CInfDifferentialForm.castDeg (by omega : k + (2 * d - k) = 2 * d)
                (cinfWedge d M k (2 * d - k) (comp p).val
                  (cinfHodgeStar ge k (compBar p).val)) := by
        have hcast_w : ∀ {a b : ℕ} (hab : a = b) (hb : k + b = 2 * d)
            (ξ : CInfDifferentialForm d M a),
            CInfDifferentialForm.castDeg (by omega : k + a = 2 * d)
                (cinfWedge d M k a (comp p).val ξ) =
              CInfDifferentialForm.castDeg hb
                (cinfWedge d M k b (comp p).val (CInfDifferentialForm.castDeg hab ξ)) := by
          rintro a _ rfl hb ξ; ext e he w v; rfl
        rw [hcast_w (by omega : k + 2 * (d - k) = 2 * d - k) (by omega)
          (cinfLefschetzPow ge k (d - k) (compBar p).val), hL_eq, cinfWedge_smul_right, map_smul]
      rw [hwedge_eq, map_smul, smul_eq_mul,
        ← cinfFormL2Inner_of_le (by omega : k ≤ 2 * d) ge (comp p).val (comp p).val]
      have hsign := hodgeRiemann_sign_eq_one k p
      push_cast
      rw [div_eq_mul_inv]
      calc _ = ((-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (k * (k + 1) / 2) *
            Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) * Complex.I ^ (2 * (p : ℤ) - (k : ℤ))) *
            (((d - k).factorial : ℂ) * ((Real.pi : ℂ) ^ (d - k))⁻¹ *
              cinfFormL2Inner ge k (comp p).val (comp p).val) := by ring
        _ = ((d - k).factorial : ℂ) * ((Real.pi : ℂ) ^ (d - k))⁻¹ *
              cinfFormL2Inner ge k (comp p).val (comp p).val := by rw [hsign, one_mul]
    rw [hwedge_sum, Finset.mul_sum]
    have hsum_eq :
        (∑ p ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k * (k - 1) / 2)) * (((Real.pi : ℂ) ^ (d - k))⁻¹) *
            (Complex.I ^ (2 * (p : ℤ) - (k : ℤ)) *
              manifoldIntegral d M
                (CInfDifferentialForm.castDeg (by omega : k + (k + 2 * (d - k)) = 2 * d)
                  (cinfWedge d M k (k + 2 * (d - k)) (comp p).val
                    (cinfLefschetzPow ge k (d - k) (compBar p).val))))) =
        ∑ p ∈ Finset.range (k + 1),
          ((((d - k).factorial : ℝ) / (Real.pi ^ (d - k)) : ℝ) : ℂ) *
            cinfFormL2Inner ge k (comp p).val (comp p).val :=
      Finset.sum_congr rfl fun p hp ↦ hdiag p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    rw [hsum_eq, Complex.re_sum]
    have hscale_pos : 0 < ((d - k).factorial : ℝ) / (Real.pi ^ (d - k)) := by
      exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos Real.pi_pos _)
    have hre_term : ∀ p : ℕ,
        (((((d - k).factorial : ℝ) / (Real.pi ^ (d - k)) : ℝ) : ℂ) *
          cinfFormL2Inner ge k (comp p).val (comp p).val).re =
        (((d - k).factorial : ℝ) / (Real.pi ^ (d - k))) *
          (cinfFormL2Inner ge k (comp p).val (comp p).val).re := fun p ↦ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hre_term]
    have hex_ne : ∃ p₀ ∈ Finset.range (k + 1), (comp p₀).val ≠ 0 := by
      by_contra hall; push Not at hall
      apply hα_ne
      rw [hsum_α]
      refine Finset.sum_eq_zero fun p hp ↦ Subtype.ext (hall p hp)
    obtain ⟨p₀, hp₀, hne₀⟩ := hex_ne
    refine Finset.sum_pos' (fun p _ ↦ mul_nonneg (le_of_lt hscale_pos)
      (cinfFormL2Inner_self_nonneg ge (comp p).val))
      ⟨p₀, hp₀, mul_pos hscale_pos (cinfFormL2Inner_self_pos ge hne₀)⟩

/-- Helper: the range of any Hodge-shifting `ℚ`-linear map `f : V₁ → V₂` (sending
`H^{r, k₁ - r}` into `H^{r + s, k₂ - (r + s)}`) is a `HodgeSubstructure` of `V₂`! -/
def hodgeSubstructure_range_of_shift {k₁ k₂ : ℤ} {V₁ : PureHodgeStructure k₁}
    {V₂ : PureHodgeStructure k₂} (f : V₁.carrier →ₗ[ℚ] V₂.carrier) (s : ℤ)
    (hf : ∀ (r : ℤ) (y : Complexification V₁.carrier),
      y ∈ V₁.hodgePiece r → LinearMap.baseChange ℂ f y ∈ V₂.hodgePiece (r + s)) :
    HodgeSubstructure V₂ where
  toSubmodule := LinearMap.range f
  hodge_decomp := by
    let fC := LinearMap.baseChange ℂ f
    have hrange_eq : complexifySubmodule (LinearMap.range f) = LinearMap.range fC := by
      apply le_antisymm
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨complexificationMap _ y, rfl⟩
      · rintro _ ⟨y, rfl⟩
        induction y using TensorProduct.inductionOn with
        | tmul c v => exact tmul_mem_complexifySubmodule c ⟨v, rfl⟩
        | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    intro x hx p
    rw [hrange_eq] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    classical
    let dy := DirectSum.decompose V₁.hodgePiece y
    have hy_sum : y = ∑ r ∈ dy.support, (dy r : Complexification V₁.carrier) :=
      (DirectSum.sum_support_decompose V₁.hodgePiece y).symm
    have hdec : DirectSum.decompose V₂.hodgePiece (fC y) =
        ∑ r ∈ dy.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + s)
          ⟨fC (dy r : Complexification V₁.carrier), hf r _ (dy r).prop⟩ := by
      change DirectSum.decomposeLinearEquiv V₂.hodgePiece (fC y) = _
      conv_lhs => rw [hy_sum]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦
        DirectSum.decompose_of_mem V₂.hodgePiece (hf r _ (dy r).prop)
    rw [hdec]
    have h1 : (∑ r ∈ dy.support, DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + s)
        ⟨fC (dy r : Complexification V₁.carrier), hf r _ (dy r).prop⟩) p =
        ∑ r ∈ dy.support, (DirectSum.of (fun t ↦ V₂.hodgePiece t) (r + s)
          ⟨fC (dy r : Complexification V₁.carrier), hf r _ (dy r).prop⟩) p := by
      change DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) p _ = _
      exact map_sum (DirectSum.component ℂ ℤ (fun t ↦ V₂.hodgePiece t) p) _ _
    rw [h1, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : p = r + s
    · subst hr; rw [DirectSum.of_eq_same]; exact ⟨dy r, rfl⟩
    · rw [DirectSum.of_eq_of_ne _ _ _ hr]; exact Submodule.zero_mem _

/-- Helper: `LinearMap.range (e.canonicalLefschetzOpGeneral k)` is a `HodgeSubstructure` of
`H^{k + 2}_sing(X(ℂ), ℚ)`! -/
def smoothProjective_lefschetzRangeHodgeSubstructure
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    HodgeSubstructure
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (k + 2)) :=
  hodgeSubstructure_range_of_shift
    (V₁ := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k)
    (V₂ := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (k + 2))
    (e.canonicalLefschetzOpGeneral k) 1 (fun r y hy ↦ by
      let _ := smoothProjectiveChartedSpace d toSpecC
      let _ := smoothProjectiveIsManifold d toSpecC
      let M := ComplexPoints toSpecC
      have hLC_eq_all : ∀ z : Complexification (RationalSingularCohomology (TopCat.of M) k),
          LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k) z =
            complexSingularCupProduct (TopCat.of M) k 2 z
              (complexificationMap _ e.hyperplaneClass) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          change c ⊗ₜ[ℚ] rationalSingularCupProduct (TopCat.of M) k 2 v e.hyperplaneClass = _
          rw [complexificationMap_apply, complexSingularCupProduct_tmul, mul_one]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      let y' : Complexification (RationalSingularCohomology (TopCat.of M) k) := y
      change LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k) y' ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
          (k + 2)).hodgePiece (r + 1)
      by_cases hr : 0 ≤ r
      · by_cases hrk : r.toNat ≤ k
        · have hcup := canonicalHodgePiece_cup_mem
            (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
            hrk (by omega : 1 ≤ 2)
            (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) k)
            (smoothProjective_singularToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) k)
            (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) 2)
            (smoothProjective_singularToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) 2)
            (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) (k + 2))
            (smoothProjective_singularToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) (k + 2))
            (by rwa [Int.toNat_of_nonneg hr]) (smoothProjective_hyperplaneClass_mem_hodgePiece
              (d := d) e)
          have hidx : ((r.toNat + 1 : ℕ) : ℤ) = r + 1 := by omega
          rw [hLC_eq_all y', ← hidx]
          exact hcup
        · have hge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
          have hmet := canonicalHodgePieceOfCInfHarmonics_eq_of_metrics
            (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) hge
            (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) k)
            (smoothProjective_singularToSmoothSingular_bijective (d := d)
              (toSpecC := toSpecC) k) r
          change y' ∈ canonicalHodgePieceOfCInfHarmonics _ k _ _ _ r at hy
          rw [hmet] at hy
          dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy
          simp only [hr, ↓reduceIte] at hy
          obtain ⟨α, hα, hαeq⟩ := hy
          have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M)
            (by omega : k < r.toNat)
          have hα0 : α = 0 := Subtype.ext (by
            have : α.val ∈ CInfBidegreeForms d M k r.toNat := hα
            rwa [hbot, Submodule.mem_bot] at this)
          rw [← hαeq, hα0, map_zero, map_zero]; exact Submodule.zero_mem _
      · change y' ∈ canonicalHodgePieceOfCInfHarmonics _ k _ _ _ r at hy
        dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy
        simp only [hr, ↓reduceIte] at hy
        rw [(Submodule.mem_bot ℂ).mp hy, map_zero]; exact Submodule.zero_mem _)

/-- **Inductive Polarization on `H^k_sing(X(ℂ), ℚ)` for EVERY `k ≤ d`** (by strong induction on `k`
combining `smoothProjective_primitivePolarization`, `smoothProjective_rationalLefschetz_isCompl`,
and `Polarization.ofIsComplHodgeSubstructures`)! -/
def smoothProjective_canonicalPolarization_of_le
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    ∀ {k : ℕ}, k ≤ d →
      Polarization
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    match k with
    | 0 =>
      let W0 := smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e hk
      have htop : W0.toSubmodule = ⊤ := by
        rw [eq_top_iff]; intro x _
        change e.canonicalLefschetzPowGeneral 0 (d - 0 + 1) x = 0
        have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
            (0 + 2 * (d - 0 + 1))) :=
          smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d)
            (toSpecC := toSpecC) (by omega)
        exact Subsingleton.elim _ _
      let φ : W0.toPureHodgeStructure.carrier ≃ₗ[ℚ]
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) 0).carrier :=
        (LinearEquiv.ofEq W0.toSubmodule ⊤ htop).trans Submodule.topEquiv
      exact Polarization.ofHodgeShiftEquiv 0 (by omega) φ
        (fun p u hu ↦ by
          have heq : LinearMap.baseChange ℂ φ.toLinearMap u =
              LinearMap.baseChange ℂ W0.toSubmodule.subtype u := by
            congr 1
          rw [add_zero, heq]; exact hu)
        (smoothProjective_primitivePolarization (d := d) e hk)
    | 1 =>
      let W1 := smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e hk
      have htop : W1.toSubmodule = ⊤ := by
        rw [eq_top_iff]; intro x _
        change e.canonicalLefschetzPowGeneral 1 (d - 1 + 1) x = 0
        have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
            (1 + 2 * (d - 1 + 1))) :=
          smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d)
            (toSpecC := toSpecC) (by omega)
        exact Subsingleton.elim _ _
      let φ : W1.toPureHodgeStructure.carrier ≃ₗ[ℚ]
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) 1).carrier :=
        (LinearEquiv.ofEq W1.toSubmodule ⊤ htop).trans Submodule.topEquiv
      exact Polarization.ofHodgeShiftEquiv 0 (by omega) φ
        (fun p u hu ↦ by
          have heq : LinearMap.baseChange ℂ φ.toLinearMap u =
              LinearMap.baseChange ℂ W1.toSubmodule.subtype u := by
            congr 1
          rw [add_zero, heq]; exact hu)
        (smoothProjective_primitivePolarization (d := d) e hk)
    | k' + 2 =>
      let Wp := smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e hk
      let WL := smoothProjective_lefschetzRangeHodgeSubstructure (d := d) e k'
      have hcompl : IsCompl Wp.toSubmodule WL.toSubmodule :=
        smoothProjective_rationalLefschetz_isCompl (d := d) e hk
      let Pp : Polarization Wp.toPureHodgeStructure :=
        smoothProjective_primitivePolarization (d := d) e hk
      let Pk' : Polarization
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k') :=
        ih k' (by omega) (by omega)
      let φ : (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) k').carrier ≃ₗ[ℚ]
          WL.toPureHodgeStructure.carrier :=
        LinearEquiv.ofInjective (e.canonicalLefschetzOpGeneral k')
          (smoothProjective_lefschetzOp_injective (d := d) e (by omega))
      let PL : Polarization WL.toPureHodgeStructure :=
        Polarization.ofHodgeShiftEquiv 1 (by push_cast; ring) φ
          (fun p u hu ↦ by
            let _ := smoothProjectiveChartedSpace d toSpecC
            let _ := smoothProjectiveIsManifold d toSpecC
            let Hk' := smoothProjective_canonicalPureHodgeStructure (d := d)
              (toSpecC := toSpecC) k'
            let fL : Hk'.carrier →ₗ[ℚ]
                (smoothProjective_canonicalPureHodgeStructure (d := d)
                  (toSpecC := toSpecC) (k' + 2)).carrier :=
              e.canonicalLefschetzOpGeneral k'
            let subWL : WL.toPureHodgeStructure.carrier →ₗ[ℚ]
                (smoothProjective_canonicalPureHodgeStructure (d := d)
                  (toSpecC := toSpecC) (k' + 2)).carrier :=
              WL.toSubmodule.subtype
            have hcomp : ∀ z : Complexification Hk'.carrier,
                LinearMap.baseChange ℂ subWL (LinearMap.baseChange ℂ φ.toLinearMap z) =
                  LinearMap.baseChange ℂ fL z := fun z ↦ by
              induction z using TensorProduct.inductionOn with
              | tmul c v => rfl
              | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
            have hLC_eq_all : ∀ z : Complexification
                (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k'),
                LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k') z =
                  complexSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k' 2 z
                    (complexificationMap _ e.hyperplaneClass) := fun z ↦ by
              induction z using TensorProduct.inductionOn with
              | tmul c v =>
                change c ⊗ₜ[ℚ] rationalSingularCupProduct _ k' 2 v e.hyperplaneClass = _
                rw [complexificationMap_apply, complexSingularCupProduct_tmul, mul_one]
              | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
            change LinearMap.baseChange ℂ subWL
                (LinearMap.baseChange ℂ φ.toLinearMap u) ∈
              (smoothProjective_canonicalPureHodgeStructure (d := d)
                (toSpecC := toSpecC) (k' + 2)).hodgePiece (p + 1)
            rw [hcomp u]
            let u' : Complexification
                (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k') := u
            change LinearMap.baseChange ℂ (e.canonicalLefschetzOpGeneral k') u' ∈
              (smoothProjective_canonicalPureHodgeStructure (d := d)
                (toSpecC := toSpecC) (k' + 2)).hodgePiece (p + 1)
            by_cases hp : 0 ≤ p
            · by_cases hpk' : p.toNat ≤ k'
              · have hcup := canonicalHodgePiece_cup_mem
                  (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
                  hpk' (by omega : 1 ≤ 2)
                  (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) k')
                  (smoothProjective_singularToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) k')
                  (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) 2)
                  (smoothProjective_singularToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) 2)
                  (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) (k' + 2))
                  (smoothProjective_singularToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) (k' + 2))
                  (by rwa [Int.toNat_of_nonneg hp])
                  (smoothProjective_hyperplaneClass_mem_hodgePiece (d := d) e)
                have hidx : ((p.toNat + 1 : ℕ) : ℤ) = p + 1 := by omega
                rw [hLC_eq_all u', ← hidx]; exact hcup
              · have hge := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
                have hmet := canonicalHodgePieceOfCInfHarmonics_eq_of_metrics
                  (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) hge
                  (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) k')
                  (smoothProjective_singularToSmoothSingular_bijective (d := d)
                    (toSpecC := toSpecC) k') p
                change u' ∈ canonicalHodgePieceOfCInfHarmonics _ k' _ _ _ p at hu
                rw [hmet] at hu
                dsimp only [canonicalHodgePieceOfCInfHarmonics] at hu
                simp only [hp, ↓reduceIte] at hu
                obtain ⟨α, hα, hαeq⟩ := hu
                have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d)
                  (M := ComplexPoints toSpecC) (by omega : k' < p.toNat)
                have hα0 : α = 0 := Subtype.ext (by
                  have : α.val ∈ CInfBidegreeForms d (ComplexPoints toSpecC) k' p.toNat := hα
                  rwa [hbot, Submodule.mem_bot] at this)
                rw [← hαeq, hα0, map_zero, map_zero]; exact Submodule.zero_mem _
            · change u' ∈ canonicalHodgePieceOfCInfHarmonics _ k' _ _ _ p at hu
              dsimp only [canonicalHodgePieceOfCInfHarmonics] at hu
              simp only [hp, ↓reduceIte] at hu
              rw [(Submodule.mem_bot ℂ).mp hu, map_zero]; exact Submodule.zero_mem _)
          Pk'
      exact Polarization.ofIsComplHodgeSubstructures Wp WL hcompl Pp PL

/-- **UNCONDITIONAL CANONICAL POLARIZATION IN EVERY DEGREE `k : ℕ`**:
For **EVERY** smooth projective variety `X / Spec ℂ` of dimension `d`, **EVERY** projective
embedding `e : ProjectiveEmbedding toSpecC`, and **EVERY** `k : ℕ`, constructs a genuine
`Polarization` on `smoothProjective_canonicalPureHodgeStructure k`! -/
def smoothProjective_canonicalPolarization
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    Polarization
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k) := by
  by_cases hkd : k ≤ d
  · exact smoothProjective_canonicalPolarization_of_le (d := d) e hkd
  · by_cases hk2d : k ≤ 2 * d
    · let k₀ := 2 * d - k
      have hk₀ : k₀ ≤ d := by omega
      let P₀ := smoothProjective_canonicalPolarization_of_le (d := d) e hk₀
      let φ : (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) k₀).carrier ≃ₗ[ℚ]
          (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) k).carrier :=
        (smoothProjective_hardLefschetzEquiv (d := d) e hk₀).trans
          (cohomCastEquiv (by omega : 2 * d - k₀ = k))
      refine Polarization.ofHodgeShiftEquiv ((k : ℤ) - (d : ℤ)) (by omega) φ ?_ P₀
      intro p u hu
      let u' : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k₀) := u
      have h1 := (smoothProjective_hardLefschetz_mem_hodgePiece_iff (d := d) e hk₀ p u').mp hu
      have hcast : ∀ {a b : ℕ} (hab : a = b) (r : ℤ)
          (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a)),
          z ∈ (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) a).hodgePiece r →
          LinearMap.baseChange ℂ (cohomCast hab) z ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d)
              (toSpecC := toSpecC) b).hodgePiece r := by
        rintro a _ rfl r z hz
        have hid : LinearMap.baseChange ℂ
            (cohomCast (T := TopCat.of (ComplexPoints toSpecC)) (rfl : a = a)) z = z := by
          change (LinearMap.baseChange ℂ LinearMap.id) z = z
          rw [LinearMap.baseChange_id]; rfl
        rw [hid]; exact hz
      have h2 := hcast (by omega : k₀ + 2 * (d - k₀) = k) (p + ((d - k₀ : ℕ) : ℤ)) _ h1
      have hidx : p + ((d - k₀ : ℕ) : ℤ) = p + ((k : ℤ) - (d : ℤ)) := by omega
      rw [hidx] at h2
      let fpow : (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) k₀).carrier →ₗ[ℚ]
          (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) (k₀ + 2 * (d - k₀))).carrier :=
        e.canonicalLefschetzPowGeneral k₀ (d - k₀)
      let fcast : (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) (k₀ + 2 * (d - k₀))).carrier →ₗ[ℚ]
          (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) k).carrier :=
        cohomCast (by omega : k₀ + 2 * (d - k₀) = k)
      have hφ_eq : ∀ z : Complexification
            (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k₀).carrier,
          LinearMap.baseChange ℂ φ.toLinearMap z =
            LinearMap.baseChange ℂ fcast (LinearMap.baseChange ℂ fpow z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          congr 1
          have hφv : φ.toLinearMap v =
              cohomCast (by omega : 2 * d - k₀ = k)
                (cohomCast (by omega : k₀ + 2 * (d - k₀) = 2 * d - k₀)
                  (e.canonicalLefschetzPowGeneral k₀ (d - k₀) v)) := by
            change cohomCastEquiv (by omega : 2 * d - k₀ = k)
                (cohomCastEquiv (by omega : k₀ + 2 * (d - k₀) = 2 * d - k₀)
                  (e.canonicalLefschetzPowGeneral k₀ (d - k₀) v)) = _
            rw [cohomCastEquiv_apply, cohomCastEquiv_apply]
          rw [hφv]
          exact cohomCast_comp (by omega : k₀ + 2 * (d - k₀) = 2 * d - k₀)
            (by omega : 2 * d - k₀ = k) (e.canonicalLefschetzPowGeneral k₀ (d - k₀) v)
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      rw [hφ_eq u]; exact h2
    · have hsub : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d)
          (toSpecC := toSpecC) (by omega)
      haveI : Subsingleton
          (smoothProjective_canonicalPureHodgeStructure (d := d)
            (toSpecC := toSpecC) k).carrier := hsub
      have hC0 : ∀ u : Complexification
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k).carrier,
          u = 0 := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul c v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact
        { form := 0
          parity_symm := fun _ _ ↦ by change (0 : ℚ) = (-1 : ℚ) ^ k * 0; ring
          hodgeRiemann_ortho := fun _ _ _ u _ _ _ ↦ by rw [hC0 u, map_zero, LinearMap.zero_apply]
          hodgeRiemann_pos := fun u hu ↦ (hu (hC0 u)).elim }

/-- **UNCONDITIONAL CANONICAL POLARIZED PURE `ℚ`-HODGE STRUCTURE (`Scheme.{0}`)**
(`smoothProjective_canonicalPolarizedHodgeStructure`):
ZERO free fields, ZERO extra hypotheses, ZERO Legacy dependencies! -/
def smoothProjective_canonicalPolarizedHodgeStructure
    {X : Scheme.{0}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{0}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    PolarizedHodgeStructure (k : ℤ) where
  toPureHodgeStructure :=
    smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k
  polarization :=
    smoothProjective_canonicalPolarization (d := d)
      (Classical.choice hproj.exists_closedImmersion) k

/-- **Universe-Polymorphic Semisimplicity of Any Polarized Pure `ℚ`-Hodge Structure**:
for ANY universe `u`, any `V : PureHodgeStructure.{u} k` equipped with `P : Polarization V`,
every `HodgeSubstructure W` admits a complementary `HodgeSubstructure W'` (`V = W ⊕ W'`). -/
theorem _root_.HodgeConjecture.Polarization.exists_hodge_complement
    {k : ℤ} {V : PureHodgeStructure.{u} k}
    (P : Polarization V) (W : HodgeSubstructure V) :
    ∃ W' : HodgeSubstructure V, IsCompl W.toSubmodule W'.toSubmodule := by
  have hdisj : Disjoint W.toSubmodule (P.form.orthogonal W.toSubmodule) := by
    rw [Submodule.disjoint_def]
    intro x hxW hxPerp
    by_contra hx0
    let u : Complexification V.carrier := complexificationMap V.carrier x
    have hu0 : u ≠ 0 := fun h ↦ hx0 (complexificationMap_injective V.carrier (by simpa [u] using h))
    have huW : u ∈ complexifySubmodule W.toSubmodule :=
      complexificationMap_mem_complexifySubmodule hxW
    have hCuW : V.weilOperator u ∈ complexifySubmodule W.toSubmodule := W.weilOperator_mem huW
    have huPerp : u ∈ (complexifyBilinForm P.form).orthogonal
        (complexifySubmodule W.toSubmodule) := by
      rw [← complexifySubmodule_orthogonal_eq]
      exact complexificationMap_mem_complexifySubmodule hxPerp
    have hzero : complexifyBilinForm P.form (V.weilOperator u)
        (complexificationConj V.carrier u) = 0 := by
      rw [complexificationConj_complexificationMap]
      exact huPerp _ hCuW
    have hpos := P.hodgeRiemann_pos u hu0
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  have hcompl : IsCompl W.toSubmodule (P.form.orthogonal W.toSubmodule) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint P.isRefl).mpr hdisj
  refine ⟨⟨P.form.orthogonal W.toSubmodule, ?_⟩, hcompl⟩
  classical
  intro z hz p
  rw [complexifySubmodule_orthogonal_eq] at hz ⊢
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw
  let dw := DirectSum.decompose V.hodgePiece w
  have hwsum : w = ∑ r ∈ dw.support, (dw r : Complexification V.carrier) :=
    (DirectSum.sum_support_decompose V.hodgePiece w).symm
  conv_lhs => rw [hwsum]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hrp : r + p = k
  · let dz := DirectSum.decompose V.hodgePiece z
    have hzsum : z = ∑ q ∈ dz.support, (dz q : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece z).symm
    have hpair_z : complexifyBilinForm P.form (dw r : Complexification V.carrier) z = 0 :=
      hz _ (W.hodge_decomp w hw r)
    rw [hzsum, map_sum] at hpair_z
    have hsingle :
        (∑ q ∈ dz.support,
          complexifyBilinForm P.form (dw r : Complexification V.carrier)
            (dz q : Complexification V.carrier)) =
          complexifyBilinForm P.form (dw r : Complexification V.carrier)
            (dz p : Complexification V.carrier) := by
      by_cases hp : p ∈ dz.support
      · refine Finset.sum_eq_single p ?_ (fun h ↦ absurd hp h)
        intro q _ hqp
        exact P.hodgeRiemann_ortho r q (by omega) _ (dw r).property _ (dz q).property
      · have hzp : (dz p : Complexification V.carrier) = 0 := by
          have : dz p = 0 := by simpa [DFinsupp.mem_support_toFun] using hp
          simp [this]
        rw [hzp, map_zero]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        exact P.hodgeRiemann_ortho r q (fun hEq ↦ hp (by rwa [show p = q by omega]))
          _ (dw r).property _ (dz q).property
    rw [← hsingle]; exact hpair_z
  · exact P.hodgeRiemann_ortho r p hrp (dw r) (dw r).property
      (DirectSum.decompose V.hodgePiece z p) (DirectSum.decompose V.hodgePiece z p).property

/-- **UNCONDITIONAL SEMISIMPLICITY OF CANONICAL HODGE STRUCTURES ON EVERY SMOOTH PROJECTIVE
VARIETY `X / Spec ℂ` (ALL UNIVERSES `u`)**:
Every `HodgeSubstructure W` of `H^k_sing(X(ℂ), ℚ)` admits a complementary `HodgeSubstructure W'`
satisfying `IsCompl W.toSubmodule W'.toSubmodule` (`H^k = W ⊕ W'`)! -/
theorem smoothProjective_hodgeStructure_semisimple
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC] (k : ℕ)
    (W : HodgeSubstructure
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k)) :
    ∃ W' : HodgeSubstructure
        (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k),
      IsCompl W.toSubmodule W'.toSubmodule :=
  (smoothProjective_canonicalPolarization (d := d)
    (Classical.choice hproj.exists_closedImmersion) k).exists_hodge_complement W

end HodgeRiemannAndPolarization

end HodgeConjecture.Cohomology
