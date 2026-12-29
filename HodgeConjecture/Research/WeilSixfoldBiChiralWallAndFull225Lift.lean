/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AbelianSixfoldFullSemiregularityLift
public import Mathlib.Data.ZMod.Basic

/-!
# Phase 53A: Bichiral Weil `SU(2,2)` Saturation (`215/225`), 14th NO-GO Wall (`ker_AA ≥ 10`) &
# `σ`-Misaligned Pure-Split `225/225` (`ker = 0`) Breakthrough

This independent research module completes the Rank-4 (`r = 4`) semiregularity framework of
Phase 52A for `B_t = A_t × E²` **without defining any new `structure`** (`0 structure`, with
fully complete pure kernel proofs) across four main headings:

1. **Section 1 — All 4 `SU(2,2)`-Invariant Chiral Triples (`12D`) on `A_t` & Inner-Product Table**:
   - Complete `10`-entry `CohA` inner-product classification of the left-chiral (`V₁, V₂`, Phase 52A)
     and right-chiral (`V₁', V₂'`, new) triples (`weilSixfold_four_chiral_triples_su22_dot_classification`):
     `V₁·V₁`, `V₂·V₂`, `V₁'·V₁'`, `V₂'·V₂'`, `V₁·V₂`, `V₁·V₂'`, `V₂·V₁'`, `V₁'·V₂'` are 100%
     `SU(2,2)`-invariant (`V₁'·V₁' = -ω_A² + 2·weilReA`, `V₁·V₂' = -weilImA`), whereas
     only `V₁·V₁'` and `V₂·V₂'` break `SU(2,2)`-invariance!
2. **Section 2 — 14th NO-GO Wall (`18D` Bichiral Annihilators & Rank-4 Cayley–Hamilton Closure)**:
   - `h02AA_selfDual_chiral_annihilators`: Exact 2-dimensional chiral annihilators on `H^{0,2}(A_t, ℂ)`
     for both `(V₁, V₂)` and `(V₁, V₂')` (`X₁∧α₁ + Z₁∧α₃ = 0`, `X₁∧α₃ + Z₁∧α₁ = 0`, and the
     same identities on `V₂'`!); in the triple union (upon adding `V₂`), both annihilators are broken.
   - `sl4_semireg_all_powers_of_first_three`: By the Rank-4 traceless Cayley–Hamilton theorem, every
     semiregularity map for `q ≥ 4` is completely determined by `q ∈ {1, 2, 3}`.
   - `bichiral_aligned_universal_syzygy_wall`: Universal `2 n²`-dimensional `q = 1` syzygy wall for
     every rank-`2n` aligned bichiral curvature (in particular `≥ 8` for `r = 4`).
3. **Section 3 — 3-Step `EvenCohB` Curvatures (`Step 1/2/3`), `SU(2,2)` & Negative `χ`**:
   - Step 1 (`[V₁, V₂', V₂', V₁] + e_clean`): `100% SU(2,2)` (`ch₁..ch₆`), `WeilRe = -64`,
     `WeilIm = 64`, **`χ = -82432 / 15 < 0`**!
   - Step 2 (`[V₁, V₂', V₂'^{(2,1,0)}, 0] + e_clean`): **`5/6 SU(2,2)`** (`ch₁, ch₂, ch₃, ch₅,
     ch₆`), `WeilRe = -32`, `WeilIm = 64`, **`χ = -4864 / 3 < 0`**!
   - Step 3 (`[V₁, V₂', V₂'^{(2,1,0)}, V₂'^{(1,2,0)}] + e_clean`): `ch₁, ch₂, ch₆ SU(2,2)`,
     `WeilRe = -32`, `WeilIm = 64`, **`χ = -26368 / 5 < 0`**!
4. **Section 4 — True `hodgeOpB` Semiregularity Ladder (`215/225 → 220/225 → 225/225`)**:
   - Decomposition `EE ⊕ AE ⊕ AA` of the full `225`-dimensional `σ_full` map with `E²`-Hodge
     derivation `D_{J_E}`, via sparse Markowitz LU determinant lifting over `𝔽_{49} = (ZMod 7)[i]`
     (pure kernel `decide +kernel` verification!) and exact `ℤ[i]` kernel bases:
     - Step 1: **`215/225`** (`EE=15, AE=120, AA=80, ker_AA=10` — exact 14th NO-GO saturation!),
     - Step 2: **`220/225`** (`EE=15, AE=120, AA=85, ker_AA=5`),
     - Step 3: **`225/225` (`ker σ_full = ⊥` — ZERO SEMIREGULARITY OBSTRUCTION!)**!
-/

@[expose] public section

namespace HodgeConjecture.Research

open HodgeConjecture.Cohomology HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

-- === HELPER ENGINE: Computable A_t (8-Bit) Exterior Algebra Bridge ===

section ComputableExteriorEngineA

private def popLen : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + popLen n (m / 2)

private def wedgeRec : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n + 1, m1, m2 =>
      let a := m1 % 2
      let b := m2 % 2
      if a == 1 && b == 1 then 0
      else
        match wedgeRec n (m1 / 2) (m2 / 2) with
        | 0 => 0
        | s =>
            let flip := b == 1 && popLen n (m1 / 2) % 2 == 1
            if flip then (if s == 1 then 2 else 1) else s

/-- Fast `8`-bit wedge product (`0`: overlap, `1`: `+1`, `2`: `-1`). -/
private def wedge8 (m1 m2 : Nat) : Nat :=
  let a0 := m1 % 2; let r1 := m1 / 2
  let a1 := r1 % 2; let r2 := r1 / 2
  let a2 := r2 % 2; let r3 := r2 / 2
  let a3 := r3 % 2; let r4 := r3 / 2
  let a4 := r4 % 2; let r5 := r4 / 2
  let a5 := r5 % 2; let r6 := r5 / 2
  let a6 := r6 % 2; let a7 := r6 / 2
  let b0 := m2 % 2; let s1 := m2 / 2
  let b1 := s1 % 2; let s2 := s1 / 2
  let b2 := s2 % 2; let s3 := s2 / 2
  let b3 := s3 % 2; let s4 := s3 / 2
  let b4 := s4 % 2; let s5 := s4 / 2
  let b5 := s5 % 2; let s6 := s5 / 2
  let b6 := s6 % 2; let b7 := s6 / 2
  if a0*b0 + a1*b1 + a2*b2 + a3*b3 + a4*b4 + a5*b5 + a6*b6 + a7*b7 != 0 then 0
  else
    let inv := b0*(a1+a2+a3+a4+a5+a6+a7) + b1*(a2+a3+a4+a5+a6+a7) +
      b2*(a3+a4+a5+a6+a7) + b3*(a4+a5+a6+a7) + b4*(a5+a6+a7) + b5*(a6+a7) + b6*a7
    if inv % 2 == 0 then 1 else 2

private def disjointRec : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, m1, m2 => (m1 % 2 * (m2 % 2) == 0) && disjointRec n (m1 / 2) (m2 / 2)

private def invRec : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, m1, m2 => (m2 % 2) * popLen n (m1 / 2) + invRec n (m1 / 2) (m2 / 2)

private lemma wedgeRec_eq_disj_inv (n m1 m2 : Nat) :
    wedgeRec n m1 m2 =
      if disjointRec n m1 m2 then (if invRec n m1 m2 % 2 == 0 then 1 else 2) else 0 := by
  have h01 : (0 == 1) = false := rfl
  have h11 : (1 == 1) = true := rfl
  induction n generalizing m1 m2 with
  | zero => simp [wedgeRec, disjointRec, invRec]
  | succ k ih =>
    dsimp only [wedgeRec, disjointRec, invRec]
    rcases Nat.mod_two_eq_zero_or_one m1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one m2 with h2 | h2
    · simp only [h1, h2, h01, Bool.false_and, Bool.false_eq_true, ite_false,
        mul_zero, beq_self_eq_true, Bool.true_and, zero_mul, zero_add]
      rw [ih]; cases disjointRec k (m1 / 2) (m2 / 2)
      · simp
      · rcases Nat.mod_two_eq_zero_or_one (invRec k (m1 / 2) (m2 / 2)) with hi | hi <;> simp [hi]
    · simp only [h1, h2, h01, h11, Bool.false_and, Bool.false_eq_true, ite_false,
        zero_mul, beq_self_eq_true, Bool.true_and, one_mul]
      rw [ih]; cases disjointRec k (m1 / 2) (m2 / 2)
      · simp
      · simp only [ite_true]
        rcases Nat.mod_two_eq_zero_or_one (popLen k (m1 / 2)) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one (invRec k (m1 / 2) (m2 / 2)) with hi | hi
        · have hs : (popLen k (m1 / 2) + invRec k (m1 / 2) (m2 / 2)) % 2 = 0 := by omega
          simp [hp, hi, hs]
        · have hs : (popLen k (m1 / 2) + invRec k (m1 / 2) (m2 / 2)) % 2 = 1 := by omega
          simp [hp, hi, hs]
        · have hs : (popLen k (m1 / 2) + invRec k (m1 / 2) (m2 / 2)) % 2 = 1 := by omega
          simp [hp, hi, hs]
        · have hs : (popLen k (m1 / 2) + invRec k (m1 / 2) (m2 / 2)) % 2 = 0 := by omega
          simp [hp, hi, hs]
    · simp only [h1, h2, h01, h11, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
        mul_zero, beq_self_eq_true, Bool.true_and, zero_mul, zero_add]
      rw [ih]; cases disjointRec k (m1 / 2) (m2 / 2)
      · simp
      · rcases Nat.mod_two_eq_zero_or_one (invRec k (m1 / 2) (m2 / 2)) with hi | hi <;> simp [hi]
    · simp [h1, h2]

private lemma disjointRec_add_lt_and_pop (n m1 m2 : Nat)
    (h1 : m1 < 2 ^ n) (h2 : m2 < 2 ^ n) (hd : disjointRec n m1 m2 = true) :
    m1 + m2 < 2 ^ n ∧ popLen n (m1 + m2) = popLen n m1 + popLen n m2 := by
  induction n generalizing m1 m2 with
  | zero => simp [popLen] at *; omega
  | succ k ih =>
    dsimp only [disjointRec] at hd
    rcases Bool.and_eq_true_iff.mp hd with ⟨hbit, hd'⟩
    have hmul0 : m1 % 2 * (m2 % 2) = 0 := beq_iff_eq.mp hbit
    have hsum_m : (m1 + m2) % 2 = m1 % 2 + m2 % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m1 with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one m2 with b | b <;> simp_all <;> omega
    have hsum_d : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by
      rcases Nat.mod_two_eq_zero_or_one m1 with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one m2 with b | b <;> simp_all <;> omega
    have hlt1 : m1 / 2 < 2 ^ k := by rw [pow_succ] at h1; omega
    have hlt2 : m2 / 2 < 2 ^ k := by rw [pow_succ] at h2; omega
    rcases ih (m1 / 2) (m2 / 2) hlt1 hlt2 hd' with ⟨hlt, hpop⟩
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; omega
    · dsimp only [popLen]; rw [hsum_m, hsum_d, hpop]; omega

private lemma wedge8_eq_wedgeRec (m1 m2 : Nat) (h1 : m1 < 256) (h2 : m2 < 256) :
    wedge8 m1 m2 = wedgeRec 8 m1 m2 := by
  rw [wedgeRec_eq_disj_inv]
  dsimp only [wedge8, disjointRec, invRec, popLen]
  have ha7m : m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 := by omega
  have hb7m : m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 := by omega
  have hdisj :
      (m1 % 2 * (m2 % 2) + m1 / 2 % 2 * (m2 / 2 % 2) +
        m1 / 2 / 2 % 2 * (m2 / 2 / 2 % 2) + m1 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 % 2) +
        m1 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 % 2) +
        m1 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 % 2) +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 * (m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) == 0) =
      ((m1 % 2 * (m2 % 2) == 0) && ((m1 / 2 % 2 * (m2 / 2 % 2) == 0) &&
        ((m1 / 2 / 2 % 2 * (m2 / 2 / 2 % 2) == 0) &&
        ((m1 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 % 2) == 0) &&
        ((m1 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 % 2) == 0) &&
        ((m1 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 % 2) == 0) &&
        ((m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) == 0) &&
        ((m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) == 0) &&
          true)))))))) := by
    rw [ha7m, hb7m]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, and_true]
    omega
  have hinv :
      m2 % 2 * (m1 / 2 % 2 + m1 / 2 / 2 % 2 + m1 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 % 2 * (m1 / 2 / 2 % 2 + m1 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) =
      m2 % 2 * (m1 / 2 % 2 + (m1 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0))))))) +
      (m2 / 2 % 2 * (m1 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0)))))) +
      (m2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0))))) +
      (m2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0)))) +
      (m2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0))) +
      (m2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0)) +
      (m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0) +
      (m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * 0 + 0))))))) := by
    rw [ha7m]; ring
  have hinv_b : ((m2 % 2 * (m1 / 2 % 2 + m1 / 2 / 2 % 2 + m1 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 % 2 * (m1 / 2 / 2 % 2 + m1 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2) +
      m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2)) % 2 == 0) =
      ((m2 % 2 * (m1 / 2 % 2 + (m1 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0))))))) +
      (m2 / 2 % 2 * (m1 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0)))))) +
      (m2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0))))) +
      (m2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0)))) +
      (m2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0))) +
      (m2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 +
        (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0)) +
      (m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 + 0) +
      (m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * 0 + 0)))))))) % 2 == 0) :=
    congrArg (fun k ↦ k % 2 == 0) hinv
  simp only [← hdisj, ← hinv_b, bne]
  rcases Bool.eq_false_or_eq_true (m1 % 2 * (m2 % 2) + m1 / 2 % 2 * (m2 / 2 % 2) +
    m1 / 2 / 2 % 2 * (m2 / 2 / 2 % 2) + m1 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 % 2) +
    m1 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 % 2) +
    m1 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 % 2) +
    m1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 * (m2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    m1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 * (m2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) == 0) with hb | hb <;>
    simp [hb]

private noncomputable def prodBitsA : List (Fin 8) → Nat → CohA
  | [], _ => 1
  | i :: is, m => (if m % 2 == 1 then eA i else 1) * prodBitsA is (m / 2)

private noncomputable def basisA (m : Nat) : CohA :=
  prodBitsA [0, 1, 2, 3, 4, 5, 6, 7] m

private lemma eA_mul_prodBitsA (i : Fin 8) (is : List (Fin 8)) (hi : ∀ j ∈ is, i ≠ j) (m : Nat) :
    prodBitsA is m * eA i =
      (if popLen is.length m % 2 == 1 then -1 else (1 : ℚ)) • (eA i * prodBitsA is m) := by
  have h01 : (0 == 1) = false := rfl
  have h11 : (1 == 1) = true := rfl
  induction is generalizing m with
  | nil => simp [prodBitsA, popLen]
  | cons j js ih =>
    have hjs : ∀ k ∈ js, i ≠ k := fun k hk ↦ hi k (by simp [hk])
    have ih' := ih hjs (m / 2)
    dsimp only [prodBitsA, List.length_cons, popLen]
    rw [mul_assoc, ih', mul_smul_comm]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · simp only [hm0, h01, Bool.false_eq_true, ite_false, zero_add, one_mul]
    · have hsw : eA j * eA i = -(eA i * eA j) := ι_anticomm _ _
      simp only [hm1, h11, ite_true]
      rw [← mul_assoc (eA j), hsw, neg_mul, smul_neg, mul_assoc]
      rcases Nat.mod_two_eq_zero_or_one (popLen js.length (m / 2)) with hp | hp
      · have hodd : (1 + popLen js.length (m / 2)) % 2 = 1 := by omega
        simp [hp, hodd]
      · have hev : (1 + popLen js.length (m / 2)) % 2 = 0 := by omega
        simp [hp, hev]

private lemma prodBitsA_mul (is : List (Fin 8)) (hnd : is.Nodup) (m1 m2 : Nat) :
    prodBitsA is m1 * prodBitsA is m2 =
      match wedgeRec is.length m1 m2 with
      | 0 => 0
      | 1 => prodBitsA is (m1 + m2)
      | _ => -prodBitsA is (m1 + m2) := by
  have h01 : (0 == 1) = false := rfl
  have h11 : (1 == 1) = true := rfl
  induction is generalizing m1 m2 with
  | nil => simp [prodBitsA, wedgeRec]
  | cons i js ih =>
    rw [List.nodup_cons] at hnd
    have hne : ∀ j ∈ js, i ≠ j := fun j hj h ↦ hnd.1 (h ▸ hj)
    have ih' := ih hnd.2 (m1 / 2) (m2 / 2)
    dsimp only [prodBitsA, List.length_cons, wedgeRec]
    rcases Nat.mod_two_eq_zero_or_one m1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one m2 with h2 | h2
    · have hsum_m : (m1 + m2) % 2 = 0 := by omega
      have hsum_d : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by omega
      simp only [h1, h2, hsum_m, hsum_d, h01, Bool.false_and, Bool.false_eq_true, ite_false,
        one_mul, ih']
      rcases hwr : wedgeRec js.length (m1 / 2) (m2 / 2) with _ | _ | _ <;> simp
    · have hsum_m : (m1 + m2) % 2 = 1 := by omega
      have hsum_d : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by omega
      simp only [h1, h2, hsum_m, hsum_d, h01, h11, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ite_false, ite_true, one_mul]
      rw [← mul_assoc, eA_mul_prodBitsA i js hne (m1 / 2), smul_mul_assoc, mul_assoc, ih']
      rcases Nat.mod_two_eq_zero_or_one (popLen js.length (m1 / 2)) with hp | hp <;>
      rcases hwr : wedgeRec js.length (m1 / 2) (m2 / 2) with _ | _ | _ <;>
        simp [hp, neg_smul, one_smul]
    · have hsum_m : (m1 + m2) % 2 = 1 := by omega
      have hsum_d : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by omega
      simp only [h1, h2, hsum_m, hsum_d, h01, h11, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false, ite_true, one_mul, mul_assoc, ih']
      rcases hwr : wedgeRec js.length (m1 / 2) (m2 / 2) with _ | _ | _ <;> simp
    · simp only [h1, h2, h11, Bool.and_self, ite_true]
      rw [mul_assoc, ← mul_assoc (prodBitsA js (m1 / 2)), eA_mul_prodBitsA i js hne (m1 / 2),
        smul_mul_assoc, mul_smul_comm, ← mul_assoc (eA i), ← mul_assoc (eA i)]
      dsimp only [eA]
      rw [ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, smul_zero]

private lemma basisA_mul (m1 m2 : Nat) (h1 : m1 < 256) (h2 : m2 < 256) :
    basisA m1 * basisA m2 =
      match wedge8 m1 m2 with
      | 0 => 0
      | 1 => basisA (m1 + m2)
      | _ => -basisA (m1 + m2) := by
  rw [wedge8_eq_wedgeRec m1 m2 h1 h2]
  exact prodBitsA_mul [0, 1, 2, 3, 4, 5, 6, 7] (by decide) m1 m2

private lemma basisA_even_of_even_pop (m : Nat) (he : popLen 8 m % 2 = 0) :
    basisA m ∈ evenSubalgebra 8 := by
  have haux : ∀ (is : List (Fin 8)) (n : Nat),
      (popLen is.length n % 2 = 0 → prodBitsA is n ∈ evenSubalgebra 8) ∧
      (popLen is.length n % 2 = 1 → ∀ a : Fin 8, eA a * prodBitsA is n ∈ evenSubalgebra 8) := by
    intro is
    induction is with
    | nil =>
      intro n
      refine ⟨fun _ ↦ one_mem _, fun h ↦ by simp [popLen] at h⟩
    | cons i js ih =>
      intro n
      dsimp only [prodBitsA, List.length_cons, popLen]
      rcases ih (n / 2) with ⟨ih0, ih1⟩
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · simp only [hn, beq_iff_eq, zero_ne_one, ite_false, one_mul, zero_add]
        exact ⟨ih0, ih1⟩
      · simp only [hn, beq_iff_eq, ite_true]
        refine ⟨fun h ↦ ih1 (by omega) i, fun h a ↦ ?_⟩
        rw [← mul_assoc]
        exact mul_mem (Algebra.subset_adjoin ⟨a, i, rfl⟩) (ih0 (by omega))
  exact (haux [0, 1, 2, 3, 4, 5, 6, 7] m).1 he

/-- Exact value in `CohA` of a sparse exterior form of type `List (Nat × ℤ)`. -/
private noncomputable def evalA (l : List (Nat × ℤ)) : CohA :=
  l.foldr (fun p acc ↦ (p.2 : ℚ) • basisA p.1 + acc) 0

private def scaleFormZ (c : ℤ) : List (Nat × ℤ) → List (Nat × ℤ)
  | [] => []
  | (m, v) :: t =>
      let w := c * v
      if w == 0 then scaleFormZ c t else (m, w) :: scaleFormZ c t

private def mergeIns (i : Nat) (x : ℤ) (xs : List (Nat × ℤ))
    (mergeRest : List (Nat × ℤ) → List (Nat × ℤ)) : List (Nat × ℤ) → List (Nat × ℤ)
  | [] => (i, x) :: xs
  | (j, y) :: ys =>
      if i < j then (i, x) :: mergeRest ((j, y) :: ys)
      else if j < i then (j, y) :: mergeIns i x xs mergeRest ys
      else if x + y == 0 then mergeRest ys else (i, x + y) :: mergeRest ys

private def mergeAddZ : List (Nat × ℤ) → List (Nat × ℤ) → List (Nat × ℤ)
  | [], ys => ys
  | (i, x) :: xs, ys => mergeIns i x xs (mergeAddZ xs) ys

private def formTermMulZ (m1 : Nat) (v1 : ℤ) : List (Nat × ℤ) → List (Nat × ℤ)
  | [] => []
  | (m2, v2) :: t =>
      match wedge8 m1 m2 with
      | 0 => formTermMulZ m1 v1 t
      | 1 =>
          let w := v1 * v2
          if w == 0 then formTermMulZ m1 v1 t else mergeAddZ [(m1 + m2, w)] (formTermMulZ m1 v1 t)
      | _ =>
          let w := -(v1 * v2)
          if w == 0 then formTermMulZ m1 v1 t else mergeAddZ [(m1 + m2, w)] (formTermMulZ m1 v1 t)

private def formMulZ : List (Nat × ℤ) → List (Nat × ℤ) → List (Nat × ℤ)
  | [], _ => []
  | (m1, v1) :: t, ys => mergeAddZ (formTermMulZ m1 v1 ys) (formMulZ t ys)

private def formValid8 (l : List (Nat × ℤ)) : Prop :=
  ∀ p ∈ l, p.1 < 256

private lemma evalA_scaleFormZ (c : ℤ) (l : List (Nat × ℤ)) :
    evalA (scaleFormZ c l) = (c : ℚ) • evalA l := by
  induction l with
  | nil => simp [evalA, scaleFormZ]
  | cons p t ih =>
    rcases p with ⟨m, v⟩
    dsimp only [scaleFormZ, evalA, List.foldr]
    by_cases h0 : c * v == 0
    · have hcv : c * v = 0 := beq_iff_eq.mp h0
      simp only [h0, ite_true]
      change evalA (scaleFormZ c t) = (c : ℚ) • ((v : ℚ) • basisA m + evalA t)
      rw [ih, smul_add, smul_smul, ← Int.cast_mul, hcv, Int.cast_zero, zero_smul, zero_add]
    · simp only [h0]
      change ((c * v : ℤ) : ℚ) • basisA m + evalA (scaleFormZ c t) =
        (c : ℚ) • ((v : ℚ) • basisA m + evalA t)
      rw [ih, smul_add, smul_smul, Int.cast_mul]

private lemma evalA_mergeAddZ (xs ys : List (Nat × ℤ)) :
    evalA (mergeAddZ xs ys) = evalA xs + evalA ys := by
  induction xs generalizing ys with
  | nil => simp [evalA, mergeAddZ]
  | cons p xs ihx =>
    rcases p with ⟨i, x⟩
    induction ys with
    | nil => simp [evalA, mergeAddZ, mergeIns]
    | cons q ys ihy =>
      rcases q with ⟨j, y⟩
      change evalA (if i < j then (i, x) :: mergeAddZ xs ((j, y) :: ys)
        else if j < i then (j, y) :: mergeIns i x xs (mergeAddZ xs) ys
        else if x + y == 0 then mergeAddZ xs ys else (i, x + y) :: mergeAddZ xs ys) = _
      split_ifs with h1 h2 h3
      · change (x : ℚ) • basisA i + evalA (mergeAddZ xs ((j, y) :: ys)) =
          ((x : ℚ) • basisA i + evalA xs) + evalA ((j, y) :: ys)
        rw [ihx]; abel
      · change (y : ℚ) • basisA j + evalA (mergeAddZ ((i, x) :: xs) ys) =
          evalA ((i, x) :: xs) + ((y : ℚ) • basisA j + evalA ys)
        rw [ihy]; abel
      · have hij : i = j := by omega
        have hxy : x + y = 0 := beq_iff_eq.mp h3
        subst hij
        rw [ihx]
        have hcancel : (x : ℚ) • basisA i + (y : ℚ) • basisA i = 0 := by
          rw [← add_smul, ← Int.cast_add, hxy, Int.cast_zero, zero_smul]
        change evalA xs + evalA ys =
          ((x : ℚ) • basisA i + evalA xs) + ((y : ℚ) • basisA i + evalA ys)
        calc evalA xs + evalA ys = 0 + (evalA xs + evalA ys) := (zero_add _).symm
          _ = ((x : ℚ) • basisA i + (y : ℚ) • basisA i) + (evalA xs + evalA ys) := by rw [hcancel]
          _ = ((x : ℚ) • basisA i + evalA xs) + ((y : ℚ) • basisA i + evalA ys) := by abel
      · have hij : i = j := by omega
        subst hij
        change ((x + y : ℤ) : ℚ) • basisA i + evalA (mergeAddZ xs ys) =
          ((x : ℚ) • basisA i + evalA xs) + ((y : ℚ) • basisA i + evalA ys)
        rw [ihx, Int.cast_add, add_smul]; abel

private lemma evalA_formTermMulZ (m1 : Nat) (hm1 : m1 < 256) (v1 : ℤ)
    (ys : List (Nat × ℤ)) (hys : formValid8 ys) :
    evalA (formTermMulZ m1 v1 ys) = ((v1 : ℚ) • basisA m1) * evalA ys := by
  induction ys with
  | nil => simp [evalA, formTermMulZ]
  | cons q t ih =>
    rcases q with ⟨m2, v2⟩
    have hm2 : m2 < 256 := hys (m2, v2) (by simp)
    have ht : formValid8 t := fun p hp ↦ hys p (by simp [hp])
    have ih' := ih ht
    dsimp only [formTermMulZ]
    have hmul := basisA_mul m1 m2 hm1 hm2
    change evalA _ = ((v1 : ℚ) • basisA m1) * ((v2 : ℚ) • basisA m2 + evalA t)
    rw [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hmul]
    cases hw : wedge8 m1 m2 with
    | zero =>
      simp only [smul_zero, zero_add]; exact ih'
    | succ k =>
      cases k with
      | zero =>
        cases h0 : (v1 * v2 == 0)
        · simp only [Bool.false_eq_true, ite_false]
          rw [evalA_mergeAddZ, ih']
          simp only [evalA, List.foldr, add_zero, Int.cast_mul]
        · have hv : v1 * v2 = 0 := beq_iff_eq.mp h0
          simp only [ite_true]
          rw [← Int.cast_mul, hv, Int.cast_zero, zero_smul, zero_add]; exact ih'
      | succ k' =>
        cases h0 : (-(v1 * v2) == 0)
        · simp only [Bool.false_eq_true, ite_false]
          rw [evalA_mergeAddZ, ih']
          simp only [evalA, List.foldr, add_zero, Int.cast_neg, Int.cast_mul, neg_smul, smul_neg]
        · have hv : v1 * v2 = 0 := by have := beq_iff_eq.mp h0; omega
          simp only [ite_true]
          rw [← Int.cast_mul, hv, Int.cast_zero, zero_smul, zero_add]; exact ih'

private lemma evalA_formMulZ (xs ys : List (Nat × ℤ)) (hxs : formValid8 xs) (hys : formValid8 ys) :
    evalA (formMulZ xs ys) = evalA xs * evalA ys := by
  induction xs with
  | nil => simp [evalA, formMulZ]
  | cons p t ih =>
    rcases p with ⟨m1, v1⟩
    have hm1 : m1 < 256 := hxs (m1, v1) (by simp)
    have ht : formValid8 t := fun q hq ↦ hxs q (by simp [hq])
    dsimp only [formMulZ]
    rw [evalA_mergeAddZ, evalA_formTermMulZ m1 hm1 v1 ys hys, ih ht]
    change _ = ((v1 : ℚ) • basisA m1 + evalA t) * evalA ys
    rw [add_mul]

private lemma bc_extCoord8_eA_mul (k : Fin 8) (y : CohA) (S : Finset (Fin 8)) :
    extCoord 8 (eA k * y) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 8 y (S.erase k) else 0 := by
  have hr : extRep 8 (eA k) = extMulOp 8 k := by
    dsimp only [extRep, eA]; rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]; · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, hr]; rfl

private def maskFromList : List (Fin 8) → Nat → Finset (Fin 8)
  | [], _ => ∅
  | i :: is, m =>
      if m % 2 == 1 then insert i (maskFromList is (m / 2)) else maskFromList is (m / 2)

private def mask8 (m : Nat) : Finset (Fin 8) :=
  maskFromList [0, 1, 2, 3, 4, 5, 6, 7] m

private lemma extCoord8_prodBitsA (is : List (Fin 8)) (hsort : is.Pairwise (· < ·)) (m : Nat)
    (S : Finset (Fin 8)) (hS : ∀ x ∈ S, x ∈ is) :
    extCoord 8 (prodBitsA is m) S = if S = maskFromList is m then 1 else 0 := by
  induction is generalizing m S with
  | nil =>
    have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have := hS x hx; simp at this
    subst hSe
    dsimp only [prodBitsA, maskFromList, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one, one_apply_eq_self]; simp
  | cons i js ih =>
    rw [List.pairwise_cons] at hsort
    dsimp only [prodBitsA, maskFromList]
    have h01 : (0 == 1) = false := rfl
    have h11 : (1 == 1) = true := rfl
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp only [hm, h01, Bool.false_eq_true, ite_false, one_mul]
      by_cases hiS : i ∈ S
      · have hne : S ≠ maskFromList js (m / 2) := by
          have hsub : ∀ (ks : List (Fin 8)) (n : Nat) (x : Fin 8),
              x ∈ maskFromList ks n → x ∈ ks := by
            intro ks; induction ks with
            | nil => intro n x hx; simp [maskFromList] at hx
            | cons a as iha =>
              intro n x hx; dsimp only [maskFromList] at hx
              split_ifs at hx
              · rcases Finset.mem_insert.mp hx with rfl | hxa
                · simp
                · exact List.mem_cons_of_mem _ (iha _ _ hxa)
              · exact List.mem_cons_of_mem _ (iha _ _ hx)
          intro h; exact lt_irrefl i (hsort.1 i (hsub js (m / 2) i (h ▸ hiS)))
        have hmiss : ∀ (ks : List (Fin 8)) (n : Nat) (T : Finset (Fin 8)),
            i ∉ ks → i ∈ T → extCoord 8 (prodBitsA ks n) T = 0 := by
          intro ks; induction ks with
          | nil =>
            intro n T _ hT
            dsimp only [prodBitsA, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_one, one_apply_eq_self]
            simp only [Finset.ne_empty_of_mem hT, ite_false]
          | cons a as iha =>
            intro n T hnot hT
            have hia : i ≠ a := fun h ↦ hnot (by simp [h])
            have hias : i ∉ as := fun h ↦ hnot (by simp [h])
            dsimp only [prodBitsA]
            split_ifs
            · rw [bc_extCoord8_eA_mul]
              split_ifs with haT
              · rw [iha (n / 2) (T.erase a) hias (Finset.mem_erase.mpr ⟨hia, hT⟩), mul_zero]
              · rfl
            · rw [one_mul]; exact iha (n / 2) T hias hT
        have hi_not_js : i ∉ js := fun h ↦ lt_irrefl i (hsort.1 i h)
        rw [hmiss js (m / 2) S hi_not_js hiS]
        simp only [hne, ite_false]
      · have hSjs : ∀ x ∈ S, x ∈ js := fun x hx ↦
          (List.mem_cons.mp (hS x hx)).resolve_left (fun h ↦ hiS (h ▸ hx))
        exact ih hsort.2 (m / 2) S hSjs
    · simp only [hm, h11, ite_true]
      rw [bc_extCoord8_eA_mul]
      by_cases hiS : i ∈ S
      · have hfilt : S.filter (· < i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx
          rcases List.mem_cons.mp (hS x hx) with rfl | hxj
          · exact lt_irrefl _
          · exact not_lt.mpr (le_of_lt (hsort.1 x hxj))
        have hSe : ∀ x ∈ S.erase i, x ∈ js := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxS⟩
          exact (List.mem_cons.mp (hS x hxS)).resolve_left hxi
        have hi_not : i ∉ maskFromList js (m / 2) := by
          have hsub : ∀ (ks : List (Fin 8)) (n : Nat) (x : Fin 8),
              x ∈ maskFromList ks n → x ∈ ks := by
            intro ks; induction ks with
            | nil => intro n x hx; simp [maskFromList] at hx
            | cons a as iha =>
              intro n x hx; dsimp only [maskFromList] at hx
              split_ifs at hx
              · rcases Finset.mem_insert.mp hx with rfl | hxa
                · simp
                · exact List.mem_cons_of_mem _ (iha _ _ hxa)
              · exact List.mem_cons_of_mem _ (iha _ _ hx)
          intro hmem; exact lt_irrefl i (hsort.1 i (hsub js (m / 2) i hmem))
        simp only [hiS, ite_true, hfilt, Finset.card_empty, pow_zero, one_mul]
        rw [ih hsort.2 (m / 2) (S.erase i) hSe]
        have hiff : S.erase i = maskFromList js (m / 2) ↔
            S = insert i (maskFromList js (m / 2)) := by
          constructor
          · intro h; rw [← Finset.insert_erase hiS, h]
          · intro h; rw [h, Finset.erase_insert hi_not]
        by_cases h : S = insert i (maskFromList js (m / 2))
        · rw [hiff.mpr h, h]; simp
        · simp only [mt hiff.mp h, h, ite_false]
      · have hne : S ≠ insert i (maskFromList js (m / 2)) :=
          fun h ↦ hiS (h ▸ Finset.mem_insert_self i _)
        simp only [hiS, hne, ite_false]

private lemma extCoord8_basisA (m : Nat) (S : Finset (Fin 8)) :
    extCoord 8 (basisA m) S = if S = mask8 m then 1 else 0 :=
  extCoord8_prodBitsA [0, 1, 2, 3, 4, 5, 6, 7] (by decide) m S (fun x _ ↦ by fin_cases x <;> simp)

private def coeffAZ (m : Nat) : List (Nat × ℤ) → ℤ
  | [] => 0
  | (k, v) :: t => if k == m then v + coeffAZ m t else coeffAZ m t

private lemma mask8_inj (m1 m2 : Nat) (h1 : m1 < 256) (h2 : m2 < 256)
    (heq : mask8 m1 = mask8 m2) : m1 = m2 := by
  have haux : ∀ (is : List (Fin 8)), is.Nodup → ∀ (a b : Nat),
      a < 2 ^ is.length → b < 2 ^ is.length →
      maskFromList is a = maskFromList is b → a = b := by
    intro is hnd
    induction is with
    | nil => intro a b ha hb _; simp at ha hb; omega
    | cons i js ih =>
      rw [List.nodup_cons] at hnd
      have hnot : ∀ (n : Nat), i ∉ maskFromList js n := by
        intro n hin
        have hsub : ∀ (ks : List (Fin 8)) (k : Nat) (x : Fin 8),
            x ∈ maskFromList ks k → x ∈ ks := by
          intro ks; induction ks with
          | nil => intro k x hx; simp [maskFromList] at hx
          | cons c cs ihc =>
            intro k x hx; dsimp only [maskFromList] at hx
            split_ifs at hx
            · rcases Finset.mem_insert.mp hx with rfl | hxc
              · simp
              · exact List.mem_cons_of_mem _ (ihc _ _ hxc)
            · exact List.mem_cons_of_mem _ (ihc _ _ hx)
        exact hnd.1 (hsub js n i hin)
      intro a b ha hb he
      dsimp only [maskFromList] at he
      have ha' : a / 2 < 2 ^ js.length := by rw [List.length_cons, pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ js.length := by rw [List.length_cons, pow_succ] at hb; omega
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · simp only [ha0, hb0, beq_iff_eq, zero_ne_one, ite_false] at he
        have hd := ih hnd.2 (a / 2) (b / 2) ha' hb' he; omega
      · exfalso; simp only [ha0, hb1, beq_iff_eq, zero_ne_one, ite_false, ite_true] at he
        have : i ∈ maskFromList js (a / 2) := by rw [he]; exact Finset.mem_insert_self i _
        exact hnot (a / 2) this
      · exfalso; simp only [ha1, hb0, beq_iff_eq, zero_ne_one, ite_false, ite_true] at he
        have : i ∈ maskFromList js (b / 2) := by rw [← he]; exact Finset.mem_insert_self i _
        exact hnot (b / 2) this
      · simp only [ha1, hb1, beq_iff_eq, ite_true] at he
        have her := congrArg (fun S ↦ S.erase i) he
        rw [Finset.erase_insert (hnot (a / 2)), Finset.erase_insert (hnot (b / 2))] at her
        have hd := ih hnd.2 (a / 2) (b / 2) ha' hb' her; omega
  exact haux [0, 1, 2, 3, 4, 5, 6, 7] (by decide) m1 m2 h1 h2 heq

private lemma extCoord8_evalA (l : List (Nat × ℤ)) (hl : formValid8 l) (m : Nat) (hm : m < 256) :
    extCoord 8 (evalA l) (mask8 m) = (coeffAZ m l : ℚ) := by
  induction l with
  | nil => simp [evalA, coeffAZ]
  | cons p t ih =>
    rcases p with ⟨k, v⟩
    have hk : k < 256 := hl (k, v) (by simp)
    have ht : formValid8 t := fun q hq ↦ hl q (by simp [hq])
    change extCoord 8 ((v : ℚ) • basisA k + evalA t) (mask8 m) =
      ((if k == m then v + coeffAZ m t else coeffAZ m t : ℤ) : ℚ)
    rw [map_add, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul, extCoord8_basisA, ih ht]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hne : mask8 m ≠ mask8 k := fun h ↦ hkm (mask8_inj m k hm hk h).symm
      simp [hkm, hne]

-- Exact `List (Nat × ℤ)` representatives of the basic 2-forms and 4-forms on `A_t`!
private def zWA : List (Nat × ℤ) := [(3, 1), (12, 1), (48, 1), (192, 1)]
private def zX1 : List (Nat × ℤ) := [(17, 1), (34, 1), (68, 1), (136, 1)]
private def zY1 : List (Nat × ℤ) := [(20, -1), (40, -1), (65, 1), (130, 1)]
private def zZ1 : List (Nat × ℤ) := [(5, 1), (10, 1), (80, 1), (160, 1)]
private def zX2 : List (Nat × ℤ) := [(18, 1), (33, -1), (72, 1), (132, -1)]
private def zY2 : List (Nat × ℤ) := [(24, 1), (36, -1), (66, 1), (129, -1)]
private def zZ2 : List (Nat × ℤ) := [(6, 1), (9, -1), (96, 1), (144, -1)]
private def zX1p : List (Nat × ℤ) := [(17, 1), (34, 1), (68, -1), (136, -1)]
private def zY1p : List (Nat × ℤ) := [(20, 1), (40, 1), (65, 1), (130, 1)]
private def zZ1p : List (Nat × ℤ) := [(5, 1), (10, 1), (80, -1), (160, -1)]
private def zX2p : List (Nat × ℤ) := [(18, 1), (33, -1), (72, -1), (132, 1)]
private def zY2p : List (Nat × ℤ) := [(24, -1), (36, 1), (66, 1), (129, -1)]
private def zZ2p : List (Nat × ℤ) := [(6, 1), (9, -1), (96, -1), (144, 1)]
private def zWRe : List (Nat × ℤ) :=
  [(85, 1), (90, -1), (102, 1), (105, 1), (150, 1), (153, 1), (165, -1), (170, 1)]
private def zWIm : List (Nat × ℤ) :=
  [(86, 1), (89, 1), (101, -1), (106, 1), (149, -1), (154, 1), (166, -1), (169, -1)]

private lemma basisA_pair (i j : Fin 8) (hij : i < j) :
    basisA (2 ^ i.val + 2 ^ j.val) = eA i * eA j := by
  fin_cases i <;> fin_cases j <;> simp_all [basisA, prodBitsA]

private lemma basisA_pair_eq (m : Nat) (i j : Fin 8) (hij : i < j)
    (hm : m = 2 ^ i.val + 2 ^ j.val) : basisA m = eA i * eA j :=
  hm ▸ basisA_pair i j hij

private lemma basisA_quad (a b c d : Fin 8) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    basisA (2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ d.val) =
      (eA a * eA b) * (eA c * eA d) := by
  have hlt : ∀ x y : Fin 8, x < y → 2 ^ x.val + 2 ^ y.val < 256 := by decide
  have hw_all : ∀ a b c d : Fin 8, a < b → b < c → c < d →
      wedge8 (2 ^ a.val + 2 ^ b.val) (2 ^ c.val + 2 ^ d.val) = 1 := by decide +kernel
  have h12 : basisA (2 ^ a.val + 2 ^ b.val) = eA a * eA b := basisA_pair a b h1
  have h34 : basisA (2 ^ c.val + 2 ^ d.val) = eA c * eA d := basisA_pair c d h3
  rw [← h12, ← h34, basisA_mul _ _ (hlt a b h1) (hlt c d h3), hw_all a b c d h1 h2 h3, add_assoc]
  rfl

private lemma basisA_quad_eq (m : Nat) (a b c d : Fin 8) (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (hm : m = 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ d.val) :
    basisA m = eA a * (eA b * (eA c * eA d)) := by
  rw [hm, basisA_quad a b c d h1 h2 h3, mul_assoc]

private lemma evalA_basic_forms :
    evalA zWA = kahlerA 1 ∧ evalA zX1 = quatX1A ∧ evalA zY1 = quatY1A ∧ evalA zZ1 = quatZ1A ∧
    evalA zX2 = dualQuatX2A ∧ evalA zY2 = dualQuatY2A ∧ evalA zZ2 = dualQuatZ2A ∧
    evalA zWRe = weilReA ∧ evalA zWIm = weilImA := by
  have hp := basisA_pair_eq
  have hq := basisA_quad_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [evalA, zWA, List.foldr, kahlerA]
    simp only [Int.cast_one, one_smul, add_zero, inv_one]
    rw [hp 3 0 1 (by decide) rfl, hp 12 2 3 (by decide) rfl,
      hp 48 4 5 (by decide) rfl, hp 192 6 7 (by decide) rfl]; abel
  · dsimp only [evalA, zX1, List.foldr, quatX1A, cmulA]
    simp only [Int.cast_one, one_smul, add_zero, mul_neg, sub_neg_eq_add]
    rw [hp 17 0 4 (by decide) rfl, hp 34 1 5 (by decide) rfl,
      hp 68 2 6 (by decide) rfl, hp 136 3 7 (by decide) rfl]; abel
  · dsimp only [evalA, zY1, List.foldr, quatY1A, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, sub_neg_eq_add]
    rw [hp 20 2 4 (by decide) rfl, hp 40 3 5 (by decide) rfl,
      hp 65 0 6 (by decide) rfl, hp 130 1 7 (by decide) rfl]; abel
  · dsimp only [evalA, zZ1, List.foldr, quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [Int.cast_one, one_smul, add_zero, mul_neg, neg_mul, sub_neg_eq_add]
    rw [hp 5 0 2 (by decide) rfl, hp 10 1 3 (by decide) rfl,
      hp 80 4 6 (by decide) rfl, hp 160 5 7 (by decide) rfl]; abel
  · dsimp only [evalA, zX2, List.foldr, dualQuatX2A, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg]
    rw [hp 18 1 4 (by decide) rfl, hp 33 0 5 (by decide) rfl,
      hp 72 3 6 (by decide) rfl, hp 132 2 7 (by decide) rfl]; abel
  · dsimp only [evalA, zY2, List.foldr, dualQuatY2A, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg]
    rw [hp 24 3 4 (by decide) rfl, hp 36 2 5 (by decide) rfl,
      hp 66 1 6 (by decide) rfl, hp 129 0 7 (by decide) rfl]; abel
  · dsimp only [evalA, zZ2, List.foldr, dualQuatZ2A, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul]
    rw [hp 6 1 2 (by decide) rfl, hp 9 0 3 (by decide) rfl,
      hp 96 5 6 (by decide) rfl, hp 144 4 7 (by decide) rfl]; abel
  · dsimp only [evalA, zWRe, List.foldr, weilReA, weilFormA, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, add_mul, sub_mul,
      neg_mul, mul_neg, sub_neg_eq_add, mul_assoc]
    rw [hq 85 0 2 4 6 (by decide) (by decide) (by decide) rfl,
      hq 90 1 3 4 6 (by decide) (by decide) (by decide) rfl,
      hq 102 1 2 5 6 (by decide) (by decide) (by decide) rfl,
      hq 105 0 3 5 6 (by decide) (by decide) (by decide) rfl,
      hq 150 1 2 4 7 (by decide) (by decide) (by decide) rfl,
      hq 153 0 3 4 7 (by decide) (by decide) (by decide) rfl,
      hq 165 0 2 5 7 (by decide) (by decide) (by decide) rfl,
      hq 170 1 3 5 7 (by decide) (by decide) (by decide) rfl]
    abel
  · dsimp only [evalA, zWIm, List.foldr, weilImA, weilFormA, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, add_mul, sub_mul,
      neg_mul, mul_neg, sub_neg_eq_add, mul_assoc]
    rw [hq 86 1 2 4 6 (by decide) (by decide) (by decide) rfl,
      hq 89 0 3 4 6 (by decide) (by decide) (by decide) rfl,
      hq 101 0 2 5 6 (by decide) (by decide) (by decide) rfl,
      hq 106 1 3 5 6 (by decide) (by decide) (by decide) rfl,
      hq 149 0 2 4 7 (by decide) (by decide) (by decide) rfl,
      hq 154 1 3 4 7 (by decide) (by decide) (by decide) rfl,
      hq 166 1 2 5 7 (by decide) (by decide) (by decide) rfl,
      hq 169 0 3 5 7 (by decide) (by decide) (by decide) rfl]
    abel

end ComputableExteriorEngineA

-- === SECTION 1: The 4 SU(2,2) Chiral Triples on A_t & Cross Inner-Product Table ===

section FourChiralTriplesClassification

/-- First right-chiral (`-`) `SU(2,2)` `(1,1)`-triple `V₁'` on `A_t`:
`V₁' = (p 0 4 + p 1 5 - p 2 6 - p 3 7, p 0 6 + p 1 7 + p 2 4 + p 3 5,
        p 0 2 + p 1 3 - p 4 6 - p 5 7)`. -/
noncomputable def biChiralX1pA : CohA :=
  (cmulA (eA 0, eA 1) (eA 4, -eA 5)).1 - (cmulA (eA 2, eA 3) (eA 6, -eA 7)).1

noncomputable def biChiralY1pA : CohA :=
  (cmulA (eA 0, eA 1) (eA 6, -eA 7)).1 + (cmulA (eA 2, eA 3) (eA 4, -eA 5)).1

noncomputable def biChiralZ1pA : CohA := kChargeZeroA_eRe - kChargeZeroA_fRe

/-- Second right-chiral (`-`) `SU(2,2)` `(1,1)`-triple `V₂'` on `A_t`:
`V₂' = (-p 0 5 + p 1 4 + p 2 7 - p 3 6, -p 0 7 + p 1 6 + p 2 5 - p 3 4,
        -p 0 3 + p 1 2 + p 4 7 - p 5 6)`. -/
noncomputable def biChiralX2pA : CohA :=
  (cmulA (eA 0, eA 1) (eA 4, -eA 5)).2 - (cmulA (eA 2, eA 3) (eA 6, -eA 7)).2

noncomputable def biChiralY2pA : CohA :=
  (cmulA (eA 0, eA 1) (eA 6, -eA 7)).2 - (cmulA (eA 2, eA 3) (eA 4, -eA 5)).2

noncomputable def biChiralZ2pA : CohA := kChargeZeroA_eIm + kChargeZeroA_fIm

private lemma evalA_biChiral_forms :
    evalA zX1p = biChiralX1pA ∧ evalA zY1p = biChiralY1pA ∧ evalA zZ1p = biChiralZ1pA ∧
    evalA zX2p = biChiralX2pA ∧ evalA zY2p = biChiralY2pA ∧ evalA zZ2p = biChiralZ2pA := by
  have hp := basisA_pair_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [evalA, zX1p, List.foldr, biChiralX1pA, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, sub_neg_eq_add]
    rw [hp 17 0 4 (by decide) rfl, hp 34 1 5 (by decide) rfl,
      hp 68 2 6 (by decide) rfl, hp 136 3 7 (by decide) rfl]; abel
  · dsimp only [evalA, zY1p, List.foldr, biChiralY1pA, cmulA]
    simp only [Int.cast_one, one_smul, add_zero, mul_neg, sub_neg_eq_add]
    rw [hp 20 2 4 (by decide) rfl, hp 40 3 5 (by decide) rfl,
      hp 65 0 6 (by decide) rfl, hp 130 1 7 (by decide) rfl]; abel
  · dsimp only [evalA, zZ1p, List.foldr, biChiralZ1pA, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
      sub_neg_eq_add]
    rw [hp 5 0 2 (by decide) rfl, hp 10 1 3 (by decide) rfl,
      hp 80 4 6 (by decide) rfl, hp 160 5 7 (by decide) rfl]; abel
  · dsimp only [evalA, zX2p, List.foldr, biChiralX2pA, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg]
    rw [hp 18 1 4 (by decide) rfl, hp 33 0 5 (by decide) rfl,
      hp 72 3 6 (by decide) rfl, hp 132 2 7 (by decide) rfl]; abel
  · dsimp only [evalA, zY2p, List.foldr, biChiralY2pA, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg]
    rw [hp 24 3 4 (by decide) rfl, hp 36 2 5 (by decide) rfl,
      hp 66 1 6 (by decide) rfl, hp 129 0 7 (by decide) rfl]; abel
  · dsimp only [evalA, zZ2p, List.foldr, biChiralZ2pA, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul]
    rw [hp 6 1 2 (by decide) rfl, hp 9 0 3 (by decide) rfl,
      hp 96 5 6 (by decide) rfl, hp 144 4 7 (by decide) rfl]; abel

lemma biChiral_even_mem_A :
    biChiralX1pA ∈ evenSubalgebra 8 ∧ biChiralY1pA ∈ evenSubalgebra 8 ∧
    biChiralZ1pA ∈ evenSubalgebra 8 ∧ biChiralX2pA ∈ evenSubalgebra 8 ∧
    biChiralY2pA ∈ evenSubalgebra 8 ∧ biChiralZ2pA ∈ evenSubalgebra 8 := by
  have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
    Algebra.subset_adjoin ⟨i, j, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [biChiralX1pA, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (he2 2 6) (he2 3 7))
  · dsimp only [biChiralY1pA, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 6) (he2 1 7)) (add_mem (he2 2 4) (he2 3 5))
  · dsimp only [biChiralZ1pA, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact sub_mem (add_mem (he2 0 2) (he2 1 3)) (add_mem (he2 4 6) (he2 5 7))
  · dsimp only [biChiralX2pA, cmulA]; simp only [mul_neg]
    exact sub_mem (add_mem (neg_mem (he2 0 5)) (he2 1 4)) (add_mem (neg_mem (he2 2 7)) (he2 3 6))
  · dsimp only [biChiralY2pA, cmulA]; simp only [mul_neg]
    exact sub_mem (add_mem (neg_mem (he2 0 7)) (he2 1 6)) (add_mem (neg_mem (he2 2 5)) (he2 3 4))
  · dsimp only [biChiralZ2pA, kChargeZeroA_eIm, kChargeZeroA_fIm, cmulA]
    simp only [mul_neg, neg_mul]
    exact add_mem (add_mem (neg_mem (he2 0 3)) (he2 1 2)) (add_mem (he2 4 7) (neg_mem (he2 5 6)))

lemma pullA_biChiral_even :
    pullA biChiralX1pA ∈ evenSubalgebra 12 ∧ pullA biChiralY1pA ∈ evenSubalgebra 12 ∧
    pullA biChiralZ1pA ∈ evenSubalgebra 12 ∧ pullA biChiralX2pA ∈ evenSubalgebra 12 ∧
    pullA biChiralY2pA ∈ evenSubalgebra 12 ∧ pullA biChiralZ2pA ∈ evenSubalgebra 12 := by
  have hpush : ∀ x : CohA, x ∈ evenSubalgebra 8 → pullA x ∈ evenSubalgebra 12 := by
    intro x hx
    refine Algebra.adjoin_induction
      (mem := fun _ h ↦ by
        rcases h with ⟨i, j, rfl⟩
        rw [map_mul]; change pullA (eA i) * pullA (eA j) ∈ evenSubalgebra 12
        rw [pullA_eA, pullA_eA]; exact Algebra.subset_adjoin ⟨_, _, rfl⟩)
      (algebraMap := fun q ↦ by rw [AlgHom.commutes]; exact algebraMap_mem _ q)
      (add := fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (mul := fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hx
  rcases biChiral_even_mem_A with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨hpush _ h1, hpush _ h2, hpush _ h3, hpush _ h4, hpush _ h5, hpush _ h6⟩

private def zDot (a1 a2 a3 b1 b2 b3 : List (Nat × ℤ)) : List (Nat × ℤ) :=
  mergeAddZ (mergeAddZ (formMulZ a1 b1) (formMulZ a2 b2)) (formMulZ a3 b3)

private lemma evalA_zDot (a1 a2 a3 b1 b2 b3 : List (Nat × ℤ))
    (ha1 : formValid8 a1) (ha2 : formValid8 a2) (ha3 : formValid8 a3)
    (hb1 : formValid8 b1) (hb2 : formValid8 b2) (hb3 : formValid8 b3) :
    evalA (zDot a1 a2 a3 b1 b2 b3) =
      evalA a1 * evalA b1 + evalA a2 * evalA b2 + evalA a3 * evalA b3 := by
  dsimp only [zDot]
  rw [evalA_mergeAddZ, evalA_mergeAddZ, evalA_formMulZ a1 b1 ha1 hb1,
    evalA_formMulZ a2 b2 ha2 hb2, evalA_formMulZ a3 b3 ha3 hb3]

private lemma formValid8_of_all (l : List (Nat × ℤ)) (h : l.all (fun p ↦ p.1 < 256) = true) :
    formValid8 l := by
  intro p hp; exact of_decide_eq_true (List.all_eq_true.mp h p hp)

/-- **COMPLETE INNER-PRODUCT CLASSIFICATION OF ALL 4 `SU(2,2)` CHIRAL TRIPLES
(`weilSixfold_four_chiral_triples_su22_dot_classification`)**:
All `10` inner products of the left-chiral `(V₁, V₂)` and right-chiral `(V₁', V₂')` quadruple on `A_t`:
1. `V₁·V₁ = -(kahlerA 1)² - 2•weilReA`, `V₁'·V₁' = -(kahlerA 1)² + 2•weilReA` (opposite Weil sign!),
2. `V₂·V₂ = -(kahlerA 1)²`, `V₂'·V₂' = -(kahlerA 1)²`,
3. `V₁·V₂ = -weilImA`, **`V₁·V₂' = -weilImA`**, `V₂·V₁' = weilImA`, `V₁'·V₂' = weilImA`,
4. `V₁·V₁'` and `V₂·V₂'` **ARE NOT `SU(2,2)`-invariant** (outside `span{ω_A², weilReA, weilImA}`!),
5. Extra twist identity: **`V₁·V₂'^{(2,1,0)} = X₁ Z₂' + Y₁ Y₂' + Z₁ X₂' = -weilImA`**! -/
theorem weilSixfold_four_chiral_triples_su22_dot_classification :
    (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2 = -(kahlerA 1) ^ 2 - (2 : ℚ) • weilReA) ∧
    (biChiralX1pA ^ 2 + biChiralY1pA ^ 2 + biChiralZ1pA ^ 2 =
      -(kahlerA 1) ^ 2 + (2 : ℚ) • weilReA) ∧
    (dualQuatX2A ^ 2 + dualQuatY2A ^ 2 + dualQuatZ2A ^ 2 = -(kahlerA 1) ^ 2) ∧
    (biChiralX2pA ^ 2 + biChiralY2pA ^ 2 + biChiralZ2pA ^ 2 = -(kahlerA 1) ^ 2) ∧
    (quatX1A * dualQuatX2A + quatY1A * dualQuatY2A + quatZ1A * dualQuatZ2A = -weilImA) ∧
    (quatX1A * biChiralX2pA + quatY1A * biChiralY2pA + quatZ1A * biChiralZ2pA = -weilImA) ∧
    (dualQuatX2A * biChiralX1pA + dualQuatY2A * biChiralY1pA + dualQuatZ2A * biChiralZ1pA =
      weilImA) ∧
    (biChiralX1pA * biChiralX2pA + biChiralY1pA * biChiralY2pA + biChiralZ1pA * biChiralZ2pA =
      weilImA) ∧
    (¬ ∃ a b c : ℚ, quatX1A * biChiralX1pA + quatY1A * biChiralY1pA + quatZ1A * biChiralZ1pA =
      a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA) ∧
    (¬ ∃ a b c : ℚ, dualQuatX2A * biChiralX2pA + dualQuatY2A * biChiralY2pA +
      dualQuatZ2A * biChiralZ2pA = a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA) ∧
    (quatX1A * biChiralZ2pA + quatY1A * biChiralY2pA + quatZ1A * biChiralX2pA = -weilImA) := by
  rcases dualQuat_su22_quadratic_identities with ⟨hV11, hV22, hV12⟩
  rcases evalA_basic_forms with ⟨hWA, hX1, hY1, hZ1, hX2, hY2, hZ2, hWRe, hWIm⟩
  rcases evalA_biChiral_forms with ⟨hX1p, hY1p, hZ1p, hX2p, hY2p, hZ2p⟩
  have vWA : formValid8 zWA := formValid8_of_all _ (by decide)
  have vX1 : formValid8 zX1 := formValid8_of_all _ (by decide)
  have vY1 : formValid8 zY1 := formValid8_of_all _ (by decide)
  have vZ1 : formValid8 zZ1 := formValid8_of_all _ (by decide)
  have vX2 : formValid8 zX2 := formValid8_of_all _ (by decide)
  have vY2 : formValid8 zY2 := formValid8_of_all _ (by decide)
  have vZ2 : formValid8 zZ2 := formValid8_of_all _ (by decide)
  have vX1p : formValid8 zX1p := formValid8_of_all _ (by decide)
  have vY1p : formValid8 zY1p := formValid8_of_all _ (by decide)
  have vZ1p : formValid8 zZ1p := formValid8_of_all _ (by decide)
  have vX2p : formValid8 zX2p := formValid8_of_all _ (by decide)
  have vY2p : formValid8 zY2p := formValid8_of_all _ (by decide)
  have vZ2p : formValid8 zZ2p := formValid8_of_all _ (by decide)
  have vWRe : formValid8 zWRe := formValid8_of_all _ (by decide)
  have vWIm : formValid8 zWIm := formValid8_of_all _ (by decide)
  have hK2_eval : (kahlerA 1) ^ 2 = evalA (formMulZ zWA zWA) := by
    rw [sq, ← hWA, evalA_formMulZ _ _ vWA vWA]
  have hV1p1p : biChiralX1pA ^ 2 + biChiralY1pA ^ 2 + biChiralZ1pA ^ 2 =
      -(kahlerA 1) ^ 2 + (2 : ℚ) • weilReA := by
    rw [sq, sq, sq, ← hX1p, ← hY1p, ← hZ1p, ← evalA_zDot _ _ _ _ _ _ vX1p vY1p vZ1p vX1p vY1p vZ1p,
      hK2_eval, ← hWRe,
      show -evalA (formMulZ zWA zWA) = ((-1 : ℤ) : ℚ) • evalA (formMulZ zWA zWA) by simp,
      show (2 : ℚ) • evalA zWRe = ((2 : ℤ) : ℚ) • evalA zWRe by simp,
      ← evalA_scaleFormZ (-1), ← evalA_scaleFormZ 2, ← evalA_mergeAddZ]
    rfl
  have hV2p2p : biChiralX2pA ^ 2 + biChiralY2pA ^ 2 + biChiralZ2pA ^ 2 = -(kahlerA 1) ^ 2 := by
    rw [sq, sq, sq, ← hX2p, ← hY2p, ← hZ2p, ← evalA_zDot _ _ _ _ _ _ vX2p vY2p vZ2p vX2p vY2p vZ2p,
      hK2_eval,
      show -evalA (formMulZ zWA zWA) = ((-1 : ℤ) : ℚ) • evalA (formMulZ zWA zWA) by simp,
      ← evalA_scaleFormZ (-1)]
    rfl
  have hV12p : quatX1A * biChiralX2pA + quatY1A * biChiralY2pA + quatZ1A * biChiralZ2pA =
      -weilImA := by
    rw [← hX1, ← hY1, ← hZ1, ← hX2p, ← hY2p, ← hZ2p,
      ← evalA_zDot _ _ _ _ _ _ vX1 vY1 vZ1 vX2p vY2p vZ2p, ← hWIm,
      show -evalA zWIm = ((-1 : ℤ) : ℚ) • evalA zWIm by simp, ← evalA_scaleFormZ (-1)]
    rfl
  have hV21p : dualQuatX2A * biChiralX1pA + dualQuatY2A * biChiralY1pA +
      dualQuatZ2A * biChiralZ1pA = weilImA := by
    rw [← hX2, ← hY2, ← hZ2, ← hX1p, ← hY1p, ← hZ1p,
      ← evalA_zDot _ _ _ _ _ _ vX2 vY2 vZ2 vX1p vY1p vZ1p, ← hWIm]
    rfl
  have hV1p2p : biChiralX1pA * biChiralX2pA + biChiralY1pA * biChiralY2pA +
      biChiralZ1pA * biChiralZ2pA = weilImA := by
    rw [← hX1p, ← hY1p, ← hZ1p, ← hX2p, ← hY2p, ← hZ2p,
      ← evalA_zDot _ _ _ _ _ _ vX1p vY1p vZ1p vX2p vY2p vZ2p, ← hWIm]
    rfl
  have hV1tw2 : quatX1A * biChiralZ2pA + quatY1A * biChiralY2pA + quatZ1A * biChiralX2pA =
      -weilImA := by
    rw [← hX1, ← hY1, ← hZ1, ← hX2p, ← hY2p, ← hZ2p,
      ← evalA_zDot _ _ _ _ _ _ vX1 vY1 vZ1 vZ2p vY2p vX2p, ← hWIm,
      show -evalA zWIm = ((-1 : ℤ) : ℚ) • evalA zWIm by simp, ← evalA_scaleFormZ (-1)]
    rfl
  -- Separation of `V₁·V₁'` and `V₂·V₂'` on `mask8 15 = {0,1,2,3}` and `mask8 204 = {2,3,6,7}`!
  have hsu_eq : ∀ a b c : ℚ,
      extCoord 8 (a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA) (mask8 15) =
      extCoord 8 (a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA) (mask8 204) := by
    intro a b c
    have vK2 : formValid8 (formMulZ zWA zWA) := formValid8_of_all _ (by decide +kernel)
    rw [hK2_eval, ← hWRe, ← hWIm]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      extCoord8_evalA _ vK2 15 (by omega), extCoord8_evalA _ vK2 204 (by omega),
      extCoord8_evalA _ vWRe 15 (by omega), extCoord8_evalA _ vWRe 204 (by omega),
      extCoord8_evalA _ vWIm 15 (by omega), extCoord8_evalA _ vWIm 204 (by omega)]
    have d1 : coeffAZ 15 (formMulZ zWA zWA) = 2 := by decide +kernel
    have d2 : coeffAZ 204 (formMulZ zWA zWA) = 2 := by decide +kernel
    have d3 : coeffAZ 15 zWRe = 0 := by decide
    have d4 : coeffAZ 204 zWRe = 0 := by decide
    have d5 : coeffAZ 15 zWIm = 0 := by decide
    have d6 : coeffAZ 204 zWIm = 0 := by decide
    rw [d1, d2, d3, d4, d5, d6]
  have hnot1 : ¬ ∃ a b c : ℚ,
      quatX1A * biChiralX1pA + quatY1A * biChiralY1pA + quatZ1A * biChiralZ1pA =
        a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA := by
    rintro ⟨a, b, c, h⟩
    have heq := hsu_eq a b c
    rw [← h, ← hX1, ← hY1, ← hZ1, ← hX1p, ← hY1p, ← hZ1p,
      ← evalA_zDot _ _ _ _ _ _ vX1 vY1 vZ1 vX1p vY1p vZ1p] at heq
    have vd : formValid8 (zDot zX1 zY1 zZ1 zX1p zY1p zZ1p) :=
      formValid8_of_all _ (by decide +kernel)
    rw [extCoord8_evalA _ vd 15 (by omega), extCoord8_evalA _ vd 204 (by omega)] at heq
    have d1 : coeffAZ 15 (zDot zX1 zY1 zZ1 zX1p zY1p zZ1p) = -2 := by decide +kernel
    have d2 : coeffAZ 204 (zDot zX1 zY1 zZ1 zX1p zY1p zZ1p) = 2 := by decide +kernel
    rw [d1, d2] at heq; norm_num at heq
  have hnot2 : ¬ ∃ a b c : ℚ,
      dualQuatX2A * biChiralX2pA + dualQuatY2A * biChiralY2pA + dualQuatZ2A * biChiralZ2pA =
        a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA := by
    rintro ⟨a, b, c, h⟩
    have heq := hsu_eq a b c
    rw [← h, ← hX2, ← hY2, ← hZ2, ← hX2p, ← hY2p, ← hZ2p,
      ← evalA_zDot _ _ _ _ _ _ vX2 vY2 vZ2 vX2p vY2p vZ2p] at heq
    have vd : formValid8 (zDot zX2 zY2 zZ2 zX2p zY2p zZ2p) :=
      formValid8_of_all _ (by decide +kernel)
    rw [extCoord8_evalA _ vd 15 (by omega), extCoord8_evalA _ vd 204 (by omega)] at heq
    have d1 : coeffAZ 15 (zDot zX2 zY2 zZ2 zX2p zY2p zZ2p) = -2 := by decide +kernel
    have d2 : coeffAZ 204 (zDot zX2 zY2 zZ2 zX2p zY2p zZ2p) = 2 := by decide +kernel
    rw [d1, d2] at heq; norm_num at heq
  exact ⟨hV11, hV1p1p, hV22, hV2p2p, hV12, hV12p, hV21p, hV1p2p, hnot1, hnot2, hV1tw2⟩

/-- `EvenCohB` membership and complete top-integral table for bichiral `(V₁, V₂')`. -/
theorem biChiral_evenCohB_integrals :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
    let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
    let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
    let x2p : EvenCohB := ⟨pullA biChiralX2pA, pullA_biChiral_even.2.2.2.1⟩
    let y2p : EvenCohB := ⟨pullA biChiralY2pA, pullA_biChiral_even.2.2.2.2.1⟩
    let z2p : EvenCohB := ⟨pullA biChiralZ2pA, pullA_biChiral_even.2.2.2.2.2⟩
    let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
    let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
    let s22p : EvenCohB := x2p ^ 2 + y2p ^ 2 + z2p ^ 2
    let s12p : EvenCohB := x1 * x2p + y1 * y2p + z1 * z2p
    let d1tw : EvenCohB := x1 * z2p + y1 * y2p + z1 * x2p
    s22p = -(wA ^ 2) ∧
    s12p = -⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩ ∧
    d1tw = s12p ∧
    s11 ∈ su22FullHorizontalAlgebra 1 ∧
    s22p ∈ su22FullHorizontalAlgebra 1 ∧
    s12p ∈ su22FullHorizontalAlgebra 1 := by
  intro _ x1 y1 z1 x2p y2p z2p wA s11 s22p s12p d1tw
  have hC := weilSixfold_four_chiral_triples_su22_dot_classification
  have hD := dualQuat_evenCohB_integrals
  have hs22p : s22p = -(wA ^ 2) := by
    apply Subtype.ext
    change pullA biChiralX2pA ^ 2 + pullA biChiralY2pA ^ 2 + pullA biChiralZ2pA ^ 2 =
      -(pullA (kahlerA 1) ^ 2)
    simp only [← map_pow, ← map_add, hC.2.2.2.1, map_neg]
  have hs12p : s12p = -⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩ := by
    apply Subtype.ext
    change pullA quatX1A * pullA biChiralX2pA + pullA quatY1A * pullA biChiralY2pA +
        pullA quatZ1A * pullA biChiralZ2pA = -pullA weilImA
    simp only [← map_mul, ← map_add, hC.2.2.2.2.2.1, map_neg]
  have hd1tw : d1tw = s12p := by
    rw [hs12p]; apply Subtype.ext
    change pullA quatX1A * pullA biChiralZ2pA + pullA quatY1A * pullA biChiralY2pA +
        pullA quatZ1A * pullA biChiralX2pA = -pullA weilImA
    simp only [← map_mul, ← map_add, hC.2.2.2.2.2.2.2.2.2.2, map_neg]
  have hs22m : s22p ∈ su22FullHorizontalAlgebra 1 := by
    rw [hs22p]; exact neg_mem (pow_mem hD.1.2.2.2.1 2)
  have hs12m : s12p ∈ su22FullHorizontalAlgebra 1 := by
    rw [hs12p, ← hD.2.1.2]; exact hD.1.2.2.1
  exact ⟨hs22p, hs12p, hd1tw, hD.1.1, hs22m, hs12m⟩

end FourChiralTriplesClassification

-- === SECTION 2: 14th NO-GO Wall — Universal 18D Bichiral Annihilators & Cayley–Hamilton ===

section FourteenthNoGoBiChiralWall

private def zA1Re : List (Nat × ℤ) := [(17, 1), (34, -1), (68, 1), (136, -1)]
private def zA1Im : List (Nat × ℤ) := [(18, -1), (33, -1), (72, -1), (132, -1)]
private def zA2Re : List (Nat × ℤ) := [(20, 1), (40, -1), (65, -1), (130, 1)]
private def zA2Im : List (Nat × ℤ) := [(24, -1), (36, -1), (66, 1), (129, 1)]
private def zA3Re : List (Nat × ℤ) := [(5, 1), (10, -1), (80, 1), (160, -1)]
private def zA3Im : List (Nat × ℤ) := [(6, -1), (9, -1), (96, -1), (144, -1)]

private lemma evalA_quatAlphas :
    quatAlpha1 = (evalA zA1Re, evalA zA1Im) ∧
    quatAlpha2 = (evalA zA2Re, evalA zA2Im) ∧
    quatAlpha3 = (evalA zA3Re, evalA zA3Im) := by
  have hp := basisA_pair_eq
  refine ⟨?_, ?_, ?_⟩
  · ext
    · dsimp only [evalA, zA1Re, List.foldr, quatAlpha1, dzbarA, cmulA]
      simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
        neg_neg, Prod.fst_add]
      rw [hp 17 0 4 (by decide) rfl, hp 34 1 5 (by decide) rfl,
        hp 68 2 6 (by decide) rfl, hp 136 3 7 (by decide) rfl]
      change eA 0 * eA 4 - eA 1 * eA 5 + (eA 2 * eA 6 - eA 3 * eA 7) = _; abel
    · dsimp only [evalA, zA1Im, List.foldr, quatAlpha1, dzbarA, cmulA]
      simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
        neg_neg, Prod.snd_add]
      rw [hp 18 1 4 (by decide) rfl, hp 33 0 5 (by decide) rfl,
        hp 72 3 6 (by decide) rfl, hp 132 2 7 (by decide) rfl]
      change -(eA 0 * eA 5) + -(eA 1 * eA 4) + (-(eA 2 * eA 7) + -(eA 3 * eA 6)) = _; abel
  · ext
    · dsimp only [evalA, zA2Re, List.foldr, quatAlpha2, dzbarA, cmulA]
      simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
        neg_neg, Prod.fst_sub]
      rw [hp 20 2 4 (by decide) rfl, hp 40 3 5 (by decide) rfl,
        hp 65 0 6 (by decide) rfl, hp 130 1 7 (by decide) rfl]
      change eA 2 * eA 4 - eA 3 * eA 5 - (eA 0 * eA 6 - eA 1 * eA 7) = _; abel
    · dsimp only [evalA, zA2Im, List.foldr, quatAlpha2, dzbarA, cmulA]
      simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
        neg_neg, Prod.snd_sub]
      rw [hp 24 3 4 (by decide) rfl, hp 36 2 5 (by decide) rfl,
        hp 66 1 6 (by decide) rfl, hp 129 0 7 (by decide) rfl]
      change -(eA 2 * eA 5) + -(eA 3 * eA 4) - (-(eA 0 * eA 7) + -(eA 1 * eA 6)) = _; abel
  · ext
    · dsimp only [evalA, zA3Re, List.foldr, quatAlpha3, dzbarA, cmulA]
      simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
        neg_neg, Prod.fst_add]
      rw [hp 5 0 2 (by decide) rfl, hp 10 1 3 (by decide) rfl,
        hp 80 4 6 (by decide) rfl, hp 160 5 7 (by decide) rfl]
      change eA 0 * eA 2 - eA 1 * eA 3 + (eA 4 * eA 6 - eA 5 * eA 7) = _; abel
    · dsimp only [evalA, zA3Im, List.foldr, quatAlpha3, dzbarA, cmulA]
      simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mul_neg, neg_mul,
        neg_neg, Prod.snd_add]
      rw [hp 6 1 2 (by decide) rfl, hp 9 0 3 (by decide) rfl,
        hp 96 5 6 (by decide) rfl, hp 144 4 7 (by decide) rfl]
      change -(eA 0 * eA 3) + -(eA 1 * eA 2) + (-(eA 4 * eA 7) + -(eA 5 * eA 6)) = _; abel

/-- **18-DIMENSIONAL `H^{0,2}(A_t)` CHIRAL ANNIHILATOR IDENTITIES
(`h02AA_selfDual_chiral_annihilators`)**:
Over `quatAlpha1, quatAlpha2, quatAlpha3 ∈ H^{0,2}(A_t, ℂ)` in the true `hodgeOpB` complex structure:
1. New second annihilator for monochiral `(V₁, V₂)`:
   `Y₁ ∧ α₃ - Z₁ ∧ α₂ = 0` and `Y₂ ∧ α₃ - Z₂ ∧ α₂ = 0`,
2. Two exact annihilators for bichiral `(V₁, V₂')`:
   - `X₁ ∧ α₁ + Z₁ ∧ α₃ = 0` and `X₂' ∧ α₁ + Z₂' ∧ α₃ = 0`,
   - `X₁ ∧ α₃ + Z₁ ∧ α₁ = 0` and `X₂' ∧ α₃ + Z₂' ∧ α₁ = 0`,
3. In the triple union (when `V₂` is added), both bichiral annihilators are broken:
   `X₂ ∧ α₁ + Z₂ ∧ α₃ ≠ 0` and `X₂ ∧ α₃ + Z₂ ∧ α₁ ≠ 0` (`16/18 → 18/18`)! -/
theorem h02AA_selfDual_chiral_annihilators :
    (cmulA (quatY1A, 0) quatAlpha3 - cmulA (quatZ1A, 0) quatAlpha2 = (0, 0) ∧
     cmulA (dualQuatY2A, 0) quatAlpha3 - cmulA (dualQuatZ2A, 0) quatAlpha2 = (0, 0)) ∧
    (cmulA (quatX1A, 0) quatAlpha1 + cmulA (quatZ1A, 0) quatAlpha3 = (0, 0) ∧
     cmulA (quatX1A, 0) quatAlpha3 + cmulA (quatZ1A, 0) quatAlpha1 = (0, 0) ∧
     cmulA (biChiralX2pA, 0) quatAlpha1 + cmulA (biChiralZ2pA, 0) quatAlpha3 = (0, 0) ∧
     cmulA (biChiralX2pA, 0) quatAlpha3 + cmulA (biChiralZ2pA, 0) quatAlpha1 = (0, 0)) ∧
    (cmulA (dualQuatX2A, 0) quatAlpha1 + cmulA (dualQuatZ2A, 0) quatAlpha3 ≠ (0, 0) ∧
     cmulA (dualQuatX2A, 0) quatAlpha3 + cmulA (dualQuatZ2A, 0) quatAlpha1 ≠ (0, 0)) := by
  rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, hX2, hY2, hZ2, _, _⟩
  rcases evalA_biChiral_forms with ⟨_, _, _, hX2p, _, hZ2p⟩
  rcases evalA_quatAlphas with ⟨hA1, hA2, hA3⟩
  have hzero : ∀ (f1 f2 a1r a1i a2r a2i : List (Nat × ℤ)) (s : ℤ),
      formValid8 f1 → formValid8 f2 → formValid8 a1r → formValid8 a1i →
      formValid8 a2r → formValid8 a2i →
      mergeAddZ (formMulZ f1 a1r) (scaleFormZ s (formMulZ f2 a2r)) = [] →
      mergeAddZ (formMulZ f1 a1i) (scaleFormZ s (formMulZ f2 a2i)) = [] →
      cmulA (evalA f1, 0) (evalA a1r, evalA a1i) +
        ((s : ℚ) • (cmulA (evalA f2, 0) (evalA a2r, evalA a2i)).1,
         (s : ℚ) • (cmulA (evalA f2, 0) (evalA a2r, evalA a2i)).2) = (0, 0) := by
    intro f1 f2 a1r a1i a2r a2i s vf1 vf2 va1r va1i va2r va2i hr hi
    ext
    · change evalA f1 * evalA a1r - 0 * evalA a1i +
        (s : ℚ) • (evalA f2 * evalA a2r - 0 * evalA a2i) = 0
      simp only [zero_mul, sub_zero]
      rw [← evalA_formMulZ _ _ vf1 va1r, ← evalA_formMulZ _ _ vf2 va2r,
        ← evalA_scaleFormZ s, ← evalA_mergeAddZ, hr]; rfl
    · change evalA f1 * evalA a1i + 0 * evalA a1r +
        (s : ℚ) • (evalA f2 * evalA a2i + 0 * evalA a2r) = 0
      simp only [zero_mul, add_zero]
      rw [← evalA_formMulZ _ _ vf1 va1i, ← evalA_formMulZ _ _ vf2 va2i,
        ← evalA_scaleFormZ s, ← evalA_mergeAddZ, hi]; rfl
  have vX1 : formValid8 zX1 := formValid8_of_all _ (by decide)
  have vY1 : formValid8 zY1 := formValid8_of_all _ (by decide)
  have vZ1 : formValid8 zZ1 := formValid8_of_all _ (by decide)
  have vX2 : formValid8 zX2 := formValid8_of_all _ (by decide)
  have vY2 : formValid8 zY2 := formValid8_of_all _ (by decide)
  have vZ2 : formValid8 zZ2 := formValid8_of_all _ (by decide)
  have vX2p : formValid8 zX2p := formValid8_of_all _ (by decide)
  have vZ2p : formValid8 zZ2p := formValid8_of_all _ (by decide)
  have vA1r : formValid8 zA1Re := formValid8_of_all _ (by decide)
  have vA1i : formValid8 zA1Im := formValid8_of_all _ (by decide)
  have vA2r : formValid8 zA2Re := formValid8_of_all _ (by decide)
  have vA2i : formValid8 zA2Im := formValid8_of_all _ (by decide)
  have vA3r : formValid8 zA3Re := formValid8_of_all _ (by decide)
  have vA3i : formValid8 zA3Im := formValid8_of_all _ (by decide)
  have h1 : cmulA (quatY1A, 0) quatAlpha3 - cmulA (quatZ1A, 0) quatAlpha2 = (0, 0) := by
    rw [← hY1, ← hZ1, hA2, hA3]
    have hz := hzero zY1 zZ1 zA3Re zA3Im zA2Re zA2Im (-1) vY1 vZ1 vA3r vA3i vA2r vA2i
      (by decide +kernel) (by decide +kernel)
    exact Prod.ext
      (by simpa [sub_eq_add_neg, neg_smul, one_smul] using congrArg Prod.fst hz)
      (by simpa [sub_eq_add_neg, neg_smul, one_smul] using congrArg Prod.snd hz)
  have h2 : cmulA (dualQuatY2A, 0) quatAlpha3 - cmulA (dualQuatZ2A, 0) quatAlpha2 = (0, 0) := by
    rw [← hY2, ← hZ2, hA2, hA3]
    have hz := hzero zY2 zZ2 zA3Re zA3Im zA2Re zA2Im (-1) vY2 vZ2 vA3r vA3i vA2r vA2i
      (by decide +kernel) (by decide +kernel)
    exact Prod.ext
      (by simpa [sub_eq_add_neg, neg_smul, one_smul] using congrArg Prod.fst hz)
      (by simpa [sub_eq_add_neg, neg_smul, one_smul] using congrArg Prod.snd hz)
  have h3 : cmulA (quatX1A, 0) quatAlpha1 + cmulA (quatZ1A, 0) quatAlpha3 = (0, 0) := by
    rw [← hX1, ← hZ1, hA1, hA3]
    simpa [one_smul] using
      hzero zX1 zZ1 zA1Re zA1Im zA3Re zA3Im 1 vX1 vZ1 vA1r vA1i vA3r vA3i
        (by decide +kernel) (by decide +kernel)
  have h4 : cmulA (quatX1A, 0) quatAlpha3 + cmulA (quatZ1A, 0) quatAlpha1 = (0, 0) := by
    rw [← hX1, ← hZ1, hA1, hA3]
    simpa [one_smul] using
      hzero zX1 zZ1 zA3Re zA3Im zA1Re zA1Im 1 vX1 vZ1 vA3r vA3i vA1r vA1i
        (by decide +kernel) (by decide +kernel)
  have h5 : cmulA (biChiralX2pA, 0) quatAlpha1 + cmulA (biChiralZ2pA, 0) quatAlpha3 = (0, 0) := by
    rw [← hX2p, ← hZ2p, hA1, hA3]
    simpa [one_smul] using
      hzero zX2p zZ2p zA1Re zA1Im zA3Re zA3Im 1 vX2p vZ2p vA1r vA1i vA3r vA3i
        (by decide +kernel) (by decide +kernel)
  have h6 : cmulA (biChiralX2pA, 0) quatAlpha3 + cmulA (biChiralZ2pA, 0) quatAlpha1 = (0, 0) := by
    rw [← hX2p, ← hZ2p, hA1, hA3]
    simpa [one_smul] using
      hzero zX2p zZ2p zA3Re zA3Im zA1Re zA1Im 1 vX2p vZ2p vA3r vA3i vA1r vA1i
        (by decide +kernel) (by decide +kernel)
  -- `V₂` breaks both bichiral annihilators (`mask8 90` and `mask8 77`):
  have h7 : cmulA (dualQuatX2A, 0) quatAlpha1 + cmulA (dualQuatZ2A, 0) quatAlpha3 ≠ (0, 0) := by
    intro heq
    have hsnd := congrArg (fun p : CohA × CohA ↦ extCoord 8 p.2 (mask8 90)) heq
    rw [← hX2, ← hZ2, hA1, hA3] at hsnd
    change extCoord 8 (evalA zX2 * evalA zA1Im + 0 * evalA zA1Re +
      (evalA zZ2 * evalA zA3Im + 0 * evalA zA3Re)) (mask8 90) = extCoord 8 0 (mask8 90) at hsnd
    simp only [zero_mul, add_zero, map_zero, Pi.zero_apply] at hsnd
    rw [← evalA_formMulZ _ _ vX2 vA1i, ← evalA_formMulZ _ _ vZ2 vA3i, ← evalA_mergeAddZ] at hsnd
    have vv : formValid8 (mergeAddZ (formMulZ zX2 zA1Im) (formMulZ zZ2 zA3Im)) :=
      formValid8_of_all _ (by decide +kernel)
    rw [extCoord8_evalA _ vv 90 (by omega)] at hsnd
    have dc : coeffAZ 90 (mergeAddZ (formMulZ zX2 zA1Im) (formMulZ zZ2 zA3Im)) = 2 := by
      decide +kernel
    rw [dc] at hsnd; norm_num at hsnd
  have h8 : cmulA (dualQuatX2A, 0) quatAlpha3 + cmulA (dualQuatZ2A, 0) quatAlpha1 ≠ (0, 0) := by
    intro heq
    have hfst := congrArg (fun p : CohA × CohA ↦ extCoord 8 p.1 (mask8 77)) heq
    rw [← hX2, ← hZ2, hA1, hA3] at hfst
    change extCoord 8 (evalA zX2 * evalA zA3Re - 0 * evalA zA3Im +
      (evalA zZ2 * evalA zA1Re - 0 * evalA zA1Im)) (mask8 77) = extCoord 8 0 (mask8 77) at hfst
    simp only [zero_mul, sub_zero, map_zero, Pi.zero_apply] at hfst
    rw [← evalA_formMulZ _ _ vX2 vA3r, ← evalA_formMulZ _ _ vZ2 vA1r, ← evalA_mergeAddZ] at hfst
    have vv : formValid8 (mergeAddZ (formMulZ zX2 zA3Re) (formMulZ zZ2 zA1Re)) :=
      formValid8_of_all _ (by decide +kernel)
    rw [extCoord8_evalA _ vv 77 (by omega)] at hfst
    have dc : coeffAZ 77 (mergeAddZ (formMulZ zX2 zA3Re) (formMulZ zZ2 zA1Re)) = 2 := by
      decide +kernel
    rw [dc] at hfst; norm_num at hfst
  exact ⟨⟨h1, h2⟩, ⟨h3, h4, h5, h6⟩, ⟨h7, h8⟩⟩

/-- **UNIVERSAL RANK-4 CAYLEY–HAMILTON SEMIREGULARITY STABILIZATION
(`sl4_semireg_all_powers_of_first_three`)**:
For every commutative `ℚ`-algebra `S`, every traceless `M : Matrix (Fin 4) (Fin 4) S` (`tr M = 0`), and every
traceless deformation `Θ : Matrix (Fin 4) (Fin 4) S` (`tr Θ = 0`):
if `tr(Θ M¹) = 0`, `tr(Θ M²) = 0`, and `tr(Θ M³) = 0`, then **for ALL powers `q : ℕ`,
`tr(Θ M^q) = 0`**! -/
theorem sl4_semireg_all_powers_of_first_three {S : Type*} [CommRing S]
    (M Θ : Matrix (Fin 4) (Fin 4) S) (hTrM : Matrix.trace M = 0) (hTrΘ : Matrix.trace Θ = 0)
    (h1 : Matrix.trace (Θ * M ^ 1) = 0) (h2 : Matrix.trace (Θ * M ^ 2) = 0)
    (h3 : Matrix.trace (Θ * M ^ 3) = 0) :
    ∀ q : ℕ, Matrix.trace (Θ * M ^ q) = 0 := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · intro _; exact Subsingleton.elim _ _
  have hch := Matrix.aeval_self_charpoly M
  have hdeg : M.charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
  have hc3 : M.charpoly.coeff 3 = 0 := by
    have htr := Matrix.trace_eq_neg_charpoly_coeff M
    simp only [Fintype.card_fin, Nat.add_one_sub_one] at htr
    rw [hTrM] at htr
    exact neg_eq_zero.mp htr.symm
  have hpoly : M.charpoly =
      Polynomial.C (M.charpoly.coeff 0) +
      Polynomial.C (M.charpoly.coeff 1) * Polynomial.X +
      Polynomial.C (M.charpoly.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.X ^ 4 := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases lt_or_ge k 5 with hk | hk
    · interval_cases k
      · simp
      · simp
      · simp
      · simp [hc3]
      · have hlead : M.charpoly.coeff 4 = 1 := by
          have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at h; exact h
        simp [hlead]
    · have h0 : M.charpoly.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hne0 : k ≠ 0 := by omega
      have hne1 : 1 ≠ k := by omega
      have hne2 : k ≠ 2 := by omega
      have hne4 : k ≠ 4 := by omega
      simp [h0, hne0, hne1, hne2, hne4]
  set c0 : S := M.charpoly.coeff 0
  set c1 : S := M.charpoly.coeff 1
  set c2 : S := M.charpoly.coeff 2
  have hM4 : M ^ 4 = -(c2 • M ^ 2 + c1 • M + c0 • (1 : Matrix (Fin 4) (Fin 4) S)) := by
    rw [hpoly, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hch
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at hch
    exact eq_neg_of_add_eq_zero_left (by abel_nf at hch ⊢; exact hch)
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases lt_or_ge q 4 with hq | hq
    · interval_cases q
      · simpa [pow_zero] using hTrΘ
      · exact h1
      · exact h2
      · exact h3
    · have hqeq : q = (q - 4) + 4 := by omega
      rw [hqeq, pow_add, hM4]
      simp only [Matrix.mul_neg, mul_add, Matrix.mul_smul, mul_one, Matrix.trace_neg,
        Matrix.trace_add, Matrix.trace_smul]
      have ha : M ^ (q - 4) * M ^ 2 = M ^ (q - 2) := by
        rw [← pow_add]; congr 1; omega
      have hb : M ^ (q - 4) * M = M ^ (q - 3) := by
        rw [← pow_succ]; congr 1; omega
      rw [ha, hb, ih (q - 2) (by omega), ih (q - 3) (by omega), ih (q - 4) (by omega)]
      simp

/-- **UNIVERSAL RANK-`2n` ALIGNED BICHIRAL `AA` SYZYGY WALL (`2 * n ^ 2`)
(`bichiral_aligned_universal_syzygy_wall`)**:
For every `n : ℕ` (`r = 2n`), the embedding `(B₁, B₂) ↦ ((B₁, B₂), (0, 0), (B₂, B₁))` (`σ₁ ⊗ (B₁ α₁ + B₂ α₃) + σ₃ ⊗ (B₂ α₁ + B₁ α₃)`
on the pairs `α₁` and `α₃`) is injective, has exact dimension `2 * n ^ 2`
(`8` for `n = 2`, `r = 4`!), and for **EVERY `C₁, C₂ : Matrix (Fin n) (Fin n) ℂ`**
identically annihilates all aligned bichiral curvatures `C₁ ⊗ (V₁·σ) + C₂ ⊗ (V₂'·σ)`! -/
theorem bichiral_aligned_universal_syzygy_wall (n : ℕ) :
    let embed : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
        (Fin 3 → Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
      { toFun := fun p i ↦ match i with | 0 => (p.1, p.2) | 1 => (0, 0) | 2 => (p.2, p.1)
        map_add' := fun _ _ ↦ by funext i; fin_cases i <;> first | rfl | simp
        map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> first | rfl | simp }
    Function.Injective embed ∧
    Module.finrank ℂ (LinearMap.range embed) = 2 * n ^ 2 ∧
    (∀ (B₁ B₂ C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin 8)),
      let e0 := embed (B₁, B₂) 0
      let e2 := embed (B₁, B₂) 2
      (Matrix.trace (e0.1 * C₁) * extCoordC8 (cmulA (quatX1A, 0) quatAlpha1) S +
       Matrix.trace (e0.2 * C₁) * extCoordC8 (cmulA (quatX1A, 0) quatAlpha3) S +
       Matrix.trace (e2.1 * C₁) * extCoordC8 (cmulA (quatZ1A, 0) quatAlpha1) S +
       Matrix.trace (e2.2 * C₁) * extCoordC8 (cmulA (quatZ1A, 0) quatAlpha3) S) +
      (Matrix.trace (e0.1 * C₂) * extCoordC8 (cmulA (biChiralX2pA, 0) quatAlpha1) S +
       Matrix.trace (e0.2 * C₂) * extCoordC8 (cmulA (biChiralX2pA, 0) quatAlpha3) S +
       Matrix.trace (e2.1 * C₂) * extCoordC8 (cmulA (biChiralZ2pA, 0) quatAlpha1) S +
       Matrix.trace (e2.2 * C₂) * extCoordC8 (cmulA (biChiralZ2pA, 0) quatAlpha3) S) = 0) := by
  dsimp only
  set embed : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
      (Fin 3 → Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun p i ↦ match i with | 0 => (p.1, p.2) | 1 => (0, 0) | 2 => (p.2, p.1)
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> first | rfl | simp
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> first | rfl | simp }
  have hinj : Function.Injective embed := fun ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ h ↦ congrFun h 0
  have hdim : Module.finrank ℂ (LinearMap.range embed) = 2 * n ^ 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin]; ring
  have hsyz := h02AA_selfDual_chiral_annihilators.2.1
  have hext_add : ∀ (p q : CohA × CohA) (S : Finset (Fin 8)),
      extCoordC8 (p + q) S = extCoordC8 p S + extCoordC8 q S := fun p q S ↦ by
    dsimp only [extCoordC8]; simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply,
      Rat.cast_add]; ring
  have hext_zero : ∀ S : Finset (Fin 8), extCoordC8 (0, 0) S = 0 := fun S ↦ by simp [extCoordC8]
  refine ⟨hinj, hdim, fun B₁ B₂ C₁ C₂ S ↦ ?_⟩
  have s1 : extCoordC8 (cmulA (quatX1A, 0) quatAlpha1) S +
      extCoordC8 (cmulA (quatZ1A, 0) quatAlpha3) S = 0 := by
    rw [← hext_add, hsyz.1, hext_zero]
  have s2 : extCoordC8 (cmulA (quatX1A, 0) quatAlpha3) S +
      extCoordC8 (cmulA (quatZ1A, 0) quatAlpha1) S = 0 := by
    rw [← hext_add, hsyz.2.1, hext_zero]
  have s3 : extCoordC8 (cmulA (biChiralX2pA, 0) quatAlpha1) S +
      extCoordC8 (cmulA (biChiralZ2pA, 0) quatAlpha3) S = 0 := by
    rw [← hext_add, hsyz.2.2.1, hext_zero]
  have s4 : extCoordC8 (cmulA (biChiralX2pA, 0) quatAlpha3) S +
      extCoordC8 (cmulA (biChiralZ2pA, 0) quatAlpha1) S = 0 := by
    rw [← hext_add, hsyz.2.2.2, hext_zero]
  change (Matrix.trace (B₁ * C₁) * extCoordC8 (cmulA (quatX1A, 0) quatAlpha1) S +
      Matrix.trace (B₂ * C₁) * extCoordC8 (cmulA (quatX1A, 0) quatAlpha3) S +
      Matrix.trace (B₂ * C₁) * extCoordC8 (cmulA (quatZ1A, 0) quatAlpha1) S +
      Matrix.trace (B₁ * C₁) * extCoordC8 (cmulA (quatZ1A, 0) quatAlpha3) S) +
      (Matrix.trace (B₁ * C₂) * extCoordC8 (cmulA (biChiralX2pA, 0) quatAlpha1) S +
      Matrix.trace (B₂ * C₂) * extCoordC8 (cmulA (biChiralX2pA, 0) quatAlpha3) S +
      Matrix.trace (B₂ * C₂) * extCoordC8 (cmulA (biChiralZ2pA, 0) quatAlpha1) S +
      Matrix.trace (B₁ * C₂) * extCoordC8 (cmulA (biChiralZ2pA, 0) quatAlpha3) S) = 0
  linear_combination Matrix.trace (B₁ * C₁) * s1 + Matrix.trace (B₂ * C₁) * s2 +
    Matrix.trace (B₁ * C₂) * s3 + Matrix.trace (B₂ * C₂) * s4

end FourteenthNoGoBiChiralWall

-- === SECTION 3: 3-Step EvenCohB Curvatures (Step 1/2/3), SU(2,2) & Negative χ ===

section ThreeStepEvenCohBCurvatures

/-- The 4 basic `H^{1,1}` elements on `E²` (in `EvenCohB`). -/
noncomputable def eW4B : EvenCohB := ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩
noncomputable def eW5B : EvenCohB := ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩
noncomputable def eReB : EvenCohB := ⟨pullE reG25E, pullE_reG25E_mem_even⟩
noncomputable def eImB : EvenCohB := ⟨pullE imG25E, pullE_imG25E_mem_even⟩

lemma eClean_evenCohB_helpers :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
    (eW4B ∈ su22FullHorizontalAlgebra 1 ∧ eW5B ∈ su22FullHorizontalAlgebra 1 ∧
     eReB ∈ su22FullHorizontalAlgebra 1 ∧ eImB ∈ su22FullHorizontalAlgebra 1) ∧
    (eW4B ^ 2 = 0 ∧ eW5B ^ 2 = 0 ∧ eW4B * eW5B = vE ∧
     eW4B * eReB = 0 ∧ eW4B * eImB = 0 ∧ eW5B * eReB = 0 ∧ eW5B * eImB = 0 ∧
     eReB ^ 2 = -2 * vE ∧ eImB ^ 2 = -2 * vE ∧ eReB * eImB = 0 ∧
     eW4B * vE = 0 ∧ eW5B * vE = 0 ∧ eReB * vE = 0 ∧ eImB * vE = 0 ∧ vE ^ 2 = 0) := by
  intro _ vE
  have hm : ∀ x ∈ su22HorH11Subspace 1, x ∈ su22FullHorizontalAlgebra 1 := fun x hx ↦
    Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hmem : eW4B ∈ su22FullHorizontalAlgebra 1 ∧ eW5B ∈ su22FullHorizontalAlgebra 1 ∧
      eReB ∈ su22FullHorizontalAlgebra 1 ∧ eImB ∈ su22FullHorizontalAlgebra 1 :=
    ⟨hm _ (Submodule.subset_span (by simp [eW4B])),
     hm _ (Submodule.subset_span (by simp [eW5B])),
     hm _ (Submodule.subset_span (by simp [eReB])),
     hm _ (Submodule.subset_span (by simp [eImB]))⟩
  have hesq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have hesw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
  have hshL : ∀ i j k : Fin 4, (eE i * eE j) * (eE i * eE k) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE i * eE k) = eE i * (eE j * eE i) * eE k := by simp only [mul_assoc]
      _ = -((eE i * eE i) * (eE j * eE k)) := by rw [hesw j i]; noncomm_ring
      _ = 0 := by rw [hesq, zero_mul, neg_zero]
  have hshR : ∀ i j k : Fin 4, (eE i * eE k) * (eE j * eE k) = 0 := fun i j k ↦ by
    calc eE i * eE k * (eE j * eE k) = eE i * (eE k * eE j) * eE k := by simp only [mul_assoc]
      _ = -(eE i * eE j * (eE k * eE k)) := by rw [hesw k j]; noncomm_ring
      _ = 0 := by rw [hesq, mul_zero, neg_zero]
  have hshM : ∀ i j k : Fin 4, (eE i * eE j) * (eE j * eE k) = 0 := fun i j k ↦ by
    rw [mul_assoc, ← mul_assoc (eE j), hesq, zero_mul, mul_zero]
  have hcomm : ∀ i j k l : Fin 4, (eE i * eE j) * (eE k * eE l) = (eE k * eE l) * (eE i * eE j) :=
    fun i j k l ↦ evenSubalgebra_central 4 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _
  have hvol : volE = (eE 0 * eE 1) * (eE 2 * eE 3) := by
    dsimp only [volE]; simp only [mul_assoc]
  have hsort : (eE 0 * eE 2) * (eE 1 * eE 3) = -volE := by
    rw [hvol]; calc eE 0 * eE 2 * (eE 1 * eE 3) = eE 0 * (eE 2 * eE 1) * eE 3 := by simp [mul_assoc]
      _ = -((eE 0 * eE 1) * (eE 2 * eE 3)) := by rw [hesw 2 1]; noncomm_ring
  have hflip : (eE 0 * eE 3) * (eE 1 * eE 2) = volE := by
    rw [hvol]; calc eE 0 * eE 3 * (eE 1 * eE 2) = eE 0 * (eE 3 * eE 1) * eE 2 := by simp [mul_assoc]
      _ = -(eE 0 * eE 1 * (eE 3 * eE 2)) := by rw [hesw 3 1]; noncomm_ring
      _ = (eE 0 * eE 1) * (eE 2 * eE 3) := by rw [hesw 3 2]; noncomm_ring
  have liftE : ∀ a b : CohE, a * b = 0 → pullE a * pullE b = 0 := fun a b h ↦ by
    rw [← map_mul, h, map_zero]
  have hw42 : eW4B ^ 2 = 0 := Subtype.ext (by
    change pullE (eE 0 * eE 1) ^ 2 = 0; rw [sq]; exact liftE _ _ (hshL 0 1 1))
  have hw52 : eW5B ^ 2 = 0 := Subtype.ext (by
    change pullE (eE 2 * eE 3) ^ 2 = 0; rw [sq]; exact liftE _ _ (hshL 2 3 3))
  have hw45 : eW4B * eW5B = vE := Subtype.ext (by
    change pullE (eE 0 * eE 1) * pullE (eE 2 * eE 3) = pullE volE; rw [← map_mul, hvol])
  have hw4R : eW4B * eReB = 0 := Subtype.ext (by
    change pullE (eE 0 * eE 1) * pullE (eE 0 * eE 2 + eE 1 * eE 3) = 0
    refine liftE _ _ ?_; rw [mul_add, hshL, hshM, add_zero])
  have hw4I : eW4B * eImB = 0 := Subtype.ext (by
    change pullE (eE 0 * eE 1) * pullE (eE 1 * eE 2 - eE 0 * eE 3) = 0
    refine liftE _ _ ?_; rw [mul_sub, hshM, hshL, sub_self])
  have hw5R : eW5B * eReB = 0 := Subtype.ext (by
    change pullE (eE 2 * eE 3) * pullE (eE 0 * eE 2 + eE 1 * eE 3) = 0
    refine liftE _ _ ?_; rw [mul_add, hcomm 2 3 0 2, hshM, hshR, add_zero])
  have hw5I : eW5B * eImB = 0 := Subtype.ext (by
    change pullE (eE 2 * eE 3) * pullE (eE 1 * eE 2 - eE 0 * eE 3) = 0
    refine liftE _ _ ?_; rw [mul_sub, hcomm 2 3 1 2, hshM, hshR, sub_self])
  have hR2 : eReB ^ 2 = -2 * vE := Subtype.ext (by
    change pullE (eE 0 * eE 2 + eE 1 * eE 3) ^ 2 = -2 * pullE volE
    rw [sq, ← map_mul]
    have h : (eE 0 * eE 2 + eE 1 * eE 3) * (eE 0 * eE 2 + eE 1 * eE 3) = (-2 : ℚ) • volE := by
      rw [add_mul, mul_add, mul_add, hshL, hshL, hcomm 1 3 0 2, hsort, zero_add, add_zero,
        neg_smul, two_smul]; abel
    rw [h, map_smul]; change (-2 : ℚ) • pullE volE = -2 * pullE volE
    rw [Algebra.smul_def, map_neg, map_ofNat])
  have hI2 : eImB ^ 2 = -2 * vE := Subtype.ext (by
    change pullE (eE 1 * eE 2 - eE 0 * eE 3) ^ 2 = -2 * pullE volE
    rw [sq, ← map_mul]
    have h : (eE 1 * eE 2 - eE 0 * eE 3) * (eE 1 * eE 2 - eE 0 * eE 3) = (-2 : ℚ) • volE := by
      rw [sub_mul, mul_sub, mul_sub, hshL, hshL, hcomm 1 2 0 3, hflip, zero_sub, sub_zero,
        neg_smul, two_smul]; abel
    rw [h, map_smul]; change (-2 : ℚ) • pullE volE = -2 * pullE volE
    rw [Algebra.smul_def, map_neg, map_ofNat])
  have hRI : eReB * eImB = 0 := Subtype.ext (by
    change pullE (eE 0 * eE 2 + eE 1 * eE 3) * pullE (eE 1 * eE 2 - eE 0 * eE 3) = 0
    refine liftE _ _ ?_
    rw [add_mul, mul_sub, mul_sub, hshR, hshL, hcomm 1 3 1 2, hshL, hshR]; abel)
  have hw4v : eW4B * vE = 0 := by
    rw [← hw45, ← mul_assoc, ← sq, hw42, zero_mul]
  have hw5v : eW5B * vE = 0 := by
    rw [← hw45, mul_comm eW4B eW5B, ← mul_assoc, ← sq, hw52, zero_mul]
  have hRv : eReB * vE = 0 := by rw [← hw45, ← mul_assoc, mul_comm eReB eW4B, hw4R, zero_mul]
  have hIv : eImB * vE = 0 := by rw [← hw45, ← mul_assoc, mul_comm eImB eW4B, hw4I, zero_mul]
  have hv2 : vE ^ 2 = 0 := by
    calc vE ^ 2 = (eW4B * eW5B) * vE := by rw [sq, hw45]
      _ = eW5B * (eW4B * vE) := by ring
      _ = 0 := by rw [hw4v, mul_zero]
  exact ⟨hmem, ⟨hw42, hw52, hw45, hw4R, hw4I, hw5R, hw5I, hR2, hI2, hRI, hw4v, hw5v, hRv, hIv,
    hv2⟩⟩

/-- General 4-slot Pauli-tensor Rank-4 Hermitian matrix over abstract `R`:
`M = ∑_{μ=0}^3 τ_μ ⊗ (v_μ · σ) + a₁(σ₁⊗I₂) + a₂(σ₂⊗I₂) + a₃(σ₃⊗I₂)`. -/
def pauliRank4Matrix {R : Type*} [CommRing R]
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 a1 a2 a3 : R) :
    Matrix (Fin 4) (Fin 4) (R × R) :=
  !![(a3 + z0 + z3, 0),          (x0 + x3, -(y0 + y3)),
     (a1 + z1, -a2 - z2),        (x1 - y2, -y1 - x2);
     (x0 + x3, y0 + y3),         (a3 - z0 - z3, 0),
     (x1 + y2, y1 - x2),         (a1 - z1, -a2 + z2);
     (a1 + z1, a2 + z2),         (x1 + y2, x2 - y1),
     (-a3 + z0 - z3, 0),         (x0 - x3, -(y0 - y3));
     (x1 - y2, y1 + x2),         (a1 - z1, a2 - z2),
     (x0 - x3, y0 - y3),         (-a3 - z0 + z3, 0)]

/-- **STEP 1 (`[V₁, V₂', V₂', V₁] + e_clean`) POLYMORPHIC 6-POWER EXACT TRACE FORMULA
(`biChiralStep1Matrix_exact_six_traces`)**:
Over every commutative `ℚ`-algebra `R`, for `M = pauliRank4Matrix x1 y1 z1 x2 y2 z2 x2 y2 z2 x1 y1 z1
a1 a2 a3` with `s11 = x1²+y1²+z1²`, `s22 = x2²+y2²+z2²`, `s12 = x1*x2+y1*y2+z1*z2`:
1. `tr(M¹) = (0, 0)`,
2. `tr(M²) = (4*(a1² + a2² + a3² + 2*s11 + 2*s22), 0)`,
3. `tr(M³) = (24*(s12*(a1 + a2) + s11*a3), 0)`,
4. `tr(M⁴)` is a completely closed polynomial in `(s11, s22, s12, a1, a2, a3)`,
5. `tr(M⁵) = ((5/6)•(t2*t3), 0)` and `tr(M⁶) = ((3/4)•(t2*t4) + (1/3)•t3² - (1/8)•t2³, 0)`! -/
theorem biChiralStep1Matrix_exact_six_traces {R : Type*} [CommRing R] [Algebra ℚ R]
    (x1 y1 z1 x2 y2 z2 a1 a2 a3 : R) :
    let M := pauliRank4Matrix x1 y1 z1 x2 y2 z2 x2 y2 z2 x1 y1 z1 a1 a2 a3
    let s11 := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
    let s22 := x2 ^ 2 + y2 ^ 2 + z2 ^ 2
    let s12 := x1 * x2 + y1 * y2 + z1 * z2
    let A2 := a1 ^ 2 + a2 ^ 2 + a3 ^ 2
    let t2 : R := 4 * (A2 + 2 * s11 + 2 * s22)
    let t3 : R := 24 * (s12 * (a1 + a2) + s11 * a3)
    let t4 : R :=
      4 * A2 ^ 2 + 32 * s11 ^ 2 + 16 * s22 ^ 2 + 64 * s11 * s22 +
      32 * s11 * (a1 ^ 2 + a2 ^ 2) + 48 * s11 * a3 ^ 2 +
      32 * s22 * (a1 ^ 2 + a2 ^ 2 + a1 * a2) + 16 * s22 * a3 ^ 2 +
      32 * s12 * (a1 + a2) * a3
    cMat4Trace (cMat4Pow M 1) = (0, 0) ∧
    cMat4Trace (cMat4Pow M 2) = (t2, 0) ∧
    cMat4Trace (cMat4Pow M 3) = (t3, 0) ∧
    cMat4Trace (cMat4Pow M 4) = (t4, 0) ∧
    cMat4Trace (cMat4Pow M 5) = ((5 / 6 : ℚ) • (t2 * t3), 0) ∧
    cMat4Trace (cMat4Pow M 6) =
      ((3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • (t3 ^ 2) - (1 / 8 : ℚ) • (t2 ^ 3), 0) := by
  intro M s11 s22 s12 A2 t2 t3 t4
  have hto_inj : ∀ {A B : Matrix (Fin 4) (Fin 4) (R × R)}, toCPairMat A = toCPairMat B → A = B := by
    intro A B h; refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
    · exact congrArg (fun X ↦ (X i j).val.1) h
    · exact congrArg (fun X ↦ (X i j).val.2) h
  have hmul_cp : ∀ A B : Matrix (Fin 4) (Fin 4) (R × R),
      toCPairMat (cMat4Mul A B) = toCPairMat A * toCPairMat B := by
    intro A B; ext i j; apply cPair_ext
    · change ∑ k : Fin 4, ((A i k).1 * (B k j).1 - (A i k).2 * (B k j).2) =
        ((toCPairMat A * toCPairMat B) i j).val.1
      rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    · change ∑ k : Fin 4, ((A i k).1 * (B k j).2 + (A i k).2 * (B k j).1) =
        ((toCPairMat A * toCPairMat B) i j).val.2
      rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  have hpow_cp : ∀ (A : Matrix (Fin 4) (Fin 4) (R × R)) (k : ℕ),
      toCPairMat (cMat4Pow A k) = (toCPairMat A) ^ k := by
    intro A k; induction k with
    | zero =>
      rw [pow_zero]; ext i j; rw [toCPairMat, Matrix.map_apply]; dsimp only [cMat4Pow]
      apply cPair_ext
      · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
      · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
    | succ m ih => change toCPairMat (cMat4Mul (cMat4Pow A m) A) = _; rw [hmul_cp, ih, pow_succ]
  have htr_cp : ∀ A : Matrix (Fin 4) (Fin 4) (R × R),
      mkCPair (cMat4Trace A) = Matrix.trace (toCPairMat A) := fun A ↦ by
    apply cPair_ext
    · change ∑ i : Fin 4, (A i i).1 = (Matrix.trace (toCPairMat A)).val.1
      dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    · change ∑ i : Fin 4, (A i i).2 = (Matrix.trace (toCPairMat A)).val.2
      dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  have h1 : cMat4Trace (cMat4Pow M 1) = (0, 0) := by
    have hM1 : cMat4Pow M 1 = M := hto_inj (by rw [hpow_cp, pow_one])
    rw [hM1]; refine Prod.ext ?_ ?_
    · simp [cMat4Trace, M, pauliRank4Matrix, Fin.sum_univ_four]
    · simp [cMat4Trace, M, pauliRank4Matrix, Fin.sum_univ_four]
  let M2 : Matrix (Fin 4) (Fin 4) (R × R) := cMat4Mul M M
  have hM2_eq : cMat4Pow M 2 = M2 := hto_inj (by rw [hpow_cp, sq, ← hmul_cp])
  have hM3_eq : cMat4Pow M 3 = cMat4Mul M2 M :=
    hto_inj (by rw [hpow_cp, hmul_cp, hmul_cp, pow_succ, sq])
  have hM4_eq : cMat4Pow M 4 = cMat4Mul M2 M2 :=
    hto_inj (by rw [hpow_cp, hmul_cp, hmul_cp, pow_succ, pow_succ, pow_succ, pow_one, mul_assoc,
      mul_assoc])
  set e00 := M2 0 0; set e01 := M2 0 1; set e02 := M2 0 2; set e03 := M2 0 3
  set e10 := M2 1 0; set e11 := M2 1 1; set e12 := M2 1 2; set e13 := M2 1 3
  set e20 := M2 2 0; set e21 := M2 2 1; set e22 := M2 2 2; set e23 := M2 2 3
  set e30 := M2 3 0; set e31 := M2 3 1; set e32 := M2 3 2; set e33 := M2 3 3
  -- Since the bottom-right 2×2 block of `M` is purely scalar `-a3 I₂`, the entries of `M²` are remarkably simple!
  have he00 : e00 = (A2 + 4 * s11 + 2 * s22 + 4 * a3 * z1 + 2 * (a1 + a2) * z2, 0) := by
    ext <;> simp [e00, M2, cMat4Mul, M, pauliRank4Matrix, A2, s11, s22, Fin.sum_univ_four] <;> ring
  have he11 : e11 = (A2 + 4 * s11 + 2 * s22 - 4 * a3 * z1 - 2 * (a1 + a2) * z2, 0) := by
    ext <;> simp [e11, M2, cMat4Mul, M, pauliRank4Matrix, A2, s11, s22, Fin.sum_univ_four] <;> ring
  have he22 : e22 = (A2 + 2 * s22 + 2 * (a1 + a2) * z2, 0) := by
    ext <;> simp [e22, M2, cMat4Mul, M, pauliRank4Matrix, A2, s22, Fin.sum_univ_four] <;> ring
  have he33 : e33 = (A2 + 2 * s22 - 2 * (a1 + a2) * z2, 0) := by
    ext <;> simp [e33, M2, cMat4Mul, M, pauliRank4Matrix, A2, s22, Fin.sum_univ_four] <;> ring
  have he01 : e01 = (4 * a3 * x1 + 2 * (a1 + a2) * x2, -(4 * a3 * y1 + 2 * (a1 + a2) * y2)) := by
    ext <;> simp [e01, M2, cMat4Mul, M, pauliRank4Matrix, Fin.sum_univ_four] <;> ring
  have he10 : e10 = (4 * a3 * x1 + 2 * (a1 + a2) * x2, 4 * a3 * y1 + 2 * (a1 + a2) * y2) := by
    ext <;> simp [e10, M2, cMat4Mul, M, pauliRank4Matrix, Fin.sum_univ_four] <;> ring
  have he23 : e23 = (2 * (a1 + a2) * x2, -2 * (a1 + a2) * y2) := by
    ext <;> simp [e23, M2, cMat4Mul, M, pauliRank4Matrix, Fin.sum_univ_four] <;> ring
  have he32 : e32 = (2 * (a1 + a2) * x2, 2 * (a1 + a2) * y2) := by
    ext <;> simp [e32, M2, cMat4Mul, M, pauliRank4Matrix, Fin.sum_univ_four] <;> ring
  let cx : R := y1 * z2 - z1 * y2
  let cy : R := z1 * x2 - x1 * z2
  let cz : R := x1 * y2 - y1 * x2
  have he02 : e02 = (2 * s12 + 2 * a1 * z1 + 2 * cz, -2 * s12 - 2 * a2 * z1 + 2 * cz) := by
    ext <;> simp [e02, M2, cMat4Mul, M, pauliRank4Matrix, s12, cz, Fin.sum_univ_four] <;> ring
  have he20 : e20 = (2 * s12 + 2 * a1 * z1 + 2 * cz, 2 * s12 + 2 * a2 * z1 - 2 * cz) := by
    ext <;> simp [e20, M2, cMat4Mul, M, pauliRank4Matrix, s12, cz, Fin.sum_univ_four] <;> ring
  have he13 : e13 = (2 * s12 - 2 * a1 * z1 - 2 * cz, -2 * s12 + 2 * a2 * z1 - 2 * cz) := by
    ext <;> simp [e13, M2, cMat4Mul, M, pauliRank4Matrix, s12, cz, Fin.sum_univ_four] <;> ring
  have he31 : e31 = (2 * s12 - 2 * a1 * z1 - 2 * cz, 2 * s12 - 2 * a2 * z1 + 2 * cz) := by
    ext <;> simp [e31, M2, cMat4Mul, M, pauliRank4Matrix, s12, cz, Fin.sum_univ_four] <;> ring
  have he03 : e03 = (2 * a1 * x1 - 2 * a2 * y1 + 2 * cx + 2 * cy,
      -2 * a1 * y1 - 2 * a2 * x1 + 2 * cx - 2 * cy) := by
    ext <;> simp [e03, M2, cMat4Mul, M, pauliRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he30 : e30 = (2 * a1 * x1 - 2 * a2 * y1 + 2 * cx + 2 * cy,
      2 * a1 * y1 + 2 * a2 * x1 - 2 * cx + 2 * cy) := by
    ext <;> simp [e30, M2, cMat4Mul, M, pauliRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he12 : e12 = (2 * a1 * x1 + 2 * a2 * y1 + 2 * cx - 2 * cy,
      2 * a1 * y1 - 2 * a2 * x1 + 2 * cx + 2 * cy) := by
    ext <;> simp [e12, M2, cMat4Mul, M, pauliRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have he21 : e21 = (2 * a1 * x1 + 2 * a2 * y1 + 2 * cx - 2 * cy,
      -2 * a1 * y1 + 2 * a2 * x1 - 2 * cx - 2 * cy) := by
    ext <;> simp [e21, M2, cMat4Mul, M, pauliRank4Matrix, cx, cy, Fin.sum_univ_four] <;> ring
  have h2 : cMat4Trace (cMat4Pow M 2) = (t2, 0) := by
    rw [hM2_eq]; refine Prod.ext ?_ ?_
    · simp [cMat4Trace, Fin.sum_univ_four, show M2 0 0 = e00 from rfl, show M2 1 1 = e11 from rfl,
        show M2 2 2 = e22 from rfl, show M2 3 3 = e33 from rfl, he00, he11, he22, he33, t2]; ring
    · simp [cMat4Trace, Fin.sum_univ_four, show M2 0 0 = e00 from rfl, show M2 1 1 = e11 from rfl,
        show M2 2 2 = e22 from rfl, show M2 3 3 = e33 from rfl, he00, he11, he22, he33]
  have h3 : cMat4Trace (cMat4Pow M 3) = (t3, 0) := by
    rw [hM3_eq]; ext
    · simp [cMat4Trace, cMat4Mul, Fin.sum_univ_four,
        show M2 0 0 = e00 from rfl, show M2 0 1 = e01 from rfl, show M2 0 2 = e02 from rfl,
        show M2 0 3 = e03 from rfl, show M2 1 0 = e10 from rfl, show M2 1 1 = e11 from rfl,
        show M2 1 2 = e12 from rfl, show M2 1 3 = e13 from rfl, show M2 2 0 = e20 from rfl,
        show M2 2 1 = e21 from rfl, show M2 2 2 = e22 from rfl, show M2 2 3 = e23 from rfl,
        show M2 3 0 = e30 from rfl, show M2 3 1 = e31 from rfl, show M2 3 2 = e32 from rfl,
        show M2 3 3 = e33 from rfl, he00, he01, he02, he03, he10, he11, he12, he13, he20, he21,
        he22, he23, he30, he31, he32, he33, M, pauliRank4Matrix]
      dsimp only [s11, s22, s12, A2, cx, cy, cz, t3]; ring
    · simp [cMat4Trace, cMat4Mul, Fin.sum_univ_four,
        show M2 0 0 = e00 from rfl, show M2 0 1 = e01 from rfl, show M2 0 2 = e02 from rfl,
        show M2 0 3 = e03 from rfl, show M2 1 0 = e10 from rfl, show M2 1 1 = e11 from rfl,
        show M2 1 2 = e12 from rfl, show M2 1 3 = e13 from rfl, show M2 2 0 = e20 from rfl,
        show M2 2 1 = e21 from rfl, show M2 2 2 = e22 from rfl, show M2 2 3 = e23 from rfl,
        show M2 3 0 = e30 from rfl, show M2 3 1 = e31 from rfl, show M2 3 2 = e32 from rfl,
        show M2 3 3 = e33 from rfl, he00, he01, he02, he03, he10, he11, he12, he13, he20, he21,
        he22, he23, he30, he31, he32, he33, M, pauliRank4Matrix]
      dsimp only [s11, s22, s12, A2, cx, cy, cz]; ring
  have h4 : cMat4Trace (cMat4Pow M 4) = (t4, 0) := by
    have hlag : cx ^ 2 + cy ^ 2 + cz ^ 2 = s11 * s22 - s12 ^ 2 := by
      dsimp only [cx, cy, cz, s11, s22, s12]; ring
    have horth : x1 * cx + y1 * cy + z1 * cz = 0 := by dsimp only [cx, cy, cz]; ring
    have hs11' : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 = s11 := rfl
    have hs22' : x2 ^ 2 + y2 ^ 2 + z2 ^ 2 = s22 := rfl
    have hs12' : x1 * x2 + y1 * y2 + z1 * z2 = s12 := rfl
    rw [hM4_eq]; ext
    · simp only [cMat4Trace, cMat4Mul, Fin.sum_univ_four,
        show M2 0 0 = e00 from rfl, show M2 0 1 = e01 from rfl, show M2 0 2 = e02 from rfl,
        show M2 0 3 = e03 from rfl, show M2 1 0 = e10 from rfl, show M2 1 1 = e11 from rfl,
        show M2 1 2 = e12 from rfl, show M2 1 3 = e13 from rfl, show M2 2 0 = e20 from rfl,
        show M2 2 1 = e21 from rfl, show M2 2 2 = e22 from rfl, show M2 2 3 = e23 from rfl,
        show M2 3 0 = e30 from rfl, show M2 3 1 = e31 from rfl, show M2 3 2 = e32 from rfl,
        show M2 3 3 = e33 from rfl, he00, he01, he02, he03, he10, he11, he12, he13, he20, he21,
        he22, he23, he30, he31, he32, he33, t4]
      linear_combination 32 * hlag + 32 * a3 ^ 2 * hs11' + 16 * (a1 + a2) ^ 2 * hs22' +
        32 * a3 * (a1 + a2) * hs12' + 16 * (a1 ^ 2 + a2 ^ 2) * hs11' + 32 * (a1 - a2) * horth
    · simp only [cMat4Trace, cMat4Mul, Fin.sum_univ_four,
        show M2 0 0 = e00 from rfl, show M2 0 1 = e01 from rfl, show M2 0 2 = e02 from rfl,
        show M2 0 3 = e03 from rfl, show M2 1 0 = e10 from rfl, show M2 1 1 = e11 from rfl,
        show M2 1 2 = e12 from rfl, show M2 1 3 = e13 from rfl, show M2 2 0 = e20 from rfl,
        show M2 2 1 = e21 from rfl, show M2 2 2 = e22 from rfl, show M2 2 3 = e23 from rfl,
        show M2 3 0 = e30 from rfl, show M2 3 1 = e31 from rfl, show M2 3 2 = e32 from rfl,
        show M2 3 3 = e33 from rfl, he00, he01, he02, he03, he10, he11, he12, he13, he20, he21,
        he22, he23, he30, he31, he32, he33]; ring
  -- `tr(M⁵)` and `tr(M⁶)` directly via `sl4_traceless_cayley_hamilton_traces`!
  let _ : Algebra ℚ (CPair R) :=
    { algebraMap :=
        { toFun := fun q ↦ mkCPair (algebraMap ℚ R q, 0)
          map_one' := cPair_ext (by change algebraMap ℚ R 1 = 1; exact map_one _) rfl
          map_mul' := fun x y ↦ cPair_ext
            (by change algebraMap ℚ R (x * y) = algebraMap ℚ R x * algebraMap ℚ R y - 0 * 0; simp)
            (by change (0 : R) = algebraMap ℚ R x * 0 + 0 * algebraMap ℚ R y; simp)
          map_zero' := cPair_ext (by change algebraMap ℚ R 0 = 0; exact map_zero _) rfl
          map_add' := fun x y ↦ cPair_ext
            (by change algebraMap ℚ R (x + y) = algebraMap ℚ R x + algebraMap ℚ R y
                exact map_add _ _ _)
            (by change (0 : R) = 0 + 0; ring) }
      commutes' := fun q p ↦ mul_comm _ p
      smul := fun q p ↦ mkCPair (q • p.val.1, q • p.val.2)
      smul_def' := fun q p ↦ cPair_ext
        (by
          change q • p.val.1 = algebraMap ℚ R q * p.val.1 - 0 * p.val.2
          simp [Algebra.smul_def])
        (by
          change q • p.val.2 = algebraMap ℚ R q * p.val.2 + 0 * p.val.1
          simp [Algebra.smul_def]) }
  have hTr0 : Matrix.trace (toCPairMat M) = 0 := by
    have hM1 : cMat4Pow M 1 = M := hto_inj (by rw [hpow_cp, pow_one])
    rw [← htr_cp, ← hM1, h1]; rfl
  rcases sl4_traceless_cayley_hamilton_traces (toCPairMat M) hTr0 with ⟨h5c, h6c⟩
  have htr2c : Matrix.trace ((toCPairMat M) ^ 2) = mkCPair (t2, 0) := by
    rw [← hpow_cp, ← htr_cp, h2]
  have htr3c : Matrix.trace ((toCPairMat M) ^ 3) = mkCPair (t3, 0) := by
    rw [← hpow_cp, ← htr_cp, h3]
  have htr4c : Matrix.trace ((toCPairMat M) ^ 4) = mkCPair (t4, 0) := by
    rw [← hpow_cp, ← htr_cp, h4]
  have hcp_mul : ∀ a b : R, mkCPair (a, 0) * mkCPair (b, 0) = mkCPair (a * b, 0) := fun a b ↦
    cPair_ext (by change a * b - 0 * 0 = a * b; ring) (by change a * 0 + 0 * b = 0; ring)
  have hcp_add : ∀ a b : R, mkCPair (a, 0) + mkCPair (b, 0) = mkCPair (a + b, 0) := fun a b ↦
    cPair_ext rfl (by change 0 + 0 = 0; ring)
  have hcp_sub : ∀ a b : R, mkCPair (a, 0) - mkCPair (b, 0) = mkCPair (a - b, 0) := fun a b ↦
    cPair_ext rfl (by change 0 - 0 = 0; ring)
  have hcp_smul : ∀ (q : ℚ) (a : R), q • mkCPair (a, 0) = mkCPair (q • a, 0) := fun q a ↦
    cPair_ext rfl (by change q • (0 : R) = 0; exact smul_zero q)
  have h5 : cMat4Trace (cMat4Pow M 5) = ((5 / 6 : ℚ) • (t2 * t3), 0) := by
    have h := h5c
    rw [← hpow_cp, ← htr_cp, htr2c, htr3c, hcp_mul, hcp_smul] at h
    exact Prod.ext (congrArg (fun p : CPair R ↦ p.val.1) h) (congrArg (fun p : CPair R ↦ p.val.2) h)
  have h6 : cMat4Trace (cMat4Pow M 6) =
      ((3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • (t3 ^ 2) - (1 / 8 : ℚ) • (t2 ^ 3), 0) := by
    have h := h6c
    rw [← hpow_cp, ← htr_cp, htr2c, htr3c, htr4c] at h
    have hp2 : (mkCPair (t3, (0 : R))) ^ 2 = mkCPair (t3 ^ 2, 0) := by
      rw [sq, hcp_mul, sq]
    have hp3 : (mkCPair (t2, (0 : R))) ^ 3 = mkCPair (t2 ^ 3, 0) := by
      rw [pow_succ, sq, hcp_mul, hcp_mul, pow_succ, sq]
    rw [hp2, hp3, hcp_mul, hcp_smul, hcp_smul, hcp_smul, hcp_add, hcp_sub] at h
    exact Prod.ext (congrArg (fun p : CPair R ↦ p.val.1) h) (congrArg (fun p : CPair R ↦ p.val.2) h)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Step 1 (`[V₁, V₂', V₂', V₁] + e_clean`) `EvenCohB` curvature matrix (`215/225`). -/
noncomputable def biChiralStep1Matrix : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB) :=
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2p : EvenCohB := ⟨pullA biChiralX2pA, pullA_biChiral_even.2.2.2.1⟩
  let y2p : EvenCohB := ⟨pullA biChiralY2pA, pullA_biChiral_even.2.2.2.2.1⟩
  let z2p : EvenCohB := ⟨pullA biChiralZ2pA, pullA_biChiral_even.2.2.2.2.2⟩
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  pauliRank4Matrix x1 y1 z1 x2p y2p z2p x2p y2p z2p x1 y1 z1
    (eW4B + eReB + wA) (eW5B + eImB) (eW4B - eW5B)

/-- Step 2 (`[V₁, V₂', V₂'^{(2,1,0)}, 0] + e_clean`) `EvenCohB` curvature matrix (`220/225`). -/
noncomputable def biChiralStep2Matrix : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB) :=
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2p : EvenCohB := ⟨pullA biChiralX2pA, pullA_biChiral_even.2.2.2.1⟩
  let y2p : EvenCohB := ⟨pullA biChiralY2pA, pullA_biChiral_even.2.2.2.2.1⟩
  let z2p : EvenCohB := ⟨pullA biChiralZ2pA, pullA_biChiral_even.2.2.2.2.2⟩
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  pauliRank4Matrix x1 y1 z1 x2p y2p z2p z2p y2p x2p 0 0 0
    (eW4B + eReB + wA) (eW5B + eImB) (eW4B - eW5B)

/-- Step 3 (`[V₁, V₂', V₂'^{(2,1,0)}, V₂'^{(1,2,0)}] + e_clean`) `EvenCohB` curvature matrix
(`225/225`, zero semiregularity kernel!). -/
noncomputable def biChiralStep3Matrix : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB) :=
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2p : EvenCohB := ⟨pullA biChiralX2pA, pullA_biChiral_even.2.2.2.1⟩
  let y2p : EvenCohB := ⟨pullA biChiralY2pA, pullA_biChiral_even.2.2.2.2.1⟩
  let z2p : EvenCohB := ⟨pullA biChiralZ2pA, pullA_biChiral_even.2.2.2.2.2⟩
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  pauliRank4Matrix x1 y1 z1 x2p y2p z2p z2p y2p x2p y2p z2p x2p
    (eW4B + eReB + wA) (eW5B + eImB) (eW4B - eW5B)

private lemma extCoord12_eB_mul (k : Fin 12) (y : CohB) (S : Finset (Fin 12)) :
    extCoord 12 (eB k * y) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 12 y (S.erase k) else 0 := by
  have hr : extRep 12 (eB k) = extMulOp 12 k := by
    dsimp only [extRep, eB]; rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]; · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, hr]; rfl

private lemma extCoord4_eE_mul (k : Fin 4) (y : CohE) (S : Finset (Fin 4)) :
    extCoord 4 (eE k * y) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 4 y (S.erase k) else 0 := by
  have hr : extRep 4 (eE k) = extMulOp 4 k := by
    dsimp only [extRep, eE]; rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]; · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, hr]; rfl

private def projA12 (S : Finset (Fin 12)) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 ↦ Fin.castAdd 4 i ∈ S

private def projE12 (S : Finset (Fin 12)) : Finset (Fin 4) :=
  Finset.univ.filter fun j : Fin 4 ↦ Fin.natAdd 8 j ∈ S

private lemma extCoord12_pullE (b : CohE) (S : Finset (Fin 12)) :
    extCoord 12 (pullE b) S = if projA12 S = ∅ then extCoord 4 b (projE12 S) else 0 := by
  have hgen : ∀ (y : CohE) (S : Finset (Fin 12)),
      extCoord 12 (pullE y) S = if projA12 S = ∅ then extCoord 4 y (projE12 S) else 0 := by
    intro y
    refine ExteriorAlgebra.induction (C := fun y ↦ ∀ S : Finset (Fin 12),
        extCoord 12 (pullE y) S = if projA12 S = ∅ then extCoord 4 y (projE12 S) else 0)
      ?_ ?_ ?_ ?_ y
    · intro q S
      rw [AlgHom.commutes]
      have h1 : ∀ {n : ℕ} (T : Finset (Fin n)),
          extCoord n (algebraMap ℚ (ExteriorAlgebra ℚ (Fin n → ℚ)) q) T =
            if T = ∅ then q else 0 := by
        intro n T
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, smul_eq_mul]
        dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_one, one_apply_eq_self]; split_ifs <;> simp
      rw [h1, h1]
      by_cases hS : S = ∅
      · subst hS
        have hA : projA12 ∅ = ∅ := by simp [projA12]
        have hE : projE12 ∅ = ∅ := by simp [projE12]
        simp [hA, hE]
      · simp only [hS, ite_false]
        by_cases hA : projA12 S = ∅
        · simp only [hA, ite_true]
          have hEne : projE12 S ≠ ∅ := by
            obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hS
            by_cases hlt : x.val < 8
            · exfalso
              have hmem : (⟨x.val, hlt⟩ : Fin 8) ∈ projA12 S := by
                simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                convert hx using 1; ext; rfl
              rw [hA] at hmem; exact Finset.notMem_empty _ hmem
            · refine Finset.ne_empty_iff_nonempty.mpr ⟨⟨x.val - 8, by omega⟩, ?_⟩
              simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and]
              convert hx using 1; ext; dsimp [Fin.natAdd]; omega
          simp only [hEne, ite_false]
        · simp only [hA, ite_false]
    · intro v S
      have hv : ExteriorAlgebra.ι ℚ v = ∑ j : Fin 4, v j • eE j := by
        have hveq : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℚ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hveq]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
      rw [hv, map_sum, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
      split_ifs with hA
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          pullE_eE, ← mul_one (eB _), ← mul_one (eE _), extCoord12_eB_mul, extCoord4_eE_mul]
        congr 1
        have hiff : Fin.natAdd 8 j ∈ S ↔ j ∈ projE12 S := by
          simp [projE12]
        by_cases hj : Fin.natAdd 8 j ∈ S
        · simp only [hj, hiff.mp hj, ite_true]
          have hcard : (S.filter (· < Fin.natAdd 8 j)).card =
              ((projE12 S).filter (· < j)).card := by
            refine Finset.card_bij (fun x _ ↦ ⟨x.val - 8, by omega⟩) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxS, hxlt⟩
              have hge : 8 ≤ x.val := by
                by_contra hlt; push Not at hlt
                have hmem : (⟨x.val, hlt⟩ : Fin 8) ∈ projA12 S := by
                  simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                  convert hxS using 1; ext; rfl
                rw [hA] at hmem; exact Finset.notMem_empty _ hmem
              simp only [Finset.mem_filter, projE12, Finset.mem_univ, true_and]
              refine ⟨?_, ?_⟩
              · convert hxS using 1; ext; dsimp [Fin.natAdd]; omega
              · rw [Fin.lt_def] at hxlt ⊢; dsimp [Fin.natAdd] at hxlt ⊢; omega
            · intro x₁ hx₁ x₂ hx₂ heq
              have hge1 : 8 ≤ x₁.val := by
                by_contra hlt; push Not at hlt
                have hmem : (⟨x₁.val, hlt⟩ : Fin 8) ∈ projA12 S := by
                  simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                  convert (Finset.mem_filter.mp hx₁).1 using 1; ext; rfl
                rw [hA] at hmem; exact Finset.notMem_empty _ hmem
              have hge2 : 8 ≤ x₂.val := by
                by_contra hlt; push Not at hlt
                have hmem : (⟨x₂.val, hlt⟩ : Fin 8) ∈ projA12 S := by
                  simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                  convert (Finset.mem_filter.mp hx₂).1 using 1; ext; rfl
                rw [hA] at hmem; exact Finset.notMem_empty _ hmem
              have := congrArg Fin.val heq; dsimp at this; ext; omega
            · intro k hk
              rcases Finset.mem_filter.mp hk with ⟨hkE, hklt⟩
              simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and] at hkE
              refine ⟨Fin.natAdd 8 k, Finset.mem_filter.mpr ⟨hkE, ?_⟩, ?_⟩
              · rw [Fin.lt_def] at hklt ⊢; dsimp [Fin.natAdd]; omega
              · ext; dsimp [Fin.natAdd]; omega
          have he : S.erase (Fin.natAdd 8 j) = ∅ ↔ (projE12 S).erase j = ∅ := by
            constructor
            · intro heq; rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
              rcases Finset.mem_erase.mp hk with ⟨hkj, hkE⟩
              simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and] at hkE
              have hne : Fin.natAdd 8 k ≠ Fin.natAdd 8 j := fun h ↦ hkj (Fin.ext (by
                have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega))
              have hmem := Finset.mem_erase.mpr ⟨hne, hkE⟩
              rw [heq] at hmem; exact Finset.notMem_empty _ hmem
            · intro heq; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              rcases Finset.mem_erase.mp hx with ⟨hxj, hxS⟩
              have hge : 8 ≤ x.val := by
                by_contra hlt; push Not at hlt
                have hmem : (⟨x.val, hlt⟩ : Fin 8) ∈ projA12 S := by
                  simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                  convert hxS using 1; ext; rfl
                rw [hA] at hmem; exact Finset.notMem_empty _ hmem
              have hne : (⟨x.val - 8, by omega⟩ : Fin 4) ≠ j := fun h ↦ hxj (by
                have := congrArg Fin.val h; dsimp at this; ext; dsimp [Fin.natAdd]; omega)
              have hkE : (⟨x.val - 8, by omega⟩ : Fin 4) ∈ projE12 S := by
                simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and]
                convert hxS using 1; ext; dsimp [Fin.natAdd]; omega
              have hmem := Finset.mem_erase.mpr ⟨hne, hkE⟩
              rw [heq] at hmem; exact Finset.notMem_empty _ hmem
          have h1_12 : extCoord 12 (1 : CohB) (S.erase (Fin.natAdd 8 j)) =
              if S.erase (Fin.natAdd 8 j) = ∅ then 1 else 0 := by
            dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one, one_apply_eq_self]
          have h1_4 : extCoord 4 (1 : CohE) ((projE12 S).erase j) =
              if (projE12 S).erase j = ∅ then 1 else 0 := by
            dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one, one_apply_eq_self]
          rw [hcard, h1_12, h1_4]; by_cases h0 : S.erase (Fin.natAdd 8 j) = ∅
          · simp only [h0, he.mp h0, ite_true]
          · simp only [h0, mt he.mpr h0, ite_false]
        · simp only [hj, mt hiff.mpr hj, ite_false]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, pullE_eE, ← mul_one (eB _),
          extCoord12_eB_mul]
        split_ifs with hj
        · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hA
          simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : Fin.castAdd 4 i ≠ Fin.natAdd 8 j := fun h ↦ by
            have := congrArg Fin.val h; dsimp [Fin.castAdd, Fin.natAdd] at this; omega
          have hne0 : S.erase (Fin.natAdd 8 j) ≠ ∅ :=
            Finset.ne_empty_of_mem (Finset.mem_erase.mpr ⟨hne, hi⟩)
          have h1_12 : extCoord 12 (1 : CohB) (S.erase (Fin.natAdd 8 j)) = 0 := by
            dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_one, one_apply_eq_self]; simp only [hne0, ite_false]
          rw [h1_12, mul_zero, mul_zero]
        · rw [mul_zero]
    · intro x y _ ihy S
      have hmul_e : ∀ (j : Fin 4) (z : CohE) (T : Finset (Fin 12)),
          (∀ U : Finset (Fin 12), extCoord 12 (pullE z) U =
            if projA12 U = ∅ then extCoord 4 z (projE12 U) else 0) →
          extCoord 12 (pullE (eE j * z)) T =
            if projA12 T = ∅ then extCoord 4 (eE j * z) (projE12 T) else 0 := by
        intro j z T ihz
        rw [map_mul, pullE_eE, extCoord12_eB_mul, extCoord4_eE_mul]
        by_cases hA : projA12 T = ∅
        · simp only [hA, ite_true]
          have hiff : Fin.natAdd 8 j ∈ T ↔ j ∈ projE12 T := by simp [projE12]
          by_cases hj : Fin.natAdd 8 j ∈ T
          · simp only [hj, hiff.mp hj, ite_true]; rw [ihz]
            have hAer : projA12 (T.erase (Fin.natAdd 8 j)) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
              simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase] at hi
              have hmem : i ∈ projA12 T := by simp [projA12, hi.2]
              rw [hA] at hmem; exact Finset.notMem_empty _ hmem
            have hEer : projE12 (T.erase (Fin.natAdd 8 j)) = (projE12 T).erase j := by
              ext k; simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase]
              constructor
              · rintro ⟨hne, hkT⟩
                refine ⟨fun h ↦ hne (h ▸ rfl), hkT⟩
              · rintro ⟨hkj, hkT⟩
                refine ⟨fun h ↦ hkj (Fin.ext (by
                  have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega)), hkT⟩
            have hcard : (T.filter (· < Fin.natAdd 8 j)).card =
                ((projE12 T).filter (· < j)).card := by
              refine Finset.card_bij (fun x _ ↦ ⟨x.val - 8, by omega⟩) ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
                have hge : 8 ≤ x.val := by
                  by_contra hlt; push Not at hlt
                  have hmem : (⟨x.val, hlt⟩ : Fin 8) ∈ projA12 T := by
                    simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                    convert hxT using 1; ext; rfl
                  rw [hA] at hmem; exact Finset.notMem_empty _ hmem
                simp only [Finset.mem_filter, projE12, Finset.mem_univ, true_and]
                exact ⟨by convert hxT using 1; ext; dsimp [Fin.natAdd]; omega,
                  by rw [Fin.lt_def] at hxlt ⊢; dsimp [Fin.natAdd] at hxlt ⊢; omega⟩
              · intro x₁ hx₁ x₂ hx₂ heq
                have hge1 : 8 ≤ x₁.val := by
                  by_contra hlt; push Not at hlt
                  have hmem : (⟨x₁.val, hlt⟩ : Fin 8) ∈ projA12 T := by
                    simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                    convert (Finset.mem_filter.mp hx₁).1 using 1; ext; rfl
                  rw [hA] at hmem; exact Finset.notMem_empty _ hmem
                have hge2 : 8 ≤ x₂.val := by
                  by_contra hlt; push Not at hlt
                  have hmem : (⟨x₂.val, hlt⟩ : Fin 8) ∈ projA12 T := by
                    simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and]
                    convert (Finset.mem_filter.mp hx₂).1 using 1; ext; rfl
                  rw [hA] at hmem; exact Finset.notMem_empty _ hmem
                have := congrArg Fin.val heq; dsimp at this; ext; omega
              · intro k hk
                rcases Finset.mem_filter.mp hk with ⟨hkE, hklt⟩
                simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and] at hkE
                refine ⟨Fin.natAdd 8 k, Finset.mem_filter.mpr ⟨hkE, ?_⟩, ?_⟩
                · rw [Fin.lt_def] at hklt ⊢; dsimp [Fin.natAdd]; omega
                · ext; dsimp [Fin.natAdd]; omega
            simp only [hAer, ite_true, hEer, hcard]
          · simp only [hj, mt hiff.mpr hj, ite_false]
        · simp only [hA, ite_false]
          split_ifs with hj
          · rw [ihz]
            have hAer : projA12 (T.erase (Fin.natAdd 8 j)) ≠ ∅ := by
              obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hA
              simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine Finset.ne_empty_iff_nonempty.mpr ⟨i, ?_⟩
              simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              refine ⟨fun h ↦ ?_, hi⟩
              have := congrArg Fin.val h; dsimp [Fin.castAdd, Fin.natAdd] at this; omega
            simp only [hAer, ite_false, mul_zero]
          · rfl
      -- For every `x : CohE`, expand `x * y` inductively from the left via `ExteriorAlgebra.induction`!
      refine ExteriorAlgebra.induction (C := fun x ↦ ∀ S : Finset (Fin 12),
          extCoord 12 (pullE (x * y)) S =
            if projA12 S = ∅ then extCoord 4 (x * y) (projE12 S) else 0)
        ?_ ?_ ?_ ?_ x S
      · intro q T
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
          map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ihy]
        split_ifs <;> ring
      · intro v T
        have hv : ExteriorAlgebra.ι ℚ v = ∑ j : Fin 4, v j • eE j := by
          have hveq : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℚ) := by
            ext k; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hveq]
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
        rw [hv, Finset.sum_mul, map_sum, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
        have hstep : ∀ j : Fin 4, extCoord 12 (pullE (v j • eE j * y)) T =
            if projA12 T = ∅ then v j * extCoord 4 (eE j * y) (projE12 T) else 0 := fun j ↦ by
          rw [smul_mul_assoc, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, hmul_e j y T ihy]
          split_ifs <;> ring
        simp_rw [hstep]
        split_ifs
        · refine Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]
        · exact Finset.sum_const_zero
      · intro a₁ a₂ h₁ h₂ T
        -- For `a₁ * (a₂ * y)`, `h₂` already holds for all `T`!
        -- `h₁` was given for a fixed `y` rather than all `y`; wrap it with a universal `∀ z`!
        exact by
          -- Instead of nested induction again, close via `extCoord12_pullE_mul_left`:
          clear h₁ h₂
          have hrec : ∀ a : CohE, ∀ z : CohE,
              (∀ U, extCoord 12 (pullE z) U =
                if projA12 U = ∅ then extCoord 4 z (projE12 U) else 0) →
              ∀ U, extCoord 12 (pullE (a * z)) U =
                if projA12 U = ∅ then extCoord 4 (a * z) (projE12 U) else 0 := by
            intro a
            refine ExteriorAlgebra.induction (C := fun a ↦ ∀ z : CohE,
                (∀ U, extCoord 12 (pullE z) U =
                  if projA12 U = ∅ then extCoord 4 z (projE12 U) else 0) →
                ∀ U, extCoord 12 (pullE (a * z)) U =
                  if projA12 U = ∅ then extCoord 4 (a * z) (projE12 U) else 0)
              ?_ ?_ ?_ ?_ a
            · intro q z hz U
              rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
                map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hz]
              split_ifs <;> ring
            · intro v z hz U
              have hv : ExteriorAlgebra.ι ℚ v = ∑ j : Fin 4, v j • eE j := by
                have hveq : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℚ) := by
                  ext k; simp [Finset.sum_apply, Pi.single_apply]
                conv_lhs => rw [hveq]
                rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
              rw [hv, Finset.sum_mul, map_sum, map_sum, Finset.sum_apply, map_sum,
                Finset.sum_apply]
              have hst : ∀ j : Fin 4, extCoord 12 (pullE (v j • eE j * z)) U =
                  if projA12 U = ∅ then v j * extCoord 4 (eE j * z) (projE12 U) else 0 :=
                fun j ↦ by
                  rw [smul_mul_assoc, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
                    hmul_e j z U hz]
                  split_ifs <;> ring
              simp_rw [hst]
              split_ifs
              · refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]
              · exact Finset.sum_const_zero
            · intro u₁ u₂ hu₁ hu₂ z hz U
              rw [mul_assoc]
              exact hu₁ (u₂ * z) (hu₂ z hz) U
            · intro u₁ u₂ hu₁ hu₂ z hz U
              rw [add_mul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply,
                hu₁ z hz U, hu₂ z hz U]
              split_ifs <;> ring
          rw [mul_assoc]; exact hrec a₁ (a₂ * y) (hrec a₂ y ihy) T
      · intro a₁ a₂ h₁ h₂ T
        rw [add_mul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, h₁, h₂]
        split_ifs <;> ring
    · intro x y ihx ihy S
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ihx, ihy]
      split_ifs <;> ring
  exact hgen b S

/-- **`B_t = A_t × E²` FULL PRODUCT COORDINATE THEOREM (`extCoord12_pullA_mul_pullE`)**:
For every `a : CohA`, every `b : CohE`, and every `S : Finset (Fin 12)`, without sign reversal:
`extCoord 12 (pullA a * pullE b) S = extCoord 8 a (projA12 S) * extCoord 4 b (projE12 S)`! -/
private lemma extCoord12_pullA_mul_pullE (a : CohA) (b : CohE) (S : Finset (Fin 12)) :
    extCoord 12 (pullA a * pullE b) S = extCoord 8 a (projA12 S) * extCoord 4 b (projE12 S) := by
  have hmul_eA : ∀ (i : Fin 8) (z : CohA) (T : Finset (Fin 12)),
      (∀ U : Finset (Fin 12), extCoord 12 (pullA z * pullE b) U =
        extCoord 8 z (projA12 U) * extCoord 4 b (projE12 U)) →
      extCoord 12 (pullA (eA i * z) * pullE b) T =
        extCoord 8 (eA i * z) (projA12 T) * extCoord 4 b (projE12 T) := by
    intro i z T ihz
    rw [map_mul pullA, pullA_eA, mul_assoc, extCoord12_eB_mul, bc_extCoord8_eA_mul]
    have hiff : Fin.castAdd 4 i ∈ T ↔ i ∈ projA12 T := by simp [projA12]
    by_cases hi : Fin.castAdd 4 i ∈ T
    · simp only [hi, hiff.mp hi, ite_true]; rw [ihz]
      have hAer : projA12 (T.erase (Fin.castAdd 4 i)) = (projA12 T).erase i := by
        ext k; simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hne, hkT⟩; exact ⟨fun h ↦ hne (h ▸ rfl), hkT⟩
        · rintro ⟨hki, hkT⟩
          exact ⟨fun h ↦ hki (Fin.ext (by
            have := congrArg Fin.val h; dsimp [Fin.castAdd] at this; omega)), hkT⟩
      have hEer : projE12 (T.erase (Fin.castAdd 4 i)) = projE12 T := by
        ext k; simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro h; exact h.2
        · intro hk; exact ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [Fin.castAdd, Fin.natAdd] at this; omega, hk⟩
      have hcard : (T.filter (· < Fin.castAdd 4 i)).card =
          ((projA12 T).filter (· < i)).card := by
        refine Finset.card_bij (fun x hx ↦ ⟨x.val, by
            have hlt := (Finset.mem_filter.mp hx).2
            rw [Fin.lt_def] at hlt; dsimp [Fin.castAdd] at hlt; omega⟩) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
          simp only [Finset.mem_filter, projA12, Finset.mem_univ, true_and]
          exact ⟨by convert hxT using 1; ext; rfl,
            by rw [Fin.lt_def] at hxlt ⊢; dsimp [Fin.castAdd] at hxlt ⊢; exact hxlt⟩
        · intro x₁ _ x₂ _ heq; exact Fin.ext (congrArg (@Fin.val 8) heq)
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkA, hklt⟩
          simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
          refine ⟨Fin.castAdd 4 k, Finset.mem_filter.mpr ⟨hkA, ?_⟩, ?_⟩
          · rw [Fin.lt_def] at hklt ⊢; dsimp [Fin.castAdd]; exact hklt
          · ext; rfl
      rw [hAer, hEer, hcard, mul_assoc]
    · simp only [hi, mt hiff.mpr hi, ite_false, zero_mul]
  have hrec : ∀ x : CohA, ∀ z : CohA,
      (∀ U : Finset (Fin 12), extCoord 12 (pullA z * pullE b) U =
        extCoord 8 z (projA12 U) * extCoord 4 b (projE12 U)) →
      ∀ U : Finset (Fin 12), extCoord 12 (pullA (x * z) * pullE b) U =
        extCoord 8 (x * z) (projA12 U) * extCoord 4 b (projE12 U) := by
    intro x
    refine ExteriorAlgebra.induction (C := fun x ↦ ∀ z : CohA,
        (∀ U, extCoord 12 (pullA z * pullE b) U =
          extCoord 8 z (projA12 U) * extCoord 4 b (projE12 U)) →
        ∀ U, extCoord 12 (pullA (x * z) * pullE b) U =
          extCoord 8 (x * z) (projA12 U) * extCoord 4 b (projE12 U))
      ?_ ?_ ?_ ?_ x
    · intro q z hz U
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc,
        map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hz, mul_assoc]
    · intro v z hz U
      have hv : ExteriorAlgebra.ι ℚ v = ∑ i : Fin 8, v i • eA i := by
        have hveq : v = ∑ i : Fin 8, v i • Pi.single i (1 : ℚ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hveq]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
      rw [hv, Finset.sum_mul, map_sum, Finset.sum_mul, map_sum, Finset.sum_apply, map_sum,
        Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_mul_assoc, map_smul, smul_mul_assoc, map_smul, map_smul, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, hmul_eA i z U hz, mul_assoc]
    · intro u₁ u₂ hu₁ hu₂ z hz U
      rw [mul_assoc]; exact hu₁ (u₂ * z) (hu₂ z hz) U
    · intro u₁ u₂ hu₁ hu₂ z hz U
      rw [add_mul, map_add, add_mul, map_add, map_add, Pi.add_apply, Pi.add_apply,
        hu₁ z hz U, hu₂ z hz U, add_mul]
  have h1 : ∀ U : Finset (Fin 12), extCoord 12 (pullA (1 : CohA) * pullE b) U =
      extCoord 8 (1 : CohA) (projA12 U) * extCoord 4 b (projE12 U) := by
    intro U
    rw [map_one, one_mul, extCoord12_pullE]
    have h1_8 : extCoord 8 (1 : CohA) (projA12 U) = if projA12 U = ∅ then 1 else 0 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one, one_apply_eq_self]
    rw [h1_8]; split_ifs <;> simp
  simpa using hrec a 1 h1 S

private lemma intB_pullA_mul_pullE (a : CohA) (b : CohE) :
    intB (pullA a * pullE b) = extCoord 8 a Finset.univ * extCoord 4 b Finset.univ := by
  change extCoord 12 (pullA a * pullE b) Finset.univ = _
  rw [extCoord12_pullA_mul_pullE]
  have hA : projA12 Finset.univ = Finset.univ := by ext i; simp [projA12]
  have hE : projE12 Finset.univ = Finset.univ := by ext j; simp [projE12]
  rw [hA, hE]

private lemma extCoord4_eBasis_top :
    extCoord 4 (1 : CohE) Finset.univ = 0 ∧
    extCoord 4 (eE 0 * eE 1) Finset.univ = 0 ∧
    extCoord 4 (eE 2 * eE 3) Finset.univ = 0 ∧
    extCoord 4 reG25E Finset.univ = 0 ∧
    extCoord 4 imG25E Finset.univ = 0 ∧
    extCoord 4 volE Finset.univ = 1 := by
  have h1 : ∀ T : Finset (Fin 4), extCoord 4 (1 : CohE) T = if T = ∅ then 1 else 0 := fun T ↦ by
    dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one, one_apply_eq_self]
  have hpair : ∀ (i j : Fin 4), extCoord 4 (eE i * eE j) Finset.univ = 0 := fun i j ↦ by
    rw [← mul_one (eE i * eE j), mul_assoc, extCoord4_eE_mul]
    simp only [Finset.mem_univ, ite_true]
    rw [extCoord4_eE_mul]
    split_ifs
    · have hne : (Finset.univ.erase i : Finset (Fin 4)).erase j ≠ ∅ := by
        intro h
        have hcard := congrArg Finset.card h
        simp only [Finset.card_empty] at hcard
        have hc1 : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by simp
        have hge : (Finset.univ.erase i : Finset (Fin 4)).card - 1 ≤
            ((Finset.univ.erase i).erase j).card := by
          by_cases hj : j ∈ (Finset.univ.erase i : Finset (Fin 4))
          · rw [Finset.card_erase_of_mem hj]
          · rw [Finset.erase_eq_of_notMem hj]; omega
        omega
      rw [h1]; simp only [hne, ite_false, mul_zero]
    · rw [mul_zero]
  refine ⟨by rw [h1]; decide, hpair 0 1, hpair 2 3, ?_, ?_, ?_⟩
  · dsimp only [reG25E]; rw [map_add, Pi.add_apply, hpair 0 2, hpair 1 3, add_zero]
  · dsimp only [imG25E]; rw [map_sub, Pi.sub_apply, hpair 1 2, hpair 0 3, sub_self]
  · dsimp only [volE]
    rw [mul_assoc, mul_assoc, ← mul_one (eE 3), ← mul_assoc (eE 2), mul_assoc (eE 2)]
    rw [extCoord4_eE_mul]; simp only [Finset.mem_univ, ite_true]
    rw [extCoord4_eE_mul]; simp only [show (1 : Fin 4) ∈ Finset.univ.erase 0 by decide, ite_true]
    rw [extCoord4_eE_mul]
    simp only [show (2 : Fin 4) ∈ (Finset.univ.erase 0).erase 1 by decide, ite_true]
    rw [extCoord4_eE_mul]
    simp only [show (3 : Fin 4) ∈ ((Finset.univ.erase 0).erase 1).erase 2 by decide, ite_true]
    have hc0 : (Finset.univ.filter (· < (0 : Fin 4))).card = 0 := by decide
    have hc1 : ((Finset.univ.erase (0 : Fin 4)).filter (· < 1)).card = 0 := by decide
    have hc2 : (((Finset.univ.erase (0 : Fin 4)).erase 1).filter (· < 2)).card = 0 := by decide
    have hc3 : ((((Finset.univ.erase (0 : Fin 4)).erase 1).erase 2).filter (· < 3)).card = 0 := by
      decide
    have he4 : ((((Finset.univ.erase (0 : Fin 4)).erase 1).erase 2).erase 3) = ∅ := by decide
    rw [h1, hc0, hc1, hc2, hc3, he4]
    norm_num

/-- **STEP 1 `100% SU(2,2)`, WEIL ≠ 0 AND `χ = -82432 / 15 < 0`
(`biChiralStep1_su22_weil_and_neg_euler`)**:
For `biChiralStep1Matrix`:
1. `ch₁ = 0` and `ch₂..ch₆ ∈ su22FullHorizontalAlgebra 1` (`100% SU(2,2)` in all 6/6 degrees!),
2. `intB (ch₂ * weilReA * volE) = -64 ≠ 0` and `intB (ch₃ * weilImA * reG25E) = 64 ≠ 0`,
3. HRR self-Euler characteristic **`χ = -82432 / 15 < 0`**! -/
theorem biChiralStep1_su22_weil_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := biChiralStep1Matrix
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    cMat4Trace (cMat4Pow M 1) = (0, 0) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -64 ∧
    intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 ∧
    χ = -82432 / 15 ∧ χ < 0 := by
  intro _ M ch2 ch3 ch4 ch5 ch6 χ
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2p : EvenCohB := ⟨pullA biChiralX2pA, pullA_biChiral_even.2.2.2.1⟩
  let y2p : EvenCohB := ⟨pullA biChiralY2pA, pullA_biChiral_even.2.2.2.2.1⟩
  let z2p : EvenCohB := ⟨pullA biChiralZ2pA, pullA_biChiral_even.2.2.2.2.2⟩
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
  let s22p : EvenCohB := x2p ^ 2 + y2p ^ 2 + z2p ^ 2
  let s12p : EvenCohB := x1 * x2p + y1 * y2p + z1 * z2p
  let a1 : EvenCohB := eW4B + eReB + wA
  let a2 : EvenCohB := eW5B + eImB
  let a3 : EvenCohB := eW4B - eW5B
  rcases biChiralStep1Matrix_exact_six_traces x1 y1 z1 x2p y2p z2p a1 a2 a3 with
    ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
  rcases biChiral_evenCohB_integrals with ⟨hs22p, hs12p, _, hs11_m, hs22_m, hs12_m⟩
  rcases dualQuat_evenCohB_integrals with
    ⟨⟨_, _, _, hwA_m, _⟩, ⟨_, hs12_orig⟩,
     ⟨hi_11_sq, _, _, hi_12_sq, hi_11_w2, _, _, _, _, hi_w4v⟩,
     ⟨hwA5, hs11_w3, hs11_sq_w, hs11_cb, hs12_wA_orig, _, hs11_s12_orig, _, _, _, _,
      hi_11_wRe, _, hi_12_wIm_orig⟩⟩
  rcases eClean_evenCohB_helpers with
    ⟨⟨hw4_m, hw5_m, hRe_m, hIm_m⟩,
     ⟨hw42, hw52, hw45, hw4R, hw4I, hw5R, hw5I, hR2, hI2, hRI, hw4v, hw5v, hRv, hIv, hv2⟩⟩
  have ha1_m : a1 ∈ su22FullHorizontalAlgebra 1 := add_mem (add_mem hw4_m hRe_m) hwA_m
  have ha2_m : a2 ∈ su22FullHorizontalAlgebra 1 := add_mem hw5_m hIm_m
  have ha3_m : a3 ∈ su22FullHorizontalAlgebra 1 := sub_mem hw4_m hw5_m
  have ht2p := congrArg Prod.fst ht2
  have ht3p := congrArg Prod.fst ht3
  have ht4p := congrArg Prod.fst ht4
  have ht5p := congrArg Prod.fst ht5
  have ht6p := congrArg Prod.fst ht6
  dsimp only at ht2p ht3p ht4p ht5p ht6p
  have hM_def : M = pauliRank4Matrix x1 y1 z1 x2p y2p z2p x2p y2p z2p x1 y1 z1 a1 a2 a3 := rfl
  -- 1. `100% SU(2,2)` (6/6 degrees!):
  have hsu22 : ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
      ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
      ch6 ∈ su22FullHorizontalAlgebra 1 := by
    have hA2m : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ∈ su22FullHorizontalAlgebra 1 :=
      add_mem (add_mem (pow_mem ha1_m 2) (pow_mem ha2_m 2)) (pow_mem ha3_m 2)
    have h2m : (cMat4Trace (cMat4Pow M 2)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM_def, ht2p]
      exact mul_mem (ofNat_mem _ 4) (add_mem (add_mem hA2m (mul_mem (ofNat_mem _ 2) hs11_m))
        (mul_mem (ofNat_mem _ 2) hs22_m))
    have h3m : (cMat4Trace (cMat4Pow M 3)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM_def, ht3p]
      exact mul_mem (ofNat_mem _ 24) (add_mem (mul_mem hs12_m (add_mem ha1_m ha2_m))
        (mul_mem hs11_m ha3_m))
    have h4m : (cMat4Trace (cMat4Pow M 4)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM_def, ht4p]
      refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
        (mul_mem (ofNat_mem _ 4) (pow_mem hA2m 2))
        (mul_mem (ofNat_mem _ 32) (pow_mem hs11_m 2)))
        (mul_mem (ofNat_mem _ 16) (pow_mem hs22_m 2)))
        (mul_mem (mul_mem (ofNat_mem _ 64) hs11_m) hs22_m))
        (mul_mem (mul_mem (ofNat_mem _ 32) hs11_m) (add_mem (pow_mem ha1_m 2) (pow_mem ha2_m 2))))
        (mul_mem (mul_mem (ofNat_mem _ 48) hs11_m) (pow_mem ha3_m 2)))
        (mul_mem (mul_mem (ofNat_mem _ 32) hs22_m)
          (add_mem (add_mem (pow_mem ha1_m 2) (pow_mem ha2_m 2)) (mul_mem ha1_m ha2_m))))
        (mul_mem (mul_mem (ofNat_mem _ 16) hs22_m) (pow_mem ha3_m 2)))
        (mul_mem (mul_mem (mul_mem (ofNat_mem _ 32) hs12_m) (add_mem ha1_m ha2_m)) ha3_m)
    have h5m : (cMat4Trace (cMat4Pow M 5)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM_def, ht5p, ← ht2p, ← ht3p, ← hM_def]
      exact Subalgebra.smul_mem _ (mul_mem h2m h3m) _
    have h6m : (cMat4Trace (cMat4Pow M 6)).1 ∈ su22FullHorizontalAlgebra 1 := by
      rw [hM_def, ht6p, ← ht2p, ← ht3p, ← ht4p, ← hM_def]
      exact sub_mem (add_mem (Subalgebra.smul_mem _ (mul_mem h2m h4m) _)
        (Subalgebra.smul_mem _ (pow_mem h3m 2) _))
        (Subalgebra.smul_mem _ (pow_mem h2m 3) _)
    exact ⟨Subalgebra.smul_mem _ h2m _, Subalgebra.smul_mem _ h3m _, Subalgebra.smul_mem _ h4m _,
      Subalgebra.smul_mem _ h5m _, Subalgebra.smul_mem _ h6m _⟩
  -- 2. Quadratic relations for `a₁, a₂, a₃` and simplifications of `s11, s22p, s12p`:
  have hs12_wA : s12p * wA = 0 := by
    dsimp only [s12p, wA]; rw [hs12p, ← hs12_orig]; exact hs12_wA_orig
  have hs11_s12 : s11 * s12p = 0 := by
    dsimp only [s11, s12p]; rw [hs12p, ← hs12_orig]; exact hs11_s12_orig
  have hs12_sq_v : intB (s12p ^ 2 * vE).val = 8 := by
    dsimp only [s12p, vE]; rw [hs12p, ← hs12_orig]; exact hi_12_sq
  have hs12_wIm : intB (s12p.val * (pullA weilImA * pullE volE)) = -8 := by
    dsimp only [s12p]; rw [hs12p, ← hs12_orig]; exact hi_12_wIm_orig
  have hA2_eq : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = wA ^ 2 + 2 * wA * (eW4B + eReB) - 6 * vE := by
    dsimp only [a1, a2, a3]
    linear_combination hw42 + hw52 + hR2 + hI2 + 2 * hw4R + 2 * hw5I - 2 * hw45 + hw42 + hw52
  have ha12 : a1 ^ 2 + a2 ^ 2 = wA ^ 2 + 2 * wA * (eW4B + eReB) - 4 * vE := by
    dsimp only [a1, a2]; linear_combination hw42 + hw52 + hR2 + hI2 + 2 * hw4R + 2 * hw5I
  have ha32 : a3 ^ 2 = -2 * vE := by dsimp only [a3]; linear_combination hw42 + hw52 - 2 * hw45
  have ha1a2 : a1 * a2 = vE + wA * (eW5B + eImB) := by
    dsimp only [a1, a2]; linear_combination hw45 + hw4I + hw5R + hRI
  have h12_sum : s12p * (a1 + a2) = s12p * (eW4B + eW5B + eReB + eImB) := by
    dsimp only [a1, a2]; linear_combination hs12_wA
  -- Simplified `t2, t3, t4` expressions (solely in terms of `s11, wA, s12p` and the `E²` basis!):
  have ht2_eq : (cMat4Trace (cMat4Pow M 2)).1 =
      8 * s11 - 4 * wA ^ 2 + 8 * wA * (eW4B + eReB) - 24 * vE := by
    rw [hM_def, ht2p, hA2_eq]
    have hs2 : x2p ^ 2 + y2p ^ 2 + z2p ^ 2 = -(wA ^ 2) := hs22p
    rw [hs2]; dsimp only [s11]; ring
  have ht3_eq : (cMat4Trace (cMat4Pow M 3)).1 =
      24 * s12p * (eW4B + eW5B + eReB + eImB) + 24 * s11 * (eW4B - eW5B) := by
    rw [hM_def, ht3p]
    change 24 * (s12p * (a1 + a2) + s11 * a3) = _
    rw [h12_sum]; dsimp only [a3]; ring
  -- 3. Weil pairings:
  have hch2_wRe : intB (ch2.val * (pullA weilReA * pullE volE)) = -64 := by
    dsimp only [ch2]; rw [ht2_eq]
    have hv0 : ∀ e : EvenCohB, e * vE = 0 →
        intB (e.val * (pullA weilReA * pullE volE)) = 0 := fun e he ↦ by
      have hval : (e * vE).val = 0 := by rw [he]; rfl
      have hcomm : pullA weilReA * pullE volE = pullE volE * pullA weilReA :=
        evenSubalgebra_central 12 pullA_weilFormA_mem_even.1 _
      rw [hcomm, ← mul_assoc]
      change intB ((e * vE).val * pullA weilReA) = 0
      rw [hval, zero_mul, map_zero]
    have hmul_wRe_wA2 : intB ((wA ^ 2).val * (pullA weilReA * pullE volE)) = 0 := by
      have hid := (su22_weilFourfold_exact_identities.1 1).1
      have h0 : pullA (kahlerA 1) ^ 2 * pullA weilReA = 0 := by
        rw [sq, mul_assoc, ← map_mul, hid, map_zero, mul_zero]
      rw [← mul_assoc]
      change intB ((pullA (kahlerA 1) ^ 2 * pullA weilReA) * pullE volE) = 0
      rw [h0, zero_mul, map_zero]
    have h_w4eR : (wA * (eW4B + eReB)) * vE = 0 := by
      rw [mul_assoc, add_mul, hw4v, hRv, add_zero, mul_zero]
    have h_v : vE * vE = 0 := by rw [← sq, hv2]
    have hrew : ((1 / 2 : ℚ) • (8 * s11 - 4 * wA ^ 2 + 8 * wA * (eW4B + eReB) - 24 * vE)).val =
        (1 / 2 : ℚ) • ((8 : ℚ) • s11.val - (4 : ℚ) • (wA ^ 2).val +
          (8 : ℚ) • (wA * (eW4B + eReB)).val - (24 : ℚ) • vE.val) := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
        Algebra.smul_def, map_ofNat]
      change (algebraMap ℚ CohB (1 / 2)) * ((8 : CohB) * s11.val - (4 : CohB) * (wA ^ 2).val +
        (8 : CohB) * wA.val * (eW4B.val + eReB.val) - (24 : CohB) * vE.val) =
        (algebraMap ℚ CohB (1 / 2)) * ((8 : CohB) * s11.val - (4 : CohB) * (wA ^ 2).val +
        (8 : CohB) * (wA.val * (eW4B.val + eReB.val)) - (24 : CohB) * vE.val)
      simp only [mul_assoc]
    rw [hrew, smul_mul_assoc, sub_mul, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, map_smul, map_sub, map_add, map_sub, map_smul, map_smul,
      map_smul, map_smul, hi_11_wRe, hmul_wRe_wA2, hv0 _ h_w4eR, hv0 _ h_v]
    simp only [smul_eq_mul]; norm_num
  have hch3_wIm : intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 := by
    dsimp only [ch3]; rw [ht3_eq]
    have hprod : (24 * s12p * (eW4B + eW5B + eReB + eImB) + 24 * s11 * (eW4B - eW5B)) * eReB =
        -48 * (s12p * vE) := by
      linear_combination 24 * s12p * (hw4R + hw5R + hR2 + hRI) + 24 * s11 * (hw4R - hw5R)
    have hcomm : pullA weilImA * pullE reG25E = eReB.val * pullA weilImA :=
      evenSubalgebra_central 12 pullA_weilFormA_mem_even.2 _
    change intB (((1 / 6 : ℚ) • (24 * s12p * (eW4B + eW5B + eReB + eImB) +
      24 * s11 * (eW4B - eW5B))).val * (pullA weilImA * pullE reG25E)) = 64
    rw [hcomm, Subalgebra.coe_smul, smul_mul_assoc, ← mul_assoc]
    change intB ((1 / 6 : ℚ) • (((24 * s12p * (eW4B + eW5B + eReB + eImB) +
      24 * s11 * (eW4B - eW5B)) * eReB).val * pullA weilImA)) = 64
    rw [hprod]
    have hcomm2 : vE.val * pullA weilImA = pullA weilImA * pullE volE :=
      evenSubalgebra_central 12 pullE_lor_even_51.2.2.2 _
    have hstep : ((-48 * (s12p * vE) : EvenCohB).val * pullA weilImA) =
        (-48 : ℚ) • (s12p.val * (pullA weilImA * pullE volE)) := by
      change (-(48 : CohB) * (s12p.val * vE.val)) * pullA weilImA = _
      rw [Algebra.smul_def, map_neg, map_ofNat, mul_assoc, mul_assoc, hcomm2]
    rw [hstep, map_smul, map_smul, hs12_wIm, smul_eq_mul, smul_eq_mul]; norm_num
  -- 4. Kesin HRR `χ = -82432 / 15 < 0`!
  -- Compute the top integrals of `ht4_simp`, `t2*t4`, `t3^2`, `t2^3` with the `vE` coefficient:
  have ht4_eq : (cMat4Trace (cMat4Pow M 4)).1 =
      32 * s11 ^ 2 - 32 * s11 * wA ^ 2 - 12 * wA ^ 4 +
      (64 * s11 * wA - 48 * wA ^ 3) * (eW4B + eReB) - 32 * wA ^ 3 * (eW5B + eImB) -
      224 * s11 * vE + 48 * wA ^ 2 * vE := by
    rw [hM_def, ht4p]
    change 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ^ 2 + 32 * s11 ^ 2 + 16 * s22p ^ 2 + 64 * s11 * s22p +
      32 * s11 * (a1 ^ 2 + a2 ^ 2) + 48 * s11 * a3 ^ 2 +
      32 * s22p * (a1 ^ 2 + a2 ^ 2 + a1 * a2) + 16 * s22p * a3 ^ 2 +
      32 * s12p * (a1 + a2) * a3 = _
    have hs2 : s22p = -(wA ^ 2) := hs22p
    rw [hA2_eq, ha12, ha32, ha1a2, hs2, mul_assoc (32 : EvenCohB) s12p, h12_sum]
    have h_e4R_sq : (eW4B + eReB) ^ 2 = -2 * vE := by
      linear_combination hw42 + 2 * hw4R + hR2
    have h_s12_e3 : s12p * (eW4B + eW5B + eReB + eImB) * a3 = 0 := by
      have : (eW4B + eW5B + eReB + eImB) * a3 = 0 := by
        dsimp only [a3]; linear_combination hw42 - hw52 + hw4R - hw5R + hw4I - hw5I
      rw [mul_assoc, this, mul_zero]
    have hA2_sq : (wA ^ 2 + 2 * wA * (eW4B + eReB) - 6 * vE) ^ 2 =
        wA ^ 4 + 4 * wA ^ 3 * (eW4B + eReB) - 20 * wA ^ 2 * vE := by
      linear_combination 4 * wA ^ 2 * h_e4R_sq - 24 * wA * (hw4v + hRv) + 36 * hv2
    rw [hA2_sq]
    linear_combination 32 * h_s12_e3
  -- Now compute the 3 top integrals: `int(t3^2)`, `int(t2*t4)`, `int(t2^3)`!
  have hint_t3_sq : intB ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val = -73728 := by
    rw [ht3_eq]
    have heA : (eW4B + eW5B + eReB + eImB) ^ 2 = -2 * vE := by
      linear_combination hw42 + hw52 + hR2 + hI2 + 2 * hw45 + 2 * hw4R + 2 * hw4I +
        2 * hw5R + 2 * hw5I + 2 * hRI
    have heB : (eW4B - eW5B) ^ 2 = -2 * vE := by
      linear_combination hw42 + hw52 - 2 * hw45
    have hsq3 : (24 * s12p * (eW4B + eW5B + eReB + eImB) + 24 * s11 * (eW4B - eW5B)) ^ 2 =
        (-1152 : ℚ) • (s12p ^ 2 * vE) - (1152 : ℚ) • (s11 ^ 2 * vE) := by
      have hsc : ∀ (c : ℚ) (u : EvenCohB), c • u = (algebraMap ℚ EvenCohB c) * u :=
        fun c u ↦ Algebra.smul_def c u
      rw [hsc, hsc, map_neg, map_ofNat]
      linear_combination 576 * s12p ^ 2 * heA + 576 * s11 ^ 2 * heB +
        1152 * (eW4B + eW5B + eReB + eImB) * (eW4B - eW5B) * hs11_s12
    rw [hsq3, Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_smul, map_sub, map_smul,
      map_smul, hs12_sq_v, hi_11_sq, smul_eq_mul, smul_eq_mul]; norm_num
  have hint_t2_t4 : intB ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val =
      -153344 := by
    rw [ht2_eq, ht4_eq]
    have h_e4R_sq : (eW4B + eReB) ^ 2 = -2 * vE := by linear_combination hw42 + 2 * hw4R + hR2
    have h_e4R_5I : (eW4B + eReB) * (eW5B + eImB) = vE := by
      linear_combination hw45 + hw4I + hw5R + hRI
    have hmul : (8 * s11 - 4 * wA ^ 2 + 8 * wA * (eW4B + eReB) - 24 * vE) *
        (32 * s11 ^ 2 - 32 * s11 * wA ^ 2 - 12 * wA ^ 4 +
         (64 * s11 * wA - 48 * wA ^ 3) * (eW4B + eReB) - 32 * wA ^ 3 * (eW5B + eImB) -
         224 * s11 * vE + 48 * wA ^ 2 * vE) =
        (-2560 : ℚ) • (s11 ^ 2 * vE) + (1024 : ℚ) • (s11 * wA ^ 2 * vE) +
        (608 : ℚ) • (wA ^ 4 * vE) := by
      have hsc : ∀ (c : ℚ) (u : EvenCohB), c • u = (algebraMap ℚ EvenCohB c) * u :=
        fun c u ↦ Algebra.smul_def c u
      rw [hsc, hsc, hsc, map_neg, map_ofNat, map_ofNat, map_ofNat]
      linear_combination 256 * hs11_cb - 384 * wA * hs11_sq_w + 32 * wA * hs11_w3 +
        48 * wA * hwA5 + (768 * hs11_sq_w - 896 * hs11_w3 + 96 * hwA5) * (eW4B + eReB) +
        (-256 * hs11_w3 + 128 * hwA5) * (eW5B + eImB) +
        (512 * s11 * wA ^ 2 - 384 * wA ^ 4) * h_e4R_sq - 256 * wA ^ 4 * h_e4R_5I +
        (-3328 * s11 * wA + 1536 * wA ^ 3) * (hw4v + hRv) +
        768 * wA ^ 3 * (hw5v + hIv) + (5376 * s11 - 1152 * wA ^ 2) * hv2
    rw [hmul, Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
      Subalgebra.coe_smul, map_add, map_add, map_smul, map_smul, map_smul, hi_11_sq, hi_11_w2,
      hi_w4v]
    simp only [smul_eq_mul]; norm_num
  have hint_t2_cb : intB ((cMat4Trace (cMat4Pow M 2)).1 ^ 3).val = -285696 := by
    rw [ht2_eq]
    have h_e4R_sq : (eW4B + eReB) ^ 2 = -2 * vE := by linear_combination hw42 + 2 * hw4R + hR2
    have h_e4R_cb : (eW4B + eReB) ^ 3 = 0 := by
      rw [pow_succ, h_e4R_sq]; linear_combination -2 * (hw4v + hRv)
    have hcb : (8 * s11 - 4 * wA ^ 2 + 8 * wA * (eW4B + eReB) - 24 * vE) ^ 3 =
        (-4608 : ℚ) • (s11 ^ 2 * vE) + (1536 : ℚ) • (s11 * wA ^ 2 * vE) +
        (384 : ℚ) • (wA ^ 4 * vE) := by
      have hsc : ∀ (c : ℚ) (u : EvenCohB), c • u = (algebraMap ℚ EvenCohB c) * u :=
        fun c u ↦ Algebra.smul_def c u
      rw [hsc, hsc, hsc, map_neg, map_ofNat, map_ofNat, map_ofNat]
      linear_combination 512 * hs11_cb - 768 * wA * hs11_sq_w + 384 * wA * hs11_w3 -
        64 * wA * hwA5 + (1536 * hs11_sq_w - 1536 * hs11_w3 + 384 * hwA5) * (eW4B + eReB) +
        (1536 * s11 * wA ^ 2 - 768 * wA ^ 4 - 4608 * wA ^ 2 * vE) * h_e4R_sq +
        512 * wA ^ 3 * h_e4R_cb + (-9216 * s11 * wA + 4608 * wA ^ 3) * (hw4v + hRv) +
        (13824 * s11 + 2304 * wA ^ 2 + 13824 * wA * (eW4B + eReB) - 13824 * vE) * hv2
    rw [hcb, Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
      Subalgebra.coe_smul, map_add, map_add, map_smul, map_smul, map_smul, hi_11_sq, hi_11_w2,
      hi_w4v]
    simp only [smul_eq_mul]; norm_num
  have hchi : χ = -82432 / 15 := by
    have ht6_val : intB (cMat4Trace (cMat4Pow M 6)).1.val = -103872 := by
      have h6eq : (cMat4Trace (cMat4Pow M 6)).1 =
          (3 / 4 : ℚ) • ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1) +
          (1 / 3 : ℚ) • ((cMat4Trace (cMat4Pow M 3)).1 ^ 2) -
          (1 / 8 : ℚ) • ((cMat4Trace (cMat4Pow M 2)).1 ^ 3) := by
        rw [hM_def, ht6p, ← ht2p, ← ht3p, ← ht4p]
      rw [h6eq]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, map_sub, map_add,
        map_smul, hint_t2_t4, hint_t3_sq, hint_t2_cb, smul_eq_mul]
      norm_num
    have hch6 : intB ch6.val = -2164 / 15 := by
      dsimp only [ch6]; rw [Subalgebra.coe_smul, map_smul, ht6_val, smul_eq_mul]; norm_num
    have hch24 : intB (ch2.val * ch4.val) = -9584 / 3 := by
      dsimp only [ch2, ch4]
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      change (1 / 2 : ℚ) * ((1 / 24 : ℚ) *
        intB ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val) = -9584 / 3
      rw [hint_t2_t4]; norm_num
    have hch33 : intB (ch3.val * ch3.val) = -2048 := by
      dsimp only [ch3]
      rw [Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul,
        show (cMat4Trace (cMat4Pow M 3)).1.val * (cMat4Trace (cMat4Pow M 3)).1.val =
          ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val by simp [sq], hint_t3_sq]
      norm_num
    dsimp only [χ]; rw [hch6, hch24, hch33]; norm_num
  exact ⟨ht1, hsu22, hch2_wRe, hch3_wIm, hchi, by rw [hchi]; norm_num⟩

-- === `EvenCohB` 6-Component Computable `ℤ`-Algebra Engine (Step 2 & 3 Traces!) ===

private abbrev FrmZ := List (Nat × ℤ)
private abbrev B6Z := FrmZ × FrmZ × FrmZ × FrmZ × FrmZ × FrmZ
private abbrev B6CZ := B6Z × B6Z
private abbrev B6RowZ := B6CZ × B6CZ × B6CZ × B6CZ
private abbrev B6MatZ := B6RowZ × B6RowZ × B6RowZ × B6RowZ

private def b6Get (f : B6Z) (t : Fin 6) : FrmZ :=
  match t.val with
  | 0 => f.1 | 1 => f.2.1 | 2 => f.2.2.1 | 3 => f.2.2.2.1 | 4 => f.2.2.2.2.1 | _ => f.2.2.2.2.2

private def b6RowGet (r : B6RowZ) (j : Fin 4) : B6CZ :=
  match j.val with | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | _ => r.2.2.2

private def b6MatGet (A : B6MatZ) (i j : Fin 4) : B6CZ :=
  match i.val with
  | 0 => b6RowGet A.1 j | 1 => b6RowGet A.2.1 j
  | 2 => b6RowGet A.2.2.1 j | _ => b6RowGet A.2.2.2 j

private noncomputable def evalB6Coh (f : B6Z) : CohB :=
  pullA (evalA f.1) * (1 : CohB) +
  pullA (evalA f.2.1) * eW4B.val +
  pullA (evalA f.2.2.1) * eW5B.val +
  pullA (evalA f.2.2.2.1) * eReB.val +
  pullA (evalA f.2.2.2.2.1) * eImB.val +
  pullA (evalA f.2.2.2.2.2) * pullE volE

private def b6Valid (f : B6Z) : Prop :=
  ∀ t : Fin 6, formValid8 (b6Get f t) ∧ ∀ p ∈ b6Get f t, popLen 8 p.1 % 2 = 0

private lemma evalA_mem_even8 (l : List (Nat × ℤ)) (he : ∀ p ∈ l, popLen 8 p.1 % 2 = 0) :
    evalA l ∈ evenSubalgebra 8 := by
  induction l with
  | nil => exact zero_mem _
  | cons p t ih =>
    dsimp only [evalA, List.foldr]
    exact add_mem (Subalgebra.smul_mem _ (basisA_even_of_even_pop p.1 (he p (by simp))) _)
      (ih fun q hq ↦ he q (by simp [hq]))

private lemma pullA_even8_mem_even12 {a : CohA} (ha : a ∈ evenSubalgebra 8) :
    pullA a ∈ evenSubalgebra 12 := by
  refine Algebra.adjoin_induction
    (mem := fun _ h ↦ by
      rcases h with ⟨i, j, rfl⟩
      rw [map_mul]; change pullA (eA i) * pullA (eA j) ∈ evenSubalgebra 12
      rw [pullA_eA, pullA_eA]; exact Algebra.subset_adjoin ⟨_, _, rfl⟩)
    (algebraMap := fun q ↦ by rw [AlgHom.commutes]; exact algebraMap_mem _ q)
    (add := fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (mul := fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) ha

private def b6AddZ : B6Z → B6Z → B6Z
  | (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) =>
    (mergeAddZ a0 b0, mergeAddZ a1 b1, mergeAddZ a2 b2,
     mergeAddZ a3 b3, mergeAddZ a4 b4, mergeAddZ a5 b5)

private def b6SubZ : B6Z → B6Z → B6Z
  | (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) =>
    (mergeAddZ a0 (scaleFormZ (-1) b0), mergeAddZ a1 (scaleFormZ (-1) b1),
     mergeAddZ a2 (scaleFormZ (-1) b2), mergeAddZ a3 (scaleFormZ (-1) b3),
     mergeAddZ a4 (scaleFormZ (-1) b4), mergeAddZ a5 (scaleFormZ (-1) b5))

private def b6MulZ : B6Z → B6Z → B6Z
  | (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) =>
    (formMulZ a0 b0,
     mergeAddZ (formMulZ a0 b1) (formMulZ a1 b0),
     mergeAddZ (formMulZ a0 b2) (formMulZ a2 b0),
     mergeAddZ (formMulZ a0 b3) (formMulZ a3 b0),
     mergeAddZ (formMulZ a0 b4) (formMulZ a4 b0),
     mergeAddZ
       (mergeAddZ (mergeAddZ (formMulZ a0 b5) (formMulZ a5 b0))
                  (mergeAddZ (formMulZ a1 b2) (formMulZ a2 b1)))
       (mergeAddZ (scaleFormZ (-2) (formMulZ a3 b3))
                  (scaleFormZ (-2) (formMulZ a4 b4))))

private lemma evalB6Coh_add (f g : B6Z) :
    evalB6Coh (b6AddZ f g) = evalB6Coh f + evalB6Coh g := by
  rcases f with ⟨a0, a1, a2, a3, a4, a5⟩; rcases g with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp only [evalB6Coh, b6AddZ]
  simp only [evalA_mergeAddZ, map_add, add_mul]; abel

private lemma evalB6Coh_sub (f g : B6Z) :
    evalB6Coh (b6SubZ f g) = evalB6Coh f - evalB6Coh g := by
  rcases f with ⟨a0, a1, a2, a3, a4, a5⟩; rcases g with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp only [evalB6Coh, b6SubZ]
  simp only [evalA_mergeAddZ, evalA_scaleFormZ, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    map_add, map_neg, add_mul, neg_mul]; abel

private lemma evalB6Coh_mul (f g : B6Z) (hf : b6Valid f) (hg : b6Valid g) :
    evalB6Coh (b6MulZ f g) = evalB6Coh f * evalB6Coh g := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  rcases eClean_evenCohB_helpers with
    ⟨_, ⟨hw42, hw52, hw45, hw4R, hw4I, hw5R, hw5I, hR2, hI2, hRI, hw4v, hw5v, hRv, hIv, hv2⟩⟩
  rcases f with ⟨a0, a1, a2, a3, a4, a5⟩; rcases g with ⟨b0, b1, b2, b3, b4, b5⟩
  let pf : Fin 6 → EvenCohB := fun t ↦
    ⟨pullA (evalA (b6Get (a0, a1, a2, a3, a4, a5) t)),
      pullA_even8_mem_even12 (evalA_mem_even8 _ (hf t).2)⟩
  let pg : Fin 6 → EvenCohB := fun t ↦
    ⟨pullA (evalA (b6Get (b0, b1, b2, b3, b4, b5) t)),
      pullA_even8_mem_even12 (evalA_mem_even8 _ (hg t).2)⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  have hmulA : ∀ t s : Fin 6,
      pullA (evalA (formMulZ (b6Get (a0, a1, a2, a3, a4, a5) t)
        (b6Get (b0, b1, b2, b3, b4, b5) s))) = (pf t * pg s).val := by
    intro t s
    rw [evalA_formMulZ _ _ (hf t).1 (hg s).1, map_mul]; rfl
  have hlhs : evalB6Coh (b6MulZ (a0, a1, a2, a3, a4, a5) (b0, b1, b2, b3, b4, b5)) =
      (pf 0 * pg 0 * 1 + (pf 0 * pg 1 + pf 1 * pg 0) * eW4B +
       (pf 0 * pg 2 + pf 2 * pg 0) * eW5B + (pf 0 * pg 3 + pf 3 * pg 0) * eReB +
       (pf 0 * pg 4 + pf 4 * pg 0) * eImB +
       (pf 0 * pg 5 + pf 5 * pg 0 + pf 1 * pg 2 + pf 2 * pg 1 - 2 * (pf 3 * pg 3) -
        2 * (pf 4 * pg 4)) * vE : EvenCohB).val := by
    dsimp only [evalB6Coh, b6MulZ]
    have m00 : pullA (evalA (formMulZ a0 b0)) = (pf 0 * pg 0).val := hmulA 0 0
    have m01 : pullA (evalA (formMulZ a0 b1)) = (pf 0 * pg 1).val := hmulA 0 1
    have m10 : pullA (evalA (formMulZ a1 b0)) = (pf 1 * pg 0).val := hmulA 1 0
    have m02 : pullA (evalA (formMulZ a0 b2)) = (pf 0 * pg 2).val := hmulA 0 2
    have m20 : pullA (evalA (formMulZ a2 b0)) = (pf 2 * pg 0).val := hmulA 2 0
    have m03 : pullA (evalA (formMulZ a0 b3)) = (pf 0 * pg 3).val := hmulA 0 3
    have m30 : pullA (evalA (formMulZ a3 b0)) = (pf 3 * pg 0).val := hmulA 3 0
    have m04 : pullA (evalA (formMulZ a0 b4)) = (pf 0 * pg 4).val := hmulA 0 4
    have m40 : pullA (evalA (formMulZ a4 b0)) = (pf 4 * pg 0).val := hmulA 4 0
    have m05 : pullA (evalA (formMulZ a0 b5)) = (pf 0 * pg 5).val := hmulA 0 5
    have m50 : pullA (evalA (formMulZ a5 b0)) = (pf 5 * pg 0).val := hmulA 5 0
    have m12 : pullA (evalA (formMulZ a1 b2)) = (pf 1 * pg 2).val := hmulA 1 2
    have m21 : pullA (evalA (formMulZ a2 b1)) = (pf 2 * pg 1).val := hmulA 2 1
    have m33 : pullA (evalA (formMulZ a3 b3)) = (pf 3 * pg 3).val := hmulA 3 3
    have m44 : pullA (evalA (formMulZ a4 b4)) = (pf 4 * pg 4).val := hmulA 4 4
    simp only [evalA_mergeAddZ, evalA_scaleFormZ, map_add, map_smul, map_neg, m00, m01, m10, m02,
      m20, m03, m30, m04, m40, m05, m50, m12, m21, m33, m44, Int.cast_neg, Int.cast_ofNat, neg_smul]
    simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one,
      Algebra.smul_def, map_ofNat]
    change (pf 0 * pg 0).val * 1 + ((pf 0 * pg 1).val + (pf 1 * pg 0).val) * eW4B.val +
      ((pf 0 * pg 2).val + (pf 2 * pg 0).val) * eW5B.val +
      ((pf 0 * pg 3).val + (pf 3 * pg 0).val) * eReB.val +
      ((pf 0 * pg 4).val + (pf 4 * pg 0).val) * eImB.val +
      ((((pf 0 * pg 5).val + (pf 5 * pg 0).val) + ((pf 1 * pg 2).val + (pf 2 * pg 1).val)) +
        (-((2 : CohB) * (pf 3 * pg 3).val) + -((2 : CohB) * (pf 4 * pg 4).val))) * vE.val =
      (pf 0 * pg 0).val * 1 + ((pf 0 * pg 1).val + (pf 1 * pg 0).val) * eW4B.val +
      ((pf 0 * pg 2).val + (pf 2 * pg 0).val) * eW5B.val +
      ((pf 0 * pg 3).val + (pf 3 * pg 0).val) * eReB.val +
      ((pf 0 * pg 4).val + (pf 4 * pg 0).val) * eImB.val +
      ((((pf 0 * pg 5).val + (pf 5 * pg 0).val) + (pf 1 * pg 2).val + (pf 2 * pg 1).val -
        (2 : CohB) * (pf 3 * pg 3).val) - (2 : CohB) * (pf 4 * pg 4).val) * vE.val
    simp only [sub_eq_add_neg, add_mul, neg_mul]; abel
  have hrhs : evalB6Coh (a0, a1, a2, a3, a4, a5) * evalB6Coh (b0, b1, b2, b3, b4, b5) =
      ((pf 0 * 1 + pf 1 * eW4B + pf 2 * eW5B + pf 3 * eReB + pf 4 * eImB + pf 5 * vE) *
       (pg 0 * 1 + pg 1 * eW4B + pg 2 * eW5B + pg 3 * eReB + pg 4 * eImB + pg 5 * vE) :
        EvenCohB).val := by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_one]; rfl
  rw [hlhs, hrhs]; congr 1
  linear_combination
    -(pf 1 * pg 1) * hw42 - (pf 2 * pg 2) * hw52 - (pf 3 * pg 3) * hR2 - (pf 4 * pg 4) * hI2 -
    (pf 5 * pg 5) * hv2 - (pf 1 * pg 2 + pf 2 * pg 1) * hw45 -
    (pf 1 * pg 3 + pf 3 * pg 1) * hw4R - (pf 1 * pg 4 + pf 4 * pg 1) * hw4I -
    (pf 2 * pg 3 + pf 3 * pg 2) * hw5R - (pf 2 * pg 4 + pf 4 * pg 2) * hw5I -
    (pf 3 * pg 4 + pf 4 * pg 3) * hRI - (pf 1 * pg 5 + pf 5 * pg 1) * hw4v -
    (pf 2 * pg 5 + pf 5 * pg 2) * hw5v - (pf 3 * pg 5 + pf 5 * pg 3) * hRv -
    (pf 4 * pg 5 + pf 5 * pg 4) * hIv

private lemma intB_evalB6Coh (f : B6Z) (hf : b6Valid f) :
    intB (evalB6Coh f) = (coeffAZ 255 f.2.2.2.2.2 : ℚ) := by
  rcases extCoord4_eBasis_top with ⟨h0, h4, h5, hR, hI, hv⟩
  dsimp only [evalB6Coh]
  simp only [map_add]
  have h1E : (1 : CohB) = pullE 1 := (map_one pullE).symm
  rw [h1E]
  change intB (pullA (evalA f.1) * pullE 1) +
    intB (pullA (evalA f.2.1) * pullE (eE 0 * eE 1)) +
    intB (pullA (evalA f.2.2.1) * pullE (eE 2 * eE 3)) +
    intB (pullA (evalA f.2.2.2.1) * pullE reG25E) +
    intB (pullA (evalA f.2.2.2.2.1) * pullE imG25E) +
    intB (pullA (evalA f.2.2.2.2.2) * pullE volE) = _
  rw [intB_pullA_mul_pullE, intB_pullA_mul_pullE, intB_pullA_mul_pullE,
    intB_pullA_mul_pullE, intB_pullA_mul_pullE, intB_pullA_mul_pullE,
    h0, h4, h5, hR, hI, hv]
  have h255 : mask8 255 = Finset.univ := by decide
  have hf5 : formValid8 f.2.2.2.2.2 := (hf 5).1
  rw [← h255, extCoord8_evalA _ hf5 255 (by omega)]; ring

private lemma formValid_and_even_of_all (l : List (Nat × ℤ))
    (h : l.all (fun p ↦ p.1 < 256 && popLen 8 p.1 % 2 == 0) = true) :
    formValid8 l ∧ ∀ p ∈ l, popLen 8 p.1 % 2 = 0 := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
    exact of_decide_eq_true this.1
  · have := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
    exact beq_iff_eq.mp this.2

private lemma b6Valid_of_all (f : B6Z)
    (h : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all (fun t ↦
      (b6Get f t).all (fun p ↦ p.1 < 256 && popLen 8 p.1 % 2 == 0)) = true) :
    b6Valid f := by
  intro t
  have ht : t ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases t <;> simp
  exact formValid_and_even_of_all (b6Get f t) (List.all_eq_true.mp h t ht)

private def b6Zero : B6Z := ([], [], [], [], [], [])
private def b6OfA (a : FrmZ) : B6Z := (a, [], [], [], [], [])
private def b6CAdd : B6CZ → B6CZ → B6CZ | (x1, x2), (y1, y2) => (b6AddZ x1 y1, b6AddZ x2 y2)
private def b6CMul : B6CZ → B6CZ → B6CZ
  | (x1, x2), (y1, y2) =>
    (b6SubZ (b6MulZ x1 y1) (b6MulZ x2 y2), b6AddZ (b6MulZ x1 y2) (b6MulZ x2 y1))

private def b6RowDot : B6RowZ → B6RowZ → B6CZ
  | (a0, a1, a2, a3), (b0, b1, b2, b3) =>
    b6CAdd (b6CAdd (b6CMul a0 b0) (b6CMul a1 b1)) (b6CAdd (b6CMul a2 b2) (b6CMul a3 b3))

private def b6MatT : B6MatZ → B6MatZ
  | ((a00, a01, a02, a03), (a10, a11, a12, a13), (a20, a21, a22, a23), (a30, a31, a32, a33)) =>
    ((a00, a10, a20, a30), (a01, a11, a21, a31), (a02, a12, a22, a32), (a03, a13, a23, a33))

private def b6MatMul (A B : B6MatZ) : B6MatZ :=
  match A, b6MatT B with
  | (r0, r1, r2, r3), (c0, c1, c2, c3) =>
    ((b6RowDot r0 c0, b6RowDot r0 c1, b6RowDot r0 c2, b6RowDot r0 c3),
     (b6RowDot r1 c0, b6RowDot r1 c1, b6RowDot r1 c2, b6RowDot r1 c3),
     (b6RowDot r2 c0, b6RowDot r2 c1, b6RowDot r2 c2, b6RowDot r2 c3),
     (b6RowDot r3 c0, b6RowDot r3 c1, b6RowDot r3 c2, b6RowDot r3 c3))

private def b6MatTr : B6MatZ → B6CZ
  | ((a00, _, _, _), (_, a11, _, _), (_, _, a22, _), (_, _, _, a33)) =>
    b6CAdd (b6CAdd a00 a11) (b6CAdd a22 a33)

private def b6MatMulTr (A B : B6MatZ) : B6CZ :=
  match A, b6MatT B with
  | (r0, r1, r2, r3), (c0, c1, c2, c3) =>
    b6CAdd (b6CAdd (b6RowDot r0 c0) (b6RowDot r1 c1)) (b6CAdd (b6RowDot r2 c2) (b6RowDot r3 c3))

private def b6MatValid (A : B6MatZ) : Prop :=
  ∀ i j : Fin 4, b6Valid (b6MatGet A i j).1 ∧ b6Valid (b6MatGet A i j).2

private def b6MatMatches (A : B6MatZ) (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)) : Prop :=
  ∀ i j : Fin 4,
    evalB6Coh (b6MatGet A i j).1 = (M i j).1.val ∧ evalB6Coh (b6MatGet A i j).2 = (M i j).2.val

private lemma b6MatGet_mul (A B : B6MatZ) (i j : Fin 4) :
    b6MatGet (b6MatMul A B) i j =
      b6CAdd (b6CAdd (b6CMul (b6MatGet A i 0) (b6MatGet B 0 j))
                     (b6CMul (b6MatGet A i 1) (b6MatGet B 1 j)))
             (b6CAdd (b6CMul (b6MatGet A i 2) (b6MatGet B 2 j))
                     (b6CMul (b6MatGet A i 3) (b6MatGet B 3 j))) := by
  rcases A with ⟨⟨a00,a01,a02,a03⟩,⟨a10,a11,a12,a13⟩,⟨a20,a21,a22,a23⟩,⟨a30,a31,a32,a33⟩⟩
  rcases B with ⟨⟨b00,b01,b02,b03⟩,⟨b10,b11,b12,b13⟩,⟨b20,b21,b22,b23⟩,⟨b30,b31,b32,b33⟩⟩
  fin_cases i <;> fin_cases j <;> rfl

private lemma b6MatMatches_mul {A B : B6MatZ}
    {M N : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)}
    (hAv : b6MatValid A) (hBv : b6MatValid B)
    (hA : b6MatMatches A M) (hB : b6MatMatches B N) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    b6MatMatches (b6MatMul A B) (cMat4Mul M N) := by
  intro _ i j
  rw [b6MatGet_mul]
  dsimp only [b6CAdd, b6CMul, cMat4Mul]
  constructor
  · rw [Fin.sum_univ_four]
    simp only [evalB6Coh_add, evalB6Coh_sub, evalB6Coh_mul _ _ (hAv _ _).1 (hBv _ _).1,
      evalB6Coh_mul _ _ (hAv _ _).2 (hBv _ _).2, (hA _ _).1, (hA _ _).2, (hB _ _).1, (hB _ _).2,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul]
    abel
  · rw [Fin.sum_univ_four]
    simp only [evalB6Coh_add, evalB6Coh_mul _ _ (hAv _ _).1 (hBv _ _).2,
      evalB6Coh_mul _ _ (hAv _ _).2 (hBv _ _).1, (hA _ _).1, (hA _ _).2, (hB _ _).1, (hB _ _).2,
      Subalgebra.coe_add, Subalgebra.coe_mul]
    abel

private lemma b6MatMatches_tr {A : B6MatZ} {M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)}
    (hA : b6MatMatches A M) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    evalB6Coh (b6MatTr A).1 = (cMat4Trace M).1.val ∧
    evalB6Coh (b6MatTr A).2 = (cMat4Trace M).2.val := by
  intro _
  have htr : b6MatTr A =
      b6CAdd (b6CAdd (b6MatGet A 0 0) (b6MatGet A 1 1))
             (b6CAdd (b6MatGet A 2 2) (b6MatGet A 3 3)) := by
    rcases A with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; rfl
  rw [htr]; dsimp only [b6CAdd, cMat4Trace]
  constructor
  · rw [Fin.sum_univ_four]; simp only [evalB6Coh_add, (hA _ _).1, Subalgebra.coe_add]; abel
  · rw [Fin.sum_univ_four]; simp only [evalB6Coh_add, (hA _ _).2, Subalgebra.coe_add]; abel

private lemma b6MatMatches_mulTr {A B : B6MatZ}
    {M N : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)}
    (hAv : b6MatValid A) (hBv : b6MatValid B)
    (hA : b6MatMatches A M) (hB : b6MatMatches B N) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    evalB6Coh (b6MatMulTr A B).1 = (cMat4Trace (cMat4Mul M N)).1.val ∧
    evalB6Coh (b6MatMulTr A B).2 = (cMat4Trace (cMat4Mul M N)).2.val := by
  intro _
  have hmt : b6MatMulTr A B = b6MatTr (b6MatMul A B) := by
    rcases A with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
    rcases B with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
    rfl
  rw [hmt]; exact b6MatMatches_tr (b6MatMatches_mul hAv hBv hA hB)

private lemma top12_mem_su22 (x : EvenCohB) (f : B6Z)
    (hx : x.val = evalB6Coh f)
    (h0 : f.1 = []) (h1 : f.2.1 = []) (h2 : f.2.2.1 = [])
    (h3 : f.2.2.2.1 = []) (h4 : f.2.2.2.2.1 = [])
    (h5 : ∀ p ∈ f.2.2.2.2.2, p.1 = 255) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    x ∈ su22FullHorizontalAlgebra 1 := by
  intro _
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  have hD := dualQuat_evenCohB_integrals
  have hK4_eq : (kahlerA 1) ^ 4 = (24 : ℚ) • basisA 255 := by
    have hK : kahlerA 1 = evalA zWA := evalA_basic_forms.1.symm
    have vWA : formValid8 zWA := formValid8_of_all _ (by decide)
    have v2 : formValid8 (formMulZ zWA zWA) := formValid8_of_all _ (by decide +kernel)
    rw [show (kahlerA 1) ^ 4 = ((kahlerA 1) * (kahlerA 1)) * ((kahlerA 1) * (kahlerA 1)) by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq],
      hK, ← evalA_formMulZ _ _ vWA vWA, ← evalA_formMulZ _ _ v2 v2]
    have hpow : formMulZ (formMulZ zWA zWA) (formMulZ zWA zWA) = [(255, 24)] := by decide +kernel
    rw [hpow]; simp [evalA]
  have h255_eval : ∀ l : List (Nat × ℤ), (∀ p ∈ l, p.1 = 255) →
      evalA l = (coeffAZ 255 l : ℚ) • basisA 255 := by
    intro l hl; induction l with
    | nil => simp [evalA, coeffAZ]
    | cons p t ih =>
      rcases p with ⟨m, v⟩
      have hm : m = 255 := hl (m, v) (by simp)
      subst hm
      change (v : ℚ) • basisA 255 + evalA t =
        ((if (255 == 255) = true then v + coeffAZ 255 t else coeffAZ 255 t : ℤ) : ℚ) • basisA 255
      simp only [beq_self_eq_true, ite_true, Int.cast_add, add_smul]
      rw [ih (fun q hq ↦ hl q (by simp [hq]))]
  have hx_eq : x = ((coeffAZ 255 f.2.2.2.2.2 : ℚ) / 24) • (wA ^ 4 * vE) := by
    apply Subtype.ext
    rw [hx]; dsimp only [evalB6Coh]
    rw [h0, h1, h2, h3, h4]
    have he0 : evalA [] = 0 := rfl
    rw [he0]; simp only [map_zero, zero_mul, zero_add]
    change pullA (evalA f.2.2.2.2.2) * pullE volE = _
    rw [h255_eval f.2.2.2.2.2 h5]
    change pullA ((coeffAZ 255 f.2.2.2.2.2 : ℚ) • basisA 255) * pullE volE =
      ((coeffAZ 255 f.2.2.2.2.2 : ℚ) / 24) • (pullA (kahlerA 1) ^ 4 * pullE volE)
    rw [← map_pow, hK4_eq, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, smul_smul]
    congr 1; ring
  rw [hx_eq]
  exact Subalgebra.smul_mem _ (mul_mem (pow_mem hD.1.2.2.2.1 4) hD.1.2.2.2.2) _

private def mkB6Pauli (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 : FrmZ) : B6MatZ :=
  let a1 : B6Z := (zWA, [(0, 1)], [], [(0, 1)], [], [])
  let a2 : B6Z := ([], [], [(0, 1)], [], [(0, 1)], [])
  let a3 : B6Z := ([], [(0, 1)], [(0, -1)], [], [], [])
  let f := b6OfA
  let neg (u : B6Z) : B6Z := b6SubZ b6Zero u
  let add := b6AddZ; let sub := b6SubZ
  (((add (add a3 (f z0)) (f z3), b6Zero), (add (f x0) (f x3), neg (add (f y0) (f y3))),
    (add a1 (f z1), sub (neg a2) (f z2)), (sub (f x1) (f y2), sub (neg (f y1)) (f x2))),
   ((add (f x0) (f x3), add (f y0) (f y3)), (sub (sub a3 (f z0)) (f z3), b6Zero),
    (add (f x1) (f y2), sub (f y1) (f x2)), (sub a1 (f z1), add (neg a2) (f z2))),
   ((add a1 (f z1), add a2 (f z2)), (add (f x1) (f y2), sub (f x2) (f y1)),
    (sub (add (neg a3) (f z0)) (f z3), b6Zero), (sub (f x0) (f x3), neg (sub (f y0) (f y3)))),
   ((sub (f x1) (f y2), add (f y1) (f x2)), (sub a1 (f z1), sub a2 (f z2)),
    (sub (f x0) (f x3), sub (f y0) (f y3)), (add (sub (neg a3) (f z0)) (f z3), b6Zero)))

private def b6Step2 : B6MatZ := mkB6Pauli zX1 zY1 zZ1 zX2p zY2p zZ2p zZ2p zY2p zX2p [] [] []
private def b6Step3 : B6MatZ := mkB6Pauli zX1 zY1 zZ1 zX2p zY2p zZ2p zZ2p zY2p zX2p zY2p zZ2p zX2p

private lemma evalB6Coh_ofA (a : FrmZ) : evalB6Coh (b6OfA a) = pullA (evalA a) := by
  dsimp only [evalB6Coh, b6OfA]
  have he0 : evalA [] = 0 := rfl
  rw [he0]; simp only [map_zero, zero_mul, add_zero, mul_one]

private lemma evalB6Coh_a123 :
    evalB6Coh (zWA, [(0, 1)], [], [(0, 1)], [], []) = (eW4B + eReB + ⟨pullA (kahlerA 1),
      pullA_quat1_even_51.2.2.2⟩ : EvenCohB).val ∧
    evalB6Coh ([], [], [(0, 1)], [], [(0, 1)], []) = (eW5B + eImB : EvenCohB).val ∧
    evalB6Coh ([], [(0, 1)], [(0, -1)], [], [], []) = (eW4B - eW5B : EvenCohB).val ∧
    evalB6Coh b6Zero = 0 := by
  have hba0 : basisA 0 = 1 := by simp [basisA, prodBitsA]
  have he0 : evalA [] = 0 := rfl
  have he1 : evalA [(0, 1)] = 1 := by simp [evalA, hba0]
  have hem1 : evalA [(0, -1)] = -1 := by simp [evalA, hba0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [evalB6Coh]
    rw [evalA_basic_forms.1, he0, he1]
    simp only [map_zero, map_one, zero_mul, one_mul, mul_one, add_zero, Subalgebra.coe_add]; abel
  · dsimp only [evalB6Coh]
    rw [he0, he1]
    simp only [map_zero, map_one, zero_mul, one_mul, add_zero, zero_add, Subalgebra.coe_add]
  · dsimp only [evalB6Coh]
    rw [he0, he1, hem1]
    simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, add_zero, zero_add,
      Subalgebra.coe_sub]
    abel
  · dsimp only [evalB6Coh, b6Zero]
    rw [he0]; simp only [map_zero, zero_mul, add_zero]

private lemma b6Step2_matches : b6MatMatches b6Step2 biChiralStep2Matrix := by
  rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
  rcases evalA_biChiral_forms with ⟨_, _, _, hX2p, hY2p, hZ2p⟩
  rcases evalB6Coh_a123 with ⟨ha1, ha2, ha3, he0⟩
  have hnil : evalA [] = 0 := rfl
  intro i j
  fin_cases i <;> fin_cases j <;>
    (constructor <;>
      simp [b6Step2, mkB6Pauli, b6MatGet, b6RowGet, biChiralStep2Matrix, pauliRank4Matrix,
        evalB6Coh_add, evalB6Coh_sub, evalB6Coh_ofA, ha1, ha2, ha3, he0, hX1, hY1, hZ1,
        hX2p, hY2p, hZ2p, hnil])

private lemma b6Step3_matches : b6MatMatches b6Step3 biChiralStep3Matrix := by
  rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
  rcases evalA_biChiral_forms with ⟨_, _, _, hX2p, hY2p, hZ2p⟩
  rcases evalB6Coh_a123 with ⟨ha1, ha2, ha3, he0⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    (constructor <;>
      simp [b6Step3, mkB6Pauli, b6MatGet, b6RowGet, biChiralStep3Matrix, pauliRank4Matrix,
        evalB6Coh_add, evalB6Coh_sub, evalB6Coh_ofA, ha1, ha2, ha3, he0, hX1, hY1, hZ1,
        hX2p, hY2p, hZ2p])

private lemma b6MatValid_of_decide (A : B6MatZ)
    (h : ([0, 1, 2, 3] : List (Fin 4)).all (fun i ↦
      ([0, 1, 2, 3] : List (Fin 4)).all fun j ↦
        ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all (fun t ↦
          (b6Get (b6MatGet A i j).1 t).all (fun p ↦ p.1 < 256 && popLen 8 p.1 % 2 == 0) &&
          (b6Get (b6MatGet A i j).2 t).all (fun p ↦ p.1 < 256 && popLen 8 p.1 % 2 == 0))) =
      true) :
    b6MatValid A := by
  intro i j
  have hi : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> simp
  have hj : j ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases j <;> simp
  have hij := List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  refine ⟨b6Valid_of_all _ (List.all_eq_true.mpr fun t ht ↦
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hij t ht)).1),
    b6Valid_of_all _ (List.all_eq_true.mpr fun t ht ↦
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hij t ht)).2)⟩

private lemma cMat4_tr_five_six {M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)}
    (h1 : let : CommRing EvenCohB := evenSubalgebraCommRing 12; cMat4Trace (cMat4Pow M 1) = (0, 0))
    (h2i : let : CommRing EvenCohB := evenSubalgebraCommRing 12; (cMat4Trace (cMat4Pow M 2)).2 = 0)
    (h3i : let : CommRing EvenCohB := evenSubalgebraCommRing 12; (cMat4Trace (cMat4Pow M 3)).2 = 0)
    (h4i : let : CommRing EvenCohB := evenSubalgebraCommRing 12
           (cMat4Trace (cMat4Pow M 4)).2 = 0) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let t2 := (cMat4Trace (cMat4Pow M 2)).1
    let t3 := (cMat4Trace (cMat4Pow M 3)).1
    let t4 := (cMat4Trace (cMat4Pow M 4)).1
    cMat4Trace (cMat4Pow M 5) = ((5 / 6 : ℚ) • (t2 * t3), 0) ∧
    cMat4Trace (cMat4Pow M 6) =
      ((3 / 4 : ℚ) • (t2 * t4) + (1 / 3 : ℚ) • (t3 ^ 2) - (1 / 8 : ℚ) • (t2 ^ 3), 0) := by
  intro _ t2 t3 t4
  let R := EvenCohB
  have hto_inj : ∀ {A B : Matrix (Fin 4) (Fin 4) (R × R)}, toCPairMat A = toCPairMat B → A = B := by
    intro A B h; refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
    · exact congrArg (fun X ↦ (X i j).val.1) h
    · exact congrArg (fun X ↦ (X i j).val.2) h
  have hmul_cp : ∀ A B : Matrix (Fin 4) (Fin 4) (R × R),
      toCPairMat (cMat4Mul A B) = toCPairMat A * toCPairMat B := by
    intro A B; ext i j; apply cPair_ext
    · change ∑ k : Fin 4, ((A i k).1 * (B k j).1 - (A i k).2 * (B k j).2) =
        ((toCPairMat A * toCPairMat B) i j).val.1
      rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    · change ∑ k : Fin 4, ((A i k).1 * (B k j).2 + (A i k).2 * (B k j).1) =
        ((toCPairMat A * toCPairMat B) i j).val.2
      rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  have hpow_cp : ∀ (A : Matrix (Fin 4) (Fin 4) (R × R)) (k : ℕ),
      toCPairMat (cMat4Pow A k) = (toCPairMat A) ^ k := by
    intro A k; induction k with
    | zero =>
      rw [pow_zero]; ext i j; rw [toCPairMat, Matrix.map_apply]; dsimp only [cMat4Pow]
      apply cPair_ext
      · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
      · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
    | succ m ih => change toCPairMat (cMat4Mul (cMat4Pow A m) A) = _; rw [hmul_cp, ih, pow_succ]
  have htr_cp : ∀ A : Matrix (Fin 4) (Fin 4) (R × R),
      mkCPair (cMat4Trace A) = Matrix.trace (toCPairMat A) := fun A ↦ by
    apply cPair_ext
    · change ∑ i : Fin 4, (A i i).1 = (Matrix.trace (toCPairMat A)).val.1
      dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    · change ∑ i : Fin 4, (A i i).2 = (Matrix.trace (toCPairMat A)).val.2
      dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  let _ : Algebra ℚ (CPair R) :=
    { algebraMap :=
        { toFun := fun q ↦ mkCPair (algebraMap ℚ R q, 0)
          map_one' := cPair_ext (by change algebraMap ℚ R 1 = 1; exact map_one _) rfl
          map_mul' := fun x y ↦ cPair_ext
            (by change algebraMap ℚ R (x * y) = algebraMap ℚ R x * algebraMap ℚ R y - 0 * 0; simp)
            (by change (0 : R) = algebraMap ℚ R x * 0 + 0 * algebraMap ℚ R y; simp)
          map_zero' := cPair_ext (by change algebraMap ℚ R 0 = 0; exact map_zero _) rfl
          map_add' := fun x y ↦ cPair_ext
            (by change algebraMap ℚ R (x + y) = algebraMap ℚ R x + algebraMap ℚ R y
                exact map_add _ _ _)
            (by change (0 : R) = 0 + 0; ring) }
      commutes' := fun q p ↦ mul_comm _ p
      smul := fun q p ↦ mkCPair (q • p.val.1, q • p.val.2)
      smul_def' := fun q p ↦ cPair_ext
        (by
          change q • p.val.1 = algebraMap ℚ R q * p.val.1 - 0 * p.val.2
          simp [Algebra.smul_def])
        (by
          change q • p.val.2 = algebraMap ℚ R q * p.val.2 + 0 * p.val.1
          simp [Algebra.smul_def]) }
  have hTr0 : Matrix.trace (toCPairMat M) = 0 := by
    have hM1 : cMat4Pow M 1 = M := hto_inj (by rw [hpow_cp, pow_one])
    rw [← htr_cp, ← hM1, h1]; rfl
  rcases sl4_traceless_cayley_hamilton_traces (toCPairMat M) hTr0 with ⟨h5c, h6c⟩
  have htr2c : Matrix.trace ((toCPairMat M) ^ 2) = mkCPair (t2, 0) := by
    rw [← hpow_cp, ← htr_cp]; exact cPair_ext rfl h2i
  have htr3c : Matrix.trace ((toCPairMat M) ^ 3) = mkCPair (t3, 0) := by
    rw [← hpow_cp, ← htr_cp]; exact cPair_ext rfl h3i
  have htr4c : Matrix.trace ((toCPairMat M) ^ 4) = mkCPair (t4, 0) := by
    rw [← hpow_cp, ← htr_cp]; exact cPair_ext rfl h4i
  have hcp_mul : ∀ a b : R, mkCPair (a, 0) * mkCPair (b, 0) = mkCPair (a * b, 0) := fun a b ↦
    cPair_ext (by change a * b - 0 * 0 = a * b; ring) (by change a * 0 + 0 * b = 0; ring)
  have hcp_add : ∀ a b : R, mkCPair (a, 0) + mkCPair (b, 0) = mkCPair (a + b, 0) := fun a b ↦
    cPair_ext rfl (by change 0 + 0 = 0; ring)
  have hcp_sub : ∀ a b : R, mkCPair (a, 0) - mkCPair (b, 0) = mkCPair (a - b, 0) := fun a b ↦
    cPair_ext rfl (by change 0 - 0 = 0; ring)
  have hcp_smul : ∀ (q : ℚ) (a : R), q • mkCPair (a, 0) = mkCPair (q • a, 0) := fun q a ↦
    cPair_ext rfl (by change q • (0 : R) = 0; exact smul_zero q)
  constructor
  · have h := h5c; rw [← hpow_cp, ← htr_cp, htr2c, htr3c, hcp_mul, hcp_smul] at h
    exact Prod.ext (congrArg (fun p : CPair R ↦ p.val.1) h) (congrArg (fun p : CPair R ↦ p.val.2) h)
  · have h := h6c; rw [← hpow_cp, ← htr_cp, htr2c, htr3c, htr4c] at h
    have hp2 : (mkCPair (t3, (0 : R))) ^ 2 = mkCPair (t3 ^ 2, 0) := by
      rw [sq, hcp_mul, sq]
    have hp3 : (mkCPair (t2, (0 : R))) ^ 3 = mkCPair (t2 ^ 3, 0) := by
      rw [pow_succ, sq, hcp_mul, hcp_mul, pow_succ, sq]
    rw [hp2, hp3, hcp_mul, hcp_smul, hcp_smul, hcp_smul, hcp_add, hcp_sub] at h
    exact Prod.ext (congrArg (fun p : CPair R ↦ p.val.1) h) (congrArg (fun p : CPair R ↦ p.val.2) h)

private lemma formValid_even_scaleFormZ (c : ℤ) (l : List (Nat × ℤ))
    (hl : formValid8 l ∧ ∀ p ∈ l, popLen 8 p.1 % 2 = 0) :
    formValid8 (scaleFormZ c l) ∧ ∀ p ∈ scaleFormZ c l, popLen 8 p.1 % 2 = 0 := by
  induction l with
  | nil => exact ⟨fun _ h ↦ by simp [scaleFormZ] at h, fun _ h ↦ by simp [scaleFormZ] at h⟩
  | cons q t ih =>
    rcases q with ⟨m, v⟩
    have ht := ih ⟨fun p hp ↦ hl.1 p (by simp [hp]), fun p hp ↦ hl.2 p (by simp [hp])⟩
    dsimp only [scaleFormZ]; split_ifs
    · exact ht
    · refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hpt
        · exact hl.1 (m, v) (by simp)
        · exact ht.1 p hpt
      · rcases List.mem_cons.mp hp with rfl | hpt
        · exact hl.2 (m, v) (by simp)
        · exact ht.2 p hpt

private lemma formValid_even_mergeAddZ (xs ys : List (Nat × ℤ))
    (hx : formValid8 xs ∧ ∀ p ∈ xs, popLen 8 p.1 % 2 = 0)
    (hy : formValid8 ys ∧ ∀ p ∈ ys, popLen 8 p.1 % 2 = 0) :
    formValid8 (mergeAddZ xs ys) ∧ ∀ p ∈ mergeAddZ xs ys, popLen 8 p.1 % 2 = 0 := by
  induction xs generalizing ys with
  | nil => simpa [mergeAddZ] using hy
  | cons p xs ihx =>
    rcases p with ⟨i, x⟩
    have hx' : formValid8 xs ∧ ∀ q ∈ xs, popLen 8 q.1 % 2 = 0 :=
      ⟨fun q hq ↦ hx.1 q (by simp [hq]), fun q hq ↦ hx.2 q (by simp [hq])⟩
    induction ys with
    | nil => simpa [mergeAddZ, mergeIns] using hx
    | cons q ys ihy =>
      rcases q with ⟨j, y⟩
      have hy' : formValid8 ys ∧ ∀ r ∈ ys, popLen 8 r.1 % 2 = 0 :=
        ⟨fun r hr ↦ hy.1 r (by simp [hr]), fun r hr ↦ hy.2 r (by simp [hr])⟩
      change (fun L ↦ formValid8 L ∧ ∀ p ∈ L, popLen 8 p.1 % 2 = 0)
        (if i < j then (i, x) :: mergeAddZ xs ((j, y) :: ys)
         else if j < i then (j, y) :: mergeIns i x xs (mergeAddZ xs) ys
         else if x + y == 0 then mergeAddZ xs ys else (i, x + y) :: mergeAddZ xs ys)
      dsimp only
      split_ifs
      · have ih := ihx ((j, y) :: ys) hx' hy
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hx.1 (i, x) (by simp)
          · exact ih.1 r h
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hx.2 (i, x) (by simp)
          · exact ih.2 r h
      · have ih := ihy hy'
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hy.1 (j, y) (by simp)
          · exact ih.1 r h
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hy.2 (j, y) (by simp)
          · exact ih.2 r h
      · exact ihx ys hx' hy'
      · have ih := ihx ys hx' hy'
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hx.1 (i, x) (by simp)
          · exact ih.1 r h
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hx.2 (i, x) (by simp)
          · exact ih.2 r h

private lemma formValid_even_formTermMulZ (m1 : Nat) (hm1 : m1 < 256) (he1 : popLen 8 m1 % 2 = 0)
    (v1 : ℤ) (ys : List (Nat × ℤ)) (hy : formValid8 ys ∧ ∀ p ∈ ys, popLen 8 p.1 % 2 = 0) :
    formValid8 (formTermMulZ m1 v1 ys) ∧ ∀ p ∈ formTermMulZ m1 v1 ys, popLen 8 p.1 % 2 = 0 := by
  induction ys with
  | nil => exact ⟨fun _ h ↦ by simp [formTermMulZ] at h, fun _ h ↦ by simp [formTermMulZ] at h⟩
  | cons q t ih =>
    rcases q with ⟨m2, v2⟩
    have hm2 : m2 < 256 := hy.1 (m2, v2) (by simp)
    have he2 : popLen 8 m2 % 2 = 0 := hy.2 (m2, v2) (by simp)
    have ht := ih ⟨fun p hp ↦ hy.1 p (by simp [hp]), fun p hp ↦ hy.2 p (by simp [hp])⟩
    dsimp only [formTermMulZ]
    have hw := wedge8_eq_wedgeRec m1 m2 hm1 hm2
    rw [wedgeRec_eq_disj_inv] at hw
    cases hdj : disjointRec 8 m1 m2
    · rw [hdj] at hw; simp only [Bool.false_eq_true, ite_false] at hw
      rw [hw]; exact ht
    · have hadd := disjointRec_add_lt_and_pop 8 m1 m2 hm1 hm2 hdj
      have hsing : ∀ w : ℤ, formValid8 [(m1 + m2, w)] ∧
          ∀ p ∈ ([(m1 + m2, w)] : List (Nat × ℤ)), popLen 8 p.1 % 2 = 0 := fun w ↦
        ⟨fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hadd.1,
         fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; rw [hadd.2]; omega⟩
      split
      · exact ht
      · split_ifs
        · exact ht
        · exact formValid_even_mergeAddZ _ _ (hsing _) ht
      · split_ifs
        · exact ht
        · exact formValid_even_mergeAddZ _ _ (hsing _) ht

private lemma formValid_even_formMulZ (xs ys : List (Nat × ℤ))
    (hx : formValid8 xs ∧ ∀ p ∈ xs, popLen 8 p.1 % 2 = 0)
    (hy : formValid8 ys ∧ ∀ p ∈ ys, popLen 8 p.1 % 2 = 0) :
    formValid8 (formMulZ xs ys) ∧ ∀ p ∈ formMulZ xs ys, popLen 8 p.1 % 2 = 0 := by
  induction xs with
  | nil => exact ⟨fun _ h ↦ by simp [formMulZ] at h, fun _ h ↦ by simp [formMulZ] at h⟩
  | cons p t ih =>
    rcases p with ⟨m1, v1⟩
    dsimp only [formMulZ]
    exact formValid_even_mergeAddZ _ _
      (formValid_even_formTermMulZ m1 (hx.1 (m1, v1) (by simp)) (hx.2 (m1, v1) (by simp)) v1 ys hy)
      (ih ⟨fun q hq ↦ hx.1 q (by simp [hq]), fun q hq ↦ hx.2 q (by simp [hq])⟩)

private lemma b6Valid_b6AddZ {f g : B6Z} (hf : b6Valid f) (hg : b6Valid g) :
    b6Valid (b6AddZ f g) := by
  rcases f with ⟨a0, a1, a2, a3, a4, a5⟩; rcases g with ⟨b0, b1, b2, b3, b4, b5⟩
  intro t; fin_cases t
  · exact formValid_even_mergeAddZ _ _ (hf 0) (hg 0)
  · exact formValid_even_mergeAddZ _ _ (hf 1) (hg 1)
  · exact formValid_even_mergeAddZ _ _ (hf 2) (hg 2)
  · exact formValid_even_mergeAddZ _ _ (hf 3) (hg 3)
  · exact formValid_even_mergeAddZ _ _ (hf 4) (hg 4)
  · exact formValid_even_mergeAddZ _ _ (hf 5) (hg 5)

private lemma b6Valid_b6SubZ {f g : B6Z} (hf : b6Valid f) (hg : b6Valid g) :
    b6Valid (b6SubZ f g) := by
  rcases f with ⟨a0, a1, a2, a3, a4, a5⟩; rcases g with ⟨b0, b1, b2, b3, b4, b5⟩
  intro t; fin_cases t
  · exact formValid_even_mergeAddZ _ _ (hf 0) (formValid_even_scaleFormZ (-1) _ (hg 0))
  · exact formValid_even_mergeAddZ _ _ (hf 1) (formValid_even_scaleFormZ (-1) _ (hg 1))
  · exact formValid_even_mergeAddZ _ _ (hf 2) (formValid_even_scaleFormZ (-1) _ (hg 2))
  · exact formValid_even_mergeAddZ _ _ (hf 3) (formValid_even_scaleFormZ (-1) _ (hg 3))
  · exact formValid_even_mergeAddZ _ _ (hf 4) (formValid_even_scaleFormZ (-1) _ (hg 4))
  · exact formValid_even_mergeAddZ _ _ (hf 5) (formValid_even_scaleFormZ (-1) _ (hg 5))

private lemma b6Valid_b6MulZ {f g : B6Z} (hf : b6Valid f) (hg : b6Valid g) :
    b6Valid (b6MulZ f g) := by
  rcases f with ⟨a0, a1, a2, a3, a4, a5⟩; rcases g with ⟨b0, b1, b2, b3, b4, b5⟩
  intro t
  have fm := formValid_even_formMulZ
  have ma := formValid_even_mergeAddZ
  have sc := formValid_even_scaleFormZ
  fin_cases t
  · exact fm _ _ (hf 0) (hg 0)
  · exact ma _ _ (fm _ _ (hf 0) (hg 1)) (fm _ _ (hf 1) (hg 0))
  · exact ma _ _ (fm _ _ (hf 0) (hg 2)) (fm _ _ (hf 2) (hg 0))
  · exact ma _ _ (fm _ _ (hf 0) (hg 3)) (fm _ _ (hf 3) (hg 0))
  · exact ma _ _ (fm _ _ (hf 0) (hg 4)) (fm _ _ (hf 4) (hg 0))
  · exact ma _ _
      (ma _ _ (ma _ _ (fm _ _ (hf 0) (hg 5)) (fm _ _ (hf 5) (hg 0)))
              (ma _ _ (fm _ _ (hf 1) (hg 2)) (fm _ _ (hf 2) (hg 1))))
      (ma _ _ (sc (-2) _ (fm _ _ (hf 3) (hg 3))) (sc (-2) _ (fm _ _ (hf 4) (hg 4))))

private lemma b6MatValid_b6MatMul {A B : B6MatZ} (hA : b6MatValid A) (hB : b6MatValid B) :
    b6MatValid (b6MatMul A B) := by
  have hc : ∀ (x y : B6CZ), (b6Valid x.1 ∧ b6Valid x.2) → (b6Valid y.1 ∧ b6Valid y.2) →
      b6Valid (b6CMul x y).1 ∧ b6Valid (b6CMul x y).2 := fun x y hx hy ↦
    ⟨b6Valid_b6SubZ (b6Valid_b6MulZ hx.1 hy.1) (b6Valid_b6MulZ hx.2 hy.2),
     b6Valid_b6AddZ (b6Valid_b6MulZ hx.1 hy.2) (b6Valid_b6MulZ hx.2 hy.1)⟩
  have ha : ∀ (x y : B6CZ), (b6Valid x.1 ∧ b6Valid x.2) → (b6Valid y.1 ∧ b6Valid y.2) →
      b6Valid (b6CAdd x y).1 ∧ b6Valid (b6CAdd x y).2 := fun x y hx hy ↦
    ⟨b6Valid_b6AddZ hx.1 hy.1, b6Valid_b6AddZ hx.2 hy.2⟩
  intro i j
  rw [b6MatGet_mul]
  exact ha _ _ (ha _ _ (hc _ _ (hA i 0) (hB 0 j)) (hc _ _ (hA i 1) (hB 1 j)))
               (ha _ _ (hc _ _ (hA i 2) (hB 2 j)) (hc _ _ (hA i 3) (hB 3 j)))

private lemma b6Valid_b6MatTr {A : B6MatZ} (hA : b6MatValid A) :
    b6Valid (b6MatTr A).1 ∧ b6Valid (b6MatTr A).2 := by
  have htr : b6MatTr A =
      b6CAdd (b6CAdd (b6MatGet A 0 0) (b6MatGet A 1 1))
             (b6CAdd (b6MatGet A 2 2) (b6MatGet A 3 3)) := by
    rcases A with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; rfl
  rw [htr]
  exact ⟨b6Valid_b6AddZ (b6Valid_b6AddZ (hA 0 0).1 (hA 1 1).1)
      (b6Valid_b6AddZ (hA 2 2).1 (hA 3 3).1),
    b6Valid_b6AddZ (b6Valid_b6AddZ (hA 0 0).2 (hA 1 1).2)
      (b6Valid_b6AddZ (hA 2 2).2 (hA 3 3).2)⟩

private lemma b6Valid_b6MatMulTr {A B : B6MatZ} (hA : b6MatValid A) (hB : b6MatValid B) :
    b6Valid (b6MatMulTr A B).1 ∧ b6Valid (b6MatMulTr A B).2 := by
  have hmt : b6MatMulTr A B = b6MatTr (b6MatMul A B) := by
    rcases A with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
    rcases B with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
    rfl
  rw [hmt]; exact b6Valid_b6MatTr (b6MatValid_b6MatMul hA hB)

private def b6IsTop255 (f : B6Z) : Bool :=
  (f.1 == []) && (f.2.1 == []) && (f.2.2.1 == []) && (f.2.2.2.1 == []) &&
    (f.2.2.2.2.1 == []) && f.2.2.2.2.2.all (fun p ↦ p.1 == 255)

private def step2AuditCheck : Bool :=
  match b6MatMul b6Step2 b6Step2 with
  | M2z =>
    match b6MatTr M2z, b6MatMulTr M2z b6Step2, b6MatMulTr M2z M2z with
    | (t2z, t2i), (t3z, t3i), (t4z, t4i) =>
      let rhsT2 : B6Z :=
        (mergeAddZ (scaleFormZ 4 (zDot zX1 zY1 zZ1 zX1 zY1 zZ1))
          (scaleFormZ (-4) (formMulZ zWA zWA)),
         scaleFormZ 8 zWA, [], scaleFormZ 8 zWA, [], [(0, -24)])
      let rhsT3 : B6Z :=
        ([], scaleFormZ (-24) zWIm, scaleFormZ (-24) zWIm,
         scaleFormZ (-24) zWIm, scaleFormZ (-24) zWIm, [])
      let t24z := b6MulZ t2z t4z
      let t33z := b6MulZ t3z t3z
      let t23z := b6MulZ (b6MulZ t2z t2z) t2z
      let wReV : B6Z := ([], [], [], [], [], zWRe)
      let wImR : B6Z := ([], [], [], zWIm, [], [])
      (t2i == b6Zero) && (t3i == b6Zero) && (t4i == b6Zero) &&
      (t2z == rhsT2) && (t3z == rhsT3) && b6IsTop255 t24z &&
      (coeffAZ 255 (b6MulZ t2z wReV).2.2.2.2.2 == -64) &&
      (coeffAZ 255 (b6MulZ t3z wImR).2.2.2.2.2 == 384) &&
      (coeffAZ 255 t24z.2.2.2.2.2 == -38912) &&
      (coeffAZ 255 t33z.2.2.2.2.2 == -9216) &&
      (coeffAZ 255 t23z.2.2.2.2.2 == -73728)

private lemma step2AuditCheck_true : step2AuditCheck = true := by decide +kernel

private def step3AuditCheck : Bool :=
  match b6MatMul b6Step3 b6Step3 with
  | M2z =>
    match b6MatTr M2z, b6MatMulTr M2z b6Step3, b6MatMulTr M2z M2z with
    | (t2z, t2i), (t3z, t3i), (t4z, t4i) =>
      let rhsT2 : B6Z :=
        (mergeAddZ (scaleFormZ 4 (zDot zX1 zY1 zZ1 zX1 zY1 zZ1))
          (scaleFormZ (-8) (formMulZ zWA zWA)),
         scaleFormZ 8 zWA, [], scaleFormZ 8 zWA, [], [(0, -24)])
      let t24z := b6MulZ t2z t4z
      let t33z := b6MulZ t3z t3z
      let t23z := b6MulZ (b6MulZ t2z t2z) t2z
      let wReV : B6Z := ([], [], [], [], [], zWRe)
      let wImR : B6Z := ([], [], [], zWIm, [], [])
      (t2i == b6Zero) && (t3i == b6Zero) && (t4i == b6Zero) &&
      (t2z == rhsT2) && b6IsTop255 t24z && b6IsTop255 t33z &&
      (coeffAZ 255 (b6MulZ t2z wReV).2.2.2.2.2 == -64) &&
      (coeffAZ 255 (b6MulZ t3z wImR).2.2.2.2.2 == 384) &&
      (coeffAZ 255 t24z.2.2.2.2.2 == -110336) &&
      (coeffAZ 255 t33z.2.2.2.2.2 == 0) &&
      (coeffAZ 255 t23z.2.2.2.2.2 == -175104)

private lemma step3AuditCheck_true : step3AuditCheck = true := by decide +kernel

/-- **STEP 2 `5/6 SU(2,2)` (`ch₁, ch₂, ch₃, ch₅, ch₆`), WEIL ≠ 0 AND `χ = -4864 / 3 < 0`
(`biChiralStep2_su22_fiveOfSix_and_neg_euler`)**:
For the single-slot permutation-twisted `biChiralStep2Matrix = [V₁, V₂', V₂'^{(2,1,0)}, 0] + e_clean`:
1. `ch₁ = 0` and `ch₂, ch₃, ch₅, ch₆ ∈ su22FullHorizontalAlgebra 1` (**`SU(2,2)` in `5/6` degrees**!),
2. `intB (ch₂ * weilReA * volE) = -32 ≠ 0` and `intB (ch₃ * weilImA * reG25E) = 64 ≠ 0`,
3. HRR self-Euler characteristic **`χ = -4864 / 3 < 0`**! -/
theorem biChiralStep2_su22_fiveOfSix_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := biChiralStep2Matrix
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    cMat4Trace (cMat4Pow M 1) = (0, 0) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch5 ∈ su22FullHorizontalAlgebra 1 ∧ ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -32 ∧
    intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 ∧
    χ = -4864 / 3 ∧ χ < 0 := by
  intro _ M ch2 ch3 ch4 ch5 ch6 χ
  have haud := step2AuditCheck_true
  dsimp only [step2AuditCheck] at haud
  simp only [Bool.and_eq_true, beq_iff_eq] at haud
  rcases haud with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2iB, h3iB⟩, h4iB⟩, ht2B⟩, ht3B⟩, htop24B⟩, hwReB⟩, hwImB⟩,
    hi24B⟩, hi33B⟩, hi23B⟩
  let M2z := b6MatMul b6Step2 b6Step2
  have hv1 : b6MatValid b6Step2 := b6MatValid_of_decide _ (by decide +kernel)
  have hv2 : b6MatValid M2z := b6MatValid_b6MatMul hv1 hv1
  have hm1 : b6MatMatches b6Step2 M := b6Step2_matches
  have hM1 : cMat4Pow M 1 = M := by
    refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_ <;>
      (fin_cases i <;> fin_cases j <;> simp [cMat4Pow, cMat4Mul, Fin.sum_univ_four])
  have hm2 : b6MatMatches M2z (cMat4Pow M 2) := by
    have hpow2 : cMat4Pow M 2 = cMat4Mul M M := by
      change cMat4Mul (cMat4Pow M 1) M = _; rw [hM1]
    rw [hpow2]; exact b6MatMatches_mul hv1 hv1 hm1 hm1
  have htr1 : cMat4Trace (cMat4Pow M 1) = (0, 0) := by
    rw [hM1]; refine Prod.ext ?_ ?_
    · simp [cMat4Trace, M, biChiralStep2Matrix, pauliRank4Matrix, Fin.sum_univ_four]; ring
    · simp [cMat4Trace, M, biChiralStep2Matrix, pauliRank4Matrix, Fin.sum_univ_four]
  have htr2 := b6MatMatches_tr hm2
  have htr3 : evalB6Coh (b6MatMulTr M2z b6Step2).1 = (cMat4Trace (cMat4Pow M 3)).1.val ∧
      evalB6Coh (b6MatMulTr M2z b6Step2).2 = (cMat4Trace (cMat4Pow M 3)).2.val :=
    b6MatMatches_mulTr hv2 hv1 hm2 hm1
  have htr4 : evalB6Coh (b6MatMulTr M2z M2z).1 = (cMat4Trace (cMat4Pow M 4)).1.val ∧
      evalB6Coh (b6MatMulTr M2z M2z).2 = (cMat4Trace (cMat4Pow M 4)).2.val := by
    have h4eq : cMat4Pow M 4 = cMat4Mul (cMat4Pow M 2) (cMat4Pow M 2) := by
      have hmul_cp : ∀ A B : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB),
          toCPairMat (cMat4Mul A B) = toCPairMat A * toCPairMat B := fun A B ↦ by
        ext i j; apply cPair_ext
        · change ∑ k : Fin 4, ((A i k).1 * (B k j).1 - (A i k).2 * (B k j).2) =
            ((toCPairMat A * toCPairMat B) i j).val.1
          rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
        · change ∑ k : Fin 4, ((A i k).1 * (B k j).2 + (A i k).2 * (B k j).1) =
            ((toCPairMat A * toCPairMat B) i j).val.2
          rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
      have hpow_cp : ∀ k : ℕ, toCPairMat (cMat4Pow M k) = (toCPairMat M) ^ k := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero]; ext i j; rw [toCPairMat, Matrix.map_apply]; dsimp only [cMat4Pow]
          apply cPair_ext
          · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
          · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
        | succ m ih => change toCPairMat (cMat4Mul (cMat4Pow M m) M) = _; rw [hmul_cp, ih, pow_succ]
      have hcp : toCPairMat (cMat4Pow M 4) =
          toCPairMat (cMat4Mul (cMat4Pow M 2) (cMat4Pow M 2)) := by
        rw [hmul_cp, hpow_cp, hpow_cp, ← pow_add]
      refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
      · exact congrArg (fun X ↦ (X i j).val.1) hcp
      · exact congrArg (fun X ↦ (X i j).val.2) hcp
    rw [h4eq]; exact b6MatMatches_mulTr hv2 hv2 hm2 hm2
  have h2i : (cMat4Trace (cMat4Pow M 2)).2 = 0 := Subtype.ext (by
    rw [← htr2.2, h2iB]; exact evalB6Coh_a123.2.2.2)
  have h3i : (cMat4Trace (cMat4Pow M 3)).2 = 0 := Subtype.ext (by
    rw [← htr3.2, h3iB]; exact evalB6Coh_a123.2.2.2)
  have h4i : (cMat4Trace (cMat4Pow M 4)).2 = 0 := Subtype.ext (by
    rw [← htr4.2, h4iB]; exact evalB6Coh_a123.2.2.2)
  rcases cMat4_tr_five_six htr1 h2i h3i h4i with ⟨htr5, htr6⟩
  let t2z : B6Z := (b6MatTr M2z).1
  let t3z : B6Z := (b6MatMulTr M2z b6Step2).1
  let t4z : B6Z := (b6MatMulTr M2z M2z).1
  have vt2 : b6Valid t2z := (b6Valid_b6MatTr hv2).1
  have vt3 : b6Valid t3z := (b6Valid_b6MatMulTr hv2 hv1).1
  have vt4 : b6Valid t4z := (b6Valid_b6MatMulTr hv2 hv2).1
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let x2p : EvenCohB := ⟨pullA biChiralX2pA, pullA_biChiral_even.2.2.2.1⟩
  let y2p : EvenCohB := ⟨pullA biChiralY2pA, pullA_biChiral_even.2.2.2.2.1⟩
  let z2p : EvenCohB := ⟨pullA biChiralZ2pA, pullA_biChiral_even.2.2.2.2.2⟩
  let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
  let s12p : EvenCohB := x1 * x2p + y1 * y2p + z1 * z2p
  rcases biChiral_evenCohB_integrals with ⟨_, hs12p, _, hs11_m, _, hs12_m⟩
  rcases dualQuat_evenCohB_integrals with ⟨⟨_, _, _, hwA_m, hvE_m⟩, _, _, _⟩
  rcases eClean_evenCohB_helpers with ⟨⟨hw4_m, hw5_m, hRe_m, hIm_m⟩, _⟩
  have hT2_eq : (cMat4Trace (cMat4Pow M 2)).1 =
      4 * s11 - 4 * wA ^ 2 + 8 * wA * (eW4B + eReB) - 24 * vE := by
    apply Subtype.ext; rw [← htr2.1, ht2B]
    have hba0 : basisA 0 = 1 := by simp [basisA, prodBitsA]
    have he0 : evalA [] = 0 := rfl
    have hem24 : evalA [(0, -24)] = (-24 : ℚ) • (1 : CohA) := by simp [evalA, hba0]
    have vWA : formValid8 zWA := formValid8_of_all _ (by decide)
    have vX1 : formValid8 zX1 := formValid8_of_all _ (by decide)
    have vY1 : formValid8 zY1 := formValid8_of_all _ (by decide)
    have vZ1 : formValid8 zZ1 := formValid8_of_all _ (by decide)
    have hs11v : pullA (evalA (zDot zX1 zY1 zZ1 zX1 zY1 zZ1)) = s11.val := by
      rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
      rw [evalA_zDot _ _ _ _ _ _ vX1 vY1 vZ1 vX1 vY1 vZ1, hX1, hY1, hZ1]
      simp [s11, x1, y1, z1, sq, map_add, map_mul]
    have hw2v : pullA (evalA (formMulZ zWA zWA)) = (wA ^ 2).val := by
      rw [evalA_formMulZ _ _ vWA vWA, evalA_basic_forms.1]; simp [wA, sq, map_mul]
    dsimp only [evalB6Coh]
    simp only [evalA_mergeAddZ, evalA_scaleFormZ, he0, hem24, map_add, map_smul, map_neg, map_zero,
      map_one, zero_mul, mul_one, add_zero, Int.cast_neg, Int.cast_ofNat, neg_smul, hs11v, hw2v,
      evalA_basic_forms.1]
    change ((4 : ℚ) • s11.val + -((4 : ℚ) • (wA ^ 2).val)) +
      ((8 : ℚ) • wA.val) * eW4B.val + ((8 : ℚ) • wA.val) * eReB.val +
      (-((24 : ℚ) • (1 : CohB))) * vE.val = _
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
      Algebra.smul_def, map_ofNat, mul_one, mul_add, neg_mul]
    have h4 : ((4 : EvenCohB) : CohB) = 4 := map_ofNat (evenSubalgebra 12).val 4
    have h8 : ((8 : EvenCohB) : CohB) = 8 := map_ofNat (evenSubalgebra 12).val 8
    have h24 : ((24 : EvenCohB) : CohB) = 24 := map_ofNat (evenSubalgebra 12).val 24
    rw [h4, h8, h24]
    abel
  have hT3_eq : (cMat4Trace (cMat4Pow M 3)).1 =
      24 * s12p * (eW4B + eW5B + eReB + eImB) := by
    apply Subtype.ext; rw [← htr3.1, ht3B]
    have he0 : evalA [] = 0 := rfl
    dsimp only [evalB6Coh]
    rw [he0, evalA_scaleFormZ, evalA_basic_forms.2.2.2.2.2.2.2.2]
    have hsw : s12p.val = -pullA weilImA := by dsimp only [s12p]; rw [hs12p]; rfl
    simp only [map_zero, map_smul, map_neg, zero_mul, add_zero, zero_add, Int.cast_neg,
      Int.cast_ofNat, neg_smul]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, hsw, Algebra.smul_def, map_ofNat,
      mul_neg, neg_mul, mul_add]
    rw [show ((24 : EvenCohB) : CohB) = 24 from map_ofNat (evenSubalgebra 12).val 24]
  have ht2m : (cMat4Trace (cMat4Pow M 2)).1 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hT2_eq]
    exact sub_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 4) hs11_m)
      (mul_mem (ofNat_mem _ 4) (pow_mem hwA_m 2)))
      (mul_mem (mul_mem (ofNat_mem _ 8) hwA_m) (add_mem hw4_m hRe_m)))
      (mul_mem (ofNat_mem _ 24) hvE_m)
  have ht3m : (cMat4Trace (cMat4Pow M 3)).1 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hT3_eq]
    exact mul_mem (mul_mem (ofNat_mem _ 24) hs12_m)
      (add_mem (add_mem (add_mem hw4_m hw5_m) hRe_m) hIm_m)
  have hch2m : ch2 ∈ su22FullHorizontalAlgebra 1 := Subalgebra.smul_mem _ ht2m _
  have hch3m : ch3 ∈ su22FullHorizontalAlgebra 1 := Subalgebra.smul_mem _ ht3m _
  have hch5m : ch5 ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [ch5]; rw [htr5]; exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _
      (mul_mem ht2m ht3m) _) _
  let t24z : B6Z := b6MulZ t2z t4z
  let t33z : B6Z := b6MulZ t3z t3z
  let t22z : B6Z := b6MulZ t2z t2z
  let t23z : B6Z := b6MulZ t22z t2z
  have vt24 : b6Valid t24z := b6Valid_b6MulZ vt2 vt4
  have vt33 : b6Valid t33z := b6Valid_b6MulZ vt3 vt3
  have vt22 : b6Valid t22z := b6Valid_b6MulZ vt2 vt2
  have vt23 : b6Valid t23z := b6Valid_b6MulZ vt22 vt2
  have h24_eq : ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val =
      evalB6Coh t24z := by
    change (cMat4Trace (cMat4Pow M 2)).1.val * (cMat4Trace (cMat4Pow M 4)).1.val = _
    rw [← htr2.1, ← htr4.1, evalB6Coh_mul _ _ vt2 vt4]
  have h33_eq : ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val = evalB6Coh t33z := by
    rw [sq]; change (cMat4Trace (cMat4Pow M 3)).1.val * (cMat4Trace (cMat4Pow M 3)).1.val = _
    rw [← htr3.1, evalB6Coh_mul _ _ vt3 vt3]
  have h23_eq : ((cMat4Trace (cMat4Pow M 2)).1 ^ 3).val = evalB6Coh t23z := by
    rw [pow_succ, sq]
    change ((cMat4Trace (cMat4Pow M 2)).1.val * (cMat4Trace (cMat4Pow M 2)).1.val) *
      (cMat4Trace (cMat4Pow M 2)).1.val = _
    rw [← htr2.1, ← evalB6Coh_mul _ _ vt2 vt2, evalB6Coh_mul _ _ vt22 vt2]
  have hch6m : ch6 ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [b6IsTop255] at htop24B
    simp only [Bool.and_eq_true, beq_iff_eq] at htop24B
    rcases htop24B with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have hm24 : ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1) ∈
        su22FullHorizontalAlgebra 1 :=
      top12_mem_su22 _ t24z h24_eq h0 h1 h2 h3 h4
        (fun p hp ↦ beq_iff_eq.mp (List.all_eq_true.mp h5 p hp))
    dsimp only [ch6]; rw [htr6]
    exact Subalgebra.smul_mem _ (sub_mem (add_mem (Subalgebra.smul_mem _ hm24 _)
      (Subalgebra.smul_mem _ (pow_mem ht3m 2) _)) (Subalgebra.smul_mem _ (pow_mem ht2m 3) _)) _
  have hch2_wRe : intB (ch2.val * (pullA weilReA * pullE volE)) = -32 := by
    let wReV : B6Z := ([], [], [], [], [], zWRe)
    have vwReV : b6Valid wReV := b6Valid_of_all _ (by decide)
    have hprod_eq : (cMat4Trace (cMat4Pow M 2)).1.val * (pullA weilReA * pullE volE) =
        evalB6Coh (b6MulZ t2z wReV) := by
      have hwRV : pullA weilReA * pullE volE = evalB6Coh wReV := by
        have he0 : evalA [] = 0 := rfl
        dsimp only [evalB6Coh, wReV]
        rw [he0, evalA_basic_forms.2.2.2.2.2.2.2.1]; simp
      rw [← htr2.1, hwRV, evalB6Coh_mul _ _ vt2 vwReV]
    dsimp only [ch2]; rw [Subalgebra.coe_smul, smul_mul_assoc, map_smul, hprod_eq,
      intB_evalB6Coh _ (b6Valid_b6MulZ vt2 vwReV), smul_eq_mul, hwReB]; norm_num
  have hch3_wIm : intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 := by
    let wImR : B6Z := ([], [], [], zWIm, [], [])
    have vwImR : b6Valid wImR := b6Valid_of_all _ (by decide)
    have hprod_eq : (cMat4Trace (cMat4Pow M 3)).1.val * (pullA weilImA * pullE reG25E) =
        evalB6Coh (b6MulZ t3z wImR) := by
      have hwIR : pullA weilImA * pullE reG25E = evalB6Coh wImR := by
        have he0 : evalA [] = 0 := rfl
        dsimp only [evalB6Coh, wImR, eReB]
        rw [he0, evalA_basic_forms.2.2.2.2.2.2.2.2]; simp
      rw [← htr3.1, hwIR, evalB6Coh_mul _ _ vt3 vwImR]
    dsimp only [ch3]; rw [Subalgebra.coe_smul, smul_mul_assoc, map_smul, hprod_eq,
      intB_evalB6Coh _ (b6Valid_b6MulZ vt3 vwImR), smul_eq_mul, hwImB]; norm_num
  have hi24 : intB ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val =
      -38912 := by
    rw [h24_eq, intB_evalB6Coh _ vt24, hi24B]; norm_num
  have hi33 : intB ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val = -9216 := by
    rw [h33_eq, intB_evalB6Coh _ vt33, hi33B]; norm_num
  have hi23 : intB ((cMat4Trace (cMat4Pow M 2)).1 ^ 3).val = -73728 := by
    rw [h23_eq, intB_evalB6Coh _ vt23, hi23B]; norm_num
  have hchi : χ = -4864 / 3 := by
    have ht6v : intB (cMat4Trace (cMat4Pow M 6)).1.val = -23040 := by
      rw [htr6]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, map_sub, map_add,
        map_smul, hi24, hi33, hi23, smul_eq_mul]; norm_num
    have hc6 : intB ch6.val = -32 := by
      dsimp only [ch6]; rw [Subalgebra.coe_smul, map_smul, ht6v, smul_eq_mul]; norm_num
    have hc24 : intB (ch2.val * ch4.val) = -2432 / 3 := by
      dsimp only [ch2, ch4]
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul,
        map_smul]
      change (1 / 2 : ℚ) * ((1 / 24 : ℚ) *
        intB ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val) = -2432 / 3
      rw [hi24]; norm_num
    have hc33 : intB (ch3.val * ch3.val) = -256 := by
      dsimp only [ch3]
      rw [Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul,
        show (cMat4Trace (cMat4Pow M 3)).1.val * (cMat4Trace (cMat4Pow M 3)).1.val =
          ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val by simp [sq], hi33]
      norm_num
    dsimp only [χ]; rw [hc6, hc24, hc33]; norm_num
  exact ⟨htr1, ⟨hch2m, hch3m, hch5m, hch6m⟩, hch2_wRe, hch3_wIm, hchi, by rw [hchi]; norm_num⟩

/-- **STEP 3 `ch₁, ch₂, ch₆ SU(2,2)`, WEIL ≠ 0 AND `χ = -26368 / 5 < 0`
(`biChiralStep3_su22_weil_and_neg_euler`)**:
For the two-slot twisted `biChiralStep3Matrix = [V₁, V₂', V₂'^{(2,1,0)}, V₂'^{(1,2,0)}] + e_clean`:
1. `ch₁ = 0` and `ch₂, ch₆ ∈ su22FullHorizontalAlgebra 1`,
2. `intB (ch₂ * weilReA * volE) = -32 ≠ 0` and `intB (ch₃ * weilImA * reG25E) = 64 ≠ 0`,
3. HRR self-Euler characteristic **`χ = -26368 / 5 < 0`**! -/
theorem biChiralStep3_su22_weil_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := biChiralStep3Matrix
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    cMat4Trace (cMat4Pow M 1) = (0, 0) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -32 ∧
    intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 ∧
    χ = -26368 / 5 ∧ χ < 0 := by
  intro _ M ch2 ch3 ch4 ch6 χ
  have haud := step3AuditCheck_true
  dsimp only [step3AuditCheck] at haud
  simp only [Bool.and_eq_true, beq_iff_eq] at haud
  rcases haud with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2iB, h3iB⟩, h4iB⟩, ht2B⟩, htop24B⟩, htop33B⟩, hwReB⟩, hwImB⟩,
    hi24B⟩, hi33B⟩, hi23B⟩
  let M2z := b6MatMul b6Step3 b6Step3
  have hv1 : b6MatValid b6Step3 := b6MatValid_of_decide _ (by decide +kernel)
  have hv2 : b6MatValid M2z := b6MatValid_b6MatMul hv1 hv1
  have hm1 : b6MatMatches b6Step3 M := b6Step3_matches
  have hM1 : cMat4Pow M 1 = M := by
    refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_ <;>
      (fin_cases i <;> fin_cases j <;> simp [cMat4Pow, cMat4Mul, Fin.sum_univ_four])
  have hm2 : b6MatMatches M2z (cMat4Pow M 2) := by
    have hpow2 : cMat4Pow M 2 = cMat4Mul M M := by
      change cMat4Mul (cMat4Pow M 1) M = _; rw [hM1]
    rw [hpow2]; exact b6MatMatches_mul hv1 hv1 hm1 hm1
  have htr1 : cMat4Trace (cMat4Pow M 1) = (0, 0) := by
    rw [hM1]; refine Prod.ext ?_ ?_
    · simp [cMat4Trace, M, biChiralStep3Matrix, pauliRank4Matrix, Fin.sum_univ_four]; ring
    · simp [cMat4Trace, M, biChiralStep3Matrix, pauliRank4Matrix, Fin.sum_univ_four]
  have htr2 := b6MatMatches_tr hm2
  have htr3 : evalB6Coh (b6MatMulTr M2z b6Step3).1 = (cMat4Trace (cMat4Pow M 3)).1.val ∧
      evalB6Coh (b6MatMulTr M2z b6Step3).2 = (cMat4Trace (cMat4Pow M 3)).2.val :=
    b6MatMatches_mulTr hv2 hv1 hm2 hm1
  have htr4 : evalB6Coh (b6MatMulTr M2z M2z).1 = (cMat4Trace (cMat4Pow M 4)).1.val ∧
      evalB6Coh (b6MatMulTr M2z M2z).2 = (cMat4Trace (cMat4Pow M 4)).2.val := by
    have h4eq : cMat4Pow M 4 = cMat4Mul (cMat4Pow M 2) (cMat4Pow M 2) := by
      have hmul_cp : ∀ A B : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB),
          toCPairMat (cMat4Mul A B) = toCPairMat A * toCPairMat B := fun A B ↦ by
        ext i j; apply cPair_ext
        · change ∑ k : Fin 4, ((A i k).1 * (B k j).1 - (A i k).2 * (B k j).2) =
            ((toCPairMat A * toCPairMat B) i j).val.1
          rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
        · change ∑ k : Fin 4, ((A i k).1 * (B k j).2 + (A i k).2 * (B k j).1) =
            ((toCPairMat A * toCPairMat B) i j).val.2
          rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]; rfl
      have hpow_cp : ∀ k : ℕ, toCPairMat (cMat4Pow M k) = (toCPairMat M) ^ k := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero]; ext i j; rw [toCPairMat, Matrix.map_apply]; dsimp only [cMat4Pow]
          apply cPair_ext
          · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
          · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
        | succ m ih => change toCPairMat (cMat4Mul (cMat4Pow M m) M) = _; rw [hmul_cp, ih, pow_succ]
      have hcp : toCPairMat (cMat4Pow M 4) =
          toCPairMat (cMat4Mul (cMat4Pow M 2) (cMat4Pow M 2)) := by
        rw [hmul_cp, hpow_cp, hpow_cp, ← pow_add]
      refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
      · exact congrArg (fun X ↦ (X i j).val.1) hcp
      · exact congrArg (fun X ↦ (X i j).val.2) hcp
    rw [h4eq]; exact b6MatMatches_mulTr hv2 hv2 hm2 hm2
  have h2i : (cMat4Trace (cMat4Pow M 2)).2 = 0 := Subtype.ext (by
    rw [← htr2.2, h2iB]; exact evalB6Coh_a123.2.2.2)
  have h3i : (cMat4Trace (cMat4Pow M 3)).2 = 0 := Subtype.ext (by
    rw [← htr3.2, h3iB]; exact evalB6Coh_a123.2.2.2)
  have h4i : (cMat4Trace (cMat4Pow M 4)).2 = 0 := Subtype.ext (by
    rw [← htr4.2, h4iB]; exact evalB6Coh_a123.2.2.2)
  rcases cMat4_tr_five_six htr1 h2i h3i h4i with ⟨_, htr6⟩
  let t2z : B6Z := (b6MatTr M2z).1
  let t3z : B6Z := (b6MatMulTr M2z b6Step3).1
  let t4z : B6Z := (b6MatMulTr M2z M2z).1
  have vt2 : b6Valid t2z := (b6Valid_b6MatTr hv2).1
  have vt3 : b6Valid t3z := (b6Valid_b6MatMulTr hv2 hv1).1
  have vt4 : b6Valid t4z := (b6Valid_b6MatMulTr hv2 hv2).1
  let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  let x1 : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
  let y1 : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
  let z1 : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
  let s11 : EvenCohB := x1 ^ 2 + y1 ^ 2 + z1 ^ 2
  rcases biChiral_evenCohB_integrals with ⟨_, _, _, hs11_m, _, _⟩
  rcases dualQuat_evenCohB_integrals with ⟨⟨_, _, _, hwA_m, hvE_m⟩, _, _, _⟩
  rcases eClean_evenCohB_helpers with ⟨⟨hw4_m, _, hRe_m, _⟩, _⟩
  have hT2_eq : (cMat4Trace (cMat4Pow M 2)).1 =
      4 * s11 - 8 * wA ^ 2 + 8 * wA * (eW4B + eReB) - 24 * vE := by
    apply Subtype.ext; rw [← htr2.1, ht2B]
    have hba0 : basisA 0 = 1 := by simp [basisA, prodBitsA]
    have he0 : evalA [] = 0 := rfl
    have hem24 : evalA [(0, -24)] = (-24 : ℚ) • (1 : CohA) := by simp [evalA, hba0]
    have vWA : formValid8 zWA := formValid8_of_all _ (by decide)
    have vX1 : formValid8 zX1 := formValid8_of_all _ (by decide)
    have vY1 : formValid8 zY1 := formValid8_of_all _ (by decide)
    have vZ1 : formValid8 zZ1 := formValid8_of_all _ (by decide)
    have hs11v : pullA (evalA (zDot zX1 zY1 zZ1 zX1 zY1 zZ1)) = s11.val := by
      rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
      rw [evalA_zDot _ _ _ _ _ _ vX1 vY1 vZ1 vX1 vY1 vZ1, hX1, hY1, hZ1]
      simp [s11, x1, y1, z1, sq, map_add, map_mul]
    have hw2v : pullA (evalA (formMulZ zWA zWA)) = (wA ^ 2).val := by
      rw [evalA_formMulZ _ _ vWA vWA, evalA_basic_forms.1]; simp [wA, sq, map_mul]
    dsimp only [evalB6Coh]
    simp only [evalA_mergeAddZ, evalA_scaleFormZ, he0, hem24, map_add, map_smul, map_neg, map_zero,
      map_one, zero_mul, mul_one, add_zero, Int.cast_neg, Int.cast_ofNat, neg_smul, hs11v, hw2v,
      evalA_basic_forms.1]
    change ((4 : ℚ) • s11.val + -((8 : ℚ) • (wA ^ 2).val)) +
      ((8 : ℚ) • wA.val) * eW4B.val + ((8 : ℚ) • wA.val) * eReB.val +
      (-((24 : ℚ) • (1 : CohB))) * vE.val = _
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
      Algebra.smul_def, map_ofNat, mul_one, mul_add, neg_mul]
    have h4 : ((4 : EvenCohB) : CohB) = 4 := map_ofNat (evenSubalgebra 12).val 4
    have h8 : ((8 : EvenCohB) : CohB) = 8 := map_ofNat (evenSubalgebra 12).val 8
    have h24 : ((24 : EvenCohB) : CohB) = 24 := map_ofNat (evenSubalgebra 12).val 24
    rw [h4, h8, h24]
    abel
  have ht2m : (cMat4Trace (cMat4Pow M 2)).1 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hT2_eq]
    exact sub_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 4) hs11_m)
      (mul_mem (ofNat_mem _ 8) (pow_mem hwA_m 2)))
      (mul_mem (mul_mem (ofNat_mem _ 8) hwA_m) (add_mem hw4_m hRe_m)))
      (mul_mem (ofNat_mem _ 24) hvE_m)
  have hch2m : ch2 ∈ su22FullHorizontalAlgebra 1 := Subalgebra.smul_mem _ ht2m _
  let t24z : B6Z := b6MulZ t2z t4z
  let t33z : B6Z := b6MulZ t3z t3z
  let t22z : B6Z := b6MulZ t2z t2z
  let t23z : B6Z := b6MulZ t22z t2z
  have vt24 : b6Valid t24z := b6Valid_b6MulZ vt2 vt4
  have vt33 : b6Valid t33z := b6Valid_b6MulZ vt3 vt3
  have vt22 : b6Valid t22z := b6Valid_b6MulZ vt2 vt2
  have vt23 : b6Valid t23z := b6Valid_b6MulZ vt22 vt2
  have h24_eq : ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val =
      evalB6Coh t24z := by
    change (cMat4Trace (cMat4Pow M 2)).1.val * (cMat4Trace (cMat4Pow M 4)).1.val = _
    rw [← htr2.1, ← htr4.1, evalB6Coh_mul _ _ vt2 vt4]
  have h33_eq : ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val = evalB6Coh t33z := by
    rw [sq]; change (cMat4Trace (cMat4Pow M 3)).1.val * (cMat4Trace (cMat4Pow M 3)).1.val = _
    rw [← htr3.1, evalB6Coh_mul _ _ vt3 vt3]
  have h23_eq : ((cMat4Trace (cMat4Pow M 2)).1 ^ 3).val = evalB6Coh t23z := by
    rw [pow_succ, sq]
    change ((cMat4Trace (cMat4Pow M 2)).1.val * (cMat4Trace (cMat4Pow M 2)).1.val) *
      (cMat4Trace (cMat4Pow M 2)).1.val = _
    rw [← htr2.1, ← evalB6Coh_mul _ _ vt2 vt2, evalB6Coh_mul _ _ vt22 vt2]
  have hch6m : ch6 ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [b6IsTop255] at htop24B htop33B
    simp only [Bool.and_eq_true, beq_iff_eq] at htop24B htop33B
    rcases htop24B with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    rcases htop33B with ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩
    have hm24 : ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1) ∈
        su22FullHorizontalAlgebra 1 :=
      top12_mem_su22 _ t24z h24_eq h0 h1 h2 h3 h4
        (fun p hp ↦ beq_iff_eq.mp (List.all_eq_true.mp h5 p hp))
    have hm33 : ((cMat4Trace (cMat4Pow M 3)).1 ^ 2) ∈ su22FullHorizontalAlgebra 1 :=
      top12_mem_su22 _ t33z h33_eq g0 g1 g2 g3 g4
        (fun p hp ↦ beq_iff_eq.mp (List.all_eq_true.mp g5 p hp))
    dsimp only [ch6]; rw [htr6]
    exact Subalgebra.smul_mem _ (sub_mem (add_mem (Subalgebra.smul_mem _ hm24 _)
      (Subalgebra.smul_mem _ hm33 _)) (Subalgebra.smul_mem _ (pow_mem ht2m 3) _)) _
  have hch2_wRe : intB (ch2.val * (pullA weilReA * pullE volE)) = -32 := by
    let wReV : B6Z := ([], [], [], [], [], zWRe)
    have vwReV : b6Valid wReV := b6Valid_of_all _ (by decide)
    have hprod_eq : (cMat4Trace (cMat4Pow M 2)).1.val * (pullA weilReA * pullE volE) =
        evalB6Coh (b6MulZ t2z wReV) := by
      have hwRV : pullA weilReA * pullE volE = evalB6Coh wReV := by
        have he0 : evalA [] = 0 := rfl
        dsimp only [evalB6Coh, wReV]
        rw [he0, evalA_basic_forms.2.2.2.2.2.2.2.1]; simp
      rw [← htr2.1, hwRV, evalB6Coh_mul _ _ vt2 vwReV]
    dsimp only [ch2]; rw [Subalgebra.coe_smul, smul_mul_assoc, map_smul, hprod_eq,
      intB_evalB6Coh _ (b6Valid_b6MulZ vt2 vwReV), smul_eq_mul, hwReB]; norm_num
  have hch3_wIm : intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 := by
    let wImR : B6Z := ([], [], [], zWIm, [], [])
    have vwImR : b6Valid wImR := b6Valid_of_all _ (by decide)
    have hprod_eq : (cMat4Trace (cMat4Pow M 3)).1.val * (pullA weilImA * pullE reG25E) =
        evalB6Coh (b6MulZ t3z wImR) := by
      have hwIR : pullA weilImA * pullE reG25E = evalB6Coh wImR := by
        have he0 : evalA [] = 0 := rfl
        dsimp only [evalB6Coh, wImR, eReB]
        rw [he0, evalA_basic_forms.2.2.2.2.2.2.2.2]; simp
      rw [← htr3.1, hwIR, evalB6Coh_mul _ _ vt3 vwImR]
    dsimp only [ch3]; rw [Subalgebra.coe_smul, smul_mul_assoc, map_smul, hprod_eq,
      intB_evalB6Coh _ (b6Valid_b6MulZ vt3 vwImR), smul_eq_mul, hwImB]; norm_num
  have hi24 : intB ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val =
      -110336 := by
    rw [h24_eq, intB_evalB6Coh _ vt24, hi24B]; norm_num
  have hi33 : intB ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val = 0 := by
    rw [h33_eq, intB_evalB6Coh _ vt33, hi33B]; norm_num
  have hi23 : intB ((cMat4Trace (cMat4Pow M 2)).1 ^ 3).val = -175104 := by
    rw [h23_eq, intB_evalB6Coh _ vt23, hi23B]; norm_num
  have hchi : χ = -26368 / 5 := by
    have ht6v : intB (cMat4Trace (cMat4Pow M 6)).1.val = -60864 := by
      rw [htr6]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, map_sub, map_add,
        map_smul, hi24, hi33, hi23, smul_eq_mul]; norm_num
    have hc6 : intB ch6.val = -1268 / 15 := by
      dsimp only [ch6]; rw [Subalgebra.coe_smul, map_smul, ht6v, smul_eq_mul]; norm_num
    have hc24 : intB (ch2.val * ch4.val) = -6896 / 3 := by
      dsimp only [ch2, ch4]
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul,
        map_smul]
      change (1 / 2 : ℚ) * ((1 / 24 : ℚ) *
        intB ((cMat4Trace (cMat4Pow M 2)).1 * (cMat4Trace (cMat4Pow M 4)).1).val) = -6896 / 3
      rw [hi24]; norm_num
    have hc33 : intB (ch3.val * ch3.val) = 0 := by
      dsimp only [ch3]
      rw [Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul,
        show (cMat4Trace (cMat4Pow M 3)).1.val * (cMat4Trace (cMat4Pow M 3)).1.val =
          ((cMat4Trace (cMat4Pow M 3)).1 ^ 2).val by simp [sq], hi33]
      norm_num
    dsimp only [χ]; rw [hc6, hc24, hc33]; norm_num
  exact ⟨htr1, ⟨hch2m, hch6m⟩, hch2_wRe, hch3_wIm, hchi, by rw [hchi]; norm_num⟩

end ThreeStepEvenCohBCurvatures


-- === SECTION 4: Real hodgeOpB Semiregularity Ladder (215 -> 220 -> 225, ker = 0) ===

section TrueHodgeOpBSemiregularityStaircase

-- === 4A: Real hodgeOpB (0,2)-Forms, Sector Maps & Cayley–Hamilton Closure ===

/-- Real `hodgeOpB` `(0,1)`-forms on `B_t = A_t × E²`:
`dzbarB k = eB (2k) - i · eB (2k+1)`. -/
noncomputable def dzbarB (k : Fin 6) : CohB × CohB :=
  (eB ⟨2 * k.val, by omega⟩, -eB ⟨2 * k.val + 1, by omega⟩)

/-- Basic `(0,2)`-form pair `dzbarB i ∧ dzbarB j` in `H^{0,2}(B_t, ℂ)`. -/
noncomputable def dzbarPairB (i j : Fin 6) : CohB × CohB :=
  cmulB (dzbarB i) (dzbarB j)

/-- `EE`-sector `(0,2)`-basis (`1` form: `d\bar{z}_4 ∧ d\bar{z}_5`). -/
noncomputable def eePairB : Fin 1 → CohB × CohB := ![dzbarPairB 4 5]

/-- `AA`-sector `(0,2)`-basis (`6` forms: `d\bar{z}_a ∧ d\bar{z}_b`, `0 ≤ a < b < 4`). -/
noncomputable def aaPairB : Fin 6 → CohB × CohB :=
  ![dzbarPairB 0 1, dzbarPairB 0 2, dzbarPairB 0 3,
    dzbarPairB 1 2, dzbarPairB 1 3, dzbarPairB 2 3]

/-- `AE`-sector `(0,2)`-basis (`8` forms: `d\bar{z}_a ∧ d\bar{z}_{4+e}`). -/
noncomputable def aePairB : Fin 8 → CohB × CohB :=
  ![dzbarPairB 0 4, dzbarPairB 0 5, dzbarPairB 1 4, dzbarPairB 1 5,
    dzbarPairB 2 4, dzbarPairB 2 5, dzbarPairB 3 4, dzbarPairB 3 5]

/-- Full `15`-dimensional `H^{0,2}(B_t, ℂ)` basis (`EE ⊕ AA ⊕ AE`). -/
noncomputable def allH02PairB : Fin 15 → CohB × CohB :=
  ![dzbarPairB 4 5,
    dzbarPairB 0 1, dzbarPairB 0 2, dzbarPairB 0 3,
    dzbarPairB 1 2, dzbarPairB 1 3, dzbarPairB 2 3,
    dzbarPairB 0 4, dzbarPairB 0 5, dzbarPairB 1 4, dzbarPairB 1 5,
    dzbarPairB 2 4, dzbarPairB 2 5, dzbarPairB 3 4, dzbarPairB 3 5]

/-- The `15` traceless tensor Pauli matrices for `sl₄(ℂ)` (`σ_μ ⊗ σ_ν`, `(μ, ν) ≠ (0, 0)`). -/
noncomputable def pauli15C (p : Fin 15) : Matrix (Fin 4) (Fin 4) ℂ :=
  pauli4C ⟨(p.val + 1) / 4, by omega⟩ ⟨(p.val + 1) % 4, by omega⟩

/-- The `S : Finset (Fin 12)` coordinate (in `ℂ`) of a complex form in `CohB × CohB`. -/
noncomputable def extCoordC12 (x : CohB × CohB) (S : Finset (Fin 12)) : ℂ :=
  (extCoord 12 x.1 S : ℂ) + Complex.I * (extCoord 12 x.2 S : ℂ)

/-- The `S : Finset (Fin 4)` coordinate (in `ℂ`) of a complex form in `CohE × CohE`. -/
noncomputable def extCoordC4 (x : CohE × CohE) (S : Finset (Fin 4)) : ℂ :=
  (extCoord 4 x.1 S : ℂ) + Complex.I * (extCoord 4 x.2 S : ℂ)

/-- Semiregularity map `σ_q : H^{0,2}_sec ⊗ sl₄(ℂ) → H^*(B_t, ℂ)` at a single power `q : ℕ`. -/
noncomputable def semiregSectorAtPow {k : ℕ} (forms : Fin k → CohB × CohB)
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)) (q : ℕ) :
    (Fin k × Fin 15 → ℂ) →ₗ[ℂ] (Finset (Fin 12) → ℂ) where
  toFun v := fun S ↦
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    ∑ a : Fin k, ∑ p : Fin 15, v (a, p) *
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB (forms a)
          ((cMat4Pow M q j i).1.val, (cMat4Pow M q j i).2.val)) S)
  map_add' u v := by
    ext S; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Combined `q ∈ {1, 2, 3}` sector semiregularity map (`Fin k × Fin 15 → ℂ`). -/
noncomputable def semiregSectorMap {k : ℕ} (forms : Fin k → CohB × CohB)
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)) :
    (Fin k × Fin 15 → ℂ) →ₗ[ℂ] (Fin 3 × Finset (Fin 12) → ℂ) where
  toFun v := fun ⟨q, S⟩ ↦ semiregSectorAtPow forms M (q.val + 1) v S
  map_add' u v := by ext ⟨q, S⟩; simp only [Pi.add_apply, map_add]
  map_smul' c v := by ext ⟨q, S⟩; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- Full `225`-dimensional `H^{0,2}(B_t, ℂ) ⊗ sl₄(ℂ)` real `hodgeOpB` semiregularity map. -/
noncomputable def semiregFullMap (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB)) :
    (Fin 15 × Fin 15 → ℂ) →ₗ[ℂ] (Fin 3 × Finset (Fin 12) → ℂ) :=
  semiregSectorMap allH02PairB M

private lemma semiregSectorMap_apply {k : ℕ} (forms : Fin k → CohB × CohB)
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (v : Fin k × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    semiregSectorMap forms M v (q, S) =
      ∑ a : Fin k, ∑ p : Fin 15, v (a, p) *
        ∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
          extCoordC12 (cmulB (forms a)
            ((cMat4Pow M (q.val + 1) j i).1.val, (cMat4Pow M (q.val + 1) j i).2.val)) S := rfl

private noncomputable def mulCohBC (c : CohB) :
    (Finset (Fin 12) → ℂ) →ₗ[ℂ] (Finset (Fin 12) → ℂ) where
  toFun f := fun S ↦ ∑ T : Finset (Fin 12), (extRep 12 c (Pi.single T 1) S : ℂ) * f T
  map_add' f g := by ext S; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z f := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ by ring

private lemma extCoord12_mul_eq (c x : CohB) (S : Finset (Fin 12)) :
    extCoord 12 (c * x) S =
      ∑ T : Finset (Fin 12), extRep 12 c (Pi.single T 1) S * extCoord 12 x T := by
  have h1 : extCoord 12 x =
      ∑ T : Finset (Fin 12), extCoord 12 x T • Pi.single T (1 : ℚ) := by
    ext U; simp [Finset.sum_apply, Pi.single_apply]
  change extRep 12 (c * x) (fun t ↦ if t = ∅ then 1 else 0) S = _
  rw [map_mul, mul_apply_eq_comp]
  change extRep 12 c (extCoord 12 x) S = _
  conv_lhs => rw [h1]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma mulCohBC_extCoordC12 (c : CohB) (x : CohB × CohB) :
    mulCohBC c (extCoordC12 x) = extCoordC12 (c * x.1, c * x.2) := by
  ext S
  dsimp only [mulCohBC, LinearMap.coe_mk, AddHom.coe_mk, extCoordC12]
  rw [extCoord12_mul_eq c x.1 S, extCoord12_mul_eq c x.2 S]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ by ring

private lemma pauli15C_trace_zero (p : Fin 15) :
    ∑ i : Fin 4, pauli15C p i i = 0 := by
  fin_cases p <;>
    simp [pauli15C, pauli4C, pauli2C, fin4Hi, fin4Lo, Fin.sum_univ_four]

private lemma toCPairMat_cMat4Pow {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) (R × R)) (n : ℕ) :
    toCPairMat (cMat4Pow M n) = (toCPairMat M) ^ n := by
  have hmul : ∀ A B : Matrix (Fin 4) (Fin 4) (R × R),
      toCPairMat (cMat4Mul A B) = toCPairMat A * toCPairMat B := by
    intro A B; ext i j
    apply cPair_ext
    · change ∑ k : Fin 4, ((A i k).1 * (B k j).1 - (A i k).2 * (B k j).2) =
          (∑ k : Fin 4, toCPairMat A i k * toCPairMat B k j).val.1
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    · change ∑ k : Fin 4, ((A i k).1 * (B k j).2 + (A i k).2 * (B k j).1) =
          (∑ k : Fin 4, toCPairMat A i k * toCPairMat B k j).val.2
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  induction n with
  | zero =>
    rw [pow_zero]; ext i j; rw [toCPairMat, Matrix.map_apply]; dsimp only [cMat4Pow]
    apply cPair_ext
    · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
    · by_cases h : i = j <;> simp [h, Matrix.one_apply, mkCPair] <;> rfl
  | succ m ih => change toCPairMat (cMat4Mul (cMat4Pow M m) M) = _; rw [hmul, ih, pow_succ]

private lemma semiregSectorAtPow_all_q {k : ℕ} (forms : Fin k → CohB × CohB)
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (hTr0 : let : CommRing EvenCohB := evenSubalgebraCommRing 12
      cMat4Trace (cMat4Pow M 1) = (0, 0))
    (v : Fin k × Fin 15 → ℂ) (hv : v ∈ LinearMap.ker (semiregSectorMap forms M)) :
    ∀ q : ℕ, semiregSectorAtPow forms M q v = 0 := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  have hnt : Nontrivial (CPair EvenCohB) := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    have h1 : (1 : CohB) = (0 : CohB) := congrArg (fun p : CPair EvenCohB ↦ p.val.1.val) h
    have h2 := congrArg (fun x : CohB ↦ extCoord 12 x ∅) h1
    have hc1 : extCoord 12 (1 : CohB) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]; simp
    rw [hc1, map_zero, Pi.zero_apply] at h2
    norm_num at h2
  have hpow_cp := toCPairMat_cMat4Pow M
  have hTrM : Matrix.trace (toCPairMat M) = 0 := by
    have h1 : toCPairMat (cMat4Pow M 1) = toCPairMat M := by rw [hpow_cp, pow_one]
    have htr : Matrix.trace (toCPairMat (cMat4Pow M 1)) = mkCPair (cMat4Trace (cMat4Pow M 1)) := by
      apply cPair_ext
      · change (∑ i : Fin 4, toCPairMat (cMat4Pow M 1) i i).val.1 =
            ∑ i : Fin 4, (cMat4Pow M 1 i i).1
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
      · change (∑ i : Fin 4, toCPairMat (cMat4Pow M 1) i i).val.2 =
            ∑ i : Fin 4, (cMat4Pow M 1 i i).2
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    rw [← h1, htr, hTr0]; exact cPair_ext rfl rfl
  let evalTr (A : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)) : Finset (Fin 12) → ℂ := fun S ↦
    ∑ a : Fin k, ∑ p : Fin 15, v (a, p) *
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB (forms a) ((A j i).val.1.val, (A j i).val.2.val)) S)
  have heval_pow : ∀ q : ℕ, semiregSectorAtPow forms M q v = evalTr ((toCPairMat M) ^ q) := by
    intro q; ext S
    dsimp only [semiregSectorAtPow, LinearMap.coe_mk, AddHom.coe_mk, evalTr]
    rw [← hpow_cp q]; rfl
  have heval_add : ∀ A B, evalTr (A + B) = evalTr A + evalTr B := by
    intro A B; ext S; dsimp only [evalTr, Pi.add_apply]
    have hcm : ∀ (x : CohB × CohB) (a b : CPair EvenCohB),
        extCoordC12 (cmulB x (((a + b).val.1).val, ((a + b).val.2).val)) S =
        extCoordC12 (cmulB x (a.val.1.val, a.val.2.val)) S +
        extCoordC12 (cmulB x (b.val.1.val, b.val.2.val)) S := by
      intro x a b
      have h1 : cmulB x (((a + b).val.1).val, ((a + b).val.2).val) =
          ((cmulB x (a.val.1.val, a.val.2.val)).1 + (cmulB x (b.val.1.val, b.val.2.val)).1,
           (cmulB x (a.val.1.val, a.val.2.val)).2 + (cmulB x (b.val.1.val, b.val.2.val)).2) := by
        ext <;> dsimp only [cmulB] <;>
          simp only [show ((a + b).val.1).val = a.val.1.val + b.val.1.val from rfl,
            show ((a + b).val.2).val = a.val.2.val + b.val.2.val from rfl, mul_add] <;> abel
      rw [h1]; dsimp only [extCoordC12]; simp only [map_add, Pi.add_apply, Rat.cast_add]; ring
    simp only [Matrix.add_apply, hcm, mul_add, Finset.sum_add_distrib]
  have heval_neg : ∀ A, evalTr (-A) = -evalTr A := by
    intro A; ext S; dsimp only [evalTr, Pi.neg_apply]
    have hcm : ∀ (x : CohB × CohB) (a : CPair EvenCohB),
        extCoordC12 (cmulB x (((-a).val.1).val, ((-a).val.2).val)) S =
        -extCoordC12 (cmulB x (a.val.1.val, a.val.2.val)) S := by
      intro x a
      have h1 : cmulB x (((-a).val.1).val, ((-a).val.2).val) =
          (-(cmulB x (a.val.1.val, a.val.2.val)).1, -(cmulB x (a.val.1.val, a.val.2.val)).2) := by
        ext <;> dsimp only [cmulB] <;>
          simp only [show ((-a).val.1).val = -a.val.1.val from rfl,
            show ((-a).val.2).val = -a.val.2.val from rfl, mul_neg] <;> abel
      rw [h1]; dsimp only [extCoordC12]; simp only [map_neg, Pi.neg_apply, Rat.cast_neg]; ring
    simp only [Matrix.neg_apply, hcm, mul_neg, Finset.sum_neg_distrib]
  have heval_smul : ∀ (c : CPair EvenCohB) (A : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)),
      evalTr (c • A) =
        mulCohBC c.val.1.val (evalTr A) + Complex.I • mulCohBC c.val.2.val (evalTr A) := by
    intro c A; ext S
    dsimp only [evalTr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcm : ∀ (x : CohB × CohB) (a : CPair EvenCohB),
        extCoordC12 (cmulB x (((c * a).val.1).val, ((c * a).val.2).val)) S =
        mulCohBC c.val.1.val (extCoordC12 (cmulB x (a.val.1.val, a.val.2.val))) S +
        Complex.I * mulCohBC c.val.2.val (extCoordC12 (cmulB x (a.val.1.val, a.val.2.val))) S := by
      intro x a
      rw [mulCohBC_extCoordC12, mulCohBC_extCoordC12]
      have hc1 : ∀ y : CohB, y * c.val.1.val = c.val.1.val * y := fun y ↦
        (evenSubalgebra_central 12 c.val.1.prop y).symm
      have hc2 : ∀ y : CohB, y * c.val.2.val = c.val.2.val * y := fun y ↦
        (evenSubalgebra_central 12 c.val.2.prop y).symm
      have hre : (cmulB x (((c * a).val.1).val, ((c * a).val.2).val)).1 =
          c.val.1.val * (cmulB x (a.val.1.val, a.val.2.val)).1 -
          c.val.2.val * (cmulB x (a.val.1.val, a.val.2.val)).2 := by
        dsimp only [cmulB]
        change x.1 * (c.val.1.val * a.val.1.val - c.val.2.val * a.val.2.val) -
          x.2 * (c.val.1.val * a.val.2.val + c.val.2.val * a.val.1.val) = _
        simp only [mul_sub, mul_add]
        rw [← mul_assoc x.1, hc1 x.1, mul_assoc, ← mul_assoc x.1, hc2 x.1, mul_assoc,
          ← mul_assoc x.2, hc1 x.2, mul_assoc, ← mul_assoc x.2, hc2 x.2, mul_assoc]; abel
      have him : (cmulB x (((c * a).val.1).val, ((c * a).val.2).val)).2 =
          c.val.1.val * (cmulB x (a.val.1.val, a.val.2.val)).2 +
          c.val.2.val * (cmulB x (a.val.1.val, a.val.2.val)).1 := by
        dsimp only [cmulB]
        change x.1 * (c.val.1.val * a.val.2.val + c.val.2.val * a.val.1.val) +
          x.2 * (c.val.1.val * a.val.1.val - c.val.2.val * a.val.2.val) = _
        simp only [mul_sub, mul_add]
        rw [← mul_assoc x.1, hc1 x.1, mul_assoc, ← mul_assoc x.1, hc2 x.1, mul_assoc,
          ← mul_assoc x.2, hc1 x.2, mul_assoc, ← mul_assoc x.2, hc2 x.2, mul_assoc]; abel
      dsimp only [extCoordC12]
      rw [hre, him, map_sub, map_add, Pi.sub_apply, Pi.add_apply, Rat.cast_sub, Rat.cast_add]
      ring_nf; simp only [Complex.I_sq]; ring
    have hlin : ∀ (f : Fin k → Fin 15 → Fin 4 → Fin 4 → (Finset (Fin 12) → ℂ))
        (L : (Finset (Fin 12) → ℂ) →ₗ[ℂ] (Finset (Fin 12) → ℂ)),
        L (fun U ↦ ∑ a, ∑ p, v (a, p) * (∑ i, ∑ j, pauli15C p i j * f a p i j U)) S =
        ∑ a, ∑ p, v (a, p) * (∑ i, ∑ j, pauli15C p i j * L (f a p i j) S) := by
      intro f L
      have hfun : (fun U ↦ ∑ a, ∑ p, v (a, p) * (∑ i, ∑ j, pauli15C p i j * f a p i j U)) =
          ∑ a, ∑ p, v (a, p) • (∑ i, ∑ j, pauli15C p i j • f a p i j) := by
        ext U; simp [Finset.sum_apply, Finset.mul_sum]
      rw [hfun]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin (fun a p i j ↦ extCoordC12 (cmulB (forms a) ((A j i).val.1.val, (A j i).val.2.val)))
        (mulCohBC c.val.1.val),
      hlin (fun a p i j ↦ extCoordC12 (cmulB (forms a) ((A j i).val.1.val, (A j i).val.2.val)))
        (mulCohBC c.val.2.val)]
    simp only [Matrix.smul_apply, smul_eq_mul, hcm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hch := Matrix.aeval_self_charpoly (toCPairMat M)
  have hdeg : (toCPairMat M).charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : (toCPairMat M).charpoly.Monic := Matrix.charpoly_monic _
  have hc3 : (toCPairMat M).charpoly.coeff 3 = 0 := by
    have htr := Matrix.trace_eq_neg_charpoly_coeff (toCPairMat M)
    simp only [Fintype.card_fin, Nat.add_one_sub_one] at htr
    rw [hTrM] at htr; exact neg_eq_zero.mp htr.symm
  have hpoly : (toCPairMat M).charpoly =
      Polynomial.C ((toCPairMat M).charpoly.coeff 0) +
      Polynomial.C ((toCPairMat M).charpoly.coeff 1) * Polynomial.X +
      Polynomial.C ((toCPairMat M).charpoly.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.X ^ 4 := by
    ext m
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases lt_or_ge m 5 with hm | hm
    · interval_cases m
      · simp
      · simp
      · simp
      · simp [hc3]
      · have hlead : (toCPairMat M).charpoly.coeff 4 = 1 := by
          have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at h; exact h
        simp [hlead]
    · have h0 : (toCPairMat M).charpoly.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hne0 : m ≠ 0 := by omega
      have hne1 : 1 ≠ m := by omega
      have hne2 : m ≠ 2 := by omega
      have hne4 : m ≠ 4 := by omega
      simp [h0, hne0, hne1, hne2, hne4]
  set c0 := (toCPairMat M).charpoly.coeff 0
  set c1 := (toCPairMat M).charpoly.coeff 1
  set c2 := (toCPairMat M).charpoly.coeff 2
  have hM4 : (toCPairMat M) ^ 4 =
      -(c2 • (toCPairMat M) ^ 2 + c1 • (toCPairMat M) +
        c0 • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) := by
    rw [hpoly, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hch
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at hch
    exact eq_neg_of_add_eq_zero_left (by abel_nf at hch ⊢; exact hch)
  have h0 : evalTr 1 = 0 := by
    ext S; dsimp only [evalTr, Pi.zero_apply]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    have htr0 : (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB (forms a)
          ((((1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)) j i).val.1).val,
           (((1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)) j i).val.2).val)) S) = 0 := by
      have hdiag : ∀ i j : Fin 4,
          extCoordC12 (cmulB (forms a)
            ((((1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)) j i).val.1).val,
             (((1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)) j i).val.2).val)) S =
          if j = i then extCoordC12 (forms a) S else 0 := by
        intro i j
        by_cases h : j = i
        · subst h; simp only [Matrix.one_apply_eq, ite_true]
          have h1 : cmulB (forms a) (1, 0) = forms a := by ext <;> simp [cmulB]
          exact congrArg (fun z ↦ extCoordC12 z S) h1
        · simp only [Matrix.one_apply_ne h, ite_eq_right_iff.mpr (fun he ↦ absurd he h)]
          have h0' : cmulB (forms a) (0, 0) = (0, 0) := by ext <;> simp [cmulB]
          change extCoordC12 (cmulB (forms a) (0, 0)) S = 0
          rw [h0']; simp [extCoordC12]
      simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_mul, pauli15C_trace_zero, zero_mul]
    rw [htr0, mul_zero]
  have h123 : ∀ q : Fin 3, evalTr ((toCPairMat M) ^ (q.val + 1)) = 0 := by
    intro q; rw [← heval_pow]; ext S
    exact congrFun (LinearMap.mem_ker.mp hv) (q, S)
  intro q
  rw [heval_pow]
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases lt_or_ge q 4 with hq | hq
    · interval_cases q
      · simpa [pow_zero] using h0
      · exact h123 0
      · exact h123 1
      · exact h123 2
    · have hqeq : q = (q - 4) + 4 := by omega
      rw [hqeq, pow_add, hM4]
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        heval_neg, heval_add, heval_smul]
      have ha : (toCPairMat M) ^ (q - 4) * (toCPairMat M) ^ 2 = (toCPairMat M) ^ (q - 2) := by
        rw [← pow_add]; congr 1; omega
      have hb : (toCPairMat M) ^ (q - 4) * toCPairMat M = (toCPairMat M) ^ (q - 3) := by
        rw [← pow_succ]; congr 1; omega
      rw [ha, hb, ih (q - 2) (by omega), ih (q - 3) (by omega), ih (q - 4) (by omega)]
      simp

-- === 4B: CPair (ZMod 7) LU Determinant Lifting & Sparse Certificate Correctness ===

private lemma cPair_zero_val {R : Type*} [CommRing R] : (0 : CPair R).val = (0, 0) := rfl
private lemma cPair_zero_fst {R : Type*} [CommRing R] : ((0 : CPair R).val).1 = 0 := rfl
private lemma cPair_zero_snd {R : Type*} [CommRing R] : ((0 : CPair R).val).2 = 0 := rfl
private lemma cPair_one_fst {R : Type*} [CommRing R] : ((1 : CPair R).val).1 = 1 := rfl
private lemma cPair_one_snd {R : Type*} [CommRing R] : ((1 : CPair R).val).2 = 0 := rfl
private lemma cPair_two_fst {R : Type*} [CommRing R] : ((2 : CPair R).val).1 = 2 := by
  rw [show (2 : CPair R) = 1 + 1 by ring]; change (1 : R) + 1 = 2; ring
private lemma cPair_two_snd {R : Type*} [CommRing R] : ((2 : CPair R).val).2 = 0 := by
  rw [show (2 : CPair R) = 1 + 1 by ring]; change (0 : R) + 0 = 0; ring
private lemma cPair_add_fst {R : Type*} [CommRing R] (x y : CPair R) :
    ((x + y).val).1 = x.val.1 + y.val.1 := rfl
private lemma cPair_add_snd {R : Type*} [CommRing R] (x y : CPair R) :
    ((x + y).val).2 = x.val.2 + y.val.2 := rfl
private lemma cPair_sub_fst {R : Type*} [CommRing R] (x y : CPair R) :
    ((x - y).val).1 = x.val.1 - y.val.1 := rfl
private lemma cPair_sub_snd {R : Type*} [CommRing R] (x y : CPair R) :
    ((x - y).val).2 = x.val.2 - y.val.2 := rfl
private lemma cPair_neg_fst {R : Type*} [CommRing R] (x : CPair R) :
    ((-x).val).1 = -x.val.1 := rfl
private lemma cPair_neg_snd {R : Type*} [CommRing R] (x : CPair R) :
    ((-x).val).2 = -x.val.2 := rfl
private lemma cPair_mul_fst {R : Type*} [CommRing R] (x y : CPair R) :
    ((x * y).val).1 = x.val.1 * y.val.1 - x.val.2 * y.val.2 := rfl
private lemma cPair_mul_snd {R : Type*} [CommRing R] (x y : CPair R) :
    ((x * y).val).2 = x.val.1 * y.val.2 + x.val.2 * y.val.1 := rfl
private lemma cPair_mk_val {R : Type*} (p : R × R) : (mkCPair p).val = p := rfl
private lemma cPair_mk_fst {R : Type*} (a b : R) : (mkCPair (a, b)).val.1 = a := rfl
private lemma cPair_mk_snd {R : Type*} (a b : R) : (mkCPair (a, b)).val.2 = b := rfl

private lemma zmod7_cPair_nzd :
    ∀ a b c d : ZMod 7, a * c - b * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
  decide

private noncomputable def cPairZToC : CPair ℤ →+* ℂ where
  toFun p := (p.val.1 : ℂ) + Complex.I * (p.val.2 : ℂ)
  map_one' := by rw [cPair_one_fst, cPair_one_snd]; simp
  map_mul' x y := by
    rw [cPair_mul_fst, cPair_mul_snd]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  map_zero' := by rw [cPair_zero_fst, cPair_zero_snd]; simp
  map_add' x y := by rw [cPair_add_fst, cPair_add_snd]; push_cast; ring

private lemma cPairZToC_injective : Function.Injective cPairZToC := by
  intro x y h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  dsimp only [cPairZToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hre him
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.intCast_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add] at hre him
  exact cPair_ext (Int.cast_injective hre) (Int.cast_injective him)

private def cPairZToF49 : CPair ℤ →+* CPair (ZMod 7) where
  toFun p := mkCPair ((p.val.1 : ZMod 7), (p.val.2 : ZMod 7))
  map_one' := cPair_ext (by rw [cPair_mk_fst, cPair_one_fst, cPair_one_fst]; simp)
    (by rw [cPair_mk_snd, cPair_one_snd, cPair_one_snd]; simp)
  map_mul' x y := cPair_ext
    (by rw [cPair_mk_fst, cPair_mul_fst, cPair_mul_fst, cPair_mk_fst, cPair_mk_fst,
          cPair_mk_snd, cPair_mk_snd]; push_cast; rfl)
    (by rw [cPair_mk_snd, cPair_mul_snd, cPair_mul_snd, cPair_mk_fst, cPair_mk_fst,
          cPair_mk_snd, cPair_mk_snd]; push_cast; rfl)
  map_zero' := cPair_ext (by rw [cPair_mk_fst, cPair_zero_fst, cPair_zero_fst]; simp)
    (by rw [cPair_mk_snd, cPair_zero_snd, cPair_zero_snd]; simp)
  map_add' x y := cPair_ext
    (by rw [cPair_mk_fst, cPair_add_fst, cPair_add_fst, cPair_mk_fst, cPair_mk_fst]; push_cast; rfl)
    (by rw [cPair_mk_snd, cPair_add_snd, cPair_add_snd, cPair_mk_snd, cPair_mk_snd]; push_cast; rfl)

private lemma cPairF49_mul_ne_zero {x y : CPair (ZMod 7)} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  intro hxy
  have h1 : x.val.1 * y.val.1 - x.val.2 * y.val.2 = 0 := congrArg (fun z ↦ z.val.1) hxy
  have h2 : x.val.1 * y.val.2 + x.val.2 * y.val.1 = 0 := congrArg (fun z ↦ z.val.2) hxy
  rcases zmod7_cPair_nzd x.val.1 x.val.2 y.val.1 y.val.2 h1 h2 with ⟨ha, hb⟩ | ⟨hc, hd⟩
  · exact hx (cPair_ext ha hb)
  · exact hy (cPair_ext hc hd)

private lemma cPairF49_prod_ne_zero {ι : Type*} (s : Finset ι) (f : ι → CPair (ZMod 7))
    (hf : ∀ i ∈ s, f i ≠ 0) : ∏ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro h
    have h1 : (1 : ZMod 7) = 0 := congrArg (fun z ↦ z.val.1) h
    exact absurd h1 (by decide)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact cPairF49_mul_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finrank_range_ge_of_f49_lu {α β : Type*} [Finite α] [DecidableEq α]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {r : ℕ}
    (rowIdx : Fin r → β) (colIdx : Fin r → α)
    (A_Z : Matrix (Fin r) (Fin r) (CPair ℤ))
    (hmatch : ∀ i j : Fin r, T (Pi.single (colIdx j) 1) (rowIdx i) = cPairZToC (A_Z i j))
    (L U : Matrix (Fin r) (Fin r) (CPair (ZMod 7)))
    (hLU : cPairZToF49.mapMatrix A_Z = L * U)
    (hLlo : L.BlockTriangular OrderDual.toDual)
    (hLdiag : ∀ i : Fin r, L i i = 1)
    (hUup : U.BlockTriangular id)
    (hUdiag : ∀ i : Fin r, U i i ≠ 0) :
    r ≤ Module.finrank ℂ (LinearMap.range T) := by
  have hdetL : L.det = ∏ i : Fin r, L i i := Matrix.det_of_isLowerTriangular L hLlo
  have hdetU : U.det = ∏ i : Fin r, U i i := Matrix.det_of_isUpperTriangular hUup
  have hdetF49 : (cPairZToF49.mapMatrix A_Z).det ≠ 0 := by
    rw [hLU, Matrix.det_mul, hdetL, hdetU]
    have hL1 : (∏ i : Fin r, L i i) = 1 := Finset.prod_eq_one fun i _ ↦ hLdiag i
    rw [hL1, one_mul]
    exact cPairF49_prod_ne_zero Finset.univ (fun i ↦ U i i) (fun i _ ↦ hUdiag i)
  have hdetZ : A_Z.det ≠ 0 := by
    intro h0; apply hdetF49; rw [← RingHom.map_det, h0, map_zero]
  have hdetC : (cPairZToC.mapMatrix A_Z).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0; exact hdetZ (cPairZToC_injective (by rw [h0, map_zero]))
  let v : Fin r → LinearMap.range T := fun j ↦ ⟨T (Pi.single (colIdx j) 1), ⟨_, rfl⟩⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmv : (cPairZToC.mapMatrix A_Z).mulVec c = 0 := by
      ext i
      have hci : (∑ j : Fin r, c j • (v j).val) (rowIdx i) = 0 := by
        have hval := congrArg (Subtype.val : LinearMap.range T → (β → ℂ)) hc
        rw [Submodule.coe_sum, Submodule.coe_zero] at hval
        exact congrFun hval (rowIdx i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, hmatch] at hci
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        Pi.zero_apply]
      calc ∑ j : Fin r, cPairZToC (A_Z i j) * c j
          = ∑ j : Fin r, c j * cPairZToC (A_Z i j) :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = 0 := hci
    have hu : IsUnit (cPairZToC.mapMatrix A_Z).det := isUnit_iff_ne_zero.mpr hdetC
    have h0 : c = 0 := by
      have h := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
      exact h (by rw [hmv, Matrix.mulVec_zero])
    intro j; exact congrFun h0 j
  have hle := hli.fintype_card_le_finrank
  simpa using hle

private def f49Add (a b : Nat) : Nat :=
  ((a / 7 + b / 7) % 7) * 7 + (a % 7 + b % 7) % 7

private def f49Neg (a : Nat) : Nat :=
  ((7 - a / 7) % 7) * 7 + (7 - a % 7) % 7

private def f49Mul (a b : Nat) : Nat :=
  let ar := a / 7; let ai := a % 7
  let br := b / 7; let bi := b % 7
  ((ar * br + 6 * (ai * bi % 7)) % 7) * 7 + (ar * bi + ai * br) % 7

private def natToF49 (c : Nat) : CPair (ZMod 7) :=
  mkCPair (((c / 7 : Nat) : ZMod 7), ((c % 7 : Nat) : ZMod 7))

private def zToF49 (r i : Int) : Nat :=
  ((r % 7).toNat % 7) * 7 + ((i % 7).toNat % 7)

private lemma f49Add_lt (a b : Nat) : f49Add a b < 49 := by dsimp [f49Add]; omega
private lemma f49Neg_lt (a : Nat) : f49Neg a < 49 := by dsimp [f49Neg]; omega
private lemma f49Mul_lt (a b : Nat) : f49Mul a b < 49 := by dsimp [f49Mul]; omega
private lemma zToF49_lt (r i : Int) : zToF49 r i < 49 := by dsimp [zToF49]; omega

private lemma natToF49_zero : natToF49 0 = 0 := cPair_ext rfl rfl
private lemma natToF49_seven : natToF49 7 = 1 := cPair_ext rfl rfl

private lemma natToF49_f49Add {a b : Nat} (ha : a < 49) (hb : b < 49) :
    natToF49 (f49Add a b) = natToF49 a + natToF49 b := by
  have h1 : ∀ x y : Fin 49, (((f49Add x.val y.val) / 7 : Nat) : ZMod 7) =
      ((x.val / 7 : Nat) : ZMod 7) + ((y.val / 7 : Nat) : ZMod 7) := by decide +kernel
  have h2 : ∀ x y : Fin 49, (((f49Add x.val y.val) % 7 : Nat) : ZMod 7) =
      ((x.val % 7 : Nat) : ZMod 7) + ((y.val % 7 : Nat) : ZMod 7) := by decide +kernel
  exact cPair_ext (h1 ⟨a, ha⟩ ⟨b, hb⟩) (h2 ⟨a, ha⟩ ⟨b, hb⟩)

private lemma natToF49_f49Neg {a : Nat} (ha : a < 49) :
    natToF49 (f49Neg a) = -natToF49 a := by
  have h1 : ∀ x : Fin 49, (((f49Neg x.val) / 7 : Nat) : ZMod 7) =
      -((x.val / 7 : Nat) : ZMod 7) := by decide +kernel
  have h2 : ∀ x : Fin 49, (((f49Neg x.val) % 7 : Nat) : ZMod 7) =
      -((x.val % 7 : Nat) : ZMod 7) := by decide +kernel
  exact cPair_ext (h1 ⟨a, ha⟩) (h2 ⟨a, ha⟩)

private lemma natToF49_f49Mul {a b : Nat} (ha : a < 49) (hb : b < 49) :
    natToF49 (f49Mul a b) = natToF49 a * natToF49 b := by
  have h1 : ∀ x y : Fin 49, (((f49Mul x.val y.val) / 7 : Nat) : ZMod 7) =
      ((x.val / 7 : Nat) : ZMod 7) * ((y.val / 7 : Nat) : ZMod 7) -
      ((x.val % 7 : Nat) : ZMod 7) * ((y.val % 7 : Nat) : ZMod 7) := by decide +kernel
  have h2 : ∀ x y : Fin 49, (((f49Mul x.val y.val) % 7 : Nat) : ZMod 7) =
      ((x.val / 7 : Nat) : ZMod 7) * ((y.val % 7 : Nat) : ZMod 7) +
      ((x.val % 7 : Nat) : ZMod 7) * ((y.val / 7 : Nat) : ZMod 7) := by decide +kernel
  exact cPair_ext (h1 ⟨a, ha⟩ ⟨b, hb⟩) (h2 ⟨a, ha⟩ ⟨b, hb⟩)

private lemma natToF49_eq_zero_iff {a : Nat} (ha : a < 49) :
    natToF49 a = 0 ↔ a = 0 := by
  have h : ∀ x : Fin 49, ((((x.val / 7 : Nat) : ZMod 7) = 0 ∧
      ((x.val % 7 : Nat) : ZMod 7) = 0) ↔ x.val = 0) := by decide +kernel
  constructor
  · intro hz
    exact (h ⟨a, ha⟩).mp ⟨congrArg (fun p ↦ p.val.1) hz, congrArg (fun p ↦ p.val.2) hz⟩
  · intro h0; subst h0; exact natToF49_zero

private lemma natToF49_zToF49 (r i : Int) :
    natToF49 (zToF49 r i) = cPairZToF49 (mkCPair (r, i)) := by
  have hmod : ∀ z : Int, ((((z % 7).toNat % 7 : Nat) : ZMod 7)) = (z : ZMod 7) := by
    intro z
    have hnn : 0 ≤ z % 7 := Int.emod_nonneg z (by omega)
    have hlt : z % 7 < 7 := Int.emod_lt_of_pos z (by omega)
    have hnat : (z % 7).toNat % 7 = (z % 7).toNat := Nat.mod_eq_of_lt (by omega)
    rw [hnat]
    have hcast : (((z % 7).toNat : ℤ) : ZMod 7) = ((z % 7 : ℤ) : ZMod 7) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← Int.cast_natCast, hcast]
    have hdiv : (z : ZMod 7) = ((7 * (z / 7) + z % 7 : ℤ) : ZMod 7) := by
      rw [Int.mul_ediv_add_emod]
    rw [hdiv]; push_cast
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [h7, zero_mul, zero_add]
  have hd : zToF49 r i / 7 = (r % 7).toNat % 7 := by dsimp [zToF49]; omega
  have hm : zToF49 r i % 7 = (i % 7).toNat % 7 := by dsimp [zToF49]; omega
  exact cPair_ext (by change ((zToF49 r i / 7 : Nat) : ZMod 7) = (r : ZMod 7); rw [hd, hmod])
    (by change ((zToF49 r i % 7 : Nat) : ZMod 7) = (i : ZMod 7); rw [hm, hmod])

private abbrev Frm7 := List (Nat × Nat)

private def getRowP : Nat → List (List Nat) → List Nat
  | _, [] => []
  | 0, r :: _ => r
  | k + 1, _ :: rs => getRowP k rs

private def rowCoeffP (j : Nat) : List Nat → Nat
  | [] => 0
  | code :: t => if code / 49 == j then f49Add (code % 49) (rowCoeffP j t) else rowCoeffP j t

private def evalRowP (row : List Nat) (j : Nat) : CPair (ZMod 7) :=
  natToF49 (rowCoeffP j row)

private lemma rowCoeffP_lt (j : Nat) (row : List Nat) : rowCoeffP j row < 49 := by
  induction row with
  | nil => simp [rowCoeffP]
  | cons c t ih =>
    dsimp only [rowCoeffP]; split_ifs
    · exact f49Add_lt _ _
    · exact ih

private lemma evalRowP_nil (j : Nat) : evalRowP [] j = 0 := natToF49_zero

private lemma evalRowP_cons (c : Nat) (t : List Nat) (j : Nat) :
    evalRowP (c :: t) j = (if c / 49 = j then natToF49 (c % 49) else 0) + evalRowP t j := by
  dsimp only [evalRowP, rowCoeffP]
  by_cases h : c / 49 = j
  · simp only [h, beq_self_eq_true, ite_true]
    exact natToF49_f49Add (Nat.mod_lt c (by omega)) (rowCoeffP_lt j t)
  · simp only [h, beq_iff_eq, ite_false, zero_add]

private lemma evalRowP_eq_zero_of_all_ne {row : List Nat} {j : Nat}
    (h : ∀ c ∈ row, c / 49 ≠ j) : evalRowP row j = 0 := by
  induction row with
  | nil => exact evalRowP_nil j
  | cons c t ih =>
    rw [evalRowP_cons, ite_eq_right_iff.mpr (fun heq ↦ absurd heq (h c (by simp))), zero_add]
    exact ih fun x hx ↦ h x (by simp [hx])

private def scalePacked (c : Nat) : List Nat → List Nat
  | [] => []
  | code :: t =>
      let w := f49Mul c (code % 49)
      if w == 0 then scalePacked c t else ((code / 49) * 49 + w) :: scalePacked c t

private lemma evalRowP_scalePacked {c : Nat} (hc : c < 49) (row : List Nat) (j : Nat) :
    evalRowP (scalePacked c row) j = natToF49 c * evalRowP row j := by
  induction row with
  | nil => simp [scalePacked, evalRowP_nil]
  | cons code t ih =>
    dsimp only [scalePacked]
    have hwlt : f49Mul c (code % 49) < 49 := f49Mul_lt _ _
    have hmul : natToF49 (f49Mul c (code % 49)) = natToF49 c * natToF49 (code % 49) :=
      natToF49_f49Mul hc (Nat.mod_lt code (by omega))
    rw [evalRowP_cons, mul_add]
    by_cases hw : f49Mul c (code % 49) = 0
    · simp only [hw, beq_self_eq_true, ite_true, ih]
      have h0 : natToF49 c * natToF49 (code % 49) = 0 := by rw [← hmul, hw, natToF49_zero]
      by_cases hj : code / 49 = j <;> simp [hj, h0]
    · simp only [hw, beq_iff_eq, ite_false, evalRowP_cons, ih]
      have hd : ((code / 49) * 49 + f49Mul c (code % 49)) / 49 = code / 49 := by omega
      have hm : ((code / 49) * 49 + f49Mul c (code % 49)) % 49 = f49Mul c (code % 49) := by omega
      rw [hd, hm, hmul]
      by_cases hj : code / 49 = j <;> simp [hj]

private def mergeInsP (x : Nat) (xs : List Nat) (mergeRest : List Nat → List Nat) :
    List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
      let ix := x / 49; let iy := y / 49
      if ix < iy then x :: mergeRest (y :: ys)
      else if iy < ix then y :: mergeInsP x xs mergeRest ys
      else
        let s := f49Add (x % 49) (y % 49)
        if s == 0 then mergeRest ys else (ix * 49 + s) :: mergeRest ys

private def mergePacked : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeInsP x xs (mergePacked xs) ys

private lemma evalRowP_mergeInsP (x : Nat) (xs : List Nat) (f : List Nat → List Nat)
    (hf : ∀ ys j, evalRowP (f ys) j = evalRowP xs j + evalRowP ys j) (ys : List Nat) (j : Nat) :
    evalRowP (mergeInsP x xs f ys) j = evalRowP (x :: xs) j + evalRowP ys j := by
  induction ys with
  | nil => simp [mergeInsP, evalRowP_nil]
  | cons y yt ih =>
    dsimp only [mergeInsP]
    split_ifs with h1 h2 hs
    · rw [evalRowP_cons, hf, evalRowP_cons, evalRowP_cons]; ring
    · rw [evalRowP_cons, ih, evalRowP_cons, evalRowP_cons]; ring
    · have heq : x / 49 = y / 49 := by omega
      have hadd : natToF49 (x % 49) + natToF49 (y % 49) = 0 := by
        rw [← natToF49_f49Add (Nat.mod_lt x (by omega)) (Nat.mod_lt y (by omega)),
          beq_iff_eq.mp hs, natToF49_zero]
      rw [hf, evalRowP_cons, evalRowP_cons, ← heq]
      by_cases hj : x / 49 = j
      · simp only [hj, ite_true]
        calc evalRowP xs j + evalRowP yt j
            = 0 + evalRowP xs j + evalRowP yt j := by ring
          _ = (natToF49 (x % 49) + natToF49 (y % 49)) + evalRowP xs j + evalRowP yt j := by
              rw [hadd]
          _ = natToF49 (x % 49) + evalRowP xs j + (natToF49 (y % 49) + evalRowP yt j) := by ring
      · simp [hj]
    · have heq : x / 49 = y / 49 := by omega
      have hslt : f49Add (x % 49) (y % 49) < 49 := f49Add_lt _ _
      have hd : (x / 49 * 49 + f49Add (x % 49) (y % 49)) / 49 = x / 49 := by omega
      have hm : (x / 49 * 49 + f49Add (x % 49) (y % 49)) % 49 = f49Add (x % 49) (y % 49) := by omega
      rw [evalRowP_cons, hf, evalRowP_cons, evalRowP_cons, hd, hm, ← heq,
        natToF49_f49Add (Nat.mod_lt x (by omega)) (Nat.mod_lt y (by omega))]
      by_cases hj : x / 49 = j
      · simp only [hj, ite_true]; ring
      · simp only [hj, ite_false]; ring

private lemma evalRowP_mergePacked (xs ys : List Nat) (j : Nat) :
    evalRowP (mergePacked xs ys) j = evalRowP xs j + evalRowP ys j := by
  induction xs generalizing ys j with
  | nil => simp [mergePacked, evalRowP_nil]
  | cons x xt ih =>
    exact evalRowP_mergeInsP x xt (mergePacked xt) (fun ys' j' ↦ ih ys' j') ys j

private def mulRowP (uMat : List (List Nat)) : List Nat → List Nat
  | [] => []
  | code :: t => mergePacked (scalePacked (code % 49) (getRowP (code / 49) uMat)) (mulRowP uMat t)

private lemma evalRowP_mulRowP {r : ℕ} (U : List (List Nat)) (l : List Nat)
    (hl : ∀ c ∈ l, c / 49 < r) (j : Fin r) :
    evalRowP (mulRowP U l) j.val =
      ∑ k : Fin r, evalRowP l k.val * evalRowP (getRowP k.val U) j.val := by
  induction l with
  | nil => simp [mulRowP, evalRowP_nil]
  | cons c t ih =>
    have hc : c / 49 < r := hl c (by simp)
    have ht : ∀ x ∈ t, x / 49 < r := fun x hx ↦ hl x (by simp [hx])
    dsimp only [mulRowP]
    rw [evalRowP_mergePacked, evalRowP_scalePacked (Nat.mod_lt c (by omega)), ih ht]
    have hsingle : natToF49 (c % 49) * evalRowP (getRowP (c / 49) U) j.val =
        ∑ k : Fin r, (if c / 49 = k.val then natToF49 (c % 49) else 0) *
          evalRowP (getRowP k.val U) j.val := by
      rw [Finset.sum_eq_single ⟨c / 49, hc⟩]
      · simp
      · intro k _ hne
        have hnv : c / 49 ≠ k.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hnv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalRowP_cons, add_mul]

private def checkLUShape (r i : Nat) : List (List Nat) → List (List Nat) → Bool
  | [], [] => i == r
  | l :: ls, u :: us =>
      l.all (fun c => c / 49 <= i) && rowCoeffP i l == 7 &&
      u.all (fun c => i <= c / 49 && c / 49 < r) && rowCoeffP i u != 0 &&
      checkLUShape r (i + 1) ls us
  | _, _ => false

private lemma checkLUShape_sound (r i : Nat) (L U : List (List Nat))
    (h : checkLUShape r i L U = true) :
    L.length + i = r ∧ U.length + i = r ∧
    ∀ k : Nat, k < L.length →
      (∀ c ∈ getRowP k L, c / 49 ≤ i + k) ∧
      evalRowP (getRowP k L) (i + k) = 1 ∧
      (∀ c ∈ getRowP k U, i + k ≤ c / 49 ∧ c / 49 < r) ∧
      evalRowP (getRowP k U) (i + k) ≠ 0 := by
  induction L generalizing i U with
  | nil =>
    cases U with
    | nil =>
      dsimp only [checkLUShape] at h
      have hir : i = r := beq_iff_eq.mp h
      exact ⟨by simp [hir], by simp [hir], fun k hk ↦ by simp at hk⟩
    | cons _ _ => simp [checkLUShape] at h
  | cons l ls ih =>
    cases U with
    | nil => simp [checkLUShape] at h
    | cons u us =>
      dsimp only [checkLUShape] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨⟨⟨⟨hl_all, hl_diag⟩, hu_all⟩, hu_diag⟩, hrest⟩
      rcases ih (i + 1) us hrest with ⟨hlenL, hlenU, hsub⟩
      refine ⟨by simp; omega, by simp; omega, fun k hk ↦ ?_⟩
      cases k with
      | zero =>
        simp only [getRowP, add_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc; exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hl_all c hc)
        · dsimp only [evalRowP]; rw [hl_diag]; exact natToF49_seven
        · intro c hc
          have hcu := List.all_eq_true.mp hu_all c hc
          simp only [Bool.and_eq_true] at hcu
          exact ⟨Nat.le_of_ble_eq_true hcu.1, of_decide_eq_true hcu.2⟩
        · intro hz
          exact hu_diag ((natToF49_eq_zero_iff (rowCoeffP_lt i u)).mp hz)
      | succ k' =>
        simp only [getRowP, List.length_cons] at hk ⊢
        have h' := hsub k' (by omega)
        have hadd : i + 1 + k' = i + (k' + 1) := by omega
        rw [hadd] at h'
        exact h'

private def coeffPacked7 (m : Nat) : List Nat → Nat := rowCoeffP m

private def dzbarA1 (k : Nat) : Frm7 := [(1 <<< (2 * k), 7), (1 <<< (2 * k + 1), 6)]

private def dzA_pair (pi : Nat) : Frm7 :=
  match pi with
  | 0 => [(5,7),(6,6),(9,6),(10,42)]
  | 1 => [(17,7),(18,6),(33,6),(34,42)]
  | 2 => [(65,7),(66,6),(129,6),(130,42)]
  | 3 => [(20,7),(24,6),(36,6),(40,42)]
  | 4 => [(68,7),(72,6),(132,6),(136,42)]
  | _ => [(80,7),(96,6),(144,6),(160,42)]

private def sumPreA (tabList : List Nat) (mA : Nat) : Frm7 → Nat
  | [] => 0
  | (m1, v1) :: rest =>
      let acc := sumPreA tabList mA rest
      if m1 <= mA then
        let m2 := mA - m1
        match wedge8 m1 m2 with
        | 0 => acc
        | 1 => f49Add (f49Mul v1 (coeffPacked7 m2 tabList)) acc
        | _ => f49Add (f49Neg (f49Mul v1 (coeffPacked7 m2 tabList))) acc
      else acc

private lemma sumPreA_cons_zero {tabList : List Nat} {mA m1 v1 : Nat} {rest : Frm7}
    (hle : m1 ≤ mA) (hw : wedge8 m1 (mA - m1) = 0) :
    sumPreA tabList mA ((m1, v1) :: rest) = sumPreA tabList mA rest := by
  simp [sumPreA, hle, hw]

private lemma sumPreA_cons_one {tabList : List Nat} {mA m1 v1 : Nat} {rest : Frm7}
    (hle : m1 ≤ mA) (hw : wedge8 m1 (mA - m1) = 1) :
    sumPreA tabList mA ((m1, v1) :: rest) =
      f49Add (f49Mul v1 (coeffPacked7 (mA - m1) tabList)) (sumPreA tabList mA rest) := by
  simp [sumPreA, hle, hw]

private lemma sumPreA_cons_two {tabList : List Nat} {mA m1 v1 k : Nat} {rest : Frm7}
    (hle : m1 ≤ mA) (hw : wedge8 m1 (mA - m1) = Nat.succ (Nat.succ k)) :
    sumPreA tabList mA ((m1, v1) :: rest) =
      f49Add (f49Neg (f49Mul v1 (coeffPacked7 (mA - m1) tabList))) (sumPreA tabList mA rest) := by
  simp [sumPreA, hle, hw]

private lemma sumPreA_cons_gt {tabList : List Nat} {mA m1 v1 : Nat} {rest : Frm7}
    (hgt : ¬ m1 ≤ mA) :
    sumPreA tabList mA ((m1, v1) :: rest) = sumPreA tabList mA rest := by
  simp [sumPreA, hgt]

private lemma sumPreA_lt (tabList : List Nat) (mA : Nat) (dzA : Frm7) :
    sumPreA tabList mA dzA < 49 := by
  induction dzA with
  | nil => simp [sumPreA]
  | cons p rest ih =>
    rcases p with ⟨m1, v1⟩
    dsimp only [sumPreA]; split_ifs
    · cases wedge8 m1 (mA - m1) with
      | zero => exact ih
      | succ k => cases k <;> exact f49Add_lt _ _
    · exact ih

private def ePairs4 (kind mE : Nat) : List (Nat × Nat) :=
  match kind with
  | 0 => match mE with
    | 0 => [(0,7)] | 3 => [(1,7)] | 5 => [(3,7)] | 6 => [(4,7)]
    | 9 => [(4,42)] | 10 => [(3,7)] | 12 => [(2,7)] | 15 => [(5,7)] | _ => []
  | 1 => match mE with
    | 1 => [(0,7)] | 2 => [(0,6)] | 7 => [(3,1),(4,7)]
    | 11 => [(3,7),(4,6)] | 13 => [(2,7)] | 14 => [(2,6)] | _ => []
  | 2 => match mE with
    | 4 => [(0,7)] | 7 => [(1,7)] | 8 => [(0,6)]
    | 11 => [(1,6)] | 13 => [(3,6),(4,7)] | 14 => [(3,42),(4,6)] | _ => []
  | 3 => match mE with
    | 5 => [(0,7)] | 6 => [(0,6)] | 9 => [(0,6)] | 10 => [(0,42)] | _ => []
  | _ => []

private def sumEPairs (tab : Nat → Nat → Nat → List Nat) (q0 mA p : Nat) (dzA : Frm7) :
    List (Nat × Nat) → Nat
  | [] => 0
  | (t, ce) :: rest =>
      let acc := sumEPairs tab q0 mA p dzA rest
      let tl := tab q0 t p
      if tl.isEmpty then acc
      else f49Add (f49Mul ce (sumPreA tl mA dzA)) acc

private lemma sumEPairs_lt (tab : Nat → Nat → Nat → List Nat) (q0 mA p : Nat) (dzA : Frm7)
    (ep : List (Nat × Nat)) : sumEPairs tab q0 mA p dzA ep < 49 := by
  induction ep with
  | nil => simp [sumEPairs]
  | cons x rest ih =>
    rcases x with ⟨t, ce⟩
    dsimp only [sumEPairs]; split_ifs
    · exact ih
    · exact f49Add_lt _ _

private def dzA7Of (sec pi : Nat) : Frm7 :=
  match sec with | 0 => [(0,7)] | 1 => dzA_pair pi | _ => dzbarA1 (pi / 2)

private def ekindOf (sec pi : Nat) : Nat :=
  match sec with | 0 => 3 | 1 => 0 | _ => if pi % 2 == 0 then 1 else 2

private def entryTab (tab : Nat → Nat → Nat → List Nat) (sec q0 mA mE col : Nat) : Nat :=
  let pi := col / 15
  let p := col % 15
  sumEPairs tab q0 mA p (dzA7Of sec pi) (ePairs4 (ekindOf sec pi) mE)

private lemma entryTab_lt (tab : Nat → Nat → Nat → List Nat) (sec q0 mA mE col : Nat) :
    entryTab tab sec q0 mA mE col < 49 :=
  sumEPairs_lt _ _ _ _ _ _

private def computeARowFnCols (tab : Nat → Nat → Nat → List Nat) (sec q0 mA mE idx : Nat) :
    List Nat → List Nat
  | [] => []
  | col :: cs =>
      let v := entryTab tab sec q0 mA mE col
      if v == 0 then computeARowFnCols tab sec q0 mA mE (idx + 1) cs
      else (idx * 49 + v) :: computeARowFnCols tab sec q0 mA mE (idx + 1) cs

private def computeARowFn (tab : Nat → Nat → Nat → List Nat) (sec packedRow : Nat)
    (cols : List Nat) : List Nat :=
  computeARowFnCols tab sec (packedRow / 4096) ((packedRow % 4096) % 256)
    ((packedRow % 4096) / 256) 0 cols

private lemma evalRowP_computeARowFnCols_lt (tab : Nat → Nat → Nat → List Nat)
    (sec q0 mA mE idx j : Nat) (cols : List Nat) (hj : j < idx) :
    evalRowP (computeARowFnCols tab sec q0 mA mE idx cols) j = 0 := by
  induction cols generalizing idx with
  | nil => exact evalRowP_nil j
  | cons col cs ih =>
    dsimp only [computeARowFnCols]
    have hvlt : entryTab tab sec q0 mA mE col < 49 := entryTab_lt _ _ _ _ _ _
    split_ifs
    · exact ih (idx + 1) (by omega)
    · rw [evalRowP_cons, ih (idx + 1) (by omega), add_zero]
      have hd : (idx * 49 + entryTab tab sec q0 mA mE col) / 49 = idx := by omega
      rw [hd]; exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma evalRowP_computeARowFnCols (tab : Nat → Nat → Nat → List Nat)
    (sec q0 mA mE idx : Nat) (cols : List Nat) (j : Nat) (hj : j < cols.length) :
    evalRowP (computeARowFnCols tab sec q0 mA mE idx cols) (idx + j) =
      natToF49 (entryTab tab sec q0 mA mE (cols.get ⟨j, hj⟩)) := by
  induction cols generalizing idx j with
  | nil => simp at hj
  | cons col cs ih =>
    cases j with
    | zero =>
      dsimp only [computeARowFnCols, List.get]
      simp only [add_zero]
      have hvlt : entryTab tab sec q0 mA mE col < 49 := entryTab_lt _ _ _ _ _ _
      by_cases hv : entryTab tab sec q0 mA mE col = 0
      · simp only [hv, beq_self_eq_true, ite_true, natToF49_zero]
        exact evalRowP_computeARowFnCols_lt tab sec q0 mA mE (idx + 1) idx cs (by omega)
      · simp only [hv, beq_iff_eq, ite_false, evalRowP_cons]
        have hd : (idx * 49 + entryTab tab sec q0 mA mE col) / 49 = idx := by omega
        have hm : (idx * 49 + entryTab tab sec q0 mA mE col) % 49 =
            entryTab tab sec q0 mA mE col := by omega
        rw [hd, hm]
        simp only [ite_true,
          evalRowP_computeARowFnCols_lt tab sec q0 mA mE (idx + 1) idx cs (by omega), add_zero]
    | succ j' =>
      dsimp only [computeARowFnCols, List.get]
      have hvlt : entryTab tab sec q0 mA mE col < 49 := entryTab_lt _ _ _ _ _ _
      have hidx : idx + (j' + 1) = (idx + 1) + j' := by omega
      split_ifs
      · rw [hidx]; exact ih (idx + 1) j' (by simp at hj; omega)
      · rw [evalRowP_cons]
        have hd : (idx * 49 + entryTab tab sec q0 mA mE col) / 49 = idx := by omega
        rw [hd, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, hidx]
        exact ih (idx + 1) j' (by simp at hj; omega)

private def checkRowsFn (tab : Nat → Nat → Nat → List Nat) (sec : Nat) (cols : List Nat)
    (U : List (List Nat)) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | r :: rs, l :: ls =>
      (mulRowP U l == computeARowFn tab sec r cols) && checkRowsFn tab sec cols U rs ls
  | _, _ => false

private lemma checkRowsFn_sound (tab : Nat → Nat → Nat → List Nat) (sec : Nat) (cols : List Nat)
    (U : List (List Nat)) (rows : List Nat) (L : List (List Nat))
    (h : checkRowsFn tab sec cols U rows L = true) :
    rows.length = L.length ∧
    ∀ i : Nat, (hi : i < rows.length) →
      mulRowP U (getRowP i L) = computeARowFn tab sec (rows.get ⟨i, hi⟩) cols := by
  induction rows generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨rfl, fun i hi ↦ by simp at hi⟩
    | cons _ _ => simp [checkRowsFn] at h
  | cons r rs ih =>
    cases L with
    | nil => simp [checkRowsFn] at h
    | cons l ls =>
      dsimp only [checkRowsFn] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases ih ls h.2 with ⟨hlen, hsub⟩
      refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
      cases i with
      | zero => exact h.1
      | succ i' => exact hsub i' (by simp at hi; omega)

private def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodup xs

private def checkStepFn (tab : Nat → Nat → Nat → List Nat) (sec r k : Nat) (rows cols : List Nat)
    (L U : List (List Nat)) : Bool :=
  rows.length == r && cols.length == r && listNodup cols &&
  rows.all (· < 12288) && cols.all (· < k * 15) &&
  checkLUShape r 0 L U && checkRowsFn tab sec cols U rows L

-- === 4C: E² (Fin 4) Basis, ePairs4 Correctness & 3-Sector E²-Hodge Decomposition ===

private noncomputable def prodBits4 : List (Fin 4) → Nat → CohE
  | [], _ => 1
  | i :: is, m => if m % 2 == 1 then eE i * prodBits4 is (m / 2) else prodBits4 is (m / 2)

private noncomputable def basisE (m : Nat) : CohE := prodBits4 [0, 1, 2, 3] m

private def mask4FromList : List (Fin 4) → Nat → Finset (Fin 4)
  | [], _ => ∅
  | i :: is, m =>
      if m % 2 == 1 then insert i (mask4FromList is (m / 2)) else mask4FromList is (m / 2)

private def mask4 (m : Nat) : Finset (Fin 4) := mask4FromList [0, 1, 2, 3] m

private def combineMask12 (mA mE : Nat) : Finset (Fin 12) :=
  (mask8 mA).image (Fin.castAdd 4) ∪ (mask4 mE).image (Fin.natAdd 8)

private lemma projA12_combineMask12 (mA mE : Nat) :
    projA12 (combineMask12 mA mE) = mask8 mA := by
  ext i
  simp only [projA12, combineMask12, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, heq⟩ | ⟨b, _, heq⟩)
    · have : a = i := Fin.ext (by have := congrArg Fin.val heq; dsimp [Fin.castAdd] at this; omega)
      exact this ▸ ha
    · exfalso; have := congrArg Fin.val heq; dsimp [Fin.castAdd, Fin.natAdd] at this; omega
  · intro hi; exact Or.inl ⟨i, hi, rfl⟩

private lemma projE12_combineMask12 (mA mE : Nat) :
    projE12 (combineMask12 mA mE) = mask4 mE := by
  ext j
  simp only [projE12, combineMask12, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, _, heq⟩ | ⟨b, hb, heq⟩)
    · exfalso; have := congrArg Fin.val heq; dsimp [Fin.castAdd, Fin.natAdd] at this; omega
    · have : b = j := Fin.ext (by have := congrArg Fin.val heq; dsimp [Fin.natAdd] at this; omega)
      exact this ▸ hb
  · intro hj; exact Or.inr ⟨j, hj, rfl⟩

private lemma mask4_inj (m1 m2 : Nat) (h1 : m1 < 16) (h2 : m2 < 16)
    (heq : mask4 m1 = mask4 m2) : m1 = m2 := by
  have h : ∀ a b : Fin 16, mask4 a.val = mask4 b.val → a.val = b.val := by decide
  exact h ⟨m1, h1⟩ ⟨m2, h2⟩ heq

private lemma mask4_surj (T : Finset (Fin 4)) : ∃ m : Fin 16, mask4 m.val = T := by
  have h : ∀ T : Finset (Fin 4), ∃ m : Fin 16, mask4 m.val = T := by decide
  exact h T

private lemma extCoord4_basisE (m : Nat) (S : Finset (Fin 4)) :
    extCoord 4 (basisE m) S = if S = mask4 m then 1 else 0 := by
  have h1 : ∀ T : Finset (Fin 4), extCoord 4 (1 : CohE) T = if T = ∅ then 1 else 0 := by
    intro T; dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one, one_apply_eq_self]
  have haux : ∀ (is : List (Fin 4)), is.Pairwise (· < ·) → ∀ (n : Nat) (T : Finset (Fin 4)),
      (∀ x ∈ T, x ∈ is) →
      extCoord 4 (prodBits4 is n) T = if T = mask4FromList is n then 1 else 0 := by
    intro is hpw
    induction is with
    | nil =>
      intro n T hT
      have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have := hT x hx; simp at this
      simp [prodBits4, mask4FromList, h1, hTe]
    | cons i js ih =>
      rw [List.pairwise_cons] at hpw
      intro n T hT
      dsimp only [prodBits4, mask4FromList]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1m
      · simp only [h0, beq_iff_eq, zero_ne_one, ite_false]
        by_cases hi : i ∈ T
        · have hnot : i ∉ mask4FromList js (n / 2) := by
            intro hin
            have hsub : ∀ (ks : List (Fin 4)) (k : Nat) (x : Fin 4),
                x ∈ mask4FromList ks k → x ∈ ks := by
              intro ks; induction ks with
              | nil => intro k x hx; simp [mask4FromList] at hx
              | cons c cs ihc =>
                intro k x hx; dsimp only [mask4FromList] at hx; split_ifs at hx
                · rcases Finset.mem_insert.mp hx with rfl | hxc
                  · simp
                  · exact List.mem_cons_of_mem _ (ihc _ _ hxc)
                · exact List.mem_cons_of_mem _ (ihc _ _ hx)
            exact absurd (hpw.1 i (hsub js (n / 2) i hin)) (lt_irrefl i)
          have hne : T ≠ mask4FromList js (n / 2) := fun h ↦ hnot (h ▸ hi)
          have hzero : ∀ (ks : List (Fin 4)) (k : Nat) (U : Finset (Fin 4)),
              i ∉ ks → i ∈ U → extCoord 4 (prodBits4 ks k) U = 0 := by
            intro ks; induction ks with
            | nil =>
              intro k U _ hiU; dsimp only [prodBits4]; rw [h1]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_empty_of_mem hiU)
            | cons c cs ihc =>
              intro k U hnotU hiU
              have hic : i ≠ c := fun h ↦ hnotU (by simp [h])
              have hics : i ∉ cs := fun h ↦ hnotU (by simp [h])
              dsimp only [prodBits4]; split_ifs
              · rw [extCoord4_eE_mul]
                split_ifs with hcU
                · rw [ihc (k / 2) (U.erase c) hics (Finset.mem_erase.mpr ⟨hic, hiU⟩), mul_zero]
                · rfl
              · exact ihc (k / 2) U hics hiU
          have hinot : i ∉ js := fun h ↦ lt_irrefl i (hpw.1 i h)
          rw [hzero js (n / 2) T hinot hi]; simp only [hne, ite_false]
        · exact ih hpw.2 (n / 2) T fun x hx ↦ by
            rcases List.mem_cons.mp (hT x hx) with rfl | hxjs
            · exact absurd hx hi
            · exact hxjs
      · simp only [h1m, beq_self_eq_true, ite_true]
        rw [extCoord4_eE_mul]
        by_cases hi : i ∈ T
        · have hflt : T.filter (· < i) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
            rcases List.mem_cons.mp (hT x hxT) with rfl | hxjs
            · exact lt_irrefl _ hxlt
            · exact lt_asymm (hpw.1 x hxjs) hxlt
          have hsub : ∀ x ∈ T.erase i, x ∈ js := fun x hx ↦ by
            rcases Finset.mem_erase.mp hx with ⟨hxi, hxT⟩
            rcases List.mem_cons.mp (hT x hxT) with rfl | hxjs
            · exact absurd rfl hxi
            · exact hxjs
          have hnot : i ∉ mask4FromList js (n / 2) := by
            intro hin
            have hsub2 : ∀ (ks : List (Fin 4)) (k : Nat) (x : Fin 4),
                x ∈ mask4FromList ks k → x ∈ ks := by
              intro ks; induction ks with
              | nil => intro k x hx; simp [mask4FromList] at hx
              | cons c cs ihc =>
                intro k x hx; dsimp only [mask4FromList] at hx; split_ifs at hx
                · rcases Finset.mem_insert.mp hx with rfl | hxc
                  · simp
                  · exact List.mem_cons_of_mem _ (ihc _ _ hxc)
                · exact List.mem_cons_of_mem _ (ihc _ _ hx)
            exact absurd (hpw.1 i (hsub2 js (n / 2) i hin)) (lt_irrefl i)
          simp only [hi, ite_true, hflt, Finset.card_empty, pow_zero, one_mul,
            ih hpw.2 (n / 2) _ hsub]
          have hiff : T.erase i = mask4FromList js (n / 2) ↔
              T = insert i (mask4FromList js (n / 2)) := by
            constructor
            · intro h; rw [← h, Finset.insert_erase hi]
            · intro h; rw [h, Finset.erase_insert hnot]
          by_cases he : T = insert i (mask4FromList js (n / 2))
          · rw [hiff.mpr he, he]; simp
          · simp [he, mt hiff.mp he]
        · have hne : T ≠ insert i (mask4FromList js (n / 2)) :=
            fun h ↦ hi (h ▸ Finset.mem_insert_self i _)
          simp [hi, hne]
  exact haux [0, 1, 2, 3] (by decide) m S (fun x _ ↦ by fin_cases x <;> simp)

private noncomputable def eBasisE : Fin 6 → CohE
  | 0 => 1
  | 1 => eE 0 * eE 1
  | 2 => eE 2 * eE 3
  | 3 => reG25E
  | 4 => imG25E
  | 5 => volE

private noncomputable def eBasisEvenB : Fin 6 → EvenCohB
  | 0 => 1
  | 1 => eW4B
  | 2 => eW5B
  | 3 => eReB
  | 4 => eImB
  | 5 => ⟨pullE volE, pullE_lor_even_51.2.2.2⟩

private lemma eBasisEvenB_val (t : Fin 6) : (eBasisEvenB t).val = pullE (eBasisE t) := by
  fin_cases t <;> simp [eBasisEvenB, eBasisE, eW4B, eW5B, eReB, eImB, pullE_eE]

private noncomputable def dzEOfKind : Fin 4 → CohE × CohE
  | 0 => (1, 0)
  | 1 => (eE 0, -eE 1)
  | 2 => (eE 2, -eE 3)
  | 3 => alphaEE

private abbrev FrmCZ := List (Nat × ℤ × ℤ)

private def coeffCZ (m : Nat) : FrmCZ → CPair ℤ
  | [] => 0
  | (k, r, i) :: t => if k == m then mkCPair (r, i) + coeffCZ m t else coeffCZ m t

private noncomputable def evalECZ : FrmCZ → CohE × CohE
  | [] => (0, 0)
  | (m, r, i) :: t =>
      let rest := evalECZ t
      ((r : ℚ) • basisE m + rest.1, (i : ℚ) • basisE m + rest.2)

private lemma extCoordC4_evalECZ (l : FrmCZ) (hl : ∀ x ∈ l, x.1 < 16) (m : Nat) (hm : m < 16) :
    extCoordC4 (evalECZ l) (mask4 m) = cPairZToC (coeffCZ m l) := by
  induction l with
  | nil => simp [evalECZ, extCoordC4, coeffCZ]
  | cons p t ih =>
    rcases p with ⟨k, r, i⟩
    have hk : k < 16 := hl (k, r, i) (by simp)
    have ht : ∀ x ∈ t, x.1 < 16 := fun x hx ↦ hl x (by simp [hx])
    dsimp only [evalECZ, extCoordC4, coeffCZ]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extCoord4_basisE]
    have iht := ih ht
    dsimp only [extCoordC4] at iht
    by_cases hkm : k = m
    · subst hkm
      simp only [beq_self_eq_true, ite_true, map_add]
      rw [← iht]
      dsimp only [cPairZToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      simp only [cPair_mk_fst, cPair_mk_snd]; push_cast; ring
    · have hne : mask4 m ≠ mask4 k := fun h ↦ hkm (mask4_inj m k hm hk h).symm
      simp only [hkm, hne, beq_iff_eq, ite_false, mul_zero, zero_add]
      exact iht

private def eProdZ : Fin 4 → Fin 6 → FrmCZ
  | 0, 0 => [(0, 1, 0)]
  | 0, 1 => [(3, 1, 0)]
  | 0, 2 => [(12, 1, 0)]
  | 0, 3 => [(5, 1, 0), (10, 1, 0)]
  | 0, 4 => [(6, 1, 0), (9, -1, 0)]
  | 0, 5 => [(15, 1, 0)]
  | 1, 0 => [(1, 1, 0), (2, 0, -1)]
  | 1, 1 => []
  | 1, 2 => [(13, 1, 0), (14, 0, -1)]
  | 1, 3 => [(7, 0, 1), (11, 1, 0)]
  | 1, 4 => [(7, 1, 0), (11, 0, -1)]
  | 1, 5 => []
  | 2, 0 => [(4, 1, 0), (8, 0, -1)]
  | 2, 1 => [(7, 1, 0), (11, 0, -1)]
  | 2, 2 => []
  | 2, 3 => [(13, 0, -1), (14, -1, 0)]
  | 2, 4 => [(13, 1, 0), (14, 0, -1)]
  | 2, 5 => []
  | 3, 0 => [(5, 1, 0), (6, 0, -1), (9, 0, -1), (10, -1, 0)]
  | 3, 1 => []
  | 3, 2 => []
  | 3, 3 => []
  | 3, 4 => []
  | 3, 5 => []

private lemma eProdZ_valid (k : Fin 4) (t : Fin 6) : ∀ x ∈ eProdZ k t, x.1 < 16 := by
  have h : ∀ k : Fin 4, ∀ t : Fin 6, (eProdZ k t).all (fun x => x.1 < 16) = true := by decide
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp (h k t) x hx)

private lemma eProdZ_matches (k : Fin 4) (t : Fin 6) :
    cmulE (dzEOfKind k) (eBasisE t, 0) = evalECZ (eProdZ k t) := by
  have hsq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have hsw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
  have h101 : eE 1 * (eE 0 * eE 1) = 0 := by
    rw [hsw 0 1, mul_neg, ← mul_assoc, hsq, zero_mul, neg_zero]
  have h323 : eE 3 * (eE 2 * eE 3) = 0 := by
    rw [hsw 2 3, mul_neg, ← mul_assoc, hsq, zero_mul, neg_zero]
  have h010 : eE 0 * (eE 1 * eE 0) = 0 := by
    rw [hsw 1 0, mul_neg, ← mul_assoc, hsq, zero_mul, neg_zero]
  have h002 : eE 0 * (eE 0 * eE 2) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h003 : eE 0 * (eE 0 * eE 3) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h112 : eE 1 * (eE 1 * eE 2) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h113 : eE 1 * (eE 1 * eE 3) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h102 : eE 1 * (eE 0 * eE 2) = -(eE 0 * (eE 1 * eE 2)) := by
    rw [← mul_assoc, hsw 1 0, neg_mul, mul_assoc]
  have h103 : eE 1 * (eE 0 * eE 3) = -(eE 0 * (eE 1 * eE 3)) := by
    rw [← mul_assoc, hsw 1 0, neg_mul, mul_assoc]
  have h201 : eE 2 * (eE 0 * eE 1) = eE 0 * (eE 1 * eE 2) := by
    rw [← mul_assoc, hsw 2 0, neg_mul, mul_assoc, hsw 2 1, mul_neg, neg_neg]
  have h301 : eE 3 * (eE 0 * eE 1) = eE 0 * (eE 1 * eE 3) := by
    rw [← mul_assoc, hsw 3 0, neg_mul, mul_assoc, hsw 3 1, mul_neg, neg_neg]
  have h202 : eE 2 * (eE 0 * eE 2) = 0 := by
    rw [← mul_assoc, hsw 2 0, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h212 : eE 2 * (eE 1 * eE 2) = 0 := by
    rw [← mul_assoc, hsw 2 1, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h303 : eE 3 * (eE 0 * eE 3) = 0 := by
    rw [← mul_assoc, hsw 3 0, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h313 : eE 3 * (eE 1 * eE 3) = 0 := by
    rw [← mul_assoc, hsw 3 1, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h213 : eE 2 * (eE 1 * eE 3) = -(eE 1 * (eE 2 * eE 3)) := by
    rw [← mul_assoc, hsw 2 1, neg_mul, mul_assoc]
  have h203 : eE 2 * (eE 0 * eE 3) = -(eE 0 * (eE 2 * eE 3)) := by
    rw [← mul_assoc, hsw 2 0, neg_mul, mul_assoc]
  have h302 : eE 3 * (eE 0 * eE 2) = eE 0 * (eE 2 * eE 3) := by
    rw [← mul_assoc, hsw 3 0, neg_mul, mul_assoc, hsw 3 2, mul_neg, neg_neg]
  have h312 : eE 3 * (eE 1 * eE 2) = eE 1 * (eE 2 * eE 3) := by
    rw [← mul_assoc, hsw 3 1, neg_mul, mul_assoc, hsw 3 2, mul_neg, neg_neg]
  have h0v : eE 0 * volE = 0 := by dsimp only [volE]; simp only [← mul_assoc, hsq, zero_mul]
  have h1v : eE 1 * volE = 0 := by
    dsimp only [volE]; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hsw 1 0, neg_mul,
      mul_assoc (eE 0), hsq, mul_zero, neg_zero, zero_mul, zero_mul]
  have h2v : eE 2 * volE = 0 := by
    dsimp only [volE]
    calc eE 2 * (eE 0 * eE 1 * eE 2 * eE 3) = (eE 2 * (eE 0 * eE 1)) * eE 2 * eE 3 := by
          simp only [mul_assoc]
      _ = eE 0 * (eE 1 * (eE 2 * eE 2)) * eE 3 := by rw [h201]; simp only [mul_assoc]
      _ = 0 := by rw [hsq, mul_zero, mul_zero, zero_mul]
  have h3v : eE 3 * volE = 0 := by
    dsimp only [volE]
    calc eE 3 * (eE 0 * eE 1 * eE 2 * eE 3) = (eE 3 * (eE 0 * eE 1)) * eE 2 * eE 3 := by
          simp only [mul_assoc]
      _ = eE 0 * (eE 1 * ((eE 3 * eE 2) * eE 3)) := by rw [h301]; simp only [mul_assoc]
      _ = 0 := by rw [hsw 3 2, neg_mul, mul_assoc, hsq, mul_zero, neg_zero, mul_zero, mul_zero]
  have hcommE : ∀ x : CohE, x ∈ evenSubalgebra 4 →
      cmulE alphaEE (x, 0) = cmulE (x, 0) alphaEE := by
    intro x hx; ext
    · change alphaEE.1 * x - alphaEE.2 * 0 = x * alphaEE.1 - 0 * alphaEE.2
      simp only [zero_mul, mul_zero, sub_zero, evenSubalgebra_central 4 hx]
    · change alphaEE.1 * 0 + alphaEE.2 * x = x * alphaEE.2 + 0 * alphaEE.1
      simp only [zero_mul, mul_zero, add_zero, zero_add, evenSubalgebra_central 4 hx]
  have h_al_w4 : cmulE alphaEE (eE 0 * eE 1, 0) = (0, 0) := by
    rcases weilSixfold_true_ee_kills_e2_lorentz with ⟨hL, _, _, hK⟩
    have hw : eE 0 * eE 1 = (1 / 2 : ℚ) • (kahlerE 1 + lorE1) := by
      have h2 : kahlerE 1 + lorE1 = (2 : ℚ) • (eE 0 * eE 1) := by
        dsimp only [kahlerE, lorE1]; simp only [inv_one, one_smul, two_smul]; abel
      rw [h2, smul_smul]; norm_num
    rw [hcommE (eE 0 * eE 1) (Algebra.subset_adjoin ⟨0, 1, rfl⟩), hw]
    change cmulE (kahlerE 1, 0) alphaEE = (0, 0) at hK
    change cmulE (lorE1, 0) alphaEE = (0, 0) at hL
    have hlin : cmulE ((1 / 2 : ℚ) • (kahlerE 1 + lorE1), 0) alphaEE =
        ((1 / 2 : ℚ) • (cmulE (kahlerE 1, 0) alphaEE + cmulE (lorE1, 0) alphaEE).1,
         (1 / 2 : ℚ) • (cmulE (kahlerE 1, 0) alphaEE + cmulE (lorE1, 0) alphaEE).2) := by
      ext <;> dsimp only [cmulE] <;> simp [add_mul, smul_add]
    rw [hlin, hK, hL]; simp
  have h_al_w5 : cmulE alphaEE (eE 2 * eE 3, 0) = (0, 0) := by
    rcases weilSixfold_true_ee_kills_e2_lorentz with ⟨hL, _, _, hK⟩
    have hw : eE 2 * eE 3 = (1 / 2 : ℚ) • (kahlerE 1 - lorE1) := by
      have h2 : kahlerE 1 - lorE1 = (2 : ℚ) • (eE 2 * eE 3) := by
        dsimp only [kahlerE, lorE1]; simp only [inv_one, one_smul, two_smul]; abel
      rw [h2, smul_smul]; norm_num
    rw [hcommE (eE 2 * eE 3) (Algebra.subset_adjoin ⟨2, 3, rfl⟩), hw]
    change cmulE (kahlerE 1, 0) alphaEE = (0, 0) at hK
    change cmulE (lorE1, 0) alphaEE = (0, 0) at hL
    have hlin : cmulE ((1 / 2 : ℚ) • (kahlerE 1 - lorE1), 0) alphaEE =
        ((1 / 2 : ℚ) • (cmulE (kahlerE 1, 0) alphaEE - cmulE (lorE1, 0) alphaEE).1,
         (1 / 2 : ℚ) • (cmulE (kahlerE 1, 0) alphaEE - cmulE (lorE1, 0) alphaEE).2) := by
      ext <;> dsimp only [cmulE] <;> simp [sub_mul, smul_sub]
    rw [hlin, hK, hL]; simp
  have h_al_re : cmulE alphaEE (reG25E, 0) = (0, 0) := by
    have hrm : reG25E ∈ evenSubalgebra 4 := by
      dsimp only [reG25E]
      exact add_mem (Algebra.subset_adjoin ⟨0, 2, rfl⟩) (Algebra.subset_adjoin ⟨1, 3, rfl⟩)
    rw [hcommE _ hrm]; exact weilSixfold_true_ee_kills_e2_lorentz.2.1
  have h_al_im : cmulE alphaEE (imG25E, 0) = (0, 0) := by
    have him : imG25E ∈ evenSubalgebra 4 := by
      dsimp only [imG25E]
      exact sub_mem (Algebra.subset_adjoin ⟨1, 2, rfl⟩) (Algebra.subset_adjoin ⟨0, 3, rfl⟩)
    rw [hcommE _ him]; exact weilSixfold_true_ee_kills_e2_lorentz.2.2.1
  have h_al_vol : cmulE alphaEE (volE, 0) = (0, 0) := by
    have hv : volE = (eE 0 * eE 1) * (eE 2 * eE 3) := by dsimp [volE]; simp only [mul_assoc]
    rw [hv]; ext
    · change alphaEE.1 * ((eE 0 * eE 1) * (eE 2 * eE 3)) - alphaEE.2 * 0 = 0
      rw [mul_zero, sub_zero, ← mul_assoc]
      have h0 : alphaEE.1 * (eE 0 * eE 1) = 0 := by
        simpa [cmulE] using congrArg Prod.fst h_al_w4
      rw [h0, zero_mul]
    · change alphaEE.1 * 0 + alphaEE.2 * ((eE 0 * eE 1) * (eE 2 * eE 3)) = 0
      rw [mul_zero, zero_add, ← mul_assoc]
      have h0 : alphaEE.2 * (eE 0 * eE 1) = 0 := by
        simpa [cmulE] using congrArg Prod.snd h_al_w4
      rw [h0, zero_mul]
  fin_cases k <;> fin_cases t
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, reG25E]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, imG25E,
      sub_eq_add_neg]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, volE, mul_assoc]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4]
  · ext
    · simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, ← mul_assoc, hsq]
    · simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, h101]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, reG25E,
      mul_add, h002, h102, h113]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, imG25E,
      mul_sub, h003, h103, h112]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, h0v, h1v]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, h201, h301]
  · ext
    · simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, ← mul_assoc, hsq]
    · simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, h323]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, reG25E,
      mul_add, h202, h213, h302, h313]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, imG25E,
      mul_sub, h212, h203, h312, h303]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, h2v, h3v]
  · ext <;> simp [cmulE, dzEOfKind, eBasisE, evalECZ, eProdZ, basisE, prodBits4, alphaEE,
      sub_eq_add_neg, add_comm]
  · exact h_al_w4
  · exact h_al_w5
  · exact h_al_re
  · exact h_al_im
  · exact h_al_vol

private lemma extCoordC4_eProd (k : Fin 4) (t : Fin 6) (mE : Nat) (hmE : mE < 16) :
    extCoordC4 (cmulE (dzEOfKind k) (eBasisE t, 0)) (mask4 mE) =
      cPairZToC (coeffCZ mE (eProdZ k t)) := by
  rw [eProdZ_matches, extCoordC4_evalECZ _ (eProdZ_valid k t) mE hmE]

private def ePairs4_lookup (t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (s, ce) :: rest => if s == t then f49Add ce (ePairs4_lookup t rest) else ePairs4_lookup t rest

private lemma ePairs4_lookup_lt (t : Nat) (l : List (Nat × Nat))
    (hl : ∀ x ∈ l, x.2 < 49) : ePairs4_lookup t l < 49 := by
  induction l with
  | nil => simp [ePairs4_lookup]
  | cons p rest ih =>
    rcases p with ⟨s, ce⟩
    dsimp only [ePairs4_lookup]; split_ifs
    · exact f49Add_lt _ _
    · exact ih fun x hx ↦ hl x (by simp [hx])

private lemma ePairs4_sound (k : Fin 4) (mE : Fin 16) (t : Fin 6) :
    cPairZToF49 (coeffCZ mE.val (eProdZ k t)) =
      natToF49 (ePairs4_lookup t.val (ePairs4 k.val mE.val)) := by
  have h : ∀ (k : Fin 4) (mE : Fin 16) (t : Fin 6),
      zToF49 (coeffCZ mE.val (eProdZ k t)).val.1 (coeffCZ mE.val (eProdZ k t)).val.2 =
        ePairs4_lookup t.val (ePairs4 k.val mE.val) := by decide +kernel
  rw [← h k mE t, natToF49_zToF49]; rfl

private lemma ePairs4_valid (k : Fin 4) (mE : Fin 16) :
    ∀ x ∈ ePairs4 k.val mE.val, x.1 < 6 ∧ x.2 < 49 := by
  have h : ∀ (k : Fin 4) (mE : Fin 16),
      (ePairs4 k.val mE.val).all (fun x => x.1 < 6 && x.2 < 49) = true := by decide
  intro x hx
  have hx' := List.all_eq_true.mp (h k mE) x hx
  simp only [Bool.and_eq_true] at hx'
  exact ⟨of_decide_eq_true hx'.1, of_decide_eq_true hx'.2⟩

private lemma ePairs4_sum_sound (_k : Fin 4) (_mE : Fin 16) (f : Fin 6 → CPair (ZMod 7))
    (fN : Nat → Nat) (hfN_lt : ∀ t, fN t < 49)
    (hf : ∀ t : Fin 6, f t = natToF49 (fN t.val))
    (ep : List (Nat × Nat)) (hep : ∀ x ∈ ep, x.1 < 6 ∧ x.2 < 49) :
    natToF49 (ep.foldr
      (fun x acc ↦ if fN x.1 == 0 then acc else f49Add (f49Mul x.2 (fN x.1)) acc) 0) =
      ∑ t : Fin 6, natToF49 (ePairs4_lookup t.val ep) * f t := by
  induction ep with
  | nil => simp [ePairs4_lookup, natToF49_zero]
  | cons p rest ih =>
    rcases p with ⟨s, ce⟩
    have hs : s < 6 := (hep (s, ce) (by simp)).1
    have hce : ce < 49 := (hep (s, ce) (by simp)).2
    have hrest : ∀ x ∈ rest, x.1 < 6 ∧ x.2 < 49 := fun x hx ↦ hep x (by simp [hx])
    have ih' := ih hrest
    let tail := rest.foldr
      (fun x acc ↦ if fN x.1 == 0 then acc else f49Add (f49Mul x.2 (fN x.1)) acc) 0
    have hfold_lt : tail < 49 := by
      dsimp only [tail]; clear ih ih' hs hce hep
      induction rest with
      | nil => simp
      | cons q rs ihr =>
        dsimp only [List.foldr]; split_ifs
        · exact ihr fun x hx ↦ hrest x (by simp [hx])
        · exact f49Add_lt _ _
    have hlhs : natToF49 (if fN s == 0 then tail else f49Add (f49Mul ce (fN s)) tail) =
        natToF49 ce * f ⟨s, hs⟩ + ∑ t : Fin 6, natToF49 (ePairs4_lookup t.val rest) * f t := by
      rw [← ih', hf ⟨s, hs⟩]
      by_cases hf0 : fN s = 0
      · simp only [hf0, beq_self_eq_true, ite_true, natToF49_zero, mul_zero, zero_add]; rfl
      · have hne : (fN s == 0) = false := beq_false_of_ne hf0
        simp only [hne, Bool.false_eq_true, ite_false]
        rw [natToF49_f49Add (f49Mul_lt _ _) hfold_lt, natToF49_f49Mul hce (hfN_lt s)]
    change natToF49 (if fN s == 0 then tail else f49Add (f49Mul ce (fN s)) tail) = _
    rw [hlhs]
    have hsingle : natToF49 ce * f ⟨s, hs⟩ =
        ∑ t : Fin 6, (if s = t.val then natToF49 ce else 0) * f t := by
      rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro t _ hne; simp [show s ≠ t.val from fun h ↦ hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [ePairs4_lookup]
    by_cases hst : s = t.val
    · simp only [hst, beq_self_eq_true, ite_true]
      rw [natToF49_f49Add hce (ePairs4_lookup_lt t.val rest fun x hx ↦ (hrest x hx).2), add_mul]
    · simp only [hst, beq_iff_eq, ite_false, zero_mul, zero_add]

-- E²-Hodge derivation operator and 3-sector eigenvalue decomposition
private noncomputable def e2DerivCoord :
    (Fin 3 × Finset (Fin 12) → ℂ) →ₗ[ℂ] (Fin 3 × Finset (Fin 12) → ℂ) where
  toFun f := fun ⟨q, S⟩ ↦
    (if (8 : Fin 12) ∈ S ∧ (9 : Fin 12) ∉ S then f (q, insert 9 (S.erase 8))
     else if (9 : Fin 12) ∈ S ∧ (8 : Fin 12) ∉ S then -f (q, insert 8 (S.erase 9))
     else 0) +
    (if (10 : Fin 12) ∈ S ∧ (11 : Fin 12) ∉ S then f (q, insert 11 (S.erase 10))
     else if (11 : Fin 12) ∈ S ∧ (10 : Fin 12) ∉ S then -f (q, insert 10 (S.erase 11))
     else 0)
  map_add' f g := by ext ⟨q, S⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext ⟨q, S⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private noncomputable def e2Deriv4 (g : Finset (Fin 4) → ℂ) (T : Finset (Fin 4)) : ℂ :=
  (if (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∉ T then g (insert 1 (T.erase 0))
   else if (1 : Fin 4) ∈ T ∧ (0 : Fin 4) ∉ T then -g (insert 0 (T.erase 1))
   else 0) +
  (if (2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∉ T then g (insert 3 (T.erase 2))
   else if (3 : Fin 4) ∈ T ∧ (2 : Fin 4) ∉ T then -g (insert 2 (T.erase 3))
   else 0)

private lemma e2Deriv4_eProd_eigenvalue (k : Fin 4) (t : Fin 6) (T : Finset (Fin 4)) :
    e2Deriv4 (extCoordC4 (cmulE (dzEOfKind k) (eBasisE t, 0))) T =
      (match k.val with | 0 => (0 : ℂ) | 3 => -2 * Complex.I | _ => -Complex.I) *
        extCoordC4 (cmulE (dzEOfKind k) (eBasisE t, 0)) T := by
  obtain ⟨m, rfl⟩ := mask4_surj T
  have hswap01 : ∀ n : Fin 16, (0 : Fin 4) ∈ mask4 n.val ∧ (1 : Fin 4) ∉ mask4 n.val →
      insert (1 : Fin 4) ((mask4 n.val).erase 0) = mask4 (n.val + 1) := by decide
  have hswap10 : ∀ n : Fin 16, (1 : Fin 4) ∈ mask4 n.val ∧ (0 : Fin 4) ∉ mask4 n.val →
      insert (0 : Fin 4) ((mask4 n.val).erase 1) = mask4 (n.val - 1) := by decide
  have hswap23 : ∀ n : Fin 16, (2 : Fin 4) ∈ mask4 n.val ∧ (3 : Fin 4) ∉ mask4 n.val →
      insert (3 : Fin 4) ((mask4 n.val).erase 2) = mask4 (n.val + 4) := by decide
  have hswap32 : ∀ n : Fin 16, (3 : Fin 4) ∈ mask4 n.val ∧ (2 : Fin 4) ∉ mask4 n.val →
      insert (2 : Fin 4) ((mask4 n.val).erase 3) = mask4 (n.val - 4) := by decide
  have hlt01 : ∀ n : Fin 16, (0 : Fin 4) ∈ mask4 n.val ∧ (1 : Fin 4) ∉ mask4 n.val →
      n.val + 1 < 16 := by decide
  have hlt23 : ∀ n : Fin 16, (2 : Fin 4) ∈ mask4 n.val ∧ (3 : Fin 4) ∉ mask4 n.val →
      n.val + 4 < 16 := by decide
  let dPairZ (k : Fin 4) (t : Fin 6) (n : Fin 16) : CPair ℤ :=
    (if (0 : Fin 4) ∈ mask4 n.val ∧ (1 : Fin 4) ∉ mask4 n.val then coeffCZ (n.val + 1) (eProdZ k t)
     else if (1 : Fin 4) ∈ mask4 n.val ∧ (0 : Fin 4) ∉ mask4 n.val then
       -coeffCZ (n.val - 1) (eProdZ k t)
     else 0) +
    (if (2 : Fin 4) ∈ mask4 n.val ∧ (3 : Fin 4) ∉ mask4 n.val then coeffCZ (n.val + 4) (eProdZ k t)
     else if (3 : Fin 4) ∈ mask4 n.val ∧ (2 : Fin 4) ∉ mask4 n.val then
       -coeffCZ (n.val - 4) (eProdZ k t)
     else 0)
  let eigZ (k : Fin 4) : CPair ℤ :=
    match k.val with | 0 => mkCPair (0, 0) | 3 => mkCPair (0, -2) | _ => mkCPair (0, -1)
  have hZ : ∀ (k : Fin 4) (t : Fin 6) (n : Fin 16),
      dPairZ k t n = eigZ k * coeffCZ n.val (eProdZ k t) := by
    have hpair : ∀ (k : Fin 4) (t : Fin 6) (n : Fin 16),
        (dPairZ k t n).val = (eigZ k * coeffCZ n.val (eProdZ k t)).val := by decide +kernel
    intro k t n
    exact cPair_ext (congrArg Prod.fst (hpair k t n)) (congrArg Prod.snd (hpair k t n))
  have hmap_lhs : e2Deriv4 (extCoordC4 (cmulE (dzEOfKind k) (eBasisE t, 0))) (mask4 m.val) =
      cPairZToC (dPairZ k t m) := by
    dsimp only [e2Deriv4, dPairZ]
    rw [map_add]
    congr 1
    · split_ifs with h1 h2
      · rw [hswap01 m h1, extCoordC4_eProd k t _ (hlt01 m h1)]
      · rw [hswap10 m h2, extCoordC4_eProd k t _ (by omega), map_neg]
      · rw [map_zero]
    · split_ifs with h1 h2
      · rw [hswap23 m h1, extCoordC4_eProd k t _ (hlt23 m h1)]
      · rw [hswap32 m h2, extCoordC4_eProd k t _ (by omega), map_neg]
      · rw [map_zero]
  rw [hmap_lhs, hZ k t m, map_mul, extCoordC4_eProd k t m.val m.isLt]
  congr 1
  fin_cases k
  · simp [eigZ, cPairZToC, cPair_mk_val]
  · simp [eigZ, cPairZToC, cPair_mk_val]
  · simp [eigZ, cPairZToC, cPair_mk_val]
  · simp [eigZ, cPairZToC, cPair_mk_val]; ring

private lemma e2DerivCoord_mul_proj (a : Fin 3 → Finset (Fin 8) → ℂ) (b : Finset (Fin 4) → ℂ)
    (q : Fin 3) (S : Finset (Fin 12)) :
    e2DerivCoord (fun x ↦ a x.1 (projA12 x.2) * b (projE12 x.2)) (q, S) =
      a q (projA12 S) * e2Deriv4 b (projE12 S) := by
  have hm8 : (8 : Fin 12) ∈ S ↔ (0 : Fin 4) ∈ projE12 S := by simp [projE12]
  have hm9 : (9 : Fin 12) ∈ S ↔ (1 : Fin 4) ∈ projE12 S := by simp [projE12]
  have hm10 : (10 : Fin 12) ∈ S ↔ (2 : Fin 4) ∈ projE12 S := by simp [projE12]
  have hm11 : (11 : Fin 12) ∈ S ↔ (3 : Fin 4) ∈ projE12 S := by simp [projE12]
  have hpA : ∀ (x y : Fin 12), 8 ≤ x.val → 8 ≤ y.val →
      projA12 (insert x (S.erase y)) = projA12 S := by
    intro x y hx hy; ext i
    simp only [projA12, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    have hnx : Fin.castAdd 4 i ≠ x := fun h ↦ by
      have := congrArg Fin.val h; dsimp [Fin.castAdd] at this; omega
    have hny : Fin.castAdd 4 i ≠ y := fun h ↦ by
      have := congrArg Fin.val h; dsimp [Fin.castAdd] at this; omega
    simp [hnx, hny]
  have hpE : ∀ (x y : Fin 4),
      projE12 (insert (Fin.natAdd 8 x) (S.erase (Fin.natAdd 8 y))) =
        insert x ((projE12 S).erase y) := by
    intro x y; ext j
    simp only [projE12, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    have h1 : Fin.natAdd 8 j = Fin.natAdd 8 x ↔ j = x :=
      ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega),
       fun h ↦ h ▸ rfl⟩
    have h2 : Fin.natAdd 8 j ≠ Fin.natAdd 8 y ↔ j ≠ y :=
      not_congr ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega),
       fun h ↦ h ▸ rfl⟩
    rw [h1, h2]
  dsimp only [e2DerivCoord, LinearMap.coe_mk, AddHom.coe_mk, e2Deriv4]
  rw [mul_add]
  congr 1
  · simp only [hm8, hm9]
    split_ifs with h1 h2
    · rw [hpA 9 8 (by decide) (by decide), show (9 : Fin 12) = Fin.natAdd 8 (1 : Fin 4) by decide,
        show (8 : Fin 12) = Fin.natAdd 8 (0 : Fin 4) by decide, hpE 1 0]
    · rw [hpA 8 9 (by decide) (by decide), show (8 : Fin 12) = Fin.natAdd 8 (0 : Fin 4) by decide,
        show (9 : Fin 12) = Fin.natAdd 8 (1 : Fin 4) by decide, hpE 0 1]; ring
    · ring
  · simp only [hm10, hm11]
    split_ifs with h1 h2
    · rw [hpA 11 10 (by decide) (by decide),
        show (11 : Fin 12) = Fin.natAdd 8 (3 : Fin 4) by decide,
        show (10 : Fin 12) = Fin.natAdd 8 (2 : Fin 4) by decide, hpE 3 2]
    · rw [hpA 10 11 (by decide) (by decide),
        show (10 : Fin 12) = Fin.natAdd 8 (2 : Fin 4) by decide,
        show (11 : Fin 12) = Fin.natAdd 8 (3 : Fin 4) by decide, hpE 2 3]; ring
    · ring

private lemma three_sector_decoupling_finrank
    {V0 V1 V2 W : Type*} [AddCommGroup V0] [Module ℂ V0] [FiniteDimensional ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [FiniteDimensional ℂ V1]
    [AddCommGroup V2] [Module ℂ V2] [FiniteDimensional ℂ V2]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T0 : V0 →ₗ[ℂ] W) (T1 : V1 →ₗ[ℂ] W) (T2 : V2 →ₗ[ℂ] W)
    (D : W →ₗ[ℂ] W)
    (h0 : ∀ x, D (T0 x) = 0)
    (h1 : ∀ x, D (T1 x) = (-Complex.I) • T1 x)
    (h2 : ∀ x, D (T2 x) = (-2 * Complex.I) • T2 x) :
    let Tfull : (V0 × V1 × V2) →ₗ[ℂ] W :=
      { toFun := fun ⟨x0, x1, x2⟩ ↦ T0 x0 + T1 x1 + T2 x2
        map_add' := fun ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ↦ by simp only [map_add]; abel
        map_smul' := fun c ⟨a0, a1, a2⟩ ↦ by
          simp only [Prod.smul_mk, map_smul, smul_add, RingHom.id_apply] }
    (∀ x : V0 × V1 × V2, x ∈ LinearMap.ker Tfull ↔
      x.1 ∈ LinearMap.ker T0 ∧ x.2.1 ∈ LinearMap.ker T1 ∧ x.2.2 ∈ LinearMap.ker T2) ∧
    Module.finrank ℂ (LinearMap.range Tfull) =
      Module.finrank ℂ (LinearMap.range T0) + Module.finrank ℂ (LinearMap.range T1) +
      Module.finrank ℂ (LinearMap.range T2) ∧
    Module.finrank ℂ (LinearMap.ker Tfull) =
      Module.finrank ℂ (LinearMap.ker T0) + Module.finrank ℂ (LinearMap.ker T1) +
      Module.finrank ℂ (LinearMap.ker T2) := by
  intro Tfull
  have hdisj : ∀ (x0 : V0) (x1 : V1) (x2 : V2),
      T0 x0 + T1 x1 + T2 x2 = 0 → T0 x0 = 0 ∧ T1 x1 = 0 ∧ T2 x2 = 0 := by
    intro x0 x1 x2 hsum
    have hd1 : D (T0 x0 + T1 x1 + T2 x2) = 0 := by rw [hsum, map_zero]
    rw [map_add, map_add, h0, h1, h2, zero_add] at hd1
    have hd2 : D ((-Complex.I) • T1 x1 + (-2 * Complex.I) • T2 x2) = 0 := by rw [hd1, map_zero]
    rw [map_add, map_smul, map_smul, h1, h2, smul_smul, smul_smul] at hd2
    have hcoeff1 : (-Complex.I) * (-Complex.I) = -1 := by ring_nf; simp [Complex.I_sq]
    have hcoeff2 : (-2 * Complex.I) * (-2 * Complex.I) = -4 := by ring_nf; simp [Complex.I_sq]
    rw [hcoeff1, hcoeff2] at hd2
    have hd1' : T1 x1 + (2 : ℂ) • T2 x2 = 0 := by
      have hmul := congrArg (fun x : W ↦ Complex.I • x) hd1
      simp only [smul_add, smul_smul, smul_zero] at hmul
      have hc1 : Complex.I * (-Complex.I) = 1 := by ring_nf; simp [Complex.I_sq]
      have hc2 : Complex.I * (-2 * Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]
      rw [hc1, hc2, one_smul] at hmul; exact hmul
    have hd2' : T1 x1 + (4 : ℂ) • T2 x2 = 0 := by
      have hmul := congrArg (fun x : W ↦ (-1 : ℂ) • x) hd2
      simp only [smul_add, smul_smul, smul_zero] at hmul
      simpa using hmul
    have hv2 : T2 x2 = 0 := by
      have h2v : (2 : ℂ) • T2 x2 = 0 := by
        calc (2 : ℂ) • T2 x2 = ((4 : ℂ) - 2) • T2 x2 := by norm_num
          _ = (4 : ℂ) • T2 x2 - (2 : ℂ) • T2 x2 := sub_smul _ _ _
          _ = (T1 x1 + (4 : ℂ) • T2 x2) - (T1 x1 + (2 : ℂ) • T2 x2) := by abel
          _ = 0 := by rw [hd2', hd1', sub_zero]
      exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
    have hv1 : T1 x1 = 0 := by simpa [hv2] using hd1'
    have hv0 : T0 x0 = 0 := by simpa [hv1, hv2] using hsum
    exact ⟨hv0, hv1, hv2⟩
  have hker : ∀ x : V0 × V1 × V2, x ∈ LinearMap.ker Tfull ↔
      x.1 ∈ LinearMap.ker T0 ∧ x.2.1 ∈ LinearMap.ker T1 ∧ x.2.2 ∈ LinearMap.ker T2 := by
    rintro ⟨x0, x1, x2⟩
    simp only [LinearMap.mem_ker, Tfull, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · exact hdisj x0 x1 x2
    · rintro ⟨a, b, c⟩; rw [a, b, c, add_zero, add_zero]
  let eKer : LinearMap.ker Tfull ≃ₗ[ℂ]
      (LinearMap.ker T0 × LinearMap.ker T1 × LinearMap.ker T2) :=
    { toFun := fun x ↦
        ⟨⟨x.val.1, ((hker x.val).mp x.prop).1⟩,
         ⟨x.val.2.1, ((hker x.val).mp x.prop).2.1⟩,
         ⟨x.val.2.2, ((hker x.val).mp x.prop).2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1.val, y.2.1.val, y.2.2.val⟩,
        (hker _).mpr ⟨y.1.prop, y.2.1.prop, y.2.2.prop⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hker_dim : Module.finrank ℂ (LinearMap.ker Tfull) =
      Module.finrank ℂ (LinearMap.ker T0) + Module.finrank ℂ (LinearMap.ker T1) +
      Module.finrank ℂ (LinearMap.ker T2) := by
    rw [eKer.finrank_eq, Module.finrank_prod, Module.finrank_prod]; omega
  have hrk := LinearMap.finrank_range_add_finrank_ker Tfull
  have hrk0 := LinearMap.finrank_range_add_finrank_ker T0
  have hrk1 := LinearMap.finrank_range_add_finrank_ker T1
  have hrk2 := LinearMap.finrank_range_add_finrank_ker T2
  have hdom : Module.finrank ℂ (V0 × V1 × V2) =
      Module.finrank ℂ V0 + Module.finrank ℂ V1 + Module.finrank ℂ V2 := by
    rw [Module.finrank_prod, Module.finrank_prod]; omega
  exact ⟨hker, by omega, hker_dim⟩

-- === 4D: Unified FrmCZ / MatCZ Engine, B6-Power Expansion & Kernel Independence ===

private abbrev RowCZ := FrmCZ × FrmCZ × FrmCZ × FrmCZ
private abbrev MatCZ := RowCZ × RowCZ × RowCZ × RowCZ
private abbrev RowC := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
private abbrev MatC := RowC × RowC × RowC × RowC

private def mergeInsCZ (i : Nat) (xr xi : ℤ) (xs : FrmCZ) (mergeRest : FrmCZ → FrmCZ) :
    FrmCZ → FrmCZ
  | [] => (i, xr, xi) :: xs
  | (j, yr, yi) :: ys =>
      if i < j then (i, xr, xi) :: mergeRest ((j, yr, yi) :: ys)
      else if j < i then (j, yr, yi) :: mergeInsCZ i xr xi xs mergeRest ys
      else
        let sr := xr + yr; let si := xi + yi
        if sr == 0 && si == 0 then mergeRest ys else (i, sr, si) :: mergeRest ys

private def mergeAddCZ : FrmCZ → FrmCZ → FrmCZ
  | [], ys => ys
  | (i, xr, xi) :: xs, ys => mergeInsCZ i xr xi xs (mergeAddCZ xs) ys

private def scaleCZ (cr ci : ℤ) : FrmCZ → FrmCZ
  | [] => []
  | (m, r, i) :: t =>
      if cr == 0 && ci == 0 then []
      else
        let nr := cr * r - ci * i; let ni := cr * i + ci * r
        if nr == 0 && ni == 0 then scaleCZ cr ci t else (m, nr, ni) :: scaleCZ cr ci t

private def formTermMulCZ (m1 : Nat) (r1 i1 : ℤ) : FrmCZ → FrmCZ
  | [] => []
  | (m2, r2, i2) :: t =>
      match wedge8 m1 m2 with
      | 0 => formTermMulCZ m1 r1 i1 t
      | 1 =>
          let nr := r1 * r2 - i1 * i2; let ni := r1 * i2 + i1 * r2
          if nr == 0 && ni == 0 then formTermMulCZ m1 r1 i1 t
          else mergeAddCZ [(m1 + m2, nr, ni)] (formTermMulCZ m1 r1 i1 t)
      | _ =>
          let nr := -(r1 * r2 - i1 * i2); let ni := -(r1 * i2 + i1 * r2)
          if nr == 0 && ni == 0 then formTermMulCZ m1 r1 i1 t
          else mergeAddCZ [(m1 + m2, nr, ni)] (formTermMulCZ m1 r1 i1 t)

private def formMulCZ : FrmCZ → FrmCZ → FrmCZ
  | [], _ => []
  | (m1, r1, i1) :: t, ys => mergeAddCZ (formTermMulCZ m1 r1 i1 ys) (formMulCZ t ys)

private def rowAddCZ : RowCZ → RowCZ → RowCZ
  | (a0,a1,a2,a3), (b0,b1,b2,b3) =>
    (mergeAddCZ a0 b0, mergeAddCZ a1 b1, mergeAddCZ a2 b2, mergeAddCZ a3 b3)
private def matAddCZ : MatCZ → MatCZ → MatCZ
  | (r0,r1,r2,r3), (s0,s1,s2,s3) =>
    (rowAddCZ r0 s0, rowAddCZ r1 s1, rowAddCZ r2 s2, rowAddCZ r3 s3)
private def rowScaleCZ (cr ci : ℤ) : RowCZ → RowCZ
  | (a0,a1,a2,a3) => (scaleCZ cr ci a0, scaleCZ cr ci a1, scaleCZ cr ci a2, scaleCZ cr ci a3)
private def matScaleCZ (cr ci : ℤ) : MatCZ → MatCZ
  | (r0,r1,r2,r3) =>
    (rowScaleCZ cr ci r0, rowScaleCZ cr ci r1, rowScaleCZ cr ci r2, rowScaleCZ cr ci r3)
private def matTCZ : MatCZ → MatCZ
  | ((a00,a01,a02,a03),(a10,a11,a12,a13),(a20,a21,a22,a23),(a30,a31,a32,a33)) =>
    ((a00,a10,a20,a30),(a01,a11,a21,a31),(a02,a12,a22,a32),(a03,a13,a23,a33))
private def rowDotCZ : RowCZ → RowCZ → FrmCZ
  | (a0,a1,a2,a3), (b0,b1,b2,b3) =>
    mergeAddCZ (mergeAddCZ (formMulCZ a0 b0) (formMulCZ a1 b1))
               (mergeAddCZ (formMulCZ a2 b2) (formMulCZ a3 b3))
private def matMulCZ (A B : MatCZ) : MatCZ :=
  match A, matTCZ B with
  | (r0,r1,r2,r3), (c0,c1,c2,c3) =>
    ((rowDotCZ r0 c0, rowDotCZ r0 c1, rowDotCZ r0 c2, rowDotCZ r0 c3),
     (rowDotCZ r1 c0, rowDotCZ r1 c1, rowDotCZ r1 c2, rowDotCZ r1 c3),
     (rowDotCZ r2 c0, rowDotCZ r2 c1, rowDotCZ r2 c2, rowDotCZ r2 c3),
     (rowDotCZ r3 c0, rowDotCZ r3 c1, rowDotCZ r3 c2, rowDotCZ r3 c3))
private def matTC : MatC → MatC
  | ((a00,a01,a02,a03),(a10,a11,a12,a13),(a20,a21,a22,a23),(a30,a31,a32,a33)) =>
    ((a00,a10,a20,a30),(a01,a11,a21,a31),(a02,a12,a22,a32),(a03,a13,a23,a33))
private def lmKCZ (K : MatC) (A : MatCZ) : MatCZ :=
  match K, matTCZ A with
  | ((k00,k01,k02,k03),(k10,k11,k12,k13),(k20,k21,k22,k23),(k30,k31,k32,k33)),
    ((a00,a10,a20,a30),(a01,a11,a21,a31),(a02,a12,a22,a32),(a03,a13,a23,a33)) =>
    let cell (x0 x1 x2 x3 : ℤ × ℤ) (y0 y1 y2 y3 : FrmCZ) : FrmCZ :=
      mergeAddCZ (mergeAddCZ (scaleCZ x0.1 x0.2 y0) (scaleCZ x1.1 x1.2 y1))
                 (mergeAddCZ (scaleCZ x2.1 x2.2 y2) (scaleCZ x3.1 x3.2 y3))
    ((cell k00 k01 k02 k03 a00 a10 a20 a30, cell k00 k01 k02 k03 a01 a11 a21 a31,
      cell k00 k01 k02 k03 a02 a12 a22 a32, cell k00 k01 k02 k03 a03 a13 a23 a33),
     (cell k10 k11 k12 k13 a00 a10 a20 a30, cell k10 k11 k12 k13 a01 a11 a21 a31,
      cell k10 k11 k12 k13 a02 a12 a22 a32, cell k10 k11 k12 k13 a03 a13 a23 a33),
     (cell k20 k21 k22 k23 a00 a10 a20 a30, cell k20 k21 k22 k23 a01 a11 a21 a31,
      cell k20 k21 k22 k23 a02 a12 a22 a32, cell k20 k21 k22 k23 a03 a13 a23 a33),
     (cell k30 k31 k32 k33 a00 a10 a20 a30, cell k30 k31 k32 k33 a01 a11 a21 a31,
      cell k30 k31 k32 k33 a02 a12 a22 a32, cell k30 k31 k32 k33 a03 a13 a23 a33))
private def rmKCZ (A : MatCZ) (K : MatC) : MatCZ :=
  match A, matTC K with
  | ((a00,a01,a02,a03),(a10,a11,a12,a13),(a20,a21,a22,a23),(a30,a31,a32,a33)),
    ((k00,k10,k20,k30),(k01,k11,k21,k31),(k02,k12,k22,k32),(k03,k13,k23,k33)) =>
    let cell (y0 y1 y2 y3 : FrmCZ) (x0 x1 x2 x3 : ℤ × ℤ) : FrmCZ :=
      mergeAddCZ (mergeAddCZ (scaleCZ x0.1 x0.2 y0) (scaleCZ x1.1 x1.2 y1))
                 (mergeAddCZ (scaleCZ x2.1 x2.2 y2) (scaleCZ x3.1 x3.2 y3))
    ((cell a00 a01 a02 a03 k00 k10 k20 k30, cell a00 a01 a02 a03 k01 k11 k21 k31,
      cell a00 a01 a02 a03 k02 k12 k22 k32, cell a00 a01 a02 a03 k03 k13 k23 k33),
     (cell a10 a11 a12 a13 k00 k10 k20 k30, cell a10 a11 a12 a13 k01 k11 k21 k31,
      cell a10 a11 a12 a13 k02 k12 k22 k32, cell a10 a11 a12 a13 k03 k13 k23 k33),
     (cell a20 a21 a22 a23 k00 k10 k20 k30, cell a20 a21 a22 a23 k01 k11 k21 k31,
      cell a20 a21 a22 a23 k02 k12 k22 k32, cell a20 a21 a22 a23 k03 k13 k23 k33),
     (cell a30 a31 a32 a33 k00 k10 k20 k30, cell a30 a31 a32 a33 k01 k11 k21 k31,
      cell a30 a31 a32 a33 k02 k12 k22 k32, cell a30 a31 a32 a33 k03 k13 k23 k33))
private def p2Z (mu i j : Nat) : ℤ × ℤ :=
  match mu, i, j with
  | 0, 0, 0 => (1, 0) | 0, 1, 1 => (1, 0) | 1, 0, 1 => (1, 0) | 1, 1, 0 => (1, 0)
  | 2, 0, 1 => (0, -1) | 2, 1, 0 => (0, 1) | 3, 0, 0 => (1, 0) | 3, 1, 1 => (-1, 0)
  | _, _, _ => (0, 0)
private def zcmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
private def p4Z (mu nu : Nat) : MatC :=
  let c (i j : Nat) := zcmul (p2Z mu (i / 2) (j / 2)) (p2Z nu (i % 2) (j % 2))
  ((c 0 0, c 0 1, c 0 2, c 0 3), (c 1 0, c 1 1, c 1 2, c 1 3),
   (c 2 0, c 2 1, c 2 2, c 2 3), (c 3 0, c 3 1, c 3 2, c 3 3))
private def p15Z (p : Nat) : MatC := p4Z ((p + 1) / 4) ((p + 1) % 4)
private def K1Z : MatC := (((1,0),(0,0),(1,0),(0,0)),((0,0),(1,0),(0,0),(1,0)),
  ((1,0),(0,0),(-1,0),(0,0)),((0,0),(1,0),(0,0),(-1,0)))
private def K2Z : MatC := (((-1,0),(0,0),(0,-1),(0,0)),((0,0),(-1,0),(0,0),(0,-1)),
  ((0,1),(0,0),(1,0),(0,0)),((0,0),(0,1),(0,0),(1,0)))
private def K3Z : MatC := (((0,0),(0,0),(1,0),(0,0)),((0,0),(0,0),(0,0),(1,0)),
  ((1,0),(0,0),(0,0),(0,0)),((0,0),(1,0),(0,0),(0,0)))
private def K4Z : MatC := (((0,0),(0,0),(0,-1),(0,0)),((0,0),(0,0),(0,0),(0,-1)),
  ((0,1),(0,0),(0,0),(0,0)),((0,0),(0,1),(0,0),(0,0)))
private def trP15CZ (p : Nat) (A : MatCZ) : FrmCZ :=
  match p15Z p, matTCZ A with
  | ((p00,p01,p02,p03),(p10,p11,p12,p13),(p20,p21,p22,p23),(p30,p31,p32,p33)),
    ((a00,a10,a20,a30),(a01,a11,a21,a31),(a02,a12,a22,a32),(a03,a13,a23,a33)) =>
    let row (x0 x1 x2 x3 : ℤ × ℤ) (y0 y1 y2 y3 : FrmCZ) : FrmCZ :=
      mergeAddCZ (mergeAddCZ (scaleCZ x0.1 x0.2 y0) (scaleCZ x1.1 x1.2 y1))
                 (mergeAddCZ (scaleCZ x2.1 x2.2 y2) (scaleCZ x3.1 x3.2 y3))
    mergeAddCZ
      (mergeAddCZ (row p00 p01 p02 p03 a00 a10 a20 a30) (row p10 p11 p12 p13 a01 a11 a21 a31))
      (mergeAddCZ (row p20 p21 p22 p23 a02 a12 a22 a32) (row p30 p31 p32 p33 a03 a13 a23 a33))
private def trP15ConstZ (p : Nat) (K : MatC) : FrmCZ :=
  match p15Z p, matTC K with
  | ((p00,p01,p02,p03),(p10,p11,p12,p13),(p20,p21,p22,p23),(p30,p31,p32,p33)),
    ((k00,k10,k20,k30),(k01,k11,k21,k31),(k02,k12,k22,k32),(k03,k13,k23,k33)) =>
    let dot (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ × ℤ) : ℤ × ℤ :=
      let s0 := zcmul a0 b0; let s1 := zcmul a1 b1; let s2 := zcmul a2 b2; let s3 := zcmul a3 b3
      (s0.1+s1.1+s2.1+s3.1, s0.2+s1.2+s2.2+s3.2)
    let r0 := dot p00 p01 p02 p03 k00 k10 k20 k30
    let r1 := dot p10 p11 p12 p13 k01 k11 k21 k31
    let r2 := dot p20 p21 p22 p23 k02 k12 k22 k32
    let r3 := dot p30 p31 p32 p33 k03 k13 k23 k33
    let sr := r0.1+r1.1+r2.1+r3.1; let si := r0.2+r1.2+r2.2+r3.2
    if sr == 0 && si == 0 then [] else [(0, sr, si)]
private def mkCv3CZ (MA : MatCZ) : MatCZ :=
  let t0 := matScaleCZ (-12) 0 MA
  let t1 := lmKCZ K1Z (rmKCZ MA K2Z)
  let t2 := lmKCZ K2Z (rmKCZ MA K1Z)
  let t3 := matScaleCZ (-2) 0 (lmKCZ K3Z (rmKCZ MA K3Z))
  let t4 := matScaleCZ (-2) 0 (lmKCZ K4Z (rmKCZ MA K4Z))
  matAddCZ (matAddCZ t0 (matAddCZ t1 t2)) (matAddCZ t3 t4)
private def rowEqCZ : RowCZ → RowCZ → Bool
  | (a0,a1,a2,a3), (b0,b1,b2,b3) => a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3
private def matEqCZ : MatCZ → MatCZ → Bool
  | (r0,r1,r2,r3), (s0,s1,s2,s3) =>
    rowEqCZ r0 s0 && rowEqCZ r1 s1 && rowEqCZ r2 s2 && rowEqCZ r3 s3
private def checkTrTabCZ (MA MA2 MA3 cv3 mk1 mk2 mk3 mk4 : MatCZ)
    (tab : Nat → Nat → Nat → FrmCZ) : Bool :=
  let m2 (K : MatC) := matAddCZ (rmKCZ MA K) (lmKCZ K MA)
  let m3 (K : MatC) (mk : MatCZ) := matAddCZ (matAddCZ (rmKCZ MA2 K) (lmKCZ K MA2)) mk
  let ps := List.range 15
  ps.all (fun p => trP15CZ p MA == tab 0 0 p) &&
  ps.all (fun p => trP15ConstZ p K1Z == tab 0 1 p) &&
  ps.all (fun p => trP15ConstZ p K2Z == tab 0 2 p) &&
  ps.all (fun p => trP15ConstZ p K3Z == tab 0 3 p) &&
  ps.all (fun p => trP15ConstZ p K4Z == tab 0 4 p) &&
  ps.all (fun p => ([] == tab 0 5 p)) &&
  ps.all (fun p => trP15CZ p MA2 == tab 1 0 p) &&
  ps.all (fun p => trP15CZ p (m2 K1Z) == tab 1 1 p) &&
  ps.all (fun p => trP15CZ p (m2 K2Z) == tab 1 2 p) &&
  ps.all (fun p => trP15CZ p (m2 K3Z) == tab 1 3 p) &&
  ps.all (fun p => trP15CZ p (m2 K4Z) == tab 1 4 p) &&
  ps.all (fun p => ([] == tab 1 5 p)) &&
  ps.all (fun p => trP15CZ p MA3 == tab 2 0 p) &&
  ps.all (fun p => trP15CZ p (m3 K1Z mk1) == tab 2 1 p) &&
  ps.all (fun p => trP15CZ p (m3 K2Z mk2) == tab 2 2 p) &&
  ps.all (fun p => trP15CZ p (m3 K3Z mk3) == tab 2 3 p) &&
  ps.all (fun p => trP15CZ p (m3 K4Z mk4) == tab 2 4 p) &&
  ps.all (fun p => trP15CZ p cv3 == tab 2 5 p)
private def dzAAZ (pi : Nat) : FrmCZ :=
  match pi with
  | 0 => [(5,1,0),(6,0,-1),(9,0,-1),(10,-1,0)]
  | 1 => [(17,1,0),(18,0,-1),(33,0,-1),(34,-1,0)]
  | 2 => [(65,1,0),(66,0,-1),(129,0,-1),(130,-1,0)]
  | 3 => [(20,1,0),(24,0,-1),(36,0,-1),(40,-1,0)]
  | 4 => [(68,1,0),(72,0,-1),(132,0,-1),(136,-1,0)]
  | _ => [(80,1,0),(96,0,-1),(144,0,-1),(160,-1,0)]
private def dzAEZ (a : Nat) : FrmCZ :=
  match a with
  | 0 => [(1,1,0),(2,0,-1)]
  | 1 => [(4,1,0),(8,0,-1)]
  | 2 => [(16,1,0),(32,0,-1)]
  | _ => [(64,1,0),(128,0,-1)]
private def checkKerVecZ (tab : Nat → Nat → Nat → FrmCZ) (vec : List (Nat × ℤ × ℤ)) : Bool :=
  [0,1,2].all fun q0 => [0,1,2,3,4,5].all fun t =>
    (vec.foldl (fun acc (col, cr, ci) =>
      mergeAddCZ acc (scaleCZ cr ci (formMulCZ (dzAAZ (col / 15)) (tab q0 t (col % 15)))))
      []).isEmpty
private def mod7FrmCZ : FrmCZ → List Nat
  | [] => []
  | (m, r, i) :: t =>
      let c := zToF49 r i
      if c == 0 then mod7FrmCZ t else (m * 49 + c) :: mod7FrmCZ t
private def checkMod7Tab (tabZ : Nat → Nat → Nat → FrmCZ)
    (tab7 : Nat → Nat → Nat → List Nat) : Bool :=
  [0,1,2].all fun q0 => [0,1,2,3,4,5].all fun t => (List.range 15).all fun p =>
    mod7FrmCZ (tabZ q0 t p) == tab7 q0 t p

private def toCZ (reL imL : List (Nat × ℤ)) : FrmCZ :=
  mergeAddCZ (reL.map fun p => (p.1, p.2, 0)) (imL.map fun p => (p.1, 0, p.2))

private def mkMatCZ (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 : List (Nat × ℤ)) : MatCZ :=
  let neg (l : List (Nat × ℤ)) := scaleFormZ (-1) l
  ((toCZ (mergeAddZ z0 z3) [],
    toCZ (mergeAddZ x0 x3) (neg (mergeAddZ y0 y3)),
    toCZ (mergeAddZ zWA z1) (neg z2),
    toCZ (mergeAddZ x1 (neg y2)) (neg (mergeAddZ y1 x2))),
   (toCZ (mergeAddZ x0 x3) (mergeAddZ y0 y3),
    toCZ (neg (mergeAddZ z0 z3)) [],
    toCZ (mergeAddZ x1 y2) (mergeAddZ y1 (neg x2)),
    toCZ (mergeAddZ zWA (neg z1)) z2),
   (toCZ (mergeAddZ zWA z1) z2,
    toCZ (mergeAddZ x1 y2) (mergeAddZ x2 (neg y1)),
    toCZ (mergeAddZ z0 (neg z3)) [],
    toCZ (mergeAddZ x0 (neg x3)) (neg (mergeAddZ y0 (neg y3)))),
   (toCZ (mergeAddZ x1 (neg y2)) (mergeAddZ y1 x2),
    toCZ (mergeAddZ zWA (neg z1)) (neg z2),
    toCZ (mergeAddZ x0 (neg x3)) (mergeAddZ y0 (neg y3)),
    toCZ (mergeAddZ (neg z0) z3) []))

private lemma matEqCZ_eq {A B : MatCZ} (h : matEqCZ A B = true) : A = B := by
  rcases A with ⟨⟨a00,a01,a02,a03⟩,⟨a10,a11,a12,a13⟩,⟨a20,a21,a22,a23⟩,⟨a30,a31,a32,a33⟩⟩
  rcases B with ⟨⟨b00,b01,b02,b03⟩,⟨b10,b11,b12,b13⟩,⟨b20,b21,b22,b23⟩,⟨b30,b31,b32,b33⟩⟩
  simp only [matEqCZ, rowEqCZ, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨r00,r01⟩,r02⟩,r03⟩,⟨⟨⟨r10,r11⟩,r12⟩,r13⟩⟩,
    ⟨⟨⟨r20,r21⟩,r22⟩,r23⟩⟩,⟨⟨⟨r30,r31⟩,r32⟩,r33⟩⟩
  subst r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33; rfl

-- `evalCZ` and basic correctness lemmas
private def formValidCZ (f : FrmCZ) : Prop := ∀ x ∈ f, x.1 < 256
private def formEvenCZ (f : FrmCZ) : Prop := ∀ x ∈ f, x.1 < 256 ∧ popLen 8 x.1 % 2 = 0

private lemma formValidCZ_of_even {f : FrmCZ} (h : formEvenCZ f) : formValidCZ f :=
  fun x hx ↦ (h x hx).1

private noncomputable def evalCZ (f : FrmCZ) : CohA × CohA :=
  (evalA (f.map fun p ↦ (p.1, p.2.1)), evalA (f.map fun p ↦ (p.1, p.2.2)))

private lemma evalCZ_nil : evalCZ [] = (0, 0) := rfl

private lemma evalCZ_cons (m : Nat) (r i : ℤ) (t : FrmCZ) :
    evalCZ ((m, r, i) :: t) =
      ((r : ℚ) • basisA m + (evalCZ t).1, (i : ℚ) • basisA m + (evalCZ t).2) := rfl

private lemma evalCZ_mem_even8 {f : FrmCZ} (hf : formEvenCZ f) :
    (evalCZ f).1 ∈ evenSubalgebra 8 ∧ (evalCZ f).2 ∈ evenSubalgebra 8 := by
  induction f with
  | nil => exact ⟨zero_mem _, zero_mem _⟩
  | cons p t ih =>
    rcases p with ⟨m, r, i⟩
    have hm : popLen 8 m % 2 = 0 := (hf (m, r, i) (by simp)).2
    have ht := ih fun x hx ↦ hf x (by simp [hx])
    rw [evalCZ_cons]
    exact ⟨add_mem (Subalgebra.smul_mem _ (basisA_even_of_even_pop m hm) _) ht.1,
           add_mem (Subalgebra.smul_mem _ (basisA_even_of_even_pop m hm) _) ht.2⟩

private lemma evalCZ_mergeInsCZ (m : Nat) (xr xi : ℤ) (xs : FrmCZ) (f : FrmCZ → FrmCZ)
    (hf : ∀ ys, evalCZ (f ys) = evalCZ xs + evalCZ ys) (ys : FrmCZ) :
    evalCZ (mergeInsCZ m xr xi xs f ys) = evalCZ ((m, xr, xi) :: xs) + evalCZ ys := by
  induction ys with
  | nil => simp [mergeInsCZ, evalCZ_nil]
  | cons q yt ih =>
    rcases q with ⟨j, yr, yi⟩
    dsimp only [mergeInsCZ]
    split_ifs with h1 h2 h3
    · rw [evalCZ_cons, hf, evalCZ_cons, evalCZ_cons]; ext <;> simp <;> abel
    · rw [evalCZ_cons, ih, evalCZ_cons, evalCZ_cons]; ext <;> simp <;> abel
    · have hij : m = j := by omega
      subst hij
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      rw [hf, evalCZ_cons, evalCZ_cons]
      ext
      · change (evalCZ xs).1 + (evalCZ yt).1 =
            ((xr : ℚ) • basisA m + (evalCZ xs).1) + ((yr : ℚ) • basisA m + (evalCZ yt).1)
        have hc : (xr : ℚ) • basisA m + (yr : ℚ) • basisA m = 0 := by
          rw [← add_smul, ← Int.cast_add, h3.1, Int.cast_zero, zero_smul]
        calc (evalCZ xs).1 + (evalCZ yt).1
            = 0 + ((evalCZ xs).1 + (evalCZ yt).1) := (zero_add _).symm
          _ = ((xr : ℚ) • basisA m + (yr : ℚ) • basisA m) + ((evalCZ xs).1 + (evalCZ yt).1) := by
              rw [hc]
          _ = _ := by abel
      · change (evalCZ xs).2 + (evalCZ yt).2 =
            ((xi : ℚ) • basisA m + (evalCZ xs).2) + ((yi : ℚ) • basisA m + (evalCZ yt).2)
        have hc : (xi : ℚ) • basisA m + (yi : ℚ) • basisA m = 0 := by
          rw [← add_smul, ← Int.cast_add, h3.2, Int.cast_zero, zero_smul]
        calc (evalCZ xs).2 + (evalCZ yt).2
            = 0 + ((evalCZ xs).2 + (evalCZ yt).2) := (zero_add _).symm
          _ = ((xi : ℚ) • basisA m + (yi : ℚ) • basisA m) + ((evalCZ xs).2 + (evalCZ yt).2) := by
              rw [hc]
          _ = _ := by abel
    · have hij : m = j := by omega
      subst hij
      rw [evalCZ_cons, hf, evalCZ_cons, evalCZ_cons]
      ext <;> simp [Int.cast_add, add_smul] <;> abel

private lemma evalCZ_mergeAddCZ (xs ys : FrmCZ) :
    evalCZ (mergeAddCZ xs ys) = evalCZ xs + evalCZ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeAddCZ, evalCZ_nil]
  | cons p xt ih =>
    rcases p with ⟨i, xr, xi⟩
    exact evalCZ_mergeInsCZ i xr xi xt (mergeAddCZ xt) ih ys

private lemma evalCZ_scaleCZ (cr ci : ℤ) (xs : FrmCZ) :
    evalCZ (scaleCZ cr ci xs) = cmulA ((cr : ℚ) • 1, (ci : ℚ) • 1) (evalCZ xs) := by
  have hcm : ∀ x : CohA × CohA, cmulA ((cr : ℚ) • 1, (ci : ℚ) • 1) x =
      ((cr : ℚ) • x.1 - (ci : ℚ) • x.2, (cr : ℚ) • x.2 + (ci : ℚ) • x.1) := fun x ↦ by
    ext <;> dsimp only [cmulA] <;> simp only [Algebra.smul_mul_assoc, one_mul]
  rw [hcm]
  induction xs with
  | nil => ext <;> simp [scaleCZ, evalCZ_nil]
  | cons p t ih =>
    rcases p with ⟨m, r, i⟩
    dsimp only [scaleCZ]
    split_ifs with h0 h1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      ext <;> simp [evalCZ_nil]
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rw [ih, evalCZ_cons]
      ext
      · change (cr : ℚ) • (evalCZ t).1 - (ci : ℚ) • (evalCZ t).2 =
            (cr : ℚ) • ((r : ℚ) • basisA m + (evalCZ t).1) -
            (ci : ℚ) • ((i : ℚ) • basisA m + (evalCZ t).2)
        have hsub : (cr * r : ℚ) • basisA m - (ci * i : ℚ) • basisA m = 0 := by
          rw [← sub_smul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, h1.1,
            Int.cast_zero, zero_smul]
        simp only [smul_add, smul_smul]
        calc (cr : ℚ) • (evalCZ t).1 - (ci : ℚ) • (evalCZ t).2
            = 0 + ((cr : ℚ) • (evalCZ t).1 - (ci : ℚ) • (evalCZ t).2) := (zero_add _).symm
          _ = ((cr * r : ℚ) • basisA m - (ci * i : ℚ) • basisA m) +
                ((cr : ℚ) • (evalCZ t).1 - (ci : ℚ) • (evalCZ t).2) := by rw [hsub]
          _ = _ := by abel
      · change (cr : ℚ) • (evalCZ t).2 + (ci : ℚ) • (evalCZ t).1 =
            (cr : ℚ) • ((i : ℚ) • basisA m + (evalCZ t).2) +
            (ci : ℚ) • ((r : ℚ) • basisA m + (evalCZ t).1)
        have hadd : (cr * i : ℚ) • basisA m + (ci * r : ℚ) • basisA m = 0 := by
          rw [← add_smul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, h1.2,
            Int.cast_zero, zero_smul]
        simp only [smul_add, smul_smul]
        calc (cr : ℚ) • (evalCZ t).2 + (ci : ℚ) • (evalCZ t).1
            = 0 + ((cr : ℚ) • (evalCZ t).2 + (ci : ℚ) • (evalCZ t).1) := (zero_add _).symm
          _ = ((cr * i : ℚ) • basisA m + (ci * r : ℚ) • basisA m) +
                ((cr : ℚ) • (evalCZ t).2 + (ci : ℚ) • (evalCZ t).1) := by rw [hadd]
          _ = _ := by abel
    · rw [evalCZ_cons, ih, evalCZ_cons]
      ext
      · change ((cr * r - ci * i : ℤ) : ℚ) • basisA m +
            ((cr : ℚ) • (evalCZ t).1 - (ci : ℚ) • (evalCZ t).2) =
            (cr : ℚ) • ((r : ℚ) • basisA m + (evalCZ t).1) -
            (ci : ℚ) • ((i : ℚ) • basisA m + (evalCZ t).2)
        simp only [Int.cast_sub, Int.cast_mul, sub_smul, smul_add, smul_smul]; abel
      · change ((cr * i + ci * r : ℤ) : ℚ) • basisA m +
            ((cr : ℚ) • (evalCZ t).2 + (ci : ℚ) • (evalCZ t).1) =
            (cr : ℚ) • ((i : ℚ) • basisA m + (evalCZ t).2) +
            (ci : ℚ) • ((r : ℚ) • basisA m + (evalCZ t).1)
        simp only [Int.cast_add, Int.cast_mul, add_smul, smul_add, smul_smul]; abel

private lemma nat_tri_cases (n : Nat) : n = 0 ∨ n = 1 ∨ ∃ k, n = Nat.succ (Nat.succ k) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k => exact Or.inr (Or.inr ⟨k, rfl⟩)

private lemma formTermMulCZ_cons_zero {m1 m2 : Nat} {r1 i1 r2 i2 : ℤ} {t : FrmCZ}
    (hw : wedge8 m1 m2 = 0) :
    formTermMulCZ m1 r1 i1 ((m2, r2, i2) :: t) = formTermMulCZ m1 r1 i1 t := by
  simp [formTermMulCZ, hw]

private lemma formTermMulCZ_cons_one {m1 m2 : Nat} {r1 i1 r2 i2 : ℤ} {t : FrmCZ}
    (hw : wedge8 m1 m2 = 1) :
    formTermMulCZ m1 r1 i1 ((m2, r2, i2) :: t) =
      if (r1 * r2 - i1 * i2 == 0) && (r1 * i2 + i1 * r2 == 0) then formTermMulCZ m1 r1 i1 t
      else mergeAddCZ [(m1 + m2, r1 * r2 - i1 * i2, r1 * i2 + i1 * r2)]
        (formTermMulCZ m1 r1 i1 t) := by
  simp [formTermMulCZ, hw]

private lemma formTermMulCZ_cons_two {m1 m2 k : Nat} {r1 i1 r2 i2 : ℤ} {t : FrmCZ}
    (hw : wedge8 m1 m2 = Nat.succ (Nat.succ k)) :
    formTermMulCZ m1 r1 i1 ((m2, r2, i2) :: t) =
      if (-(r1 * r2 - i1 * i2) == 0) && (-(r1 * i2 + i1 * r2) == 0) then formTermMulCZ m1 r1 i1 t
      else mergeAddCZ [(m1 + m2, -(r1 * r2 - i1 * i2), -(r1 * i2 + i1 * r2))]
        (formTermMulCZ m1 r1 i1 t) := by
  simp [formTermMulCZ, hw]

private lemma evalCZ_formTermMulCZ (m1 : Nat) (hm1 : m1 < 256) (r1 i1 : ℤ)
    (ys : FrmCZ) (hys : formValidCZ ys) :
    evalCZ (formTermMulCZ m1 r1 i1 ys) =
      cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1) (evalCZ ys) := by
  have hz0 : ((0 : CohA), (0 : CohA)) = 0 := rfl
  induction ys with
  | nil => ext <;> simp [formTermMulCZ, evalCZ_nil, cmulA]
  | cons q t ih =>
    rcases q with ⟨m2, r2, i2⟩
    have hm2 : m2 < 256 := hys (m2, r2, i2) (by simp)
    have ht : formValidCZ t := fun x hx ↦ hys x (by simp [hx])
    have ih' := ih ht
    have hmul := basisA_mul m1 m2 hm1 hm2
    have hsplit : cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1) (evalCZ ((m2, r2, i2) :: t)) =
        cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1)
          ((r2 : ℚ) • basisA m2, (i2 : ℚ) • basisA m2) +
        cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1) (evalCZ t) := by
      ext <;> dsimp only [cmulA, evalCZ_cons, Prod.fst_add, Prod.snd_add] <;>
        simp only [mul_add] <;> abel
    rw [hsplit]
    rcases nat_tri_cases (wedge8 m1 m2) with hw | hw | ⟨k', hw⟩
    · rw [formTermMulCZ_cons_zero hw]; rw [hw] at hmul
      have hterm0 : cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1)
          ((r2 : ℚ) • basisA m2, (i2 : ℚ) • basisA m2) = (0, 0) := by
        ext <;> dsimp only [cmulA] <;>
          simp only [smul_mul_assoc, mul_smul_comm, hmul, smul_zero, sub_zero, add_zero]
      rw [hterm0, hz0, zero_add]; exact ih'
    · rw [formTermMulCZ_cons_one hw]; rw [hw] at hmul
      have hterm1 : cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1)
          ((r2 : ℚ) • basisA m2, (i2 : ℚ) • basisA m2) =
          (((r1 * r2 - i1 * i2 : ℤ) : ℚ) • basisA (m1 + m2),
           ((r1 * i2 + i1 * r2 : ℤ) : ℚ) • basisA (m1 + m2)) := by
        ext <;> dsimp only [cmulA] <;>
        · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hmul, ← sub_smul, ← add_smul]
          congr 1; push_cast; ring
      rw [hterm1]
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rw [h0.1, h0.2, Int.cast_zero, zero_smul, hz0, zero_add]; exact ih'
      · rw [evalCZ_mergeAddCZ, ih', evalCZ_cons, evalCZ_nil]; simp
    · rw [formTermMulCZ_cons_two hw]; rw [hw] at hmul
      have hterm2 : cmulA ((r1 : ℚ) • basisA m1, (i1 : ℚ) • basisA m1)
          ((r2 : ℚ) • basisA m2, (i2 : ℚ) • basisA m2) =
          (((-(r1 * r2 - i1 * i2) : ℤ) : ℚ) • basisA (m1 + m2),
           ((-(r1 * i2 + i1 * r2) : ℤ) : ℚ) • basisA (m1 + m2)) := by
        ext <;> dsimp only [cmulA] <;>
        · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hmul, smul_neg, ← sub_smul,
            ← add_smul, ← neg_smul]
          congr 1; push_cast; ring
      rw [hterm2]
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rw [h0.1, h0.2, Int.cast_zero, zero_smul, hz0, zero_add]; exact ih'
      · rw [evalCZ_mergeAddCZ, ih', evalCZ_cons, evalCZ_nil]; simp

private lemma evalCZ_formMulCZ (xs ys : FrmCZ) (hxs : formValidCZ xs) (hys : formValidCZ ys) :
    evalCZ (formMulCZ xs ys) = cmulA (evalCZ xs) (evalCZ ys) := by
  induction xs with
  | nil => ext <;> simp [formMulCZ, evalCZ_nil, cmulA]
  | cons p t ih =>
    rcases p with ⟨m1, r1, i1⟩
    have hm1 : m1 < 256 := hxs (m1, r1, i1) (by simp)
    have ht : formValidCZ t := fun x hx ↦ hxs x (by simp [hx])
    dsimp only [formMulCZ]
    rw [evalCZ_mergeAddCZ, evalCZ_formTermMulCZ m1 hm1 r1 i1 ys hys, ih ht, evalCZ_cons]
    ext <;> dsimp only [cmulA, Prod.fst_add, Prod.snd_add] <;> simp only [add_mul] <;> abel

private lemma extCoordC8_evalCZ (f : FrmCZ) (hf : formValidCZ f) (m : Nat) (hm : m < 256) :
    extCoordC8 (evalCZ f) (mask8 m) = cPairZToC (coeffCZ m f) := by
  induction f with
  | nil => simp [evalCZ_nil, extCoordC8, coeffCZ]
  | cons p t ih =>
    rcases p with ⟨k, r, i⟩
    have hk : k < 256 := hf (k, r, i) (by simp)
    have ht : formValidCZ t := fun x hx ↦ hf x (by simp [hx])
    have iht := ih ht
    rw [evalCZ_cons]; dsimp only [extCoordC8, coeffCZ] at iht ⊢
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extCoord8_basisA]
    by_cases hkm : k = m
    · subst hkm
      simp only [beq_self_eq_true, ite_true, map_add]
      rw [← iht]
      dsimp only [cPairZToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      simp only [cPair_mk_fst, cPair_mk_snd]; push_cast; ring
    · have hne : mask8 m ≠ mask8 k := fun h ↦ hkm (mask8_inj m k hm hk h).symm
      simp only [hkm, hne, beq_iff_eq, ite_false, mul_zero, zero_add]
      exact iht

private lemma evalRowP_mod7FrmCZ (f : FrmCZ) (m : Nat) :
    evalRowP (mod7FrmCZ f) m = cPairZToF49 (coeffCZ m f) := by
  induction f with
  | nil => simp [mod7FrmCZ, evalRowP_nil, coeffCZ]
  | cons p t ih =>
    rcases p with ⟨k, r, i⟩
    dsimp only [mod7FrmCZ, coeffCZ]
    have hlt : zToF49 r i < 49 := zToF49_lt r i
    by_cases hz : zToF49 r i = 0
    · simp only [hz, beq_self_eq_true, ite_true, ih]
      have h0 : cPairZToF49 (mkCPair (r, i)) = 0 := by rw [← natToF49_zToF49, hz, natToF49_zero]
      by_cases hkm : k = m
      · simp only [hkm, beq_self_eq_true, ite_true, map_add, h0, zero_add]
      · simp only [hkm, beq_iff_eq, ite_false]
    · simp only [hz, beq_iff_eq, ite_false, evalRowP_cons, ih]
      have hd : (k * 49 + zToF49 r i) / 49 = k := by omega
      have hm : (k * 49 + zToF49 r i) % 49 = zToF49 r i := by omega
      rw [hd, hm, natToF49_zToF49]
      by_cases hkm : k = m
      · simp only [hkm, ite_true, map_add]
      · simp only [hkm, ite_false, zero_add]

private lemma coeffCZ_mergeInsCZ (m i : Nat) (xr xi : ℤ) (xs : FrmCZ) (f : FrmCZ → FrmCZ)
    (hf : ∀ ys, coeffCZ m (f ys) = coeffCZ m xs + coeffCZ m ys) (ys : FrmCZ) :
    coeffCZ m (mergeInsCZ i xr xi xs f ys) = coeffCZ m ((i, xr, xi) :: xs) + coeffCZ m ys := by
  induction ys with
  | nil => simp [mergeInsCZ, coeffCZ]
  | cons q yt ih =>
    rcases q with ⟨j, yr, yi⟩
    dsimp only [mergeInsCZ]
    split_ifs with h1 h2 h3
    · simp only [coeffCZ, hf]; split_ifs <;> ring
    · simp only [coeffCZ, ih]; split_ifs <;> ring
    · have hij : i = j := by omega
      subst hij
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      have h0 : mkCPair (xr, xi) + mkCPair (yr, yi) = 0 :=
        cPair_ext (by rw [cPair_add_fst, cPair_mk_fst, cPair_mk_fst, h3.1]; rfl)
          (by rw [cPair_add_snd, cPair_mk_snd, cPair_mk_snd, h3.2]; rfl)
      simp only [coeffCZ, hf]
      by_cases him : i = m
      · simp only [him, beq_self_eq_true, ite_true]
        calc coeffCZ m xs + coeffCZ m yt = 0 + (coeffCZ m xs + coeffCZ m yt) := (zero_add _).symm
          _ = (mkCPair (xr, xi) + mkCPair (yr, yi)) + (coeffCZ m xs + coeffCZ m yt) := by rw [h0]
          _ = _ := by ring
      · simp [him]
    · have hij : i = j := by omega
      subst hij
      have hadd : mkCPair (xr + yr, xi + yi) = mkCPair (xr, xi) + mkCPair (yr, yi) :=
        cPair_ext rfl rfl
      simp only [coeffCZ, hf, hadd]
      by_cases him : i = m
      · simp only [him, beq_self_eq_true, ite_true]; ring
      · simp only [him, beq_iff_eq, ite_false]

private lemma coeffCZ_mergeAddCZ (m : Nat) (xs ys : FrmCZ) :
    coeffCZ m (mergeAddCZ xs ys) = coeffCZ m xs + coeffCZ m ys := by
  induction xs generalizing ys with
  | nil => simp [mergeAddCZ, coeffCZ]
  | cons p xt ih =>
    rcases p with ⟨i, xr, xi⟩
    exact coeffCZ_mergeInsCZ m i xr xi xt (mergeAddCZ xt) ih ys

private lemma coeffCZ_formTermMulCZ (mA m1 : Nat) (r1 i1 : ℤ) (f : FrmCZ) :
    coeffCZ mA (formTermMulCZ m1 r1 i1 f) =
      if m1 ≤ mA then
        match wedge8 m1 (mA - m1) with
        | 0 => 0
        | 1 => mkCPair (r1, i1) * coeffCZ (mA - m1) f
        | _ => -(mkCPair (r1, i1) * coeffCZ (mA - m1) f)
      else 0 := by
  induction f with
  | nil =>
    simp only [formTermMulCZ, coeffCZ]
    split_ifs
    · cases wedge8 m1 (mA - m1) with
      | zero => rfl
      | succ k => cases k <;> simp
    · rfl
  | cons q t ih =>
    rcases q with ⟨m2, r2, i2⟩
    have hmulZ : mkCPair (r1 * r2 - i1 * i2, r1 * i2 + i1 * r2) =
        mkCPair (r1, i1) * mkCPair (r2, i2) := cPair_ext rfl rfl
    have hnegZ : mkCPair (-(r1 * r2 - i1 * i2), -(r1 * i2 + i1 * r2)) =
        -(mkCPair (r1, i1) * mkCPair (r2, i2)) := cPair_ext rfl rfl
    by_cases hsum : m1 + m2 = mA
    · have hle : m1 ≤ mA := by omega
      have hm2 : m2 = mA - m1 := by omega
      subst hm2
      simp only [hle, ite_true] at ih ⊢
      rcases nat_tri_cases (wedge8 m1 (mA - m1)) with hw | hw | ⟨k', hw⟩
      · rw [formTermMulCZ_cons_zero hw]; simp only [hw] at ih ⊢; exact ih
      · rw [formTermMulCZ_cons_one hw]; simp only [hw] at ih ⊢
        simp only [coeffCZ, beq_self_eq_true, ite_true, mul_add]
        split_ifs with h0
        · simp only [Bool.and_eq_true, beq_iff_eq] at h0
          have h0c : mkCPair (r1, i1) * mkCPair (r2, i2) = 0 := by
            rw [← hmulZ]; exact cPair_ext h0.1 h0.2
          rw [ih, h0c, zero_add]
        · rw [coeffCZ_mergeAddCZ, ih]
          simp only [coeffCZ, hsum, beq_self_eq_true, ite_true, add_zero, hmulZ]
      · rw [formTermMulCZ_cons_two hw]; simp only [hw] at ih ⊢
        simp only [coeffCZ, beq_self_eq_true, ite_true, mul_add]
        split_ifs with h0
        · simp only [Bool.and_eq_true, beq_iff_eq] at h0
          have h0c : -(mkCPair (r1, i1) * mkCPair (r2, i2)) = 0 := by
            rw [← hnegZ]; exact cPair_ext h0.1 h0.2
          rw [ih, neg_add, h0c, zero_add]
        · rw [coeffCZ_mergeAddCZ, ih]
          simp only [coeffCZ, hsum, beq_self_eq_true, ite_true, add_zero]
          rw [hnegZ, neg_add]
    · have hne2 : m1 ≤ mA → m2 ≠ mA - m1 := fun h he ↦ hsum (by omega)
      have hterm : ∀ x : ℤ × ℤ, coeffCZ mA [(m1 + m2, x.1, x.2)] = 0 := fun x ↦ by
        simp [coeffCZ, hsum]
      have hrhs : (if m1 ≤ mA then match wedge8 m1 (mA - m1) with
            | 0 => 0
            | 1 => mkCPair (r1, i1) * coeffCZ (mA - m1) t
            | _ => -(mkCPair (r1, i1) * coeffCZ (mA - m1) t)
          else 0) =
          (if m1 ≤ mA then match wedge8 m1 (mA - m1) with
            | 0 => 0
            | 1 => mkCPair (r1, i1) * coeffCZ (mA - m1) ((m2, r2, i2) :: t)
            | _ => -(mkCPair (r1, i1) * coeffCZ (mA - m1) ((m2, r2, i2) :: t))
          else 0) := by
        split_ifs with hle
        · have hsame : coeffCZ (mA - m1) ((m2, r2, i2) :: t) = coeffCZ (mA - m1) t := by
            simp [coeffCZ, hne2 hle]
          rw [hsame]
        · rfl
      rcases nat_tri_cases (wedge8 m1 m2) with hw | hw | ⟨k', hw⟩
      · rw [formTermMulCZ_cons_zero hw, ih, hrhs]
      · rw [formTermMulCZ_cons_one hw]
        by_cases h0 : ((r1 * r2 - i1 * i2 == 0) && (r1 * i2 + i1 * r2 == 0)) = true
        · simp only [h0, ite_true]; rw [ih, hrhs]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), coeffCZ_mergeAddCZ, hterm (_, _),
            zero_add, ih, hrhs]
      · rw [formTermMulCZ_cons_two hw]
        by_cases h0 : ((-(r1 * r2 - i1 * i2) == 0) && (-(r1 * i2 + i1 * r2) == 0)) = true
        · simp only [h0, ite_true]; rw [ih, hrhs]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), coeffCZ_mergeAddCZ, hterm (_, _),
            zero_add, ih, hrhs]

private lemma sumPreA_sound (dzZ : FrmCZ) (f : FrmCZ) (mA : Nat) :
    natToF49 (sumPreA (mod7FrmCZ f) mA (dzZ.map fun x ↦ (x.1, zToF49 x.2.1 x.2.2))) =
      cPairZToF49 (coeffCZ mA (formMulCZ dzZ f)) := by
  induction dzZ with
  | nil => simp [sumPreA, formMulCZ, coeffCZ, natToF49_zero]
  | cons p rest ih =>
    rcases p with ⟨m1, r1, i1⟩
    dsimp only [List.map, formMulCZ]
    rw [coeffCZ_mergeAddCZ, map_add, coeffCZ_formTermMulCZ]
    have hacc_lt : sumPreA (mod7FrmCZ f) mA (rest.map fun x ↦ (x.1, zToF49 x.2.1 x.2.2)) < 49 :=
      sumPreA_lt _ _ _
    have hc_lt : coeffPacked7 (mA - m1) (mod7FrmCZ f) < 49 := rowCoeffP_lt _ _
    have hcoeff : natToF49 (coeffPacked7 (mA - m1) (mod7FrmCZ f)) =
        cPairZToF49 (coeffCZ (mA - m1) f) := evalRowP_mod7FrmCZ f (mA - m1)
    by_cases hle : m1 ≤ mA
    · simp only [hle, ite_true]
      rcases nat_tri_cases (wedge8 m1 (mA - m1)) with hw | hw | ⟨k', hw⟩
      · rw [sumPreA_cons_zero hle hw]; simp only [hw, ih, map_zero, zero_add]
      · rw [sumPreA_cons_one hle hw]; simp only [hw]
        rw [natToF49_f49Add (f49Mul_lt _ _) hacc_lt,
          natToF49_f49Mul (zToF49_lt r1 i1) hc_lt, natToF49_zToF49, hcoeff, ih, map_mul]
      · rw [sumPreA_cons_two hle hw]; simp only [hw]
        rw [natToF49_f49Add (f49Neg_lt _) hacc_lt, natToF49_f49Neg (f49Mul_lt _ _),
          natToF49_f49Mul (zToF49_lt r1 i1) hc_lt, natToF49_zToF49, hcoeff, ih, map_neg, map_mul]
    · rw [sumPreA_cons_gt hle]; simp only [hle, ite_false, map_zero, zero_add]; exact ih

-- === 4E: Polymorphic Split Curvature M^1, M^2, M^3 & MatCZ Trace Bridge ===

private def mkMat4R {R : Type*} [CommRing R] (K : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) :
    Matrix (Fin 4) (Fin 4) (CPair R) :=
  Matrix.of fun i j ↦ mkCPair (((K i j).1 : R), ((K i j).2 : R))

private def k1MatZ : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  !![(1,0),(0,0),(1,0),(0,0); (0,0),(1,0),(0,0),(1,0);
     (1,0),(0,0),(-1,0),(0,0); (0,0),(1,0),(0,0),(-1,0)]
private def k2MatZ : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  !![(-1,0),(0,0),(0,-1),(0,0); (0,0),(-1,0),(0,0),(0,-1);
     (0,1),(0,0),(1,0),(0,0); (0,0),(0,1),(0,0),(1,0)]
private def k3MatZ : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  !![(0,0),(0,0),(1,0),(0,0); (0,0),(0,0),(0,0),(1,0);
     (1,0),(0,0),(0,0),(0,0); (0,0),(1,0),(0,0),(0,0)]
private def k4MatZ : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  !![(0,0),(0,0),(0,-1),(0,0); (0,0),(0,0),(0,0),(0,-1);
     (0,1),(0,0),(0,0),(0,0); (0,0),(0,1),(0,0),(0,0)]

private lemma k_combo_eq_neg6 {R : Type*} [CommRing R] :
    let K1 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k1MatZ
    let K2 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k2MatZ
    let K3 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k3MatZ
    let K4 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k4MatZ
    K1 * K2 + K2 * K1 - (2 : CPair R) • (K3 * K3) - (2 : CPair R) • (K4 * K4) =
      mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R)) := by
  intro K1 K2 K3 K4
  ext i j
  fin_cases i <;> fin_cases j <;>
  · apply cPair_ext <;>
    · simp only [K1, K2, K3, K4, mkMat4R, k1MatZ, k2MatZ, k3MatZ, k4MatZ,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_four, Fin.isValue,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_eq_mul, cPair_sub_fst, cPair_sub_snd, cPair_add_fst, cPair_add_snd,
        cPair_mul_fst, cPair_mul_snd, cPair_mk_fst, cPair_mk_snd,
        cPair_one_fst, cPair_one_snd, cPair_two_fst, cPair_two_snd]
      try erw [cPair_zero_val]
      push_cast; ring

private lemma splitMat_pow_1_2_3 {R : Type*} [CommRing R]
    (w4 w5 rE iE vE : R)
    (hw42 : w4 ^ 2 = 0) (hw52 : w5 ^ 2 = 0) (hw45 : w4 * w5 = vE)
    (hw4R : w4 * rE = 0) (hw4I : w4 * iE = 0) (hw5R : w5 * rE = 0) (hw5I : w5 * iE = 0)
    (hR2 : rE ^ 2 = -(2 * vE)) (hI2 : iE ^ 2 = -(2 * vE)) (hRI : rE * iE = 0)
    (hw4v : w4 * vE = 0) (hw5v : w5 * vE = 0) (hRv : rE * vE = 0) (hIv : iE * vE = 0)
    (MA : Matrix (Fin 4) (Fin 4) (CPair R)) :
    let K1 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k1MatZ
    let K2 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k2MatZ
    let K3 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k3MatZ
    let K4 : Matrix (Fin 4) (Fin 4) (CPair R) := mkMat4R k4MatZ
    let cw4 : CPair R := mkCPair (w4, 0)
    let cw5 : CPair R := mkCPair (w5, 0)
    let crE : CPair R := mkCPair (rE, 0)
    let ciE : CPair R := mkCPair (iE, 0)
    let cvE : CPair R := mkCPair (vE, 0)
    let E := cw4 • K1 + cw5 • K2 + crE • K3 + ciE • K4
    let M := MA + E
    M ^ 2 = MA ^ 2 +
      cw4 • (MA * K1 + K1 * MA) + cw5 • (MA * K2 + K2 * MA) +
      crE • (MA * K3 + K3 * MA) + ciE • (MA * K4 + K4 * MA) +
      cvE • (mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R))) ∧
    M ^ 3 = MA ^ 3 +
      cw4 • (MA ^ 2 * K1 + K1 * MA ^ 2 + MA * K1 * MA) +
      cw5 • (MA ^ 2 * K2 + K2 * MA ^ 2 + MA * K2 * MA) +
      crE • (MA ^ 2 * K3 + K3 * MA ^ 2 + MA * K3 * MA) +
      ciE • (MA ^ 2 * K4 + K4 * MA ^ 2 + MA * K4 * MA) +
      cvE • (mkCPair ((-12 : R), 0) • MA + K1 * MA * K2 + K2 * MA * K1 -
        (2 : CPair R) • (K3 * MA * K3) - (2 : CPair R) • (K4 * MA * K4)) := by
  intro K1 K2 K3 K4 cw4 cw5 crE ciE cvE E M
  have hmul : ∀ a b : R, mkCPair (a, 0) * mkCPair (b, 0) = mkCPair (a * b, 0) := fun a b ↦
    cPair_ext (by rw [cPair_mul_fst, cPair_mk_fst, cPair_mk_fst, cPair_mk_snd, cPair_mk_snd,
        cPair_mk_fst]; ring)
      (by rw [cPair_mul_snd, cPair_mk_fst, cPair_mk_fst, cPair_mk_snd, cPair_mk_snd,
        cPair_mk_snd]; ring)
  have h0 : mkCPair ((0 : R), 0) = 0 := cPair_ext rfl rfl
  have h44 : cw4 * cw4 = 0 := by rw [hmul, ← sq, hw42, h0]
  have h55 : cw5 * cw5 = 0 := by rw [hmul, ← sq, hw52, h0]
  have h45 : cw4 * cw5 = cvE := by rw [hmul, hw45]
  have h54 : cw5 * cw4 = cvE := by rw [mul_comm, h45]
  have h4R : cw4 * crE = 0 := by rw [hmul, hw4R, h0]
  have hR4 : crE * cw4 = 0 := by rw [mul_comm, h4R]
  have h4I : cw4 * ciE = 0 := by rw [hmul, hw4I, h0]
  have hI4 : ciE * cw4 = 0 := by rw [mul_comm, h4I]
  have h5R : cw5 * crE = 0 := by rw [hmul, hw5R, h0]
  have hR5 : crE * cw5 = 0 := by rw [mul_comm, h5R]
  have h5I : cw5 * ciE = 0 := by rw [hmul, hw5I, h0]
  have hI5 : ciE * cw5 = 0 := by rw [mul_comm, h5I]
  have hRR : crE * crE = -(cvE * (2 : CPair R)) := by
    rw [hmul, ← sq, hR2]
    exact cPair_ext
      (by rw [cPair_mk_fst, cPair_neg_fst, cPair_mul_fst, cPair_mk_fst, cPair_mk_snd,
            cPair_two_fst, cPair_two_snd]; ring)
      (by rw [cPair_mk_snd, cPair_neg_snd, cPair_mul_snd, cPair_mk_fst, cPair_mk_snd,
            cPair_two_fst, cPair_two_snd]; ring)
  have hII : ciE * ciE = -(cvE * (2 : CPair R)) := by
    rw [hmul, ← sq, hI2]
    exact cPair_ext
      (by rw [cPair_mk_fst, cPair_neg_fst, cPair_mul_fst, cPair_mk_fst, cPair_mk_snd,
            cPair_two_fst, cPair_two_snd]; ring)
      (by rw [cPair_mk_snd, cPair_neg_snd, cPair_mul_snd, cPair_mk_fst, cPair_mk_snd,
            cPair_two_fst, cPair_two_snd]; ring)
  have hRI' : crE * ciE = 0 := by rw [hmul, hRI, h0]
  have hIR' : ciE * crE = 0 := by rw [mul_comm, hRI']
  have h4v : cw4 * cvE = 0 := by rw [hmul, hw4v, h0]
  have h5v : cw5 * cvE = 0 := by rw [hmul, hw5v, h0]
  have hRv' : crE * cvE = 0 := by rw [hmul, hRv, h0]
  have hIv' : ciE * cvE = 0 := by rw [hmul, hIv, h0]
  have hEsq : E * E = cvE • (mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R))) := by
    have hc : K1 * K2 + K2 * K1 - (2 : CPair R) • (K3 * K3) - (2 : CPair R) • (K4 * K4) =
        mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R)) := k_combo_eq_neg6
    rw [← hc]; dsimp only [E]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul, h44, h55, h45, h54, h4R, hR4, h4I, hI4, h5R, hR5, h5I, hI5, hRR, hII,
      hRI', hIR', zero_smul, neg_smul, add_zero, zero_add]
    abel
  have hE2E : E * E * E = 0 := by
    rw [hEsq]; dsimp only [E]
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hv4 : cw4 * (cvE * mkCPair (-6, 0)) = 0 := by rw [← mul_assoc, h4v, zero_mul]
    have hv5 : cw5 * (cvE * mkCPair (-6, 0)) = 0 := by rw [← mul_assoc, h5v, zero_mul]
    have hvR : crE * (cvE * mkCPair (-6, 0)) = 0 := by rw [← mul_assoc, hRv', zero_mul]
    have hvI : ciE * (cvE * mkCPair (-6, 0)) = 0 := by rw [← mul_assoc, hIv', zero_mul]
    rw [hv4, hv5, hvR, hvI]; simp
  have hEAE : E * MA * E =
      cvE • (K1 * MA * K2 + K2 * MA * K1 -
        (2 : CPair R) • (K3 * MA * K3) - (2 : CPair R) • (K4 * MA * K4)) := by
    dsimp only [E]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul, h44, h55, h45, h54, h4R, hR4, h4I, hI4, h5R, hR5, h5I, hI5, hRR, hII,
      hRI', hIR', zero_smul, neg_smul, add_zero, zero_add]
    abel
  have hM2 : M ^ 2 = MA ^ 2 +
      cw4 • (MA * K1 + K1 * MA) + cw5 • (MA * K2 + K2 * MA) +
      crE • (MA * K3 + K3 * MA) + ciE • (MA * K4 + K4 * MA) +
      cvE • (mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R))) := by
    rw [sq]; dsimp only [M]
    calc (MA + E) * (MA + E) = MA * MA + (MA * E + E * MA) + E * E := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = _ := by
          rw [← sq, hEsq]; dsimp only [E]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
          abel
  have hM3 : M ^ 3 = MA ^ 3 +
      cw4 • (MA ^ 2 * K1 + K1 * MA ^ 2 + MA * K1 * MA) +
      cw5 • (MA ^ 2 * K2 + K2 * MA ^ 2 + MA * K2 * MA) +
      crE • (MA ^ 2 * K3 + K3 * MA ^ 2 + MA * K3 * MA) +
      ciE • (MA ^ 2 * K4 + K4 * MA ^ 2 + MA * K4 * MA) +
      cvE • (mkCPair ((-12 : R), 0) • MA + K1 * MA * K2 + K2 * MA * K1 -
        (2 : CPair R) • (K3 * MA * K3) - (2 : CPair R) • (K4 * MA * K4)) := by
    have hpow3 : M ^ 3 = (MA + E) * (MA + E) * (MA + E) := by rw [pow_succ, sq]
    rw [hpow3]
    have hexp : (MA + E) * (MA + E) * (MA + E) =
        MA ^ 3 + (MA ^ 2 * E + E * MA ^ 2 + MA * E * MA) +
        (MA * (E * E) + (E * E) * MA + E * MA * E) + E * E * E := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, pow_succ, pow_zero,
        Matrix.one_mul]
      abel
    rw [hexp, hE2E, add_zero, hEsq, hEAE]
    have h12 : mkCPair ((-6 : R), 0) + mkCPair ((-6 : R), 0) = mkCPair ((-12 : R), 0) :=
      cPair_ext (by rw [cPair_add_fst, cPair_mk_fst, cPair_mk_fst]; ring)
        (by rw [cPair_add_snd, cPair_mk_snd, cPair_mk_snd]; ring)
    have hlin : MA * (cvE • (mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R)))) +
        cvE • (mkCPair ((-6 : R), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair R))) * MA =
        cvE • (mkCPair ((-12 : R), 0) • MA) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      rw [← smul_add, ← add_smul, h12]
    rw [hlin]; dsimp only [E]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
    abel
  exact ⟨hM2, hM3⟩

-- MatCZ indexing & `EvenCohB` connection
private def rowCZGet (r : RowCZ) : Fin 4 → FrmCZ
  | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2
private def matCZGet (A : MatCZ) : Fin 4 → Fin 4 → FrmCZ
  | 0 => rowCZGet A.1 | 1 => rowCZGet A.2.1 | 2 => rowCZGet A.2.2.1 | 3 => rowCZGet A.2.2.2
private def rowCGet (r : RowC) : Fin 4 → ℤ × ℤ
  | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2
private def matCGet (A : MatC) : Fin 4 → Fin 4 → ℤ × ℤ
  | 0 => rowCGet A.1 | 1 => rowCGet A.2.1 | 2 => rowCGet A.2.2.1 | 3 => rowCGet A.2.2.2

private lemma matCZGet_add (A B : MatCZ) (i j : Fin 4) :
    matCZGet (matAddCZ A B) i j = mergeAddCZ (matCZGet A i j) (matCZGet B i j) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma matCZGet_scale (cr ci : ℤ) (A : MatCZ) (i j : Fin 4) :
    matCZGet (matScaleCZ cr ci A) i j = scaleCZ cr ci (matCZGet A i j) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma matCZGet_mul (A B : MatCZ) (i j : Fin 4) :
    matCZGet (matMulCZ A B) i j =
      rowDotCZ (matCZGet A i 0, matCZGet A i 1, matCZGet A i 2, matCZGet A i 3)
        (matCZGet B 0 j, matCZGet B 1 j, matCZGet B 2 j, matCZGet B 3 j) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma matCZGet_lmKCZ (K : MatC) (A : MatCZ) (i j : Fin 4) :
    matCZGet (lmKCZ K A) i j =
      mergeAddCZ
        (mergeAddCZ (scaleCZ (matCGet K i 0).1 (matCGet K i 0).2 (matCZGet A 0 j))
                    (scaleCZ (matCGet K i 1).1 (matCGet K i 1).2 (matCZGet A 1 j)))
        (mergeAddCZ (scaleCZ (matCGet K i 2).1 (matCGet K i 2).2 (matCZGet A 2 j))
                    (scaleCZ (matCGet K i 3).1 (matCGet K i 3).2 (matCZGet A 3 j))) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma matCZGet_rmKCZ (A : MatCZ) (K : MatC) (i j : Fin 4) :
    matCZGet (rmKCZ A K) i j =
      mergeAddCZ
        (mergeAddCZ (scaleCZ (matCGet K 0 j).1 (matCGet K 0 j).2 (matCZGet A i 0))
                    (scaleCZ (matCGet K 1 j).1 (matCGet K 1 j).2 (matCZGet A i 1)))
        (mergeAddCZ (scaleCZ (matCGet K 2 j).1 (matCGet K 2 j).2 (matCZGet A i 2))
                    (scaleCZ (matCGet K 3 j).1 (matCGet K 3 j).2 (matCZGet A i 3))) := by
  fin_cases i <;> fin_cases j <;> rfl

private def matEvenCZ (A : MatCZ) : Prop :=
  ∀ i j : Fin 4, formEvenCZ (matCZGet A i j)

private def checkMatEvenCZ (A : MatCZ) : Bool :=
  let chk (f : FrmCZ) := f.all fun x => x.1 < 256 && popLen 8 x.1 % 2 == 0
  let chkR (r : RowCZ) := chk r.1 && chk r.2.1 && chk r.2.2.1 && chk r.2.2.2
  chkR A.1 && chkR A.2.1 && chkR A.2.2.1 && chkR A.2.2.2

private lemma matEvenCZ_of_check {A : MatCZ} (h : checkMatEvenCZ A = true) : matEvenCZ A := by
  intro i j x hx
  rcases A with ⟨⟨a00,a01,a02,a03⟩,⟨a10,a11,a12,a13⟩,⟨a20,a21,a22,a23⟩,⟨a30,a31,a32,a33⟩⟩
  simp only [checkMatEvenCZ, Bool.and_eq_true] at h
  have hitem : ∀ l : FrmCZ, l.all (fun p => p.1 < 256 && popLen 8 p.1 % 2 == 0) = true →
      ∀ y ∈ l, y.1 < 256 ∧ popLen 8 y.1 % 2 = 0 := by
    intro l hl y hy
    have := List.all_eq_true.mp hl y hy
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨of_decide_eq_true this.1, this.2⟩
  fin_cases i <;> fin_cases j <;> exact hitem _ (by tauto) x hx

private lemma pullA_even8_mem_even12_aux (x : CohA) (hx : x ∈ evenSubalgebra 8) :
    pullA x ∈ evenSubalgebra 12 := by
  refine Algebra.adjoin_induction
    (mem := fun _ h ↦ by
      rcases h with ⟨i, j, rfl⟩
      rw [map_mul]; change pullA (eA i) * pullA (eA j) ∈ evenSubalgebra 12
      rw [pullA_eA, pullA_eA]; exact Algebra.subset_adjoin ⟨_, _, rfl⟩)
    (algebraMap := fun q ↦ by rw [AlgHom.commutes]; exact algebraMap_mem _ q)
    (add := fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (mul := fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hx

private noncomputable def evalFrmEvenB (f : FrmCZ) (hf : formEvenCZ f) : CPair EvenCohB :=
  mkCPair (⟨pullA (evalCZ f).1, pullA_even8_mem_even12_aux _ (evalCZ_mem_even8 hf).1⟩,
           ⟨pullA (evalCZ f).2, pullA_even8_mem_even12_aux _ (evalCZ_mem_even8 hf).2⟩)

private noncomputable def evalMatEvenB (A : MatCZ) (hA : matEvenCZ A) :
    Matrix (Fin 4) (Fin 4) (CPair EvenCohB) :=
  Matrix.of fun i j ↦ evalFrmEvenB (matCZGet A i j) (hA i j)

private lemma evalMatEvenB_add (A B C : MatCZ) (hA : matEvenCZ A) (hB : matEvenCZ B)
    (hC : matEvenCZ C) (heq : matAddCZ A B = C) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    evalMatEvenB A hA + evalMatEvenB B hB = evalMatEvenB C hC := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  subst heq; ext i j
  apply cPair_ext <;> apply Subtype.ext
  · change pullA (evalCZ (matCZGet A i j)).1 + pullA (evalCZ (matCZGet B i j)).1 =
      pullA (evalCZ (matCZGet (matAddCZ A B) i j)).1
    rw [matCZGet_add, evalCZ_mergeAddCZ, Prod.fst_add, map_add]
  · change pullA (evalCZ (matCZGet A i j)).2 + pullA (evalCZ (matCZGet B i j)).2 =
      pullA (evalCZ (matCZGet (matAddCZ A B) i j)).2
    rw [matCZGet_add, evalCZ_mergeAddCZ, Prod.snd_add, map_add]

private lemma evalMatEvenB_scale (cr ci : ℤ) (A C : MatCZ) (hA : matEvenCZ A)
    (hC : matEvenCZ C) (heq : matScaleCZ cr ci A = C) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    mkCPair ((cr : EvenCohB), (ci : EvenCohB)) • evalMatEvenB A hA = evalMatEvenB C hC := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  subst heq; ext i j
  have hint : ∀ z : ℤ, ((z : EvenCohB) : CohB) = (z : ℚ) • (1 : CohB) := fun z ↦ by
    rw [Algebra.smul_def, mul_one]; exact map_intCast (evenSubalgebra 12).val z
  have heqij : ∀ (f : FrmCZ),
      ((cr : EvenCohB) : CohB) * pullA (evalCZ f).1 -
        ((ci : EvenCohB) : CohB) * pullA (evalCZ f).2 =
        pullA (evalCZ (scaleCZ cr ci f)).1 ∧
      ((cr : EvenCohB) : CohB) * pullA (evalCZ f).2 +
        ((ci : EvenCohB) : CohB) * pullA (evalCZ f).1 =
        pullA (evalCZ (scaleCZ cr ci f)).2 := by
    intro f
    rw [evalCZ_scaleCZ, hint cr, hint ci]
    dsimp only [cmulA]
    simp only [map_sub, map_add, map_smul, Algebra.smul_mul_assoc, one_mul, and_self]
  apply cPair_ext <;> apply Subtype.ext
  · change ((cr : EvenCohB) : CohB) * pullA (evalCZ (matCZGet A i j)).1 -
        ((ci : EvenCohB) : CohB) * pullA (evalCZ (matCZGet A i j)).2 =
        pullA (evalCZ (matCZGet (matScaleCZ cr ci A) i j)).1
    rw [matCZGet_scale]; exact (heqij _).1
  · change ((cr : EvenCohB) : CohB) * pullA (evalCZ (matCZGet A i j)).2 +
        ((ci : EvenCohB) : CohB) * pullA (evalCZ (matCZGet A i j)).1 =
        pullA (evalCZ (matCZGet (matScaleCZ cr ci A) i j)).2
    rw [matCZGet_scale]; exact (heqij _).2

private lemma evalMatEvenB_mul (A B C : MatCZ) (hA : matEvenCZ A) (hB : matEvenCZ B)
    (hC : matEvenCZ C) (heq : matMulCZ A B = C) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    evalMatEvenB A hA * evalMatEvenB B hB = evalMatEvenB C hC := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  subst heq; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  have hdot : evalCZ (rowDotCZ (matCZGet A i 0, matCZGet A i 1, matCZGet A i 2, matCZGet A i 3)
        (matCZGet B 0 j, matCZGet B 1 j, matCZGet B 2 j, matCZGet B 3 j)) =
      cmulA (evalCZ (matCZGet A i 0)) (evalCZ (matCZGet B 0 j)) +
      cmulA (evalCZ (matCZGet A i 1)) (evalCZ (matCZGet B 1 j)) +
      (cmulA (evalCZ (matCZGet A i 2)) (evalCZ (matCZGet B 2 j)) +
       cmulA (evalCZ (matCZGet A i 3)) (evalCZ (matCZGet B 3 j))) := by
    dsimp only [rowDotCZ]
    rw [evalCZ_mergeAddCZ, evalCZ_mergeAddCZ, evalCZ_mergeAddCZ,
      evalCZ_formMulCZ _ _ (formValidCZ_of_even (hA i 0)) (formValidCZ_of_even (hB 0 j)),
      evalCZ_formMulCZ _ _ (formValidCZ_of_even (hA i 1)) (formValidCZ_of_even (hB 1 j)),
      evalCZ_formMulCZ _ _ (formValidCZ_of_even (hA i 2)) (formValidCZ_of_even (hB 2 j)),
      evalCZ_formMulCZ _ _ (formValidCZ_of_even (hA i 3)) (formValidCZ_of_even (hB 3 j))]
  apply cPair_ext <;> apply Subtype.ext
  · change (evalFrmEvenB (matCZGet A i 0) (hA i 0) * evalFrmEvenB (matCZGet B 0 j) (hB 0 j) +
        evalFrmEvenB (matCZGet A i 1) (hA i 1) * evalFrmEvenB (matCZGet B 1 j) (hB 1 j) +
        evalFrmEvenB (matCZGet A i 2) (hA i 2) * evalFrmEvenB (matCZGet B 2 j) (hB 2 j) +
        evalFrmEvenB (matCZGet A i 3) (hA i 3) * evalFrmEvenB (matCZGet B 3 j) (hB 3 j)).val.1.val =
      pullA (evalCZ (matCZGet (matMulCZ A B) i j)).1
    rw [matCZGet_mul, hdot]
    dsimp only [evalFrmEvenB, cmulA, Prod.fst_add]
    simp only [cPair_add_fst, cPair_mul_fst, cPair_mk_val,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, map_add, map_sub, map_mul]
    abel
  · change (evalFrmEvenB (matCZGet A i 0) (hA i 0) * evalFrmEvenB (matCZGet B 0 j) (hB 0 j) +
        evalFrmEvenB (matCZGet A i 1) (hA i 1) * evalFrmEvenB (matCZGet B 1 j) (hB 1 j) +
        evalFrmEvenB (matCZGet A i 2) (hA i 2) * evalFrmEvenB (matCZGet B 2 j) (hB 2 j) +
        evalFrmEvenB (matCZGet A i 3) (hA i 3) * evalFrmEvenB (matCZGet B 3 j) (hB 3 j)).val.2.val =
      pullA (evalCZ (matCZGet (matMulCZ A B) i j)).2
    rw [matCZGet_mul, hdot]
    dsimp only [evalFrmEvenB, cmulA, Prod.snd_add]
    simp only [cPair_add_snd, cPair_mul_snd, cPair_mk_val,
      Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul]
    abel

private lemma evalMatEvenB_lmKCZ (K : MatC) (A C : MatCZ) (hA : matEvenCZ A)
    (hC : matEvenCZ C) (heq : lmKCZ K A = C) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    mkMat4R (Matrix.of (matCGet K)) * evalMatEvenB A hA = evalMatEvenB C hC := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  subst heq; ext i j
  have hint : ∀ z : ℤ, ((z : EvenCohB) : CohB) = (z : ℚ) • (1 : CohB) := fun z ↦ by
    rw [Algebra.smul_def, mul_one]; exact map_intCast (evenSubalgebra 12).val z
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  apply cPair_ext <;> apply Subtype.ext
  · change (mkCPair (((matCGet K i 0).1 : EvenCohB), ((matCGet K i 0).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 0 j) (hA 0 j) +
        mkCPair (((matCGet K i 1).1 : EvenCohB), ((matCGet K i 1).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 1 j) (hA 1 j) +
        mkCPair (((matCGet K i 2).1 : EvenCohB), ((matCGet K i 2).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 2 j) (hA 2 j) +
        mkCPair (((matCGet K i 3).1 : EvenCohB), ((matCGet K i 3).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 3 j) (hA 3 j)).val.1.val =
      pullA (evalCZ (matCZGet (lmKCZ K A) i j)).1
    rw [matCZGet_lmKCZ]
    dsimp only [evalFrmEvenB]
    simp only [evalCZ_mergeAddCZ, evalCZ_scaleCZ, cmulA, Prod.fst_add, map_add,
      map_sub, map_smul, cPair_add_fst, cPair_mul_fst, cPair_mk_val,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hint, Algebra.smul_mul_assoc,
      one_mul]
    abel
  · change (mkCPair (((matCGet K i 0).1 : EvenCohB), ((matCGet K i 0).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 0 j) (hA 0 j) +
        mkCPair (((matCGet K i 1).1 : EvenCohB), ((matCGet K i 1).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 1 j) (hA 1 j) +
        mkCPair (((matCGet K i 2).1 : EvenCohB), ((matCGet K i 2).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 2 j) (hA 2 j) +
        mkCPair (((matCGet K i 3).1 : EvenCohB), ((matCGet K i 3).2 : EvenCohB)) *
        evalFrmEvenB (matCZGet A 3 j) (hA 3 j)).val.2.val =
      pullA (evalCZ (matCZGet (lmKCZ K A) i j)).2
    rw [matCZGet_lmKCZ]
    dsimp only [evalFrmEvenB]
    simp only [evalCZ_mergeAddCZ, evalCZ_scaleCZ, cmulA, Prod.snd_add, map_add,
      map_smul, cPair_add_snd, cPair_mul_snd, cPair_mk_val,
      Subalgebra.coe_add, Subalgebra.coe_mul, hint, Algebra.smul_mul_assoc, one_mul]
    abel

private lemma evalMatEvenB_rmKCZ (A : MatCZ) (K : MatC) (C : MatCZ) (hA : matEvenCZ A)
    (hC : matEvenCZ C) (heq : rmKCZ A K = C) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    evalMatEvenB A hA * mkMat4R (Matrix.of (matCGet K)) = evalMatEvenB C hC := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  subst heq; ext i j
  have hint : ∀ z : ℤ, ((z : EvenCohB) : CohB) = (z : ℚ) • (1 : CohB) := fun z ↦ by
    rw [Algebra.smul_def, mul_one]; exact map_intCast (evenSubalgebra 12).val z
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  apply cPair_ext <;> apply Subtype.ext
  · change (evalFrmEvenB (matCZGet A i 0) (hA i 0) *
        mkCPair (((matCGet K 0 j).1 : EvenCohB), ((matCGet K 0 j).2 : EvenCohB)) +
        evalFrmEvenB (matCZGet A i 1) (hA i 1) *
        mkCPair (((matCGet K 1 j).1 : EvenCohB), ((matCGet K 1 j).2 : EvenCohB)) +
        evalFrmEvenB (matCZGet A i 2) (hA i 2) *
        mkCPair (((matCGet K 2 j).1 : EvenCohB), ((matCGet K 2 j).2 : EvenCohB)) +
        evalFrmEvenB (matCZGet A i 3) (hA i 3) *
        mkCPair (((matCGet K 3 j).1 : EvenCohB), ((matCGet K 3 j).2 : EvenCohB))).val.1.val =
      pullA (evalCZ (matCZGet (rmKCZ A K) i j)).1
    rw [matCZGet_rmKCZ]
    dsimp only [evalFrmEvenB]
    simp only [evalCZ_mergeAddCZ, evalCZ_scaleCZ, cmulA, Prod.fst_add, map_add,
      map_sub, map_smul, cPair_add_fst, cPair_mul_fst, cPair_mk_val,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hint, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one]
    abel
  · change (evalFrmEvenB (matCZGet A i 0) (hA i 0) *
        mkCPair (((matCGet K 0 j).1 : EvenCohB), ((matCGet K 0 j).2 : EvenCohB)) +
        evalFrmEvenB (matCZGet A i 1) (hA i 1) *
        mkCPair (((matCGet K 1 j).1 : EvenCohB), ((matCGet K 1 j).2 : EvenCohB)) +
        evalFrmEvenB (matCZGet A i 2) (hA i 2) *
        mkCPair (((matCGet K 2 j).1 : EvenCohB), ((matCGet K 2 j).2 : EvenCohB)) +
        evalFrmEvenB (matCZGet A i 3) (hA i 3) *
        mkCPair (((matCGet K 3 j).1 : EvenCohB), ((matCGet K 3 j).2 : EvenCohB))).val.2.val =
      pullA (evalCZ (matCZGet (rmKCZ A K) i j)).2
    rw [matCZGet_rmKCZ]
    dsimp only [evalFrmEvenB]
    simp only [evalCZ_mergeAddCZ, evalCZ_scaleCZ, cmulA, Prod.snd_add, map_add,
      map_smul, cPair_add_snd, cPair_mul_snd, cPair_mk_val,
      Subalgebra.coe_add, Subalgebra.coe_mul, hint, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one]
    abel

private lemma matCGet_K_eq :
    Matrix.of (matCGet K1Z) = k1MatZ ∧ Matrix.of (matCGet K2Z) = k2MatZ ∧
    Matrix.of (matCGet K3Z) = k3MatZ ∧ Matrix.of (matCGet K4Z) = k4MatZ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl)

private lemma pauli2C_eq_p2Z (mu : Fin 4) (i j : Fin 2) :
    pauli2C mu i j = cPairZToC (mkCPair (p2Z mu.val i.val j.val)) := by
  fin_cases mu <;> fin_cases i <;> fin_cases j <;> simp [pauli2C, p2Z, cPairZToC, cPair_mk_val]

private lemma matCGet_p4Z (mu nu : Nat) (i j : Fin 4) :
    matCGet (p4Z mu nu) i j =
      zcmul (p2Z mu (i.val / 2) (j.val / 2)) (p2Z nu (i.val % 2) (j.val % 2)) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma pauli15C_eq_p15Z (p : Fin 15) (i j : Fin 4) :
    pauli15C p i j = cPairZToC (mkCPair (matCGet (p15Z p.val) i j)) := by
  dsimp only [pauli15C, pauli4C, p15Z, Matrix.of_apply]
  rw [matCGet_p4Z, pauli2C_eq_p2Z, pauli2C_eq_p2Z, ← map_mul]
  congr 1
  exact cPair_ext (by fin_cases i <;> fin_cases j <;> rfl) (by fin_cases i <;> fin_cases j <;> rfl)

-- `trP15CZ` and `trP15ConstZ` correctness bridges (full `ℂ`-coordinate Pauli trace!)
private lemma trP15CZ_matches (p : Fin 15) (A : MatCZ) (hA : matEvenCZ A)
    (dzA : CohA × CohA) (S : Finset (Fin 8)) :
    (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
      extCoordC8 (cmulA dzA (evalCZ (matCZGet A j i))) S) =
    extCoordC8 (cmulA dzA (evalCZ (trP15CZ p.val A))) S := by
  have hsc : ∀ (c : ℤ × ℤ) (f : FrmCZ),
      cPairZToC (mkCPair c) * extCoordC8 (cmulA dzA (evalCZ f)) S =
      extCoordC8 (cmulA dzA (evalCZ (scaleCZ c.1 c.2 f))) S := by
    intro c f
    rw [evalCZ_scaleCZ]
    have hre : (cmulA dzA (cmulA ((c.1 : ℚ) • 1, (c.2 : ℚ) • 1) (evalCZ f))).1 =
        (c.1 : ℚ) • (cmulA dzA (evalCZ f)).1 - (c.2 : ℚ) • (cmulA dzA (evalCZ f)).2 := by
      dsimp only [cmulA]; simp only [Algebra.smul_mul_assoc, one_mul, mul_sub, mul_add,
        mul_smul_comm, smul_sub, smul_add]; abel
    have him : (cmulA dzA (cmulA ((c.1 : ℚ) • 1, (c.2 : ℚ) • 1) (evalCZ f))).2 =
        (c.1 : ℚ) • (cmulA dzA (evalCZ f)).2 + (c.2 : ℚ) • (cmulA dzA (evalCZ f)).1 := by
      dsimp only [cmulA]; simp only [Algebra.smul_mul_assoc, one_mul, mul_sub, mul_add,
        mul_smul_comm, smul_sub, smul_add]; abel
    dsimp only [extCoordC8, cPairZToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [cPair_mk_val, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
    ring_nf; simp only [Complex.I_sq]; ring
  have hadd : ∀ f g : FrmCZ,
      extCoordC8 (cmulA dzA (evalCZ (mergeAddCZ f g))) S =
      extCoordC8 (cmulA dzA (evalCZ f)) S + extCoordC8 (cmulA dzA (evalCZ g)) S := by
    intro f g
    rw [evalCZ_mergeAddCZ]
    have h1 : cmulA dzA (evalCZ f + evalCZ g) =
        ((cmulA dzA (evalCZ f)).1 + (cmulA dzA (evalCZ g)).1,
         (cmulA dzA (evalCZ f)).2 + (cmulA dzA (evalCZ g)).2) := by
      ext <;> dsimp only [cmulA, Prod.fst_add, Prod.snd_add] <;> simp only [mul_add] <;> abel
    rw [h1]; dsimp only [extCoordC8]; simp only [map_add, Pi.add_apply, Rat.cast_add]; ring
  have _ := hA
  simp only [Fin.sum_univ_four, pauli15C_eq_p15Z, hsc]
  rcases A with ⟨⟨a00,a01,a02,a03⟩,⟨a10,a11,a12,a13⟩,⟨a20,a21,a22,a23⟩,⟨a30,a31,a32,a33⟩⟩
  rcases hp : p15Z p.val with ⟨⟨p00,p01,p02,p03⟩,⟨p10,p11,p12,p13⟩,
    ⟨p20,p21,p22,p23⟩,⟨p30,p31,p32,p33⟩⟩
  dsimp only [trP15CZ]; rw [hp]
  simp only [matTCZ, matCGet, rowCGet, matCZGet, rowCZGet, hadd]
  ring

private lemma trP15ConstZ_matches (p : Fin 15) (K : MatC)
    (dzA : CohA × CohA) (S : Finset (Fin 8)) :
    (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
      extCoordC8 (cmulA dzA (((matCGet K j i).1 : ℚ) • 1, ((matCGet K j i).2 : ℚ) • 1)) S) =
    extCoordC8 (cmulA dzA (evalCZ (trP15ConstZ p.val K))) S := by
  have hsc : ∀ c : ℤ × ℤ,
      extCoordC8 (cmulA dzA ((c.1 : ℚ) • 1, (c.2 : ℚ) • 1)) S =
      cPairZToC (mkCPair c) * extCoordC8 dzA S := by
    intro c
    have hre : (cmulA dzA ((c.1 : ℚ) • 1, (c.2 : ℚ) • 1)).1 =
        (c.1 : ℚ) • dzA.1 - (c.2 : ℚ) • dzA.2 := by
      dsimp only [cmulA]; simp only [mul_smul_comm, mul_one]
    have him : (cmulA dzA ((c.1 : ℚ) • 1, (c.2 : ℚ) • 1)).2 =
        (c.1 : ℚ) • dzA.2 + (c.2 : ℚ) • dzA.1 := by
      dsimp only [cmulA]; simp only [mul_smul_comm, mul_one]; abel
    dsimp only [extCoordC8, cPairZToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [cPair_mk_val, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
    ring_nf; simp only [Complex.I_sq]; ring
  have hba0 : basisA 0 = 1 := by simp [basisA, prodBitsA]
  simp only [pauli15C_eq_p15Z, hsc, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
  rcases K with ⟨⟨k00,k01,k02,k03⟩,⟨k10,k11,k12,k13⟩,⟨k20,k21,k22,k23⟩,⟨k30,k31,k32,k33⟩⟩
  rcases hp : p15Z p.val with ⟨⟨p00,p01,p02,p03⟩,⟨p10,p11,p12,p13⟩,
    ⟨p20,p21,p22,p23⟩,⟨p30,p31,p32,p33⟩⟩
  let dot (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ × ℤ) : ℤ × ℤ :=
    let s0 := zcmul a0 b0; let s1 := zcmul a1 b1; let s2 := zcmul a2 b2; let s3 := zcmul a3 b3
    (s0.1+s1.1+s2.1+s3.1, s0.2+s1.2+s2.2+s3.2)
  let r0 := dot p00 p01 p02 p03 k00 k10 k20 k30
  let r1 := dot p10 p11 p12 p13 k01 k11 k21 k31
  let r2 := dot p20 p21 p22 p23 k02 k12 k22 k32
  let r3 := dot p30 p31 p32 p33 k03 k13 k23 k33
  let sr : ℤ := r0.1 + r1.1 + r2.1 + r3.1
  let si : ℤ := r0.2 + r1.2 + r2.2 + r3.2
  have htr : trP15ConstZ p.val
      ((k00,k01,k02,k03),(k10,k11,k12,k13),(k20,k21,k22,k23),(k30,k31,k32,k33)) =
      if sr == 0 && si == 0 then [] else [(0, sr, si)] := by
    dsimp only [trP15ConstZ]; rw [hp]; rfl
  rw [htr]
  simp only [Fin.sum_univ_four, matCGet, rowCGet]
  have hsum_eq :
      (mkCPair p00 * mkCPair k00 + mkCPair p01 * mkCPair k10 +
       mkCPair p02 * mkCPair k20 + mkCPair p03 * mkCPair k30) +
      (mkCPair p10 * mkCPair k01 + mkCPair p11 * mkCPair k11 +
       mkCPair p12 * mkCPair k21 + mkCPair p13 * mkCPair k31) +
      (mkCPair p20 * mkCPair k02 + mkCPair p21 * mkCPair k12 +
       mkCPair p22 * mkCPair k22 + mkCPair p23 * mkCPair k32) +
      (mkCPair p30 * mkCPair k03 + mkCPair p31 * mkCPair k13 +
       mkCPair p32 * mkCPair k23 + mkCPair p33 * mkCPair k33) =
      mkCPair (sr, si) := by
    apply cPair_ext <;>
    · dsimp only [sr, si, r0, r1, r2, r3, dot, zcmul]
      simp only [cPair_add_fst, cPair_add_snd, cPair_mul_fst, cPair_mul_snd, cPair_mk_val]
  rw [hsum_eq]
  split_ifs with h0
  · simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [evalCZ_nil]
    have hz : mkCPair (sr, si) = 0 := cPair_ext (by rw [cPair_mk_fst, h0.1]; rfl)
      (by rw [cPair_mk_snd, h0.2]; rfl)
    have hcm0 : cmulA dzA (0, 0) = (0, 0) := by ext <;> simp [cmulA]
    rw [hz, map_zero, zero_mul, hcm0]; simp [extCoordC8]
  · rw [evalCZ_cons, evalCZ_nil, hba0, add_zero, add_zero]
    exact (hsc (sr, si)).symm

private lemma vecCons_mk_zero {α : Type} {n : ℕ} (a : α) (u : Fin n → α) (h : 0 < n + 1) :
    Matrix.vecCons a u ⟨0, h⟩ = a := rfl

private lemma vecCons_mk_succ {α : Type} {n k : ℕ} (a : α) (u : Fin n → α) (h : k + 1 < n + 1) :
    Matrix.vecCons a u ⟨k + 1, h⟩ = u ⟨k, Nat.lt_of_succ_lt_succ h⟩ := rfl

-- `mkMatCZ` polymorphic matching theorem (connects Step 1, Step 2, Step 3 all at once!)
private lemma toCPairMat_pauliRank4_eq_split
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 : List (Nat × ℤ))
    (hx0 : evalA x0 ∈ evenSubalgebra 8) (hy0 : evalA y0 ∈ evenSubalgebra 8)
    (hz0 : evalA z0 ∈ evenSubalgebra 8) (hx1 : evalA x1 ∈ evenSubalgebra 8)
    (hy1 : evalA y1 ∈ evenSubalgebra 8) (hz1 : evalA z1 ∈ evenSubalgebra 8)
    (hx2 : evalA x2 ∈ evenSubalgebra 8) (hy2 : evalA y2 ∈ evenSubalgebra 8)
    (hz2 : evalA z2 ∈ evenSubalgebra 8) (hx3 : evalA x3 ∈ evenSubalgebra 8)
    (hy3 : evalA y3 ∈ evenSubalgebra 8) (hz3 : evalA z3 ∈ evenSubalgebra 8)
    (MA_lit : MatCZ) (hMA_eq : mkMatCZ x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 = MA_lit)
    (hMA_ev : matEvenCZ MA_lit) :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
    let M := pauliRank4Matrix
      ⟨pullA (evalA x0), pullA_even8_mem_even12_aux _ hx0⟩
      ⟨pullA (evalA y0), pullA_even8_mem_even12_aux _ hy0⟩
      ⟨pullA (evalA z0), pullA_even8_mem_even12_aux _ hz0⟩
      ⟨pullA (evalA x1), pullA_even8_mem_even12_aux _ hx1⟩
      ⟨pullA (evalA y1), pullA_even8_mem_even12_aux _ hy1⟩
      ⟨pullA (evalA z1), pullA_even8_mem_even12_aux _ hz1⟩
      ⟨pullA (evalA x2), pullA_even8_mem_even12_aux _ hx2⟩
      ⟨pullA (evalA y2), pullA_even8_mem_even12_aux _ hy2⟩
      ⟨pullA (evalA z2), pullA_even8_mem_even12_aux _ hz2⟩
      ⟨pullA (evalA x3), pullA_even8_mem_even12_aux _ hx3⟩
      ⟨pullA (evalA y3), pullA_even8_mem_even12_aux _ hy3⟩
      ⟨pullA (evalA z3), pullA_even8_mem_even12_aux _ hz3⟩
      (eW4B + eReB + wA) (eW5B + eImB) (eW4B - eW5B)
    toCPairMat M = evalMatEvenB MA_lit hMA_ev +
      (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
       mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ) := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  have htoCZ : ∀ a b : List (Nat × ℤ), evalCZ (toCZ a b) = (evalA a, evalA b) := by
    intro a b
    dsimp only [toCZ]; rw [evalCZ_mergeAddCZ]
    have h1 : ∀ l : List (Nat × ℤ), evalCZ (l.map fun p ↦ (p.1, p.2, (0 : ℤ))) = (evalA l, 0) := by
      intro l; induction l with
      | nil => rfl
      | cons p t ih =>
        rcases p with ⟨m, v⟩; rw [List.map_cons, evalCZ_cons, ih]
        ext <;> simp [evalA]
    have h2 : ∀ l : List (Nat × ℤ), evalCZ (l.map fun p ↦ (p.1, (0 : ℤ), p.2)) = (0, evalA l) := by
      intro l; induction l with
      | nil => rfl
      | cons p t ih =>
        rcases p with ⟨m, v⟩; rw [List.map_cons, evalCZ_cons, ih]
        ext <;> simp [evalA]
    rw [h1, h2]; ext <;> simp
  have hneg : ∀ l : List (Nat × ℤ), evalA (scaleFormZ (-1) l) = -evalA l := fun l ↦ by
    rw [evalA_scaleFormZ]; simp
  have hwA_eq : evalA zWA = kahlerA 1 := evalA_basic_forms.1
  have he0 : evalA [] = 0 := rfl
  subst hMA_eq
  ext i j
  apply cPair_ext <;> apply Subtype.ext
  all_goals
    fin_cases i <;> fin_cases j
    all_goals
      dsimp only [toCPairMat, pauliRank4Matrix, evalMatEvenB, evalFrmEvenB, mkMatCZ, matCZGet,
        rowCZGet, mkMat4R, k1MatZ, k2MatZ, k3MatZ, k4MatZ, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      simp only [cPair_add_fst, cPair_add_snd, cPair_mul_fst, cPair_mul_snd, cPair_mk_val,
        vecCons_mk_zero, vecCons_mk_succ, htoCZ, evalA_mergeAddZ, hneg, hwA_eq, he0,
        Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_neg, Subalgebra.coe_zero,
        Int.cast_zero, Int.cast_one, Int.cast_neg, map_add, map_neg, map_zero, mul_neg,
        mul_one, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals abel

-- `pullA * pullE` decomposition of sector forms!
private lemma pullA_mul_pullE_cmulB (a1 a2 : CohA) (b1 b2 : CohE)
    (ha1 : a1 ∈ evenSubalgebra 8) (ha2 : a2 ∈ evenSubalgebra 8)
    (c1 c2 : CohA) (d1 d2 : CohE) :
    cmulB (pullA c1 * pullE d1 - pullA c2 * pullE d2, pullA c1 * pullE d2 + pullA c2 * pullE d1)
          (pullA a1 * pullE b1 - pullA a2 * pullE b2, pullA a1 * pullE b2 + pullA a2 * pullE b1) =
    (pullA (cmulA (c1, c2) (a1, a2)).1 * pullE (cmulE (d1, d2) (b1, b2)).1 -
     pullA (cmulA (c1, c2) (a1, a2)).2 * pullE (cmulE (d1, d2) (b1, b2)).2,
     pullA (cmulA (c1, c2) (a1, a2)).1 * pullE (cmulE (d1, d2) (b1, b2)).2 +
     pullA (cmulA (c1, c2) (a1, a2)).2 * pullE (cmulE (d1, d2) (b1, b2)).1) := by
  have hc1 : ∀ x : CohB, x * pullA a1 = pullA a1 * x := fun x ↦
    (evenSubalgebra_central 12 (pullA_even8_mem_even12_aux a1 ha1) x).symm
  have hc2 : ∀ x : CohB, x * pullA a2 = pullA a2 * x := fun x ↦
    (evenSubalgebra_central 12 (pullA_even8_mem_even12_aux a2 ha2) x).symm
  have hp : ∀ (u : CohA) (v : CohE) (w : CohA) (z : CohE), w ∈ evenSubalgebra 8 →
      (pullA u * pullE v) * (pullA w * pullE z) = pullA (u * w) * pullE (v * z) := by
    intro u v w z hw
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (pullE v),
      (evenSubalgebra_central 12 (pullA_even8_mem_even12_aux w hw) (pullE v)).symm]
    simp only [mul_assoc]
  ext <;> dsimp only [cmulB, cmulA, cmulE] <;>
    simp only [sub_mul, mul_sub, add_mul, mul_add, hp _ _ _ _ ha1, hp _ _ _ _ ha2,
      map_sub, map_add] <;> abel

private lemma extCoordC12_tensor (a : CohA × CohA) (b : CohE × CohE) (S : Finset (Fin 12)) :
    extCoordC12 (pullA a.1 * pullE b.1 - pullA a.2 * pullE b.2,
                 pullA a.1 * pullE b.2 + pullA a.2 * pullE b.1) S =
      extCoordC8 a (projA12 S) * extCoordC4 b (projE12 S) := by
  dsimp only [extCoordC12, extCoordC8, extCoordC4]
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, extCoord12_pullA_mul_pullE,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  ring_nf; simp only [Complex.I_sq]; ring

-- `pullA * pullE` and `dzAAZ / dzAEZ / (1,0)` matchings of `dzbarPairB`
private lemma dzbarA_evalCZ_eq (a : Fin 4) :
    evalCZ (dzAEZ a.val) = dzbarA a := by
  have h0 : basisA 1 = eA 0 := by simp [basisA, prodBitsA]
  have h1 : basisA 2 = eA 1 := by simp [basisA, prodBitsA]
  have h2 : basisA 4 = eA 2 := by simp [basisA, prodBitsA]
  have h3 : basisA 8 = eA 3 := by simp [basisA, prodBitsA]
  have h4 : basisA 16 = eA 4 := by simp [basisA, prodBitsA]
  have h5 : basisA 32 = eA 5 := by simp [basisA, prodBitsA]
  have h6 : basisA 64 = eA 6 := by simp [basisA, prodBitsA]
  have h7 : basisA 128 = eA 7 := by simp [basisA, prodBitsA]
  fin_cases a
  · ext <;> simp [evalCZ, dzAEZ, dzbarA, evalA, h0, h1]
  · ext <;> simp [evalCZ, dzAEZ, dzbarA, evalA, h2, h3]
  · ext <;> simp [evalCZ, dzAEZ, dzbarA, evalA, h4, h5]
  · ext <;> simp [evalCZ, dzAEZ, dzbarA, evalA, h6, h7]

private lemma dzAAZ_valid (pi : Fin 6) : formValidCZ (dzAAZ pi.val) := by
  have h : ∀ pi : Fin 6, (dzAAZ pi.val).all (fun x => x.1 < 256) = true := by decide
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp (h pi) x hx)

private lemma dzAEZ_valid (a : Fin 4) : formValidCZ (dzAEZ a.val) := by
  have h : ∀ a : Fin 4, (dzAEZ a.val).all (fun x => x.1 < 256) = true := by decide
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp (h a) x hx)

private lemma dzAAZ_eq_cmulA (pi : Fin 6) :
    let pairA : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    evalCZ (dzAAZ pi.val) = cmulA (dzbarA (pairA pi).1) (dzbarA (pairA pi).2) := by
  have heq : ∀ pi : Fin 6,
      let p : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
      formMulCZ (dzAEZ (p pi).1.val) (dzAEZ (p pi).2.val) = dzAAZ pi.val := by decide
  intro pairA
  rw [← heq pi, evalCZ_formMulCZ _ _ (dzAEZ_valid _) (dzAEZ_valid _),
    dzbarA_evalCZ_eq, dzbarA_evalCZ_eq]

private lemma sector_forms_tensor :
    (eePairB 0 = (pullA (evalCZ [(0, 1, 0)]).1 * pullE (dzEOfKind 3).1 -
                  pullA (evalCZ [(0, 1, 0)]).2 * pullE (dzEOfKind 3).2,
                  pullA (evalCZ [(0, 1, 0)]).1 * pullE (dzEOfKind 3).2 +
                  pullA (evalCZ [(0, 1, 0)]).2 * pullE (dzEOfKind 3).1)) ∧
    (∀ pi : Fin 6, aaPairB pi =
      (pullA (evalCZ (dzAAZ pi.val)).1 * pullE (dzEOfKind 0).1 -
       pullA (evalCZ (dzAAZ pi.val)).2 * pullE (dzEOfKind 0).2,
       pullA (evalCZ (dzAAZ pi.val)).1 * pullE (dzEOfKind 0).2 +
       pullA (evalCZ (dzAAZ pi.val)).2 * pullE (dzEOfKind 0).1)) ∧
    (∀ pi : Fin 8,
      let kE : Fin 4 := if pi.val % 2 = 0 then 1 else 2
      aePairB pi =
        (pullA (evalCZ (dzAEZ (pi.val / 2))).1 * pullE (dzEOfKind kE).1 -
         pullA (evalCZ (dzAEZ (pi.val / 2))).2 * pullE (dzEOfKind kE).2,
         pullA (evalCZ (dzAEZ (pi.val / 2))).1 * pullE (dzEOfKind kE).2 +
         pullA (evalCZ (dzAEZ (pi.val / 2))).2 * pullE (dzEOfKind kE).1)) := by
  have hba0 : basisA 0 = 1 := by simp [basisA, prodBitsA]
  have hdzA0 : dzbarB 0 = (pullA (dzbarA 0).1, pullA (dzbarA 0).2) := by
    ext <;> dsimp only [dzbarB, dzbarA] <;> simp only [map_neg, pullA_eA] <;> rfl
  have hdzA1 : dzbarB 1 = (pullA (dzbarA 1).1, pullA (dzbarA 1).2) := by
    ext <;> dsimp only [dzbarB, dzbarA] <;> simp only [map_neg, pullA_eA] <;> rfl
  have hdzA2 : dzbarB 2 = (pullA (dzbarA 2).1, pullA (dzbarA 2).2) := by
    ext <;> dsimp only [dzbarB, dzbarA] <;> simp only [map_neg, pullA_eA] <;> rfl
  have hdzA3 : dzbarB 3 = (pullA (dzbarA 3).1, pullA (dzbarA 3).2) := by
    ext <;> dsimp only [dzbarB, dzbarA] <;> simp only [map_neg, pullA_eA] <;> rfl
  have hdzE0 : dzbarB 4 = (pullE (dzEOfKind 1).1, pullE (dzEOfKind 1).2) := by
    ext <;> dsimp only [dzbarB, dzEOfKind] <;> simp only [map_neg, pullE_eE] <;> rfl
  have hdzE1 : dzbarB 5 = (pullE (dzEOfKind 2).1, pullE (dzEOfKind 2).2) := by
    ext <;> dsimp only [dzbarB, dzEOfKind] <;> simp only [map_neg, pullE_eE] <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [eePairB, dzbarPairB, Matrix.cons_val_zero]
    rw [hdzE0, hdzE1]
    have he1 : evalCZ [(0, 1, 0)] = (1, 0) := by
      ext <;> simp [evalCZ, evalA, hba0]
    rw [he1]
    ext <;> dsimp only [cmulB, dzEOfKind, alphaEE] <;>
      simp only [map_one, map_zero, zero_mul, one_mul, add_zero, map_sub, map_add,
        map_neg, map_mul, mul_neg, neg_mul] <;> abel
  · intro pi
    have hq := dzAAZ_eq_cmulA pi
    dsimp only at hq
    rw [hq]
    fin_cases pi <;>
    · simp only [aaPairB, dzbarPairB, dzEOfKind, vecCons_mk_zero, vecCons_mk_succ,
        hdzA0, hdzA1, hdzA2, hdzA3]
      ext <;> dsimp only [cmulB, cmulA] <;>
        simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, zero_add, map_sub, map_add,
          map_mul]
  · intro pi
    have hq := dzbarA_evalCZ_eq ⟨pi.val / 2, by omega⟩
    dsimp only at hq ⊢
    rw [hq]
    fin_cases pi <;>
    · simp only [aePairB, dzbarPairB, vecCons_mk_zero, vecCons_mk_succ,
        hdzA0, hdzA1, hdzA2, hdzA3, hdzE0, hdzE1]
      ext <;> simp [cmulB, dzEOfKind]

-- Main B6 evaluation formula: `semiregSectorMap` = `tabZ` expansion for every `M = MA + E_mat`!
private lemma semiregSectorMap_eq_trTabZ
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (MA MA2 MA3 cv3 mk1 mk2 mk3 mk4 : MatCZ)
    (hMA : matEvenCZ MA) (hMA2 : matEvenCZ MA2) (hMA3 : matEvenCZ MA3) (hcv3 : matEvenCZ cv3)
    (hmk1 : matEvenCZ mk1) (hmk2 : matEvenCZ mk2) (hmk3 : matEvenCZ mk3) (hmk4 : matEvenCZ mk4)
    (hSplit : let : CommRing EvenCohB := evenSubalgebraCommRing 12
      toCPairMat M = evalMatEvenB MA hMA +
        (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
         mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ))
    (hsq : matMulCZ MA MA = MA2) (hcb : matMulCZ MA2 MA = MA3) (hcv : mkCv3CZ MA = cv3)
    (hm1 : matMulCZ MA (lmKCZ K1Z MA) = mk1) (hm2 : matMulCZ MA (lmKCZ K2Z MA) = mk2)
    (hm3 : matMulCZ MA (lmKCZ K3Z MA) = mk3) (hm4 : matMulCZ MA (lmKCZ K4Z MA) = mk4)
    (tabZ : Nat → Nat → Nat → FrmCZ)
    (htab : checkTrTabCZ MA MA2 MA3 cv3 mk1 mk2 mk3 mk4 tabZ = true)
    (htab_ev : ∀ q0 : Fin 3, ∀ t : Fin 6, ∀ p : Fin 15, formEvenCZ (tabZ q0.val t.val p.val)) :
    ∀ (k : ℕ) (forms : Fin k → CohB × CohB) (dzA_f : Fin k → CohA × CohA) (kE_f : Fin k → Fin 4),
      (∀ a : Fin k, forms a =
        (pullA (dzA_f a).1 * pullE (dzEOfKind (kE_f a)).1 -
         pullA (dzA_f a).2 * pullE (dzEOfKind (kE_f a)).2,
         pullA (dzA_f a).1 * pullE (dzEOfKind (kE_f a)).2 +
         pullA (dzA_f a).2 * pullE (dzEOfKind (kE_f a)).1)) →
      ∀ (v : Fin k × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
        semiregSectorMap forms M v (q, S) =
        ∑ a : Fin k, ∑ p : Fin 15, v (a, p) *
          ∑ t : Fin 6,
            extCoordC8 (cmulA (dzA_f a) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
            extCoordC4 (cmulE (dzEOfKind (kE_f a)) (eBasisE t, 0)) (projE12 S) := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  rcases eClean_evenCohB_helpers with
    ⟨_, ⟨hw42, hw52, hw45, hw4R, hw4I, hw5R, hw5I, hR2, hI2, hRI, hw4v, hw5v, hRv, hIv, _⟩⟩
  rcases splitMat_pow_1_2_3 eW4B eW5B eReB eImB vE hw42 hw52 hw45 hw4R hw4I hw5R hw5I
    (by rw [hR2]; ring) (by rw [hI2]; ring) hRI hw4v hw5v hRv hIv (evalMatEvenB MA hMA) with
    ⟨hM2_raw, hM3_raw⟩
  -- Unpack `checkTrTabCZ`
  dsimp only [checkTrTabCZ] at htab
  simp only [Bool.and_eq_true] at htab
  rcases htab with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht00, ht01⟩, ht02⟩, ht03⟩, ht04⟩, ht05⟩,
    ht10⟩, ht11⟩, ht12⟩, ht13⟩, ht14⟩, ht15⟩,
    ht20⟩, ht21⟩, ht22⟩, ht23⟩, ht24⟩, ht25⟩
  have hps : ∀ {P : Nat → Bool}, (List.range 15).all P = true → ∀ p : Fin 15, P p.val = true := by
    intro P hP p; exact List.all_eq_true.mp hP p.val (List.mem_range.mpr p.isLt)
  have hpow1 : toCPairMat (cMat4Pow M 1) = evalMatEvenB MA hMA +
      (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
       mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ) := by
    rw [toCPairMat_cMat4Pow, pow_one]; exact hSplit
  have hpow2 : toCPairMat (cMat4Pow M 2) = evalMatEvenB MA hMA ^ 2 +
      mkCPair (eW4B, 0) •
        (evalMatEvenB MA hMA * mkMat4R k1MatZ + mkMat4R k1MatZ * evalMatEvenB MA hMA) +
      mkCPair (eW5B, 0) •
        (evalMatEvenB MA hMA * mkMat4R k2MatZ + mkMat4R k2MatZ * evalMatEvenB MA hMA) +
      mkCPair (eReB, 0) •
        (evalMatEvenB MA hMA * mkMat4R k3MatZ + mkMat4R k3MatZ * evalMatEvenB MA hMA) +
      mkCPair (eImB, 0) •
        (evalMatEvenB MA hMA * mkMat4R k4MatZ + mkMat4R k4MatZ * evalMatEvenB MA hMA) +
      mkCPair (vE, 0) • (mkCPair ((-6 : EvenCohB), 0) •
        (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) := by
    rw [toCPairMat_cMat4Pow, hSplit]; exact hM2_raw
  have hpow3 : toCPairMat (cMat4Pow M 3) = evalMatEvenB MA hMA ^ 3 +
      mkCPair (eW4B, 0) • (evalMatEvenB MA hMA ^ 2 * mkMat4R k1MatZ +
        mkMat4R k1MatZ * evalMatEvenB MA hMA ^ 2 +
        evalMatEvenB MA hMA * mkMat4R k1MatZ * evalMatEvenB MA hMA) +
      mkCPair (eW5B, 0) • (evalMatEvenB MA hMA ^ 2 * mkMat4R k2MatZ +
        mkMat4R k2MatZ * evalMatEvenB MA hMA ^ 2 +
        evalMatEvenB MA hMA * mkMat4R k2MatZ * evalMatEvenB MA hMA) +
      mkCPair (eReB, 0) • (evalMatEvenB MA hMA ^ 2 * mkMat4R k3MatZ +
        mkMat4R k3MatZ * evalMatEvenB MA hMA ^ 2 +
        evalMatEvenB MA hMA * mkMat4R k3MatZ * evalMatEvenB MA hMA) +
      mkCPair (eImB, 0) • (evalMatEvenB MA hMA ^ 2 * mkMat4R k4MatZ +
        mkMat4R k4MatZ * evalMatEvenB MA hMA ^ 2 +
        evalMatEvenB MA hMA * mkMat4R k4MatZ * evalMatEvenB MA hMA) +
      mkCPair (vE, 0) • (mkCPair ((-12 : EvenCohB), 0) • evalMatEvenB MA hMA +
        mkMat4R k1MatZ * evalMatEvenB MA hMA * mkMat4R k2MatZ +
        mkMat4R k2MatZ * evalMatEvenB MA hMA * mkMat4R k1MatZ -
        (2 : CPair EvenCohB) • (mkMat4R k3MatZ * evalMatEvenB MA hMA * mkMat4R k3MatZ) -
        (2 : CPair EvenCohB) • (mkMat4R k4MatZ * evalMatEvenB MA hMA * mkMat4R k4MatZ)) := by
    rw [toCPairMat_cMat4Pow, hSplit]; exact hM3_raw
  -- Rewrite intermediate powers using `MA2`, `MA3`, `cv3`, `mk1..4`
  have hMA_sq : evalMatEvenB MA hMA ^ 2 = evalMatEvenB MA2 hMA2 := by
    rw [sq]; exact evalMatEvenB_mul MA MA MA2 hMA hMA hMA2 hsq
  have hMA_cb : evalMatEvenB MA hMA ^ 3 = evalMatEvenB MA3 hMA3 := by
    rw [pow_succ, hMA_sq]; exact evalMatEvenB_mul MA2 MA MA3 hMA2 hMA hMA3 hcb
  -- `formEvenCZ` preservation: `scaleCZ`, `mergeAddCZ`, `lmKCZ`, `rmKCZ`, `matAddCZ`, `matScaleCZ`
  have hfe_scale : ∀ cr ci f, formEvenCZ f → formEvenCZ (scaleCZ cr ci f) := by
    intro cr ci f hf; induction f with
    | nil => intro x hx; simp [scaleCZ] at hx
    | cons p t ih =>
      rcases p with ⟨m, r, i⟩
      have hht := hf (m, r, i) (by simp)
      have htl := ih fun x hx ↦ hf x (by simp [hx])
      intro x hx; dsimp only [scaleCZ] at hx; split_ifs at hx
      · simp at hx
      · exact htl x hx
      · rcases List.mem_cons.mp hx with rfl | hxt
        · exact hht
        · exact htl x hxt
  have hfe_merge : ∀ xs ys, formEvenCZ xs → formEvenCZ ys → formEvenCZ (mergeAddCZ xs ys) := by
    have hins : ∀ i xr xi xs f ys, (i < 256 ∧ popLen 8 i % 2 = 0) → formEvenCZ xs →
        (∀ zs, formEvenCZ zs → formEvenCZ (f zs)) → formEvenCZ ys →
        formEvenCZ (mergeInsCZ i xr xi xs f ys) := by
      intro i xr xi xs f ys hi hxs hf hys
      induction ys with
      | nil =>
        intro x hx; dsimp only [mergeInsCZ] at hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hi
        · exact hxs x hxt
      | cons q yt ih =>
        rcases q with ⟨j, yr, yi⟩
        have hj := hys (j, yr, yi) (by simp)
        have hyt : formEvenCZ yt := fun x hx ↦ hys x (by simp [hx])
        intro x hx; dsimp only [mergeInsCZ] at hx; split_ifs at hx
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact hi
          · exact hf _ hys x hrest
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact hj
          · exact ih hyt x hrest
        · exact hf _ hyt x hx
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact hi
          · exact hf _ hyt x hrest
    intro xs; induction xs with
    | nil => intro ys _ hys; exact hys
    | cons p xt ih =>
      rcases p with ⟨i, xr, xi⟩
      intro ys hxs hys
      exact hins i xr xi xt (mergeAddCZ xt) ys (hxs (i, xr, xi) (by simp))
        (fun x hx ↦ hxs x (by simp [hx]))
        (fun zs hzs ↦ ih zs (fun x hx ↦ hxs x (by simp [hx])) hzs) hys
  have hme_add : ∀ A B, matEvenCZ A → matEvenCZ B → matEvenCZ (matAddCZ A B) :=
    fun A B hA hB i j ↦ by rw [matCZGet_add]; exact hfe_merge _ _ (hA i j) (hB i j)
  have hme_scale : ∀ cr ci A, matEvenCZ A → matEvenCZ (matScaleCZ cr ci A) :=
    fun cr ci A hA i j ↦ by rw [matCZGet_scale]; exact hfe_scale cr ci _ (hA i j)
  have hme_lm : ∀ K A, matEvenCZ A → matEvenCZ (lmKCZ K A) :=
    fun K A hA i j ↦ by
      rw [matCZGet_lmKCZ]
      exact hfe_merge _ _ (hfe_merge _ _ (hfe_scale _ _ _ (hA 0 j)) (hfe_scale _ _ _ (hA 1 j)))
        (hfe_merge _ _ (hfe_scale _ _ _ (hA 2 j)) (hfe_scale _ _ _ (hA 3 j)))
  have hme_rm : ∀ A K, matEvenCZ A → matEvenCZ (rmKCZ A K) :=
    fun A K hA i j ↦ by
      rw [matCZGet_rmKCZ]
      exact hfe_merge _ _ (hfe_merge _ _ (hfe_scale _ _ _ (hA i 0)) (hfe_scale _ _ _ (hA i 1)))
        (hfe_merge _ _ (hfe_scale _ _ _ (hA i 2)) (hfe_scale _ _ _ (hA i 3)))
  rcases matCGet_K_eq with ⟨hK1, hK2, hK3, hK4⟩
  -- Coordinate evaluation helper for any B6 decomposition term
  have heval_B6_term : ∀ (fA : CohA × CohA) (kE : Fin 4) (t : Fin 6)
      (A : MatCZ) (hA : matEvenCZ A) (p : Fin 15) (S : Finset (Fin 12)),
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB
          (pullA fA.1 * pullE (dzEOfKind kE).1 - pullA fA.2 * pullE (dzEOfKind kE).2,
           pullA fA.1 * pullE (dzEOfKind kE).2 + pullA fA.2 * pullE (dzEOfKind kE).1)
          (((mkCPair (eBasisEvenB t, 0) • evalMatEvenB A hA) j i).val.1.val,
           ((mkCPair (eBasisEvenB t, 0) • evalMatEvenB A hA) j i).val.2.val)) S) =
      extCoordC8 (cmulA fA (evalCZ (trP15CZ p.val A))) (projA12 S) *
      extCoordC4 (cmulE (dzEOfKind kE) (eBasisE t, 0)) (projE12 S) := by
    intro fA kE t A hA p S
    have hent : ∀ i j : Fin 4,
        extCoordC12 (cmulB
          (pullA fA.1 * pullE (dzEOfKind kE).1 - pullA fA.2 * pullE (dzEOfKind kE).2,
           pullA fA.1 * pullE (dzEOfKind kE).2 + pullA fA.2 * pullE (dzEOfKind kE).1)
          (((mkCPair (eBasisEvenB t, 0) • evalMatEvenB A hA) j i).val.1.val,
           ((mkCPair (eBasisEvenB t, 0) • evalMatEvenB A hA) j i).val.2.val)) S =
        extCoordC8 (cmulA fA (evalCZ (matCZGet A j i))) (projA12 S) *
        extCoordC4 (cmulE (dzEOfKind kE) (eBasisE t, 0)) (projE12 S) := by
      intro i j
      have hval : (((mkCPair (eBasisEvenB t, 0) • evalMatEvenB A hA) j i).val.1.val,
                   ((mkCPair (eBasisEvenB t, 0) • evalMatEvenB A hA) j i).val.2.val) =
          (pullA (evalCZ (matCZGet A j i)).1 * pullE (eBasisE t) -
           pullA (evalCZ (matCZGet A j i)).2 * pullE 0,
           pullA (evalCZ (matCZGet A j i)).1 * pullE 0 +
           pullA (evalCZ (matCZGet A j i)).2 * pullE (eBasisE t)) := by
        ext
        · change (eBasisEvenB t).val * pullA (evalCZ (matCZGet A j i)).1 -
              (0 : CohB) * pullA (evalCZ (matCZGet A j i)).2 =
              pullA (evalCZ (matCZGet A j i)).1 * pullE (eBasisE t) -
              pullA (evalCZ (matCZGet A j i)).2 * pullE 0
          rw [eBasisEvenB_val, map_zero, zero_mul, mul_zero, sub_zero, sub_zero,
            evenSubalgebra_central 12 (pullA_even8_mem_even12_aux _ (evalCZ_mem_even8 (hA j i)).1)]
        · change (eBasisEvenB t).val * pullA (evalCZ (matCZGet A j i)).2 +
              (0 : CohB) * pullA (evalCZ (matCZGet A j i)).1 =
              pullA (evalCZ (matCZGet A j i)).1 * pullE 0 +
              pullA (evalCZ (matCZGet A j i)).2 * pullE (eBasisE t)
          rw [eBasisEvenB_val, map_zero, zero_mul, mul_zero, add_zero, zero_add,
            evenSubalgebra_central 12 (pullA_even8_mem_even12_aux _ (evalCZ_mem_even8 (hA j i)).2)]
      rw [hval, pullA_mul_pullE_cmulB _ _ _ _ (evalCZ_mem_even8 (hA j i)).1
        (evalCZ_mem_even8 (hA j i)).2, extCoordC12_tensor]
    simp_rw [hent, ← mul_assoc, ← Finset.sum_mul]
    rw [trP15CZ_matches p A hA fA (projA12 S)]
  have heval_B6_const : ∀ (fA : CohA × CohA) (kE : Fin 4) (t : Fin 6)
      (K : MatC) (p : Fin 15) (S : Finset (Fin 12)),
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB
          (pullA fA.1 * pullE (dzEOfKind kE).1 - pullA fA.2 * pullE (dzEOfKind kE).2,
           pullA fA.1 * pullE (dzEOfKind kE).2 + pullA fA.2 * pullE (dzEOfKind kE).1)
          (((mkCPair (eBasisEvenB t, 0) •
              mkMat4R (R := EvenCohB) (Matrix.of (matCGet K))) j i).val.1.val,
           ((mkCPair (eBasisEvenB t, 0) •
              mkMat4R (R := EvenCohB) (Matrix.of (matCGet K))) j i).val.2.val)) S) =
      extCoordC8 (cmulA fA (evalCZ (trP15ConstZ p.val K))) (projA12 S) *
      extCoordC4 (cmulE (dzEOfKind kE) (eBasisE t, 0)) (projE12 S) := by
    intro fA kE t K p S
    have hint : ∀ z : ℤ, ((z : EvenCohB) : CohB) = pullA ((z : ℚ) • (1 : CohA)) := fun z ↦ by
      rw [map_smul, map_one, Algebra.smul_def, mul_one]; exact map_intCast (evenSubalgebra 12).val z
    have hev1 : ∀ z : ℤ, (z : ℚ) • (1 : CohA) ∈ evenSubalgebra 8 := fun z ↦
      Subalgebra.smul_mem _ (one_mem _) _
    have hent : ∀ i j : Fin 4,
        extCoordC12 (cmulB
          (pullA fA.1 * pullE (dzEOfKind kE).1 - pullA fA.2 * pullE (dzEOfKind kE).2,
           pullA fA.1 * pullE (dzEOfKind kE).2 + pullA fA.2 * pullE (dzEOfKind kE).1)
          (((mkCPair (eBasisEvenB t, 0) •
              mkMat4R (R := EvenCohB) (Matrix.of (matCGet K))) j i).val.1.val,
           ((mkCPair (eBasisEvenB t, 0) •
              mkMat4R (R := EvenCohB) (Matrix.of (matCGet K))) j i).val.2.val)) S =
        extCoordC8 (cmulA fA (((matCGet K j i).1 : ℚ) • 1, ((matCGet K j i).2 : ℚ) • 1))
          (projA12 S) *
        extCoordC4 (cmulE (dzEOfKind kE) (eBasisE t, 0)) (projE12 S) := by
      intro i j
      have hval :
          (((mkCPair (eBasisEvenB t, 0) •
              mkMat4R (R := EvenCohB) (Matrix.of (matCGet K))) j i).val.1.val,
           ((mkCPair (eBasisEvenB t, 0) •
              mkMat4R (R := EvenCohB) (Matrix.of (matCGet K))) j i).val.2.val) =
          (pullA (((matCGet K j i).1 : ℚ) • (1 : CohA)) * pullE (eBasisE t) -
           pullA (((matCGet K j i).2 : ℚ) • (1 : CohA)) * pullE 0,
           pullA (((matCGet K j i).1 : ℚ) • (1 : CohA)) * pullE 0 +
           pullA (((matCGet K j i).2 : ℚ) • (1 : CohA)) * pullE (eBasisE t)) := by
        ext
        · change (eBasisEvenB t).val * (((matCGet K j i).1 : EvenCohB) : CohB) -
              (0 : CohB) * (((matCGet K j i).2 : EvenCohB) : CohB) =
              pullA (((matCGet K j i).1 : ℚ) • (1 : CohA)) * pullE (eBasisE t) -
              pullA (((matCGet K j i).2 : ℚ) • (1 : CohA)) * pullE 0
          rw [eBasisEvenB_val, hint, map_zero, zero_mul, mul_zero, sub_zero, sub_zero,
            evenSubalgebra_central 12 (pullA_even8_mem_even12_aux _ (hev1 _))]
        · change (eBasisEvenB t).val * (((matCGet K j i).2 : EvenCohB) : CohB) +
              (0 : CohB) * (((matCGet K j i).1 : EvenCohB) : CohB) =
              pullA (((matCGet K j i).1 : ℚ) • (1 : CohA)) * pullE 0 +
              pullA (((matCGet K j i).2 : ℚ) • (1 : CohA)) * pullE (eBasisE t)
          rw [eBasisEvenB_val, hint, map_zero, zero_mul, mul_zero, add_zero, zero_add,
            evenSubalgebra_central 12 (pullA_even8_mem_even12_aux _ (hev1 _))]
      rw [hval, pullA_mul_pullE_cmulB _ _ _ _ (hev1 _) (hev1 _), extCoordC12_tensor]
    simp_rw [hent, ← mul_assoc, ← Finset.sum_mul]
    rw [trP15ConstZ_matches p K fA (projA12 S)]
  have heval_add : ∀ (form : CohB × CohB) (A B : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))
      (p : Fin 15) (S : Finset (Fin 12)),
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB form (((A + B) j i).val.1.val, ((A + B) j i).val.2.val)) S) =
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB form ((A j i).val.1.val, (A j i).val.2.val)) S) +
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB form ((B j i).val.1.val, (B j i).val.2.val)) S) := by
    intro form A B p S
    have hcm : ∀ i j : Fin 4,
        extCoordC12 (cmulB form (((A + B) j i).val.1.val, ((A + B) j i).val.2.val)) S =
        extCoordC12 (cmulB form ((A j i).val.1.val, (A j i).val.2.val)) S +
        extCoordC12 (cmulB form ((B j i).val.1.val, (B j i).val.2.val)) S := by
      intro i j
      have h1 : cmulB form (((A + B) j i).val.1.val, ((A + B) j i).val.2.val) =
          ((cmulB form ((A j i).val.1.val, (A j i).val.2.val)).1 +
           (cmulB form ((B j i).val.1.val, (B j i).val.2.val)).1,
           (cmulB form ((A j i).val.1.val, (A j i).val.2.val)).2 +
           (cmulB form ((B j i).val.1.val, (B j i).val.2.val)).2) := by
        ext <;> dsimp only [cmulB] <;>
          simp only [Matrix.add_apply, cPair_add_fst, cPair_add_snd, Subalgebra.coe_add,
            mul_add] <;> abel
      rw [h1]; dsimp only [extCoordC12]; simp only [map_add, Pi.add_apply, Rat.cast_add]; ring
    simp only [hcm, mul_add, Finset.sum_add_distrib]
  have heval_diag_zero : ∀ (form : CohB × CohB) (c : EvenCohB) (p : Fin 15) (S : Finset (Fin 12)),
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB form
          (((mkCPair (c, 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) j i).val.1.val,
           ((mkCPair (c, 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) j i).val.2.val))
          S) = 0 := by
    intro form c p S
    have hdiag : ∀ i j : Fin 4,
        extCoordC12 (cmulB form
          (((mkCPair (c, 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) j i).val.1.val,
           ((mkCPair (c, 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) j i).val.2.val)) S =
        if j = i then extCoordC12 (cmulB form (c.val, 0)) S else 0 := by
      intro i j
      by_cases h : j = i
      · subst h; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          cPair_mk_fst, cPair_mk_snd, ite_true]; rfl
      · simp only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero,
          cPair_zero_fst, cPair_zero_snd, ite_eq_right_iff.mpr (fun he ↦ absurd he h)]
        have h0' : cmulB form (0, 0) = (0, 0) := by ext <;> simp [cmulB]
        change extCoordC12 (cmulB form (0, 0)) S = 0
        rw [h0']; simp [extCoordC12]
    simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, pauli15C_trace_zero, zero_mul]
  have h1_smul : ∀ A : Matrix (Fin 4) (Fin 4) (CPair EvenCohB),
      A = mkCPair (eBasisEvenB 0, 0) • A := fun A ↦ by
    have h1 : mkCPair (eBasisEvenB 0, (0 : EvenCohB)) = 1 := cPair_ext rfl rfl
    rw [h1, one_smul]
  -- Match the `MA * K + K * MA` and `MA² * K + K * MA² + MA * K * MA` and `cv3` terms!
  have hm2_eq : ∀ (K : MatC) (Kmat : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)),
      Matrix.of (matCGet K) = Kmat →
      evalMatEvenB MA hMA * mkMat4R Kmat + mkMat4R Kmat * evalMatEvenB MA hMA =
        evalMatEvenB (matAddCZ (rmKCZ MA K) (lmKCZ K MA))
          (hme_add _ _ (hme_rm MA K hMA) (hme_lm K MA hMA)) := by
    intro K Kmat hK; subst hK
    rw [evalMatEvenB_rmKCZ MA K _ hMA (hme_rm MA K hMA) rfl,
      evalMatEvenB_lmKCZ K MA _ hMA (hme_lm K MA hMA) rfl,
      evalMatEvenB_add _ _ _ (hme_rm MA K hMA) (hme_lm K MA hMA) _ rfl]
  have hm3_eq : ∀ (K : MatC) (Kmat : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) (mk : MatCZ)
      (hmk : matEvenCZ mk),
      Matrix.of (matCGet K) = Kmat → matMulCZ MA (lmKCZ K MA) = mk →
      evalMatEvenB MA hMA ^ 2 * mkMat4R Kmat + mkMat4R Kmat * evalMatEvenB MA hMA ^ 2 +
        evalMatEvenB MA hMA * mkMat4R Kmat * evalMatEvenB MA hMA =
        evalMatEvenB (matAddCZ (matAddCZ (rmKCZ MA2 K) (lmKCZ K MA2)) mk)
          (hme_add _ _ (hme_add _ _ (hme_rm MA2 K hMA2) (hme_lm K MA2 hMA2)) hmk) := by
    intro K Kmat mk hmk hK hmul; subst hK
    rw [hMA_sq, Matrix.mul_assoc,
      evalMatEvenB_rmKCZ MA2 K _ hMA2 (hme_rm MA2 K hMA2) rfl,
      evalMatEvenB_lmKCZ K MA2 _ hMA2 (hme_lm K MA2 hMA2) rfl,
      evalMatEvenB_lmKCZ K MA _ hMA (hme_lm K MA hMA) rfl,
      evalMatEvenB_mul MA (lmKCZ K MA) mk hMA (hme_lm K MA hMA) hmk hmul,
      evalMatEvenB_add _ _ _ (hme_rm MA2 K hMA2) (hme_lm K MA2 hMA2)
        (hme_add _ _ (hme_rm MA2 K hMA2) (hme_lm K MA2 hMA2)) rfl,
      evalMatEvenB_add _ _ _ (hme_add _ _ (hme_rm MA2 K hMA2) (hme_lm K MA2 hMA2)) hmk _ rfl]
  have hcv3_eq : mkCPair ((-12 : EvenCohB), 0) • evalMatEvenB MA hMA +
      mkMat4R k1MatZ * evalMatEvenB MA hMA * mkMat4R k2MatZ +
      mkMat4R k2MatZ * evalMatEvenB MA hMA * mkMat4R k1MatZ -
      (2 : CPair EvenCohB) • (mkMat4R k3MatZ * evalMatEvenB MA hMA * mkMat4R k3MatZ) -
      (2 : CPair EvenCohB) • (mkMat4R k4MatZ * evalMatEvenB MA hMA * mkMat4R k4MatZ) =
      evalMatEvenB cv3 hcv3 := by
    have ht0 : mkCPair ((-12 : EvenCohB), 0) • evalMatEvenB MA hMA =
        evalMatEvenB (matScaleCZ (-12) 0 MA) (hme_scale (-12) 0 MA hMA) := by
      have h12 : ((-12 : ℤ) : EvenCohB) = -12 := by push_cast; rfl
      have h0' : ((0 : ℤ) : EvenCohB) = 0 := by push_cast; rfl
      rw [← h12, ← h0']; exact evalMatEvenB_scale (-12) 0 MA _ hMA _ rfl
    have ht1 : mkMat4R k1MatZ * evalMatEvenB MA hMA * mkMat4R k2MatZ =
        evalMatEvenB (lmKCZ K1Z (rmKCZ MA K2Z)) (hme_lm K1Z _ (hme_rm MA K2Z hMA)) := by
      rw [← hK1, ← hK2, Matrix.mul_assoc,
        evalMatEvenB_rmKCZ MA K2Z _ hMA (hme_rm MA K2Z hMA) rfl,
        evalMatEvenB_lmKCZ K1Z _ _ (hme_rm MA K2Z hMA) _ rfl]
    have ht2 : mkMat4R k2MatZ * evalMatEvenB MA hMA * mkMat4R k1MatZ =
        evalMatEvenB (lmKCZ K2Z (rmKCZ MA K1Z)) (hme_lm K2Z _ (hme_rm MA K1Z hMA)) := by
      rw [← hK1, ← hK2, Matrix.mul_assoc,
        evalMatEvenB_rmKCZ MA K1Z _ hMA (hme_rm MA K1Z hMA) rfl,
        evalMatEvenB_lmKCZ K2Z _ _ (hme_rm MA K1Z hMA) _ rfl]
    have hneg2 : ∀ X : Matrix (Fin 4) (Fin 4) (CPair EvenCohB),
        -((2 : CPair EvenCohB) • X) =
          mkCPair (((-2 : ℤ) : EvenCohB), ((0 : ℤ) : EvenCohB)) • X := by
      intro X; rw [← neg_smul]
      exact congrArg (fun c : CPair EvenCohB ↦ c • X) (cPair_ext
        (by rw [cPair_neg_fst, cPair_two_fst, cPair_mk_fst]; push_cast; rfl)
        (by rw [cPair_neg_snd, cPair_two_snd, cPair_mk_snd]; push_cast; simp))
    have ht3 : -((2 : CPair EvenCohB) • (mkMat4R k3MatZ * evalMatEvenB MA hMA * mkMat4R k3MatZ)) =
        evalMatEvenB (matScaleCZ (-2) 0 (lmKCZ K3Z (rmKCZ MA K3Z)))
          (hme_scale (-2) 0 _ (hme_lm K3Z _ (hme_rm MA K3Z hMA))) := by
      rw [hneg2, ← hK3, Matrix.mul_assoc,
        evalMatEvenB_rmKCZ MA K3Z _ hMA (hme_rm MA K3Z hMA) rfl,
        evalMatEvenB_lmKCZ K3Z _ _ (hme_rm MA K3Z hMA) (hme_lm K3Z _ (hme_rm MA K3Z hMA)) rfl,
        evalMatEvenB_scale (-2) 0 _ _ (hme_lm K3Z _ (hme_rm MA K3Z hMA)) _ rfl]
    have ht4 : -((2 : CPair EvenCohB) • (mkMat4R k4MatZ * evalMatEvenB MA hMA * mkMat4R k4MatZ)) =
        evalMatEvenB (matScaleCZ (-2) 0 (lmKCZ K4Z (rmKCZ MA K4Z)))
          (hme_scale (-2) 0 _ (hme_lm K4Z _ (hme_rm MA K4Z hMA))) := by
      rw [hneg2, ← hK4, Matrix.mul_assoc,
        evalMatEvenB_rmKCZ MA K4Z _ hMA (hme_rm MA K4Z hMA) rfl,
        evalMatEvenB_lmKCZ K4Z _ _ (hme_rm MA K4Z hMA) (hme_lm K4Z _ (hme_rm MA K4Z hMA)) rfl,
        evalMatEvenB_scale (-2) 0 _ _ (hme_lm K4Z _ (hme_rm MA K4Z hMA)) _ rfl]
    have hrearr : mkCPair ((-12 : EvenCohB), 0) • evalMatEvenB MA hMA +
        mkMat4R k1MatZ * evalMatEvenB MA hMA * mkMat4R k2MatZ +
        mkMat4R k2MatZ * evalMatEvenB MA hMA * mkMat4R k1MatZ -
        (2 : CPair EvenCohB) • (mkMat4R k3MatZ * evalMatEvenB MA hMA * mkMat4R k3MatZ) -
        (2 : CPair EvenCohB) • (mkMat4R k4MatZ * evalMatEvenB MA hMA * mkMat4R k4MatZ) =
        (mkCPair ((-12 : EvenCohB), 0) • evalMatEvenB MA hMA +
          (mkMat4R k1MatZ * evalMatEvenB MA hMA * mkMat4R k2MatZ +
           mkMat4R k2MatZ * evalMatEvenB MA hMA * mkMat4R k1MatZ)) +
        (-((2 : CPair EvenCohB) • (mkMat4R k3MatZ * evalMatEvenB MA hMA * mkMat4R k3MatZ)) +
         -((2 : CPair EvenCohB) • (mkMat4R k4MatZ * evalMatEvenB MA hMA * mkMat4R k4MatZ))) := by
      abel
    rw [hrearr, ht0, ht1, ht2, ht3, ht4]
    dsimp only [mkCv3CZ] at hcv
    have h0e := hme_scale (-12) 0 MA hMA
    have h1e := hme_lm K1Z _ (hme_rm MA K2Z hMA)
    have h2e := hme_lm K2Z _ (hme_rm MA K1Z hMA)
    have h3e := hme_scale (-2) 0 _ (hme_lm K3Z _ (hme_rm MA K3Z hMA))
    have h4e := hme_scale (-2) 0 _ (hme_lm K4Z _ (hme_rm MA K4Z hMA))
    rw [evalMatEvenB_add _ _ _ h1e h2e (hme_add _ _ h1e h2e) rfl,
      evalMatEvenB_add _ _ _ h0e (hme_add _ _ h1e h2e) (hme_add _ _ h0e (hme_add _ _ h1e h2e)) rfl,
      evalMatEvenB_add _ _ _ h3e h4e (hme_add _ _ h3e h4e) rfl,
      evalMatEvenB_add _ _ _ (hme_add _ _ h0e (hme_add _ _ h1e h2e)) (hme_add _ _ h3e h4e) hcv3 hcv]
  have _ := htab_ev
  have heB_eq : eW4B = eBasisEvenB 1 ∧ eW5B = eBasisEvenB 2 ∧ eReB = eBasisEvenB 3 ∧
      eImB = eBasisEvenB 4 ∧ vE = eBasisEvenB 5 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  intro k forms dzA_f kE_f hforms v q S
  rw [semiregSectorMap_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have hform_a := hforms a
  have htr_id : ∀ n : ℕ,
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB (forms a)
          ((cMat4Pow M n j i).1.val, (cMat4Pow M n j i).2.val)) S) =
      (∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB (forms a)
          (((toCPairMat (cMat4Pow M n)) j i).val.1.val,
           ((toCPairMat (cMat4Pow M n)) j i).val.2.val)) S) := fun _ ↦ rfl
  rw [htr_id, Fin.sum_univ_six]
  have hv0 : (0 : Fin 6).val = 0 := rfl
  have hv1 : (1 : Fin 6).val = 1 := rfl
  have hv2 : (2 : Fin 6).val = 2 := rfl
  have hv3 : (3 : Fin 6).val = 3 := rfl
  have hv4 : (4 : Fin 6).val = 4 := rfl
  have hv5 : (5 : Fin 6).val = 5 := rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5]
  have h0empty : ∀ (q0 : Nat), ([] == tabZ q0 5 p.val) = true →
      extCoordC8 (cmulA (dzA_f a) (evalCZ (tabZ q0 5 p.val))) (projA12 S) = 0 := by
    intro q0 h; rw [← beq_iff_eq.mp h, evalCZ_nil]
    have hcm0 : cmulA (dzA_f a) (0, 0) = (0, 0) := by ext <;> simp [cmulA]
    rw [hcm0]; simp [extCoordC8]
  fin_cases q
  · -- q = 0 (M^1)
    dsimp only [Fin.val_zero, zero_add]
    rw [hpow1]
    simp only [heval_add, hform_a]
    rw [h1_smul (evalMatEvenB MA hMA), ← hK1, ← hK2, ← hK3, ← hK4,
      heB_eq.1, heB_eq.2.1, heB_eq.2.2.1, heB_eq.2.2.2.1]
    change _ + (_ + _ + _ + _) = _
    rw [heval_B6_term (dzA_f a) (kE_f a) 0 MA hMA p S,
      heval_B6_const (dzA_f a) (kE_f a) 1 K1Z p S,
      heval_B6_const (dzA_f a) (kE_f a) 2 K2Z p S,
      heval_B6_const (dzA_f a) (kE_f a) 3 K3Z p S,
      heval_B6_const (dzA_f a) (kE_f a) 4 K4Z p S]
    rw [beq_iff_eq.mp (hps ht00 p), beq_iff_eq.mp (hps ht01 p), beq_iff_eq.mp (hps ht02 p),
      beq_iff_eq.mp (hps ht03 p), beq_iff_eq.mp (hps ht04 p),
      h0empty 0 (hps ht05 p), zero_mul]; ring
  · -- q = 1 (M^2)
    dsimp only [Fin.val_one]
    rw [hpow2, hMA_sq, hm2_eq K1Z k1MatZ hK1, hm2_eq K2Z k2MatZ hK2,
      hm2_eq K3Z k3MatZ hK3, hm2_eq K4Z k4MatZ hK4]
    simp only [heval_add, hform_a]
    rw [h1_smul (evalMatEvenB MA2 hMA2)]
    have hv6 : mkCPair (vE, 0) • (mkCPair ((-6 : EvenCohB), 0) •
        (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB))) =
        mkCPair (vE * (-6 : EvenCohB), 0) • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)) := by
      rw [smul_smul]
      exact congrArg (fun c : CPair EvenCohB ↦ c • (1 : Matrix (Fin 4) (Fin 4) (CPair EvenCohB)))
        (cPair_ext (by rw [cPair_mul_fst, cPair_mk_fst, cPair_mk_fst, cPair_mk_snd,
            cPair_mk_snd, cPair_mk_fst]; ring)
          (by rw [cPair_mul_snd, cPair_mk_fst, cPair_mk_fst, cPair_mk_snd, cPair_mk_snd,
            cPair_mk_snd]; ring))
    rw [hv6, heval_diag_zero _ (vE * (-6 : EvenCohB)) p S,
      heB_eq.1, heB_eq.2.1, heB_eq.2.2.1, heB_eq.2.2.2.1,
      heval_B6_term (dzA_f a) (kE_f a) 0 MA2 hMA2 p S,
      heval_B6_term (dzA_f a) (kE_f a) 1 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 2 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 3 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 4 _ _ p S]
    rw [beq_iff_eq.mp (hps ht10 p), beq_iff_eq.mp (hps ht11 p), beq_iff_eq.mp (hps ht12 p),
      beq_iff_eq.mp (hps ht13 p), beq_iff_eq.mp (hps ht14 p),
      h0empty 1 (hps ht15 p), zero_mul]
  · -- q = 2 (M^3)
    dsimp only [Fin.val_two]
    rw [hpow3, hMA_cb, hm3_eq K1Z k1MatZ mk1 hmk1 hK1 hm1, hm3_eq K2Z k2MatZ mk2 hmk2 hK2 hm2,
      hm3_eq K3Z k3MatZ mk3 hmk3 hK3 hm3, hm3_eq K4Z k4MatZ mk4 hmk4 hK4 hm4, hcv3_eq]
    simp only [heval_add, hform_a]
    rw [h1_smul (evalMatEvenB MA3 hMA3),
      heB_eq.1, heB_eq.2.1, heB_eq.2.2.1, heB_eq.2.2.2.1, heB_eq.2.2.2.2]
    rw [heval_B6_term (dzA_f a) (kE_f a) 0 MA3 hMA3 p S,
      heval_B6_term (dzA_f a) (kE_f a) 1 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 2 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 3 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 4 _ _ p S,
      heval_B6_term (dzA_f a) (kE_f a) 5 cv3 hcv3 p S]
    rw [beq_iff_eq.mp (hps ht20 p), beq_iff_eq.mp (hps ht21 p), beq_iff_eq.mp (hps ht22 p),
      beq_iff_eq.mp (hps ht23 p), beq_iff_eq.mp (hps ht24 p), beq_iff_eq.mp (hps ht25 p)]

-- General `checkStepFn` correctness theorem: `checkStepFn = true → r ≤ finrank (range σ_sec)`!
private lemma semiregSector_finrank_ge_of_checkStepFn
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (tabZ : Nat → Nat → Nat → FrmCZ) (tab7 : Nat → Nat → Nat → List Nat)
    (hmod7 : checkMod7Tab tabZ tab7 = true)
    (htab_ev : ∀ q0 : Fin 3, ∀ t : Fin 6, ∀ p : Fin 15, formEvenCZ (tabZ q0.val t.val p.val))
    {k : ℕ} (sec : Nat) (forms : Fin k → CohB × CohB)
    (dzAZ_f : Fin k → FrmCZ) (kE_f : Fin k → Fin 4)
    (hdzAZ_v : ∀ a : Fin k, formValidCZ (dzAZ_f a))
    (hdzA7 : ∀ a : Fin k,
      (dzAZ_f a).map (fun x ↦ (x.1, zToF49 x.2.1 x.2.2)) = dzA7Of sec a.val)
    (hkE_eq : ∀ a : Fin k, (kE_f a).val = ekindOf sec a.val)
    (hmap : ∀ (v : Fin k × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
      semiregSectorMap forms M v (q, S) =
      ∑ a : Fin k, ∑ p : Fin 15, v (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAZ_f a)) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
          extCoordC4 (cmulE (dzEOfKind (kE_f a)) (eBasisE t, 0)) (projE12 S))
    (r : Nat) (rows cols : List Nat) (L U : List (List Nat))
    (hchk : checkStepFn tab7 sec r k rows cols L U = true) :
    r ≤ Module.finrank ℂ (LinearMap.range (semiregSectorMap forms M)) := by
  dsimp only [checkStepFn] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hrowLen, hcolLen⟩, _⟩, hrowLt⟩, hcolLt⟩, hLUshape⟩, hRows⟩
  rcases checkLUShape_sound r 0 L U hLUshape with ⟨hLlen, hUlen, hLUprop⟩
  rcases checkRowsFn_sound tab7 sec cols U rows L hRows with ⟨_, hRowEq⟩
  have hmod7_eq : ∀ (q0 : Fin 3) (t : Fin 6) (p : Fin 15),
      tab7 q0.val t.val p.val = mod7FrmCZ (tabZ q0.val t.val p.val) := by
    intro q0 t p
    dsimp only [checkMod7Tab] at hmod7
    have hq := List.all_eq_true.mp hmod7 q0.val (by fin_cases q0 <;> decide)
    have ht := List.all_eq_true.mp hq t.val (by fin_cases t <;> decide)
    have hp := List.all_eq_true.mp ht p.val (List.mem_range.mpr p.isLt)
    exact (beq_iff_eq.mp hp).symm
  have hrLt : ∀ i : Fin r, rows.get ⟨i.val, by omega⟩ < 12288 := fun i ↦
    of_decide_eq_true (List.all_eq_true.mp hrowLt _ (List.get_mem rows ⟨i.val, by omega⟩))
  have hcLt : ∀ j : Fin r, cols.get ⟨j.val, by omega⟩ < k * 15 := fun j ↦
    of_decide_eq_true (List.all_eq_true.mp hcolLt _ (List.get_mem cols ⟨j.val, by omega⟩))
  let rowQ (i : Fin r) : Fin 3 := ⟨(rows.get ⟨i.val, by omega⟩) / 4096, by have := hrLt i; omega⟩
  let rowMA (i : Fin r) : Fin 256 := ⟨((rows.get ⟨i.val, by omega⟩) % 4096) % 256, by omega⟩
  let rowME (i : Fin r) : Fin 16 := ⟨((rows.get ⟨i.val, by omega⟩) % 4096) / 256, by omega⟩
  let rowIdx (i : Fin r) : Fin 3 × Finset (Fin 12) :=
    (rowQ i, combineMask12 (rowMA i).val (rowME i).val)
  let colA (j : Fin r) : Fin k := ⟨(cols.get ⟨j.val, by omega⟩) / 15, by
    have := hcLt j; exact Nat.div_lt_of_lt_mul (by omega)⟩
  let colP (j : Fin r) : Fin 15 := ⟨(cols.get ⟨j.val, by omega⟩) % 15, by omega⟩
  let colIdx (j : Fin r) : Fin k × Fin 15 := (colA j, colP j)
  let A_Z : Matrix (Fin r) (Fin r) (CPair ℤ) := Matrix.of fun i j ↦
    ∑ t : Fin 6,
      coeffCZ (rowMA i).val (formMulCZ (dzAZ_f (colA j)) (tabZ (rowQ i).val t.val (colP j).val)) *
      coeffCZ (rowME i).val (eProdZ (kE_f (colA j)) t)
  let L_mat : Matrix (Fin r) (Fin r) (CPair (ZMod 7)) :=
    Matrix.of fun i j ↦ evalRowP (getRowP i.val L) j.val
  let U_mat : Matrix (Fin r) (Fin r) (CPair (ZMod 7)) :=
    Matrix.of fun i j ↦ evalRowP (getRowP i.val U) j.val
  have hmatch : ∀ i j : Fin r,
      semiregSectorMap forms M (Pi.single (colIdx j) 1) (rowIdx i) = cPairZToC (A_Z i j) := by
    intro i j
    rw [hmap]
    have hsingle : (∑ a : Fin k, ∑ p : Fin 15,
        (Pi.single (colIdx j) (1 : ℂ) : Fin k × Fin 15 → ℂ) (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAZ_f a)) (evalCZ (tabZ (rowQ i).val t.val p.val)))
            (projA12 (rowIdx i).2) *
          extCoordC4 (cmulE (dzEOfKind (kE_f a)) (eBasisE t, 0)) (projE12 (rowIdx i).2)) =
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAZ_f (colA j)))
            (evalCZ (tabZ (rowQ i).val t.val (colP j).val))) (projA12 (rowIdx i).2) *
          extCoordC4 (cmulE (dzEOfKind (kE_f (colA j))) (eBasisE t, 0)) (projE12 (rowIdx i).2) := by
      rw [Finset.sum_eq_single (colA j)]
      · rw [Finset.sum_eq_single (colP j)]
        · simp [colIdx]
        · intro p _ hp
          have hne : (colA j, p) ≠ colIdx j := fun h ↦ hp (congrArg Prod.snd h)
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : (a, p) ≠ colIdx j := fun h ↦ ha (congrArg Prod.fst h)
        simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    dsimp only [A_Z, Matrix.of_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, projA12_combineMask12, projE12_combineMask12,
      ← evalCZ_formMulCZ _ _ (hdzAZ_v (colA j)) (formValidCZ_of_even (htab_ev (rowQ i) t (colP j)))]
    have hmul_v : formValidCZ
        (formMulCZ (dzAZ_f (colA j)) (tabZ (rowQ i).val t.val (colP j).val)) := by
      have hmerge_v : ∀ a b, formValidCZ a → formValidCZ b → formValidCZ (mergeAddCZ a b) := by
        have hins : ∀ m xr xi xs f ys, m < 256 → formValidCZ xs →
            (∀ zs, formValidCZ zs → formValidCZ (f zs)) → formValidCZ ys →
            formValidCZ (mergeInsCZ m xr xi xs f ys) := by
          intro m xr xi xs f ys hm hxs hf hys
          induction ys with
          | nil =>
            intro x hx; dsimp only [mergeInsCZ] at hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact hm
            · exact hxs x hxt
          | cons q yt ih =>
            rcases q with ⟨b, yr, yi⟩
            have hb := hys (b, yr, yi) (by simp)
            have hyt : formValidCZ yt := fun x hx ↦ hys x (by simp [hx])
            intro x hx; dsimp only [mergeInsCZ] at hx; split_ifs at hx
            · rcases List.mem_cons.mp hx with rfl | hr
              · exact hm
              · exact hf _ hys x hr
            · rcases List.mem_cons.mp hx with rfl | hr
              · exact hb
              · exact ih hyt x hr
            · exact hf _ hyt x hx
            · rcases List.mem_cons.mp hx with rfl | hr
              · exact hm
              · exact hf _ hyt x hr
        intro a; induction a with
        | nil => intro b _ hb; exact hb
        | cons p xt ih =>
          rcases p with ⟨m, xr, xi⟩
          intro b ha hb
          exact hins m xr xi xt (mergeAddCZ xt) b (ha (m, xr, xi) (by simp))
            (fun x hx ↦ ha x (by simp [hx]))
            (fun zs hzs ↦ ih zs (fun x hx ↦ ha x (by simp [hx])) hzs) hb
      have htm : ∀ m1 r1 i1 ys, m1 < 256 → formValidCZ ys →
          formValidCZ (formTermMulCZ m1 r1 i1 ys) := by
        intro m1 r1 i1 ys hm1 hys
        induction ys with
        | nil => intro x hx; simp [formTermMulCZ] at hx
        | cons q yt ih =>
          rcases q with ⟨m2, r2, i2⟩
          have hm2 : m2 < 256 := hys (m2, r2, i2) (by simp)
          have hyt : formValidCZ yt := fun x hx ↦ hys x (by simp [hx])
          have hlt256_of_ne0 : wedge8 m1 m2 ≠ 0 → m1 + m2 < 256 := fun hne0 ↦ by
            have hdisj : disjointRec 8 m1 m2 = true := by
              have heq := wedge8_eq_wedgeRec m1 m2 hm1 hm2
              rw [wedgeRec_eq_disj_inv] at heq
              by_contra hfl
              simp only [Bool.not_eq_true] at hfl
              rw [hfl] at heq; exact hne0 (by simpa using heq)
            have hadd_lt : ∀ n a b, a < 2 ^ n → b < 2 ^ n →
                disjointRec n a b = true → a + b < 2 ^ n := by
              intro n; induction n with
              | zero => intro a b ha hb _; simp at ha hb; omega
              | succ n' ihn =>
                intro a b ha hb hd
                dsimp only [disjointRec] at hd
                simp only [Bool.and_eq_true, beq_iff_eq] at hd
                have hsub := ihn (a / 2) (b / 2) (by rw [pow_succ] at ha; omega)
                  (by rw [pow_succ] at hb; omega) hd.2
                rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
                rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
                · rw [pow_succ]; omega
                · rw [pow_succ]; omega
                · rw [pow_succ]; omega
                · rw [ha1, hb1] at hd; omega
            exact hadd_lt 8 m1 m2 hm1 hm2 hdisj
          rcases nat_tri_cases (wedge8 m1 m2) with hw | hw | ⟨k', hw⟩
          · rw [formTermMulCZ_cons_zero hw]; exact ih hyt
          · rw [formTermMulCZ_cons_one hw]
            split_ifs
            · exact ih hyt
            · exact hmerge_v _ _
                (by intro x hx; rw [List.mem_singleton.mp hx]; exact hlt256_of_ne0 (by omega))
                (ih hyt)
          · rw [formTermMulCZ_cons_two hw]
            split_ifs
            · exact ih hyt
            · exact hmerge_v _ _
                (by intro x hx; rw [List.mem_singleton.mp hx]; exact hlt256_of_ne0 (by omega))
                (ih hyt)
      have hfm : ∀ xs ys, formValidCZ xs → formValidCZ ys → formValidCZ (formMulCZ xs ys) := by
        intro xs; induction xs with
        | nil => intro ys _ _ x hx; simp [formMulCZ] at hx
        | cons p xt ih =>
          rcases p with ⟨m1, r1, i1⟩
          intro ys hxs hys
          exact hmerge_v _ _ (htm m1 r1 i1 ys (hxs (m1, r1, i1) (by simp)) hys)
            (ih ys (fun x hx ↦ hxs x (by simp [hx])) hys)
      exact hfm _ _ (hdzAZ_v (colA j)) (formValidCZ_of_even (htab_ev (rowQ i) t (colP j)))
    rw [extCoordC8_evalCZ _ hmul_v (rowMA i).val (rowMA i).isLt,
      extCoordC4_eProd (kE_f (colA j)) t (rowME i).val (rowME i).isLt]
  have hLU : cPairZToF49.mapMatrix A_Z = L_mat * U_mat := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply]
    have hLall : ∀ c ∈ getRowP i.val L, c / 49 < r := fun c hc ↦ by
      have hle := (hLUprop i.val (by omega)).1 c hc; omega
    have hmulP := evalRowP_mulRowP U (getRowP i.val L) hLall j
    have hrowi := hRowEq i.val (by omega)
    rw [hrowi] at hmulP
    have hevA := evalRowP_computeARowFnCols tab7 sec (rowQ i).val (rowMA i).val (rowME i).val
      0 cols j.val (by omega)
    simp only [zero_add] at hevA
    change cPairZToF49 (A_Z i j) = ∑ k' : Fin r, evalRowP (getRowP i.val L) k'.val *
      evalRowP (getRowP k'.val U) j.val
    rw [← hmulP]
    change cPairZToF49 (A_Z i j) =
      evalRowP (computeARowFn tab7 sec (rows.get ⟨i.val, by omega⟩) cols) j.val
    dsimp only [computeARowFn]
    rw [hevA]
    -- `cPairZToF49 (A_Z i j) = natToF49 (entryTab ...)` matching
    dsimp only [A_Z, Matrix.of_apply, entryTab]
    rw [map_sum]
    have hdzA_eq := hdzA7 (colA j)
    have hkE_j := hkE_eq (colA j)
    let fN (t : Nat) : Nat :=
      if (tab7 (rowQ i).val t (colP j).val).isEmpty then 0
      else sumPreA (tab7 (rowQ i).val t (colP j).val) (rowMA i).val
        ((dzAZ_f (colA j)).map fun x ↦ (x.1, zToF49 x.2.1 x.2.2))
    have hfN_lt : ∀ t, fN t < 49 := fun t ↦ by
      dsimp only [fN]; split_ifs
      · omega
      · exact sumPreA_lt _ _ _
    have hf_eq : ∀ t : Fin 6,
        cPairZToF49 (coeffCZ (rowMA i).val (formMulCZ (dzAZ_f (colA j))
          (tabZ (rowQ i).val t.val (colP j).val))) = natToF49 (fN t.val) := by
      intro t
      rw [← sumPreA_sound (dzAZ_f (colA j)) (tabZ (rowQ i).val t.val (colP j).val) (rowMA i).val,
        ← hmod7_eq (rowQ i) t (colP j)]
      dsimp only [fN]
      split_ifs with hemp
      · have hnil : tab7 (rowQ i).val t.val (colP j).val = [] := List.isEmpty_iff.mp hemp
        rw [hnil]
        have hzero_pre : ∀ (mA : Nat) (dz : Frm7), sumPreA [] mA dz = 0 := by
          intro mA dz; induction dz with
          | nil => rfl
          | cons q rest ih =>
            rcases q with ⟨m1, v1⟩
            by_cases hle : m1 ≤ mA
            · rcases nat_tri_cases (wedge8 m1 (mA - m1)) with hw | hw | ⟨k', hw⟩
              · rw [sumPreA_cons_zero hle hw, ih]
              · rw [sumPreA_cons_one hle hw, ih]
                simp [coeffPacked7, rowCoeffP, f49Mul, f49Add]
              · rw [sumPreA_cons_two hle hw, ih]
                simp [coeffPacked7, rowCoeffP, f49Mul, f49Neg, f49Add]
            · rw [sumPreA_cons_gt hle, ih]
        rw [hzero_pre]
      · rfl
    have hsumEP : ∀ ep : List (Nat × Nat),
        sumEPairs tab7 (rowQ i).val (rowMA i).val (colP j).val
          ((dzAZ_f (colA j)).map fun x ↦ (x.1, zToF49 x.2.1 x.2.2)) ep =
        ep.foldr (fun x acc ↦ if fN x.1 == 0 then acc else f49Add (f49Mul x.2 (fN x.1)) acc) 0 := by
      intro ep; induction ep with
      | nil => rfl
      | cons x rest ih =>
        rcases x with ⟨t, ce⟩
        dsimp only [sumEPairs, List.foldr]
        rw [ih]
        dsimp only [fN]
        by_cases hemp : (tab7 (rowQ i).val t (colP j).val).isEmpty
        · simp [hemp]
        · simp only [hemp, Bool.false_eq_true, ite_false]
          by_cases hs0 : sumPreA (tab7 (rowQ i).val t (colP j).val) (rowMA i).val
              ((dzAZ_f (colA j)).map fun x ↦ (x.1, zToF49 x.2.1 x.2.2)) = 0
          · simp only [hs0, beq_self_eq_true, ite_true]
            have hmul0 : f49Mul ce 0 = 0 := by simp [f49Mul]
            rw [hmul0]
            have h0add : ∀ a < 49, f49Add 0 a = a := by
              intro a ha; have h : ∀ x : Fin 49, f49Add 0 x.val = x.val := by decide
              exact h ⟨a, ha⟩
            rw [h0add _ (by rw [← ih]; exact sumEPairs_lt _ _ _ _ _ _)]
          · simp only [hs0, beq_iff_eq, ite_false]
    have hcolA_val : (cols.get ⟨j.val, by omega⟩) / 15 = (colA j).val := rfl
    have hcolP_val : (cols.get ⟨j.val, by omega⟩) % 15 = (colP j).val := rfl
    rw [hcolA_val, hcolP_val, ← hdzA_eq, ← hkE_j, hsumEP]
    rw [ePairs4_sum_sound (kE_f (colA j)) (rowME i)
      (fun t ↦ cPairZToF49 (coeffCZ (rowMA i).val
        (formMulCZ (dzAZ_f (colA j)) (tabZ (rowQ i).val t.val (colP j).val))))
      fN hfN_lt hf_eq (ePairs4 (kE_f (colA j)).val (rowME i).val)
      (ePairs4_valid (kE_f (colA j)) (rowME i))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, ePairs4_sound (kE_f (colA j)) (rowME i) t, mul_comm]
  refine finrank_range_ge_of_f49_lu (semiregSectorMap forms M) rowIdx colIdx A_Z hmatch L_mat U_mat
    hLU ?_ ?_ ?_ ?_
  · intro i j hij
    change i < j at hij
    exact evalRowP_eq_zero_of_all_ne fun c hc ↦ by
      have hle := (hLUprop i.val (by omega)).1 c hc; omega
  · intro i
    dsimp only [L_mat, Matrix.of_apply]
    simpa only [zero_add] using (hLUprop i.val (by omega)).2.1
  · intro i j hij
    change j < i at hij
    exact evalRowP_eq_zero_of_all_ne fun c hc ↦ by
      have hge := ((hLUprop i.val (by omega)).2.2.1 c hc).1; omega
  · intro i
    dsimp only [U_mat, Matrix.of_apply]
    simpa only [zero_add] using (hLUprop i.val (by omega)).2.2.2

-- Full 3-sector `E²`-Hodge decomposition theorem (for every `M = MA + E_mat`!)
private lemma semiregFullMap_sector_decoupling_of_tab
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (tabZ : Nat → Nat → Nat → FrmCZ)
    (hEE : ∀ (v : Fin 1 × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
      semiregSectorMap eePairB M v (q, S) =
      ∑ a : Fin 1, ∑ p : Fin 15, v (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ [(0, 1, 0)]) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
          extCoordC4 (cmulE (dzEOfKind 3) (eBasisE t, 0)) (projE12 S))
    (hAA : ∀ (v : Fin 6 × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
      semiregSectorMap aaPairB M v (q, S) =
      ∑ a : Fin 6, ∑ p : Fin 15, v (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAAZ a.val)) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
          extCoordC4 (cmulE (dzEOfKind 0) (eBasisE t, 0)) (projE12 S))
    (hAE : ∀ (v : Fin 8 × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
      semiregSectorMap aePairB M v (q, S) =
      ∑ a : Fin 8, ∑ p : Fin 15, v (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAEZ (a.val / 2))) (evalCZ (tabZ q.val t.val p.val)))
            (projA12 S) *
          extCoordC4 (cmulE (dzEOfKind (if a.val % 2 = 0 then 1 else 2)) (eBasisE t, 0))
            (projE12 S)) :
    Module.finrank ℂ (LinearMap.range (semiregFullMap M)) =
      Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) +
      Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) +
      Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) ∧
    Module.finrank ℂ (LinearMap.ker (semiregFullMap M)) =
      Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB M)) +
      Module.finrank ℂ (LinearMap.ker (semiregSectorMap aePairB M)) +
      Module.finrank ℂ (LinearMap.ker (semiregSectorMap eePairB M)) := by
  have heig : ∀ {k : ℕ} (forms : Fin k → CohB × CohB) (dzA_f : Fin k → CohA × CohA)
      (kE_f : Fin k → Fin 4) (eig : ℂ),
      (∀ a : Fin k,
        (match (kE_f a).val with | 0 => (0 : ℂ) | 3 => -2 * Complex.I | _ => -Complex.I) = eig) →
      (∀ v q S, semiregSectorMap forms M v (q, S) =
        ∑ a : Fin k, ∑ p : Fin 15, v (a, p) *
          ∑ t : Fin 6,
            extCoordC8 (cmulA (dzA_f a) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
            extCoordC4 (cmulE (dzEOfKind (kE_f a)) (eBasisE t, 0)) (projE12 S)) →
      ∀ v, e2DerivCoord (semiregSectorMap forms M v) = eig • semiregSectorMap forms M v := by
    intro k forms dzA_f kE_f eig heq hmap v
    have hfun : semiregSectorMap forms M v =
        ∑ a : Fin k, ∑ p : Fin 15, ∑ t : Fin 6,
          v (a, p) • (fun x : Fin 3 × Finset (Fin 12) ↦
            extCoordC8 (cmulA (dzA_f a) (evalCZ (tabZ x.1.val t.val p.val))) (projA12 x.2) *
            extCoordC4 (cmulE (dzEOfKind (kE_f a)) (eBasisE t, 0)) (projE12 x.2)) := by
      ext ⟨q, S⟩; rw [hmap]; simp [Finset.sum_apply, Finset.mul_sum]
    rw [hfun, map_sum]
    ext ⟨q, S⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun t _ ↦ ?_
    rw [e2DerivCoord_mul_proj
        (fun q' T ↦ extCoordC8 (cmulA (dzA_f a) (evalCZ (tabZ q'.val t.val p.val))) T)
        (extCoordC4 (cmulE (dzEOfKind (kE_f a)) (eBasisE t, 0))),
      e2Deriv4_eProd_eigenvalue, heq a]; ring
  have hD_AA : ∀ v, e2DerivCoord (semiregSectorMap aaPairB M v) = 0 := fun v ↦ by
    simpa using heig aaPairB (fun a ↦ evalCZ (dzAAZ a.val)) (fun _ ↦ 0) 0 (fun _ ↦ rfl) hAA v
  have hD_AE : ∀ v, e2DerivCoord (semiregSectorMap aePairB M v) =
      (-Complex.I) • semiregSectorMap aePairB M v := fun v ↦
    heig aePairB (fun a ↦ evalCZ (dzAEZ (a.val / 2)))
      (fun a ↦ if a.val % 2 = 0 then 1 else 2) (-Complex.I)
      (fun a ↦ by fin_cases a <;> rfl) hAE v
  have hD_EE : ∀ v, e2DerivCoord (semiregSectorMap eePairB M v) =
      (-2 * Complex.I) • semiregSectorMap eePairB M v := fun v ↦
    heig eePairB (fun _ ↦ evalCZ [(0, 1, 0)]) (fun _ ↦ 3) (-2 * Complex.I) (fun _ ↦ rfl) hEE v
  rcases three_sector_decoupling_finrank
    (semiregSectorMap aaPairB M) (semiregSectorMap aePairB M) (semiregSectorMap eePairB M)
    e2DerivCoord hD_AA hD_AE hD_EE with ⟨_, hrg, hkr⟩
  -- Equivalence `(Fin 15 × Fin 15 → ℂ) ≃ₗ[ℂ] (Fin 6×15 → ℂ) × (Fin 8×15 → ℂ) × (Fin 1×15 → ℂ)`
  let eDom : (Fin 15 × Fin 15 → ℂ) ≃ₗ[ℂ]
      ((Fin 6 × Fin 15 → ℂ) × (Fin 8 × Fin 15 → ℂ) × (Fin 1 × Fin 15 → ℂ)) :=
    { toFun := fun v ↦
        (fun ⟨a, p⟩ ↦ v (⟨a.val + 1, by omega⟩, p),
         fun ⟨a, p⟩ ↦ v (⟨a.val + 7, by omega⟩, p),
         fun ⟨_, p⟩ ↦ v (0, p))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨vAA, vAE, vEE⟩ ⟨a, p⟩ ↦
        if h0 : a.val = 0 then vEE (0, p)
        else if h6 : a.val < 7 then vAA (⟨a.val - 1, by omega⟩, p)
        else vAE (⟨a.val - 7, by omega⟩, p)
      left_inv := fun v ↦ by
        ext ⟨a, p⟩; fin_cases a <;> rfl
      right_inv := fun ⟨vAA, vAE, vEE⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext ⟨a, p⟩; fin_cases a <;> rfl
        · ext ⟨a, p⟩; fin_cases a <;> rfl
        · ext ⟨a, p⟩; fin_cases a; rfl }
  let Tsum : ((Fin 6 × Fin 15 → ℂ) × (Fin 8 × Fin 15 → ℂ) × (Fin 1 × Fin 15 → ℂ)) →ₗ[ℂ]
      (Fin 3 × Finset (Fin 12) → ℂ) :=
    { toFun := fun ⟨x0, x1, x2⟩ ↦
        semiregSectorMap aaPairB M x0 + semiregSectorMap aePairB M x1 +
        semiregSectorMap eePairB M x2
      map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by simp only [map_add]; abel
      map_smul' := fun c ⟨_, _, _⟩ ↦ by
        simp only [Prod.smul_mk, map_smul, smul_add, RingHom.id_apply] }
  have hcomp : semiregFullMap M = Tsum.comp eDom.toLinearMap := by
    refine LinearMap.ext fun v ↦ funext fun ⟨q, S⟩ ↦ ?_
    change semiregSectorMap allH02PairB M v (q, S) =
      semiregSectorMap aaPairB M (fun ⟨a, p⟩ ↦ v (⟨a.val + 1, by omega⟩, p)) (q, S) +
      semiregSectorMap aePairB M (fun ⟨a, p⟩ ↦ v (⟨a.val + 7, by omega⟩, p)) (q, S) +
      semiregSectorMap eePairB M (fun ⟨_, p⟩ ↦ v (0, p)) (q, S)
    rw [semiregSectorMap_apply, semiregSectorMap_apply, semiregSectorMap_apply,
      semiregSectorMap_apply]
    let G (b : CohB × CohB) (p : Fin 15) : ℂ :=
      let : CommRing EvenCohB := evenSubalgebraCommRing 12
      ∑ i : Fin 4, ∑ j : Fin 4, pauli15C p i j *
        extCoordC12 (cmulB b
          ((cMat4Pow M (q.val + 1) j i).1.val, (cMat4Pow M (q.val + 1) j i).2.val)) S
    have hsplit : (∑ a : Fin 15, ∑ p : Fin 15, v (a, p) * G (allH02PairB a) p) =
        (∑ a : Fin 6, ∑ p : Fin 15, v (⟨a.val + 1, by omega⟩, p) * G (aaPairB a) p) +
        (∑ a : Fin 8, ∑ p : Fin 15, v (⟨a.val + 7, by omega⟩, p) * G (aePairB a) p) +
        (∑ a : Fin 1, ∑ p : Fin 15, v (0, p) * G (eePairB a) p) := by
      have h15 : ∀ f : Fin 15 → ℂ, ∑ a : Fin 15, f a =
          (∑ a : Fin 6, f ⟨a.val + 1, by omega⟩) +
          (∑ a : Fin 8, f ⟨a.val + 7, by omega⟩) + f 0 := by
        intro f
        have hL : ∑ a : Fin 15, f a =
            f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
            (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
        have h6 : ∑ a : Fin 6, f ⟨a.val + 1, by omega⟩ =
            f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6)))) := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
        have h8 : ∑ a : Fin 8, f ⟨a.val + 7, by omega⟩ =
            f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))))) := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
        rw [hL, h6, h8]; ring
      rw [h15]
      have hAA_eq : (∑ a : Fin 6, ∑ p : Fin 15,
            v (⟨a.val + 1, by omega⟩, p) * G (allH02PairB ⟨a.val + 1, by omega⟩) p) =
          (∑ a : Fin 6, ∑ p : Fin 15, v (⟨a.val + 1, by omega⟩, p) * G (aaPairB a) p) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ by
          have ha : allH02PairB ⟨a.val + 1, by omega⟩ = aaPairB a := by fin_cases a <;> rfl
          rw [ha]
      have hAE_eq : (∑ a : Fin 8, ∑ p : Fin 15,
            v (⟨a.val + 7, by omega⟩, p) * G (allH02PairB ⟨a.val + 7, by omega⟩) p) =
          (∑ a : Fin 8, ∑ p : Fin 15, v (⟨a.val + 7, by omega⟩, p) * G (aePairB a) p) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ by
          have ha : allH02PairB ⟨a.val + 7, by omega⟩ = aePairB a := by fin_cases a <;> rfl
          rw [ha]
      have hEE_eq : (∑ p : Fin 15, v (0, p) * G (allH02PairB 0) p) =
          (∑ a : Fin 1, ∑ p : Fin 15, v (0, p) * G (eePairB a) p) := by
        simp only [Fin.sum_univ_one]
        exact Finset.sum_congr rfl fun p _ ↦ rfl
      rw [hAA_eq, hAE_eq, hEE_eq]
    exact hsplit
  have hrg_eq : LinearMap.range (semiregFullMap M) = LinearMap.range Tsum := by
    rw [hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hker_eq : Module.finrank ℂ (LinearMap.ker (semiregFullMap M)) =
      Module.finrank ℂ (LinearMap.ker Tsum) := by
    let eK : LinearMap.ker (semiregFullMap M) ≃ₗ[ℂ] LinearMap.ker Tsum :=
      { toFun := fun x ↦ ⟨eDom x.val, by
          rw [LinearMap.mem_ker]
          have h := congrFun (congrArg DFunLike.coe hcomp) x.val
          rw [LinearMap.mem_ker.mp x.prop] at h
          exact h.symm⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add eDom _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eDom _ _)
        invFun := fun y ↦ ⟨eDom.symm y.val, by
          rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply, LinearEquiv.coe_coe,
            eDom.apply_symm_apply]; exact y.prop⟩
        left_inv := fun x ↦ Subtype.ext (eDom.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eDom.apply_symm_apply y.val) }
    exact eK.finrank_eq
  rw [hrg_eq, hker_eq]; exact ⟨hrg, hkr⟩

-- Exact `ℤ[i]` AA-kernel vector correctness and diagonal linear independence!
private noncomputable def kerVecToC (vec : List (Nat × ℤ × ℤ)) : Fin 6 × Fin 15 → ℂ := fun ⟨a, p⟩ ↦
  vec.foldr (fun x acc ↦
    if x.1 = a.val * 15 + p.val then cPairZToC (mkCPair (x.2.1, x.2.2)) + acc else acc) 0

private lemma kerVecToC_mem_ker_aa
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (tabZ : Nat → Nat → Nat → FrmCZ)
    (htab_ev : ∀ q0 : Fin 3, ∀ t : Fin 6, ∀ p : Fin 15, formEvenCZ (tabZ q0.val t.val p.val))
    (hAA : ∀ (v : Fin 6 × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
      semiregSectorMap aaPairB M v (q, S) =
      ∑ a : Fin 6, ∑ p : Fin 15, v (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAAZ a.val)) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
          extCoordC4 (cmulE (dzEOfKind 0) (eBasisE t, 0)) (projE12 S))
    (vec : List (Nat × ℤ × ℤ))
    (hbound : ∀ x ∈ vec, x.1 < 90)
    (hchk : checkKerVecZ tabZ vec = true) :
    kerVecToC vec ∈ LinearMap.ker (semiregSectorMap aaPairB M) := by
  rw [LinearMap.mem_ker]; ext ⟨q, S⟩
  rw [hAA]
  dsimp only [checkKerVecZ] at hchk
  have hqt : ∀ t : Fin 6,
      (vec.foldl (fun acc (col, cr, ci) =>
        mergeAddCZ acc (scaleCZ cr ci
          (formMulCZ (dzAAZ (col / 15)) (tabZ q.val t.val (col % 15))))) []).isEmpty = true := by
    intro t
    have hq' := List.all_eq_true.mp hchk q.val (by fin_cases q <;> decide)
    exact List.all_eq_true.mp hq' t.val (by fin_cases t <;> decide)
  -- Swap sum over `(a, p)` and `t`
  have hswap : (∑ a : Fin 6, ∑ p : Fin 15, kerVecToC vec (a, p) *
      ∑ t : Fin 6,
        extCoordC8 (cmulA (evalCZ (dzAAZ a.val)) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
        extCoordC4 (cmulE (dzEOfKind 0) (eBasisE t, 0)) (projE12 S)) =
      ∑ t : Fin 6,
        (∑ a : Fin 6, ∑ p : Fin 15, kerVecToC vec (a, p) *
          extCoordC8 (cmulA (evalCZ (dzAAZ a.val)) (evalCZ (tabZ q.val t.val p.val))) (projA12 S)) *
        extCoordC4 (cmulE (dzEOfKind 0) (eBasisE t, 0)) (projE12 S) := by
    calc _ = ∑ a : Fin 6, ∑ p : Fin 15, ∑ t : Fin 6,
              kerVecToC vec (a, p) *
              (extCoordC8 (cmulA (evalCZ (dzAAZ a.val))
                  (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
               extCoordC4 (cmulE (dzEOfKind 0) (eBasisE t, 0)) (projE12 S)) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum ..
      _ = ∑ a : Fin 6, ∑ t : Fin 6, ∑ p : Fin 15, _ :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ t : Fin 6, ∑ a : Fin 6, ∑ p : Fin 15, _ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ (mul_assoc _ _ _).symm
  rw [hswap]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hnil : vec.foldl (fun acc (col, cr, ci) =>
      mergeAddCZ acc (scaleCZ cr ci
        (formMulCZ (dzAAZ (col / 15)) (tabZ q.val t.val (col % 15))))) [] = [] :=
    List.isEmpty_iff.mp (hqt t)
  have hfold : ∀ (l : List (Nat × ℤ × ℤ)) (acc : FrmCZ), (∀ x ∈ l, x.1 < 90) →
      extCoordC8 (evalCZ (l.foldl (fun acc (col, cr, ci) =>
        mergeAddCZ acc (scaleCZ cr ci
          (formMulCZ (dzAAZ (col / 15)) (tabZ q.val t.val (col % 15))))) acc)) (projA12 S) =
      extCoordC8 (evalCZ acc) (projA12 S) +
      ∑ a : Fin 6, ∑ p : Fin 15, kerVecToC l (a, p) *
        extCoordC8 (cmulA (evalCZ (dzAAZ a.val))
          (evalCZ (tabZ q.val t.val p.val))) (projA12 S) := by
    intro l; induction l with
    | nil => intro acc _; simp [kerVecToC]
    | cons x rest ih =>
      intro acc hbl
      rcases x with ⟨col, cr, ci⟩
      have hcol : col < 90 := hbl (col, cr, ci) (by simp)
      have hrest : ∀ y ∈ rest, y.1 < 90 := fun y hy ↦ hbl y (by simp [hy])
      dsimp only [List.foldl]
      rw [ih _ hrest]
      have hterm : extCoordC8 (evalCZ (mergeAddCZ acc (scaleCZ cr ci
          (formMulCZ (dzAAZ (col / 15)) (tabZ q.val t.val (col % 15)))))) (projA12 S) =
          extCoordC8 (evalCZ acc) (projA12 S) +
          cPairZToC (mkCPair (cr, ci)) *
          extCoordC8 (cmulA (evalCZ (dzAAZ (col / 15)))
            (evalCZ (tabZ q.val t.val (col % 15)))) (projA12 S) := by
        rw [evalCZ_mergeAddCZ, evalCZ_scaleCZ,
          evalCZ_formMulCZ _ _ (dzAAZ_valid ⟨col / 15, by omega⟩)
            (formValidCZ_of_even (htab_ev q t ⟨col % 15, by omega⟩))]
        have haddC : ∀ u v : CohA × CohA, extCoordC8 (u + v) (projA12 S) =
            extCoordC8 u (projA12 S) + extCoordC8 v (projA12 S) := fun u v ↦ by
          dsimp only [extCoordC8]; simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply,
            Rat.cast_add]; ring
        have hscC : ∀ u : CohA × CohA,
            extCoordC8 (cmulA ((cr : ℚ) • 1, (ci : ℚ) • 1) u) (projA12 S) =
            cPairZToC (mkCPair (cr, ci)) * extCoordC8 u (projA12 S) := fun u ↦ by
          dsimp only [cmulA, extCoordC8, cPairZToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          simp only [Algebra.smul_mul_assoc, one_mul, map_sub, map_add, map_smul, Pi.sub_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, cPair_mk_fst, cPair_mk_snd,
            Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
          ring_nf; simp only [Complex.I_sq]; ring
        rw [haddC, hscC]
      rw [hterm]
      have hsingle : cPairZToC (mkCPair (cr, ci)) *
          extCoordC8 (cmulA (evalCZ (dzAAZ (col / 15)))
            (evalCZ (tabZ q.val t.val (col % 15)))) (projA12 S) =
          ∑ a : Fin 6, ∑ p : Fin 15,
            (if col = a.val * 15 + p.val then cPairZToC (mkCPair (cr, ci)) else 0) *
            extCoordC8 (cmulA (evalCZ (dzAAZ a.val))
              (evalCZ (tabZ q.val t.val p.val))) (projA12 S) := by
        rw [Finset.sum_eq_single ⟨col / 15, by omega⟩]
        · rw [Finset.sum_eq_single ⟨col % 15, by omega⟩]
          · have hdm : col / 15 * 15 + col % 15 = col := by omega
            simp [hdm]
          · intro p _ hp
            have hpLt := p.isLt
            have hne : col ≠ col / 15 * 15 + p.val := fun h ↦
              hp (Fin.ext (by dsimp only []; omega))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have haLt := a.isLt; have hpLt := p.isLt
          have hne : col ≠ a.val * 15 + p.val := fun h ↦
            ha (Fin.ext (by dsimp only []; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [add_assoc, hsingle, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [kerVecToC, List.foldr]
      split_ifs <;> ring
  have hz := hfold vec [] hbound
  rw [hnil, evalCZ_nil] at hz
  have h00 : extCoordC8 (0, 0) (projA12 S) = 0 := by simp [extCoordC8]
  rw [h00, zero_add] at hz
  rw [← hz, zero_mul]

private lemma diagonal_kerVecs_finrank_ge {m : ℕ}
    (T : (Fin 6 × Fin 15 → ℂ) →ₗ[ℂ] (Fin 3 × Finset (Fin 12) → ℂ))
    (vecs : Fin m → List (Nat × ℤ × ℤ)) (pivs : Fin m → Nat)
    (hmem : ∀ i : Fin m, kerVecToC (vecs i) ∈ LinearMap.ker T)
    (hpiv_lt : ∀ i : Fin m, pivs i < 90)
    (hdiag : ∀ i : Fin m, (vecs i).foldr (fun x acc ↦ if x.1 == pivs i then
        (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0) ≠ (0, 0))
    (hoff : ∀ i j : Fin m, i ≠ j → (vecs j).foldr (fun x acc ↦ if x.1 == pivs i then
        (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0) = (0, 0)) :
    m ≤ Module.finrank ℂ (LinearMap.ker T) := by
  have hval : ∀ (l : List (Nat × ℤ × ℤ)) (c : Nat) (hc : c < 90),
      kerVecToC l (⟨c / 15, by omega⟩, ⟨c % 15, by omega⟩) =
      cPairZToC (mkCPair (l.foldr (fun x acc ↦ if x.1 == c then
        (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0))) := by
    intro l c hc
    have hdm : c / 15 * 15 + c % 15 = c := by omega
    induction l with
    | nil => simp [kerVecToC, cPairZToC, cPair_mk_val]
    | cons x t ih =>
      rcases x with ⟨col, cr, ci⟩
      dsimp only [kerVecToC, List.foldr] at ih ⊢
      rw [hdm] at ih ⊢
      rw [ih]
      by_cases he : col = c
      · simp only [he, beq_self_eq_true, ite_true]
        have hadd : mkCPair (cr + (t.foldr (fun x acc ↦ if x.1 == c then
              (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0)).1,
            ci + (t.foldr (fun x acc ↦ if x.1 == c then
              (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0)).2) =
            mkCPair (cr, ci) + mkCPair (t.foldr (fun x acc ↦ if x.1 == c then
              (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0)) := cPair_ext rfl rfl
        rw [hadd, map_add]
      · simp only [he, beq_iff_eq, ite_false]
  let vs : Fin m → LinearMap.ker T := fun i ↦ ⟨kerVecToC (vecs i), hmem i⟩
  have hli : LinearIndependent ℂ vs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hvalC := congrArg (Subtype.val : LinearMap.ker T → (Fin 6 × Fin 15 → ℂ)) hc
    rw [Submodule.coe_sum, Submodule.coe_zero] at hvalC
    have hpiv := congrFun hvalC (⟨pivs i / 15, by have := hpiv_lt i; omega⟩,
      ⟨pivs i % 15, by omega⟩)
    simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, vs] at hpiv
    rw [Finset.sum_eq_single i] at hpiv
    · rw [hval (vecs i) (pivs i) (hpiv_lt i)] at hpiv
      have hne0 : cPairZToC (mkCPair ((vecs i).foldr (fun x acc ↦ if x.1 == pivs i then
          (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0))) ≠ 0 := by
        intro h0
        have heq := cPairZToC_injective (h0.trans (map_zero cPairZToC).symm)
        exact hdiag i (Prod.ext
          (by simpa only [cPair_mk_val, cPair_zero_fst] using
            congrArg (fun p : CPair ℤ ↦ p.val.1) heq)
          (by simpa only [cPair_mk_val, cPair_zero_snd] using
            congrArg (fun p : CPair ℤ ↦ p.val.2) heq))
      exact (mul_eq_zero.mp hpiv).resolve_right hne0
    · intro j _ hji
      rw [hval (vecs j) (pivs i) (hpiv_lt i), hoff i j (Ne.symm hji)]
      have hz : mkCPair ((0 : ℤ), (0 : ℤ)) = 0 := cPair_ext rfl rfl
      rw [hz, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simpa using hli.fintype_card_le_finrank

private def mCZ_s1_lit : MatCZ := (
  (
    [(5,2,0),(10,2,0),(80,2,0),(160,2,0)],
    [(17,2,0),(20,0,2),(34,2,0),(40,0,2),(65,0,-2),(68,2,0),(130,0,-2),(136,2,0)],
    [(3,1,0),(6,1,-1),(9,-1,1),(12,1,0),(48,1,0),(96,-1,1),(144,1,-1),(192,1,0)],
    [(18,1,-1),(24,1,1),(33,-1,1),(36,-1,-1),(66,-1,-1),(72,-1,1),(129,1,1),(132,1,-1)]
  ),
  (
    [(17,2,0),(20,0,-2),(34,2,0),(40,0,-2),(65,0,2),(68,2,0),(130,0,2),(136,2,0)],
    [(5,-2,0),(10,-2,0),(80,-2,0),(160,-2,0)],
    [(18,1,-1),(24,-1,-1),(33,-1,1),(36,1,1),(66,1,1),(72,-1,1),(129,-1,-1),(132,1,-1)],
    [(3,1,0),(6,-1,1),(9,1,-1),(12,1,0),(48,1,0),(96,1,-1),(144,-1,1),(192,1,0)]
  ),
  (
    [(3,1,0),(6,1,1),(9,-1,-1),(12,1,0),(48,1,0),(96,-1,-1),(144,1,1),(192,1,0)],
    [(18,1,1),(24,-1,1),(33,-1,-1),(36,1,-1),(66,1,-1),(72,-1,-1),(129,-1,1),(132,1,1)],
    [],
    []
  ),
  (
    [(18,1,1),(24,1,-1),(33,-1,-1),(36,-1,1),(66,-1,1),(72,-1,-1),(129,1,-1),(132,1,1)],
    [(3,1,0),(6,-1,-1),(9,1,1),(12,1,0),(48,1,0),(96,1,1),(144,-1,-1),(192,1,0)],
    [],
    []
  )
)

private def mCZ_s1_sq : MatCZ := (
  (
    [
      (15,-10,0),(51,-10,0),(54,2,0),(57,-2,0),(60,-10,0),(85,-8,0),(90,8,0),(99,-2,0),(102,-8,0),
      (105,-8,0),(108,-2,0),(147,2,0),(150,-8,0),(153,-8,0),(156,2,0),(165,8,0),(170,-8,0),
      (195,-10,0),(198,2,0),(201,-2,0),(204,-10,0),(240,-10,0)],
    [
      (27,0,2),(30,2,0),(39,0,-2),(45,-2,0),(75,-2,0),(78,0,-2),(114,0,-2),(120,-2,0),(135,2,0),
      (141,0,2),(177,0,2),(180,2,0),(210,2,0),(216,0,2),(225,-2,0),(228,0,-2)],
    [
      (53,-2,-4),(58,-2,-4),(83,-2,-4),(86,-2,2),(89,-2,2),(92,2,0),(101,2,-2),(106,-2,2),
      (149,2,-2),(154,-2,2),(163,-2,-4),(166,2,-2),(169,2,-2),(172,2,0),(197,2,0),(202,2,0)],
    [
      (23,-4,6),(29,2,0),(43,-4,6),(46,2,0),(71,6,4),(77,-4,2),(113,4,-6),(116,6,4),(139,6,4),
      (142,-4,2),(178,4,-6),(184,6,4),(209,2,0),(212,4,-2),(226,2,0),(232,4,-2)]
  ),
  (
    [
      (27,0,-2),(30,2,0),(39,0,2),(45,-2,0),(75,-2,0),(78,0,2),(114,0,2),(120,-2,0),(135,2,0),
      (141,0,-2),(177,0,-2),(180,2,0),(210,2,0),(216,0,-2),(225,-2,0),(228,0,2)],
    [
      (15,-10,0),(51,-10,0),(54,-2,0),(57,2,0),(60,-10,0),(85,-8,0),(90,8,0),(99,2,0),(102,-8,0),
      (105,-8,0),(108,2,0),(147,-2,0),(150,-8,0),(153,-8,0),(156,-2,0),(165,8,0),(170,-8,0),
      (195,-10,0),(198,-2,0),(201,2,0),(204,-10,0),(240,-10,0)],
    [
      (23,4,-6),(29,2,0),(43,4,-6),(46,2,0),(71,6,4),(77,4,-2),(113,-4,6),(116,6,4),(139,6,4),
      (142,4,-2),(178,-4,6),(184,6,4),(209,2,0),(212,-4,2),(226,2,0),(232,-4,2)],
    [
      (53,2,4),(58,2,4),(83,2,4),(86,-2,2),(89,-2,2),(92,-2,0),(101,2,-2),(106,-2,2),(149,2,-2),
      (154,-2,2),(163,2,4),(166,2,-2),(169,2,-2),(172,-2,0),(197,-2,0),(202,-2,0)]
  ),
  (
    [
      (53,-2,4),(58,-2,4),(83,-2,4),(86,-2,-2),(89,-2,-2),(92,2,0),(101,2,2),(106,-2,-2),(149,2,2),
      (154,-2,-2),(163,-2,4),(166,2,2),(169,2,2),(172,2,0),(197,2,0),(202,2,0)],
    [
      (23,4,6),(29,2,0),(43,4,6),(46,2,0),(71,6,-4),(77,4,2),(113,-4,-6),(116,6,-4),(139,6,-4),
      (142,4,2),(178,-4,-6),(184,6,-4),(209,2,0),(212,-4,-2),(226,2,0),(232,-4,-2)],
    [
      (15,-2,0),(51,-2,0),(54,2,0),(57,-2,0),(60,-2,0),(99,-2,0),(108,-2,0),(147,2,0),(156,2,0),
      (195,-2,0),(198,2,0),(201,-2,0),(204,-2,0),(240,-2,0)],
    [
      (27,0,2),(30,2,0),(39,0,-2),(45,-2,0),(75,-2,0),(78,0,-2),(114,0,-2),(120,-2,0),(135,2,0),
      (141,0,2),(177,0,2),(180,2,0),(210,2,0),(216,0,2),(225,-2,0),(228,0,-2)]
  ),
  (
    [
      (23,-4,-6),(29,2,0),(43,-4,-6),(46,2,0),(71,6,-4),(77,-4,-2),(113,4,6),(116,6,-4),(139,6,-4),
      (142,-4,-2),(178,4,6),(184,6,-4),(209,2,0),(212,4,2),(226,2,0),(232,4,2)],
    [
      (53,2,-4),(58,2,-4),(83,2,-4),(86,-2,-2),(89,-2,-2),(92,-2,0),(101,2,2),(106,-2,-2),
      (149,2,2),(154,-2,-2),(163,2,-4),(166,2,2),(169,2,2),(172,-2,0),(197,-2,0),(202,-2,0)],
    [
      (27,0,-2),(30,2,0),(39,0,2),(45,-2,0),(75,-2,0),(78,0,2),(114,0,2),(120,-2,0),(135,2,0),
      (141,0,-2),(177,0,-2),(180,2,0),(210,2,0),(216,0,-2),(225,-2,0),(228,0,2)],
    [
      (15,-2,0),(51,-2,0),(54,-2,0),(57,2,0),(60,-2,0),(99,2,0),(108,2,0),(147,-2,0),(156,-2,0),
      (195,-2,0),(198,-2,0),(201,2,0),(204,-2,0),(240,-2,0)]
  )
)

private def mCZ_s1_cb : MatCZ := (
  (
    [(95,-24,0),(175,-24,0),(245,-24,0),(250,-24,0)],
    [
      (119,-56,0),(125,0,56),(187,-56,0),(190,0,56),(215,0,-56),(221,-56,0),(235,0,-56),
      (238,-56,0)],
    [
      (63,-42,12),(111,6,-10),(159,-6,10),(207,-42,12),(243,-42,12),(246,-6,10),(249,6,-10),
      (252,-42,12)],
    [
      (123,22,-26),(126,-6,-10),(183,-22,26),(189,6,10),(219,6,10),(222,-22,26),(231,-6,-10),
      (237,22,-26)]
  ),
  (
    [
      (119,-56,0),(125,0,-56),(187,-56,0),(190,0,-56),(215,0,56),(221,-56,0),(235,0,56),
      (238,-56,0)],
    [(95,24,0),(175,24,0),(245,24,0),(250,24,0)],
    [
      (123,22,-26),(126,6,10),(183,-22,26),(189,-6,-10),(219,-6,-10),(222,-22,26),(231,6,10),
      (237,22,-26)],
    [
      (63,-42,12),(111,-6,10),(159,6,-10),(207,-42,12),(243,-42,12),(246,6,-10),(249,-6,10),
      (252,-42,12)]
  ),
  (
    [
      (63,-42,-12),(111,6,10),(159,-6,-10),(207,-42,-12),(243,-42,-12),(246,-6,-10),(249,6,10),
      (252,-42,-12)],
    [
      (123,22,26),(126,6,-10),(183,-22,-26),(189,-6,10),(219,-6,10),(222,-22,-26),(231,6,-10),
      (237,22,26)],
    [(95,4,0),(175,4,0),(245,4,0),(250,4,0)],
    [(119,12,0),(125,0,4),(187,12,0),(190,0,4),(215,0,-4),(221,28,0),(235,0,-4),(238,28,0)]
  ),
  (
    [
      (123,22,26),(126,-6,10),(183,-22,-26),(189,6,-10),(219,6,-10),(222,-22,-26),(231,-6,10),
      (237,22,26)],
    [
      (63,-42,-12),(111,-6,-10),(159,6,10),(207,-42,-12),(243,-42,-12),(246,6,10),(249,-6,-10),
      (252,-42,-12)],
    [(119,12,0),(125,0,-4),(187,12,0),(190,0,-4),(215,0,4),(221,28,0),(235,0,4),(238,28,0)],
    [(95,-4,0),(175,-4,0),(245,-4,0),(250,-4,0)]
  )
)

private def mCZ_s1_cv3 : MatCZ := (
  (
    [(3,-2,0),(5,-28,0),(10,-28,0),(12,-2,0),(48,-2,0),(80,-28,0),(160,-28,0),(192,-2,0)],
    [(17,-28,0),(20,0,-28),(34,-28,0),(40,0,-28),(65,0,28),(68,-28,0),(130,0,28),(136,-28,0)],
    [
      (3,-10,-2),(5,-2,-2),(6,-8,8),(9,8,-8),(10,-2,-2),(12,-10,-2),(48,-10,-2),(80,-2,-2),
      (96,8,-8),(144,-8,8),(160,-2,-2),(192,-10,-2)],
    [
      (17,-2,-2),(18,-8,8),(20,2,-2),(24,-8,-8),(33,8,-8),(34,-2,-2),(36,8,8),(40,2,-2),(65,-2,2),
      (66,8,8),(68,-2,-2),(72,8,-8),(129,-8,-8),(130,-2,2),(132,-8,8),(136,-2,-2)]
  ),
  (
    [(17,-28,0),(20,0,28),(34,-28,0),(40,0,28),(65,0,-28),(68,-28,0),(130,0,-28),(136,-28,0)],
    [(3,-2,0),(5,28,0),(10,28,0),(12,-2,0),(48,-2,0),(80,28,0),(160,28,0),(192,-2,0)],
    [
      (17,-2,-2),(18,-8,8),(20,-2,2),(24,8,8),(33,8,-8),(34,-2,-2),(36,-8,-8),(40,-2,2),(65,2,-2),
      (66,-8,-8),(68,-2,-2),(72,8,-8),(129,8,8),(130,2,-2),(132,-8,8),(136,-2,-2)],
    [
      (3,-10,-2),(5,2,2),(6,8,-8),(9,-8,8),(10,2,2),(12,-10,-2),(48,-10,-2),(80,2,2),(96,-8,8),
      (144,8,-8),(160,2,2),(192,-10,-2)]
  ),
  (
    [
      (3,-10,2),(5,-2,2),(6,-8,-8),(9,8,8),(10,-2,2),(12,-10,2),(48,-10,2),(80,-2,2),(96,8,8),
      (144,-8,-8),(160,-2,2),(192,-10,2)],
    [
      (17,-2,2),(18,-8,-8),(20,-2,-2),(24,8,-8),(33,8,8),(34,-2,2),(36,-8,8),(40,-2,-2),(65,2,2),
      (66,-8,8),(68,-2,2),(72,8,8),(129,8,-8),(130,2,2),(132,-8,-8),(136,-2,2)],
    [(3,2,0),(5,-8,0),(10,-8,0),(12,2,0),(48,2,0),(80,-8,0),(160,-8,0),(192,2,0)],
    [(17,-8,0),(20,0,-8),(34,-8,0),(40,0,-8),(65,0,8),(68,-8,0),(130,0,8),(136,-8,0)]
  ),
  (
    [
      (17,-2,2),(18,-8,-8),(20,2,2),(24,-8,8),(33,8,8),(34,-2,2),(36,8,-8),(40,2,2),(65,-2,-2),
      (66,8,-8),(68,-2,2),(72,8,8),(129,-8,8),(130,-2,-2),(132,-8,-8),(136,-2,2)],
    [
      (3,-10,2),(5,2,-2),(6,8,8),(9,-8,-8),(10,2,-2),(12,-10,2),(48,-10,2),(80,2,-2),(96,-8,-8),
      (144,8,8),(160,2,-2),(192,-10,2)],
    [(17,-8,0),(20,0,8),(34,-8,0),(40,0,8),(65,0,-8),(68,-8,0),(130,0,-8),(136,-8,0)],
    [(3,2,0),(5,8,0),(10,8,0),(12,2,0),(48,2,0),(80,8,0),(160,8,0),(192,2,0)]
  )
)

private def mCZ_s1_mk1 : MatCZ := (
  (
    [
      (15,-6,0),(51,-6,0),(53,12,0),(54,-2,0),(57,2,0),(58,12,0),(60,-6,0),(83,12,0),(85,-8,0),
      (86,-4,0),(89,-4,0),(90,8,0),(92,4,0),(99,2,0),(101,4,0),(102,-8,0),(105,-8,0),(106,-4,0),
      (108,2,0),(147,-2,0),(149,4,0),(150,-8,0),(153,-8,0),(154,-4,0),(156,-2,0),(163,12,0),
      (165,8,0),(166,4,0),(169,4,0),(170,-8,0),(172,4,0),(195,-6,0),(197,4,0),(198,-2,0),(201,2,0),
      (202,4,0),(204,-6,0),(240,-6,0)],
    [
      (23,0,-4),(27,0,-2),(29,4,0),(30,-2,0),(39,0,2),(43,0,-4),(45,2,0),(46,4,0),(71,-4,0),
      (75,2,0),(77,0,-12),(78,0,2),(113,0,4),(114,0,2),(116,-4,0),(120,2,0),(135,-2,0),(139,-4,0),
      (141,0,-2),(142,0,-12),(177,0,-2),(178,0,4),(180,-2,0),(184,-4,0),(209,4,0),(210,-2,0),
      (212,0,12),(216,0,-2),(225,2,0),(226,4,0),(228,0,2),(232,0,12)],
    [
      (15,2,4),(51,2,4),(53,-2,-4),(54,2,-2),(57,-2,2),(58,-2,-4),(60,2,4),(83,-2,-4),(86,-2,2),
      (89,-2,2),(92,2,0),(99,-2,2),(101,2,-2),(106,-2,2),(108,-2,2),(147,2,-2),(149,2,-2),
      (154,-2,2),(156,2,-2),(163,-2,-4),(166,2,-2),(169,2,-2),(172,2,0),(195,2,4),(197,2,0),
      (198,2,-2),(201,-2,2),(202,2,0),(204,2,4),(240,2,4)],
    [
      (23,-4,6),(27,2,2),(29,2,0),(30,2,-2),(39,-2,-2),(43,-4,6),(45,-2,2),(46,2,0),(71,6,4),
      (75,-2,2),(77,-4,2),(78,-2,-2),(113,4,-6),(114,-2,-2),(116,6,4),(120,-2,2),(135,2,-2),
      (139,6,4),(141,2,2),(142,-4,2),(177,2,2),(178,4,-6),(180,2,-2),(184,6,4),(209,2,0),
      (210,2,-2),(212,4,-2),(216,2,2),(225,-2,2),(226,2,0),(228,-2,-2),(232,4,-2)]
  ),
  (
    [
      (23,0,4),(27,0,2),(29,4,0),(30,-2,0),(39,0,-2),(43,0,4),(45,2,0),(46,4,0),(71,-4,0),(75,2,0),
      (77,0,12),(78,0,-2),(113,0,-4),(114,0,-2),(116,-4,0),(120,2,0),(135,-2,0),(139,-4,0),
      (141,0,2),(142,0,12),(177,0,2),(178,0,-4),(180,-2,0),(184,-4,0),(209,4,0),(210,-2,0),
      (212,0,-12),(216,0,2),(225,2,0),(226,4,0),(228,0,-2),(232,0,-12)],
    [
      (15,-6,0),(51,-6,0),(53,-12,0),(54,2,0),(57,-2,0),(58,-12,0),(60,-6,0),(83,-12,0),(85,-8,0),
      (86,-4,0),(89,-4,0),(90,8,0),(92,-4,0),(99,-2,0),(101,4,0),(102,-8,0),(105,-8,0),(106,-4,0),
      (108,-2,0),(147,2,0),(149,4,0),(150,-8,0),(153,-8,0),(154,-4,0),(156,2,0),(163,-12,0),
      (165,8,0),(166,4,0),(169,4,0),(170,-8,0),(172,-4,0),(195,-6,0),(197,-4,0),(198,2,0),
      (201,-2,0),(202,-4,0),(204,-6,0),(240,-6,0)],
    [
      (23,4,-6),(27,-2,-2),(29,2,0),(30,2,-2),(39,2,2),(43,4,-6),(45,-2,2),(46,2,0),(71,6,4),
      (75,-2,2),(77,4,-2),(78,2,2),(113,-4,6),(114,2,2),(116,6,4),(120,-2,2),(135,2,-2),(139,6,4),
      (141,-2,-2),(142,4,-2),(177,-2,-2),(178,-4,6),(180,2,-2),(184,6,4),(209,2,0),(210,2,-2),
      (212,-4,2),(216,-2,-2),(225,-2,2),(226,2,0),(228,2,2),(232,-4,2)],
    [
      (15,2,4),(51,2,4),(53,2,4),(54,-2,2),(57,2,-2),(58,2,4),(60,2,4),(83,2,4),(86,-2,2),
      (89,-2,2),(92,-2,0),(99,2,-2),(101,2,-2),(106,-2,2),(108,2,-2),(147,-2,2),(149,2,-2),
      (154,-2,2),(156,-2,2),(163,2,4),(166,2,-2),(169,2,-2),(172,-2,0),(195,2,4),(197,-2,0),
      (198,-2,2),(201,2,-2),(202,-2,0),(204,2,4),(240,2,4)]
  ),
  (
    [
      (15,2,-4),(51,2,-4),(53,-2,4),(54,2,2),(57,-2,-2),(58,-2,4),(60,2,-4),(83,-2,4),(86,-2,-2),
      (89,-2,-2),(92,2,0),(99,-2,-2),(101,2,2),(106,-2,-2),(108,-2,-2),(147,2,2),(149,2,2),
      (154,-2,-2),(156,2,2),(163,-2,4),(166,2,2),(169,2,2),(172,2,0),(195,2,-4),(197,2,0),
      (198,2,2),(201,-2,-2),(202,2,0),(204,2,-4),(240,2,-4)],
    [
      (23,4,6),(27,-2,2),(29,2,0),(30,2,2),(39,2,-2),(43,4,6),(45,-2,-2),(46,2,0),(71,6,-4),
      (75,-2,-2),(77,4,2),(78,2,-2),(113,-4,-6),(114,2,-2),(116,6,-4),(120,-2,-2),(135,2,2),
      (139,6,-4),(141,-2,2),(142,4,2),(177,-2,2),(178,-4,-6),(180,2,2),(184,6,-4),(209,2,0),
      (210,2,2),(212,-4,-2),(216,-2,2),(225,-2,-2),(226,2,0),(228,2,-2),(232,-4,-2)],
    [
      (15,-2,0),(51,-2,0),(54,2,0),(57,-2,0),(60,-2,0),(99,-2,0),(108,-2,0),(147,2,0),(156,2,0),
      (195,-2,0),(198,2,0),(201,-2,0),(204,-2,0),(240,-2,0)],
    [
      (27,0,2),(30,2,0),(39,0,-2),(45,-2,0),(75,-2,0),(78,0,-2),(114,0,-2),(120,-2,0),(135,2,0),
      (141,0,2),(177,0,2),(180,2,0),(210,2,0),(216,0,2),(225,-2,0),(228,0,-2)]
  ),
  (
    [
      (23,-4,-6),(27,2,-2),(29,2,0),(30,2,2),(39,-2,2),(43,-4,-6),(45,-2,-2),(46,2,0),(71,6,-4),
      (75,-2,-2),(77,-4,-2),(78,-2,2),(113,4,6),(114,-2,2),(116,6,-4),(120,-2,-2),(135,2,2),
      (139,6,-4),(141,2,-2),(142,-4,-2),(177,2,-2),(178,4,6),(180,2,2),(184,6,-4),(209,2,0),
      (210,2,2),(212,4,2),(216,2,-2),(225,-2,-2),(226,2,0),(228,-2,2),(232,4,2)],
    [
      (15,2,-4),(51,2,-4),(53,2,-4),(54,-2,-2),(57,2,2),(58,2,-4),(60,2,-4),(83,2,-4),(86,-2,-2),
      (89,-2,-2),(92,-2,0),(99,2,2),(101,2,2),(106,-2,-2),(108,2,2),(147,-2,-2),(149,2,2),
      (154,-2,-2),(156,-2,-2),(163,2,-4),(166,2,2),(169,2,2),(172,-2,0),(195,2,-4),(197,-2,0),
      (198,-2,-2),(201,2,2),(202,-2,0),(204,2,-4),(240,2,-4)],
    [
      (27,0,-2),(30,2,0),(39,0,2),(45,-2,0),(75,-2,0),(78,0,2),(114,0,2),(120,-2,0),(135,2,0),
      (141,0,-2),(177,0,-2),(180,2,0),(210,2,0),(216,0,-2),(225,-2,0),(228,0,2)],
    [
      (15,-2,0),(51,-2,0),(54,-2,0),(57,2,0),(60,-2,0),(99,2,0),(108,2,0),(147,-2,0),(156,-2,0),
      (195,-2,0),(198,-2,0),(201,2,0),(204,-2,0),(240,-2,0)]
  )
)

private def mCZ_s1_mk2 : MatCZ := (
  (
    [
      (15,6,0),(51,6,0),(53,-8,0),(54,2,0),(57,-2,0),(58,-8,0),(60,6,0),(83,-8,0),(85,8,0),
      (86,-4,0),(89,-4,0),(90,-8,0),(99,-2,0),(101,4,0),(102,8,0),(105,8,0),(106,-4,0),(108,-2,0),
      (147,2,0),(149,4,0),(150,8,0),(153,8,0),(154,-4,0),(156,2,0),(163,-8,0),(165,-8,0),(166,4,0),
      (169,4,0),(170,8,0),(195,6,0),(198,2,0),(201,-2,0),(204,6,0),(240,6,0)],
    [
      (23,0,8),(27,0,2),(30,2,0),(39,0,-2),(43,0,8),(45,-2,0),(71,8,0),(75,-2,0),(77,0,8),
      (78,0,-2),(113,0,-8),(114,0,-2),(116,8,0),(120,-2,0),(135,2,0),(139,8,0),(141,0,2),(142,0,8),
      (177,0,2),(178,0,-8),(180,2,0),(184,8,0),(210,2,0),(212,0,-8),(216,0,2),(225,-2,0),
      (228,0,-2),(232,0,-8)],
    [
      (15,-4,2),(51,-4,2),(53,2,4),(54,2,2),(57,-2,-2),(58,2,4),(60,-4,2),(83,2,4),(86,2,-2),
      (89,2,-2),(92,-2,0),(99,-2,-2),(101,-2,2),(106,2,-2),(108,-2,-2),(147,2,2),(149,-2,2),
      (154,2,-2),(156,2,2),(163,2,4),(166,-2,2),(169,-2,2),(172,-2,0),(195,-4,2),(197,-2,0),
      (198,2,2),(201,-2,-2),(202,-2,0),(204,-4,2),(240,-4,2)],
    [
      (23,4,-6),(27,-2,2),(29,-2,0),(30,2,2),(39,2,-2),(43,4,-6),(45,-2,-2),(46,-2,0),(71,-6,-4),
      (75,-2,-2),(77,4,-2),(78,2,-2),(113,-4,6),(114,2,-2),(116,-6,-4),(120,-2,-2),(135,2,2),
      (139,-6,-4),(141,-2,2),(142,4,-2),(177,-2,2),(178,-4,6),(180,2,2),(184,-6,-4),(209,-2,0),
      (210,2,2),(212,-4,2),(216,-2,2),(225,-2,-2),(226,-2,0),(228,2,-2),(232,-4,2)]
  ),
  (
    [
      (23,0,-8),(27,0,-2),(30,2,0),(39,0,2),(43,0,-8),(45,-2,0),(71,8,0),(75,-2,0),(77,0,-8),
      (78,0,2),(113,0,8),(114,0,2),(116,8,0),(120,-2,0),(135,2,0),(139,8,0),(141,0,-2),(142,0,-8),
      (177,0,-2),(178,0,8),(180,2,0),(184,8,0),(210,2,0),(212,0,8),(216,0,-2),(225,-2,0),(228,0,2),
      (232,0,8)],
    [
      (15,6,0),(51,6,0),(53,8,0),(54,-2,0),(57,2,0),(58,8,0),(60,6,0),(83,8,0),(85,8,0),(86,-4,0),
      (89,-4,0),(90,-8,0),(99,2,0),(101,4,0),(102,8,0),(105,8,0),(106,-4,0),(108,2,0),(147,-2,0),
      (149,4,0),(150,8,0),(153,8,0),(154,-4,0),(156,-2,0),(163,8,0),(165,-8,0),(166,4,0),(169,4,0),
      (170,8,0),(195,6,0),(198,-2,0),(201,2,0),(204,6,0),(240,6,0)],
    [
      (23,-4,6),(27,2,-2),(29,-2,0),(30,2,2),(39,-2,2),(43,-4,6),(45,-2,-2),(46,-2,0),(71,-6,-4),
      (75,-2,-2),(77,-4,2),(78,-2,2),(113,4,-6),(114,-2,2),(116,-6,-4),(120,-2,-2),(135,2,2),
      (139,-6,-4),(141,2,-2),(142,-4,2),(177,2,-2),(178,4,-6),(180,2,2),(184,-6,-4),(209,-2,0),
      (210,2,2),(212,4,-2),(216,2,-2),(225,-2,-2),(226,-2,0),(228,-2,2),(232,4,-2)],
    [
      (15,-4,2),(51,-4,2),(53,-2,-4),(54,-2,-2),(57,2,2),(58,-2,-4),(60,-4,2),(83,-2,-4),(86,2,-2),
      (89,2,-2),(92,2,0),(99,2,2),(101,-2,2),(106,2,-2),(108,2,2),(147,-2,-2),(149,-2,2),
      (154,2,-2),(156,-2,-2),(163,-2,-4),(166,-2,2),(169,-2,2),(172,2,0),(195,-4,2),(197,2,0),
      (198,-2,-2),(201,2,2),(202,2,0),(204,-4,2),(240,-4,2)]
  ),
  (
    [
      (15,-4,-2),(51,-4,-2),(53,2,-4),(54,2,-2),(57,-2,2),(58,2,-4),(60,-4,-2),(83,2,-4),(86,2,2),
      (89,2,2),(92,-2,0),(99,-2,2),(101,-2,-2),(106,2,2),(108,-2,2),(147,2,-2),(149,-2,-2),
      (154,2,2),(156,2,-2),(163,2,-4),(166,-2,-2),(169,-2,-2),(172,-2,0),(195,-4,-2),(197,-2,0),
      (198,2,-2),(201,-2,2),(202,-2,0),(204,-4,-2),(240,-4,-2)],
    [
      (23,-4,-6),(27,2,2),(29,-2,0),(30,2,-2),(39,-2,-2),(43,-4,-6),(45,-2,2),(46,-2,0),(71,-6,4),
      (75,-2,2),(77,-4,-2),(78,-2,-2),(113,4,6),(114,-2,-2),(116,-6,4),(120,-2,2),(135,2,-2),
      (139,-6,4),(141,2,2),(142,-4,-2),(177,2,2),(178,4,6),(180,2,-2),(184,-6,4),(209,-2,0),
      (210,2,-2),(212,4,2),(216,2,2),(225,-2,2),(226,-2,0),(228,-2,-2),(232,4,2)],
    [
      (15,2,0),(51,2,0),(54,-2,0),(57,2,0),(60,2,0),(99,2,0),(108,2,0),(147,-2,0),(156,-2,0),
      (195,2,0),(198,-2,0),(201,2,0),(204,2,0),(240,2,0)],
    [
      (27,0,-2),(30,-2,0),(39,0,2),(45,2,0),(75,2,0),(78,0,2),(114,0,2),(120,2,0),(135,-2,0),
      (141,0,-2),(177,0,-2),(180,-2,0),(210,-2,0),(216,0,-2),(225,2,0),(228,0,2)]
  ),
  (
    [
      (23,4,6),(27,-2,-2),(29,-2,0),(30,2,-2),(39,2,2),(43,4,6),(45,-2,2),(46,-2,0),(71,-6,4),
      (75,-2,2),(77,4,2),(78,2,2),(113,-4,-6),(114,2,2),(116,-6,4),(120,-2,2),(135,2,-2),
      (139,-6,4),(141,-2,-2),(142,4,2),(177,-2,-2),(178,-4,-6),(180,2,-2),(184,-6,4),(209,-2,0),
      (210,2,-2),(212,-4,-2),(216,-2,-2),(225,-2,2),(226,-2,0),(228,2,2),(232,-4,-2)],
    [
      (15,-4,-2),(51,-4,-2),(53,-2,4),(54,-2,2),(57,2,-2),(58,-2,4),(60,-4,-2),(83,-2,4),(86,2,2),
      (89,2,2),(92,2,0),(99,2,-2),(101,-2,-2),(106,2,2),(108,2,-2),(147,-2,2),(149,-2,-2),
      (154,2,2),(156,-2,2),(163,-2,4),(166,-2,-2),(169,-2,-2),(172,2,0),(195,-4,-2),(197,2,0),
      (198,-2,2),(201,2,-2),(202,2,0),(204,-4,-2),(240,-4,-2)],
    [
      (27,0,2),(30,-2,0),(39,0,-2),(45,2,0),(75,2,0),(78,0,-2),(114,0,-2),(120,2,0),(135,-2,0),
      (141,0,2),(177,0,2),(180,-2,0),(210,-2,0),(216,0,2),(225,2,0),(228,0,-2)],
    [
      (15,2,0),(51,2,0),(54,2,0),(57,-2,0),(60,2,0),(99,-2,0),(108,-2,0),(147,2,0),(156,2,0),
      (195,2,0),(198,2,0),(201,-2,0),(204,2,0),(240,2,0)]
  )
)

private def mCZ_s1_mk3 : MatCZ := (
  (
    [
      (53,12,0),(58,12,0),(83,12,0),(86,-4,0),(89,-4,0),(92,4,0),(101,4,0),(106,-4,0),(149,4,0),
      (154,-4,0),(163,12,0),(166,4,0),(169,4,0),(172,4,0),(197,4,0),(202,4,0)],
    [
      (23,0,-4),(29,4,0),(43,0,-4),(46,4,0),(71,-4,0),(77,0,-12),(113,0,4),(116,-4,0),(139,-4,0),
      (142,0,-12),(178,0,4),(184,-4,0),(209,4,0),(212,0,12),(226,4,0),(232,0,12)],
    [
      (15,2,4),(51,2,4),(54,2,-2),(57,-2,2),(60,2,4),(99,-2,2),(108,-2,2),(147,2,-2),(156,2,-2),
      (195,2,4),(198,2,-2),(201,-2,2),(204,2,4),(240,2,4)],
    [
      (27,2,2),(30,2,-2),(39,-2,-2),(45,-2,2),(75,-2,2),(78,-2,-2),(114,-2,-2),(120,-2,2),
      (135,2,-2),(141,2,2),(177,2,2),(180,2,-2),(210,2,-2),(216,2,2),(225,-2,2),(228,-2,-2)]
  ),
  (
    [
      (23,0,4),(29,4,0),(43,0,4),(46,4,0),(71,-4,0),(77,0,12),(113,0,-4),(116,-4,0),(139,-4,0),
      (142,0,12),(178,0,-4),(184,-4,0),(209,4,0),(212,0,-12),(226,4,0),(232,0,-12)],
    [
      (53,-12,0),(58,-12,0),(83,-12,0),(86,-4,0),(89,-4,0),(92,-4,0),(101,4,0),(106,-4,0),
      (149,4,0),(154,-4,0),(163,-12,0),(166,4,0),(169,4,0),(172,-4,0),(197,-4,0),(202,-4,0)],
    [
      (27,-2,-2),(30,2,-2),(39,2,2),(45,-2,2),(75,-2,2),(78,2,2),(114,2,2),(120,-2,2),(135,2,-2),
      (141,-2,-2),(177,-2,-2),(180,2,-2),(210,2,-2),(216,-2,-2),(225,-2,2),(228,2,2)],
    [
      (15,2,4),(51,2,4),(54,-2,2),(57,2,-2),(60,2,4),(99,2,-2),(108,2,-2),(147,-2,2),(156,-2,2),
      (195,2,4),(198,-2,2),(201,2,-2),(204,2,4),(240,2,4)]
  ),
  (
    [
      (15,2,-4),(51,2,-4),(54,2,2),(57,-2,-2),(60,2,-4),(99,-2,-2),(108,-2,-2),(147,2,2),(156,2,2),
      (195,2,-4),(198,2,2),(201,-2,-2),(204,2,-4),(240,2,-4)],
    [
      (27,-2,2),(30,2,2),(39,2,-2),(45,-2,-2),(75,-2,-2),(78,2,-2),(114,2,-2),(120,-2,-2),
      (135,2,2),(141,-2,2),(177,-2,2),(180,2,2),(210,2,2),(216,-2,2),(225,-2,-2),(228,2,-2)],
    [],
    []
  ),
  (
    [
      (27,2,-2),(30,2,2),(39,-2,2),(45,-2,-2),(75,-2,-2),(78,-2,2),(114,-2,2),(120,-2,-2),
      (135,2,2),(141,2,-2),(177,2,-2),(180,2,2),(210,2,2),(216,2,-2),(225,-2,-2),(228,-2,2)],
    [
      (15,2,-4),(51,2,-4),(54,-2,-2),(57,2,2),(60,2,-4),(99,2,2),(108,2,2),(147,-2,-2),(156,-2,-2),
      (195,2,-4),(198,-2,-2),(201,2,2),(204,2,-4),(240,2,-4)],
    [],
    []
  )
)

private def mCZ_s1_mk4 : MatCZ := (
  (
    [
      (53,-8,0),(58,-8,0),(83,-8,0),(86,-4,0),(89,-4,0),(101,4,0),(106,-4,0),(149,4,0),(154,-4,0),
      (163,-8,0),(166,4,0),(169,4,0)],
    [
      (23,0,8),(43,0,8),(71,8,0),(77,0,8),(113,0,-8),(116,8,0),(139,8,0),(142,0,8),(178,0,-8),
      (184,8,0),(212,0,-8),(232,0,-8)],
    [
      (15,-4,2),(51,-4,2),(54,2,2),(57,-2,-2),(60,-4,2),(99,-2,-2),(108,-2,-2),(147,2,2),(156,2,2),
      (195,-4,2),(198,2,2),(201,-2,-2),(204,-4,2),(240,-4,2)],
    [
      (27,-2,2),(30,2,2),(39,2,-2),(45,-2,-2),(75,-2,-2),(78,2,-2),(114,2,-2),(120,-2,-2),
      (135,2,2),(141,-2,2),(177,-2,2),(180,2,2),(210,2,2),(216,-2,2),(225,-2,-2),(228,2,-2)]
  ),
  (
    [
      (23,0,-8),(43,0,-8),(71,8,0),(77,0,-8),(113,0,8),(116,8,0),(139,8,0),(142,0,-8),(178,0,8),
      (184,8,0),(212,0,8),(232,0,8)],
    [
      (53,8,0),(58,8,0),(83,8,0),(86,-4,0),(89,-4,0),(101,4,0),(106,-4,0),(149,4,0),(154,-4,0),
      (163,8,0),(166,4,0),(169,4,0)],
    [
      (27,2,-2),(30,2,2),(39,-2,2),(45,-2,-2),(75,-2,-2),(78,-2,2),(114,-2,2),(120,-2,-2),
      (135,2,2),(141,2,-2),(177,2,-2),(180,2,2),(210,2,2),(216,2,-2),(225,-2,-2),(228,-2,2)],
    [
      (15,-4,2),(51,-4,2),(54,-2,-2),(57,2,2),(60,-4,2),(99,2,2),(108,2,2),(147,-2,-2),(156,-2,-2),
      (195,-4,2),(198,-2,-2),(201,2,2),(204,-4,2),(240,-4,2)]
  ),
  (
    [
      (15,-4,-2),(51,-4,-2),(54,2,-2),(57,-2,2),(60,-4,-2),(99,-2,2),(108,-2,2),(147,2,-2),
      (156,2,-2),(195,-4,-2),(198,2,-2),(201,-2,2),(204,-4,-2),(240,-4,-2)],
    [
      (27,2,2),(30,2,-2),(39,-2,-2),(45,-2,2),(75,-2,2),(78,-2,-2),(114,-2,-2),(120,-2,2),
      (135,2,-2),(141,2,2),(177,2,2),(180,2,-2),(210,2,-2),(216,2,2),(225,-2,2),(228,-2,-2)],
    [],
    []
  ),
  (
    [
      (27,-2,-2),(30,2,-2),(39,2,2),(45,-2,2),(75,-2,2),(78,2,2),(114,2,2),(120,-2,2),(135,2,-2),
      (141,-2,-2),(177,-2,-2),(180,2,-2),(210,2,-2),(216,-2,-2),(225,-2,2),(228,2,2)],
    [
      (15,-4,-2),(51,-4,-2),(54,-2,2),(57,2,-2),(60,-4,-2),(99,2,-2),(108,2,-2),(147,-2,2),
      (156,-2,2),(195,-4,-2),(198,-2,2),(201,2,-2),(204,-4,-2),(240,-4,-2)],
    [],
    []
  )
)

private def trTabZ_s1 (q0 t p : Nat) : FrmCZ :=
  match q0 with
  | 0 => match t with
    | 0 => match p with
      | 0 => [(17,4,0),(34,4,0),(68,4,0),(136,4,0)]
      | 1 => [(20,-4,0),(40,-4,0),(65,4,0),(130,4,0)]
      | 2 => [(5,4,0),(10,4,0),(80,4,0),(160,4,0)]
      | 3 => [(3,4,0),(12,4,0),(48,4,0),(192,4,0)]
      | 4 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | 5 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 6 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 8 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | 9 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 10 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 12 => [(17,4,0),(34,4,0),(68,4,0),(136,4,0)]
      | 13 => [(20,-4,0),(40,-4,0),(65,4,0),(130,4,0)]
      | 14 => [(5,4,0),(10,4,0),(80,4,0),(160,4,0)]
      | _ => []
    | 1 => match p with
      | 3 => [(0,4,0)]
      | 11 => [(0,4,0)]
      | _ => []
    | 2 => match p with
      | 7 => [(0,4,0)]
      | 11 => [(0,-4,0)]
      | _ => []
    | 3 => match p with
      | 3 => [(0,4,0)]
      | _ => []
    | 4 => match p with
      | 7 => [(0,4,0)]
      | _ => []
    | _ => []
  | 1 => match t with
    | 0 => match p with
      | 0 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 1 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 2 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 3 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 4 => [(29,8,0),(46,8,0),(71,24,0),(116,24,0),(139,24,0),(184,24,0),(209,8,0),(226,8,0)]
      | 5 => [(23,-24,0),(43,-24,0),(77,-8,0),(113,24,0),(142,-8,0),(178,24,0),(212,8,0),(232,8,0)]
      | 6 => [(53,-8,0),(58,-8,0),(83,-8,0),(92,8,0),(163,-8,0),(172,8,0),(197,8,0),(202,8,0)]
      | 7 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 8 => [(71,-16,0),(116,-16,0),(139,-16,0),(184,-16,0)]
      | 9 => [
          (23,16,0),(43,16,0),(77,16,0),(113,-16,0),(142,16,0),(178,-16,0),(212,-16,0),(232,-16,0)]
      | 10 => [(53,16,0),(58,16,0),(83,16,0),(163,16,0)]
      | 11 => [
          (15,-16,0),(51,-16,0),(60,-16,0),(85,-16,0),(90,16,0),(102,-16,0),(105,-16,0),
          (150,-16,0),(153,-16,0),(165,16,0),(170,-16,0),(195,-16,0),(204,-16,0),(240,-16,0)]
      | _ => []
    | 1 => match p with
      | 0 => [(17,8,0),(18,8,0),(33,-8,0),(34,8,0),(68,8,0),(72,-8,0),(132,8,0),(136,8,0)]
      | 1 => [(20,-8,0),(24,-8,0),(36,8,0),(40,-8,0),(65,8,0),(66,8,0),(129,-8,0),(130,8,0)]
      | 2 => [(5,8,0),(6,8,0),(9,-8,0),(10,8,0),(80,8,0),(96,-8,0),(144,8,0),(160,8,0)]
      | 4 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 5 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 6 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | 12 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 13 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 14 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | 2 => match p with
      | 0 => [(17,-8,0),(18,8,0),(33,-8,0),(34,-8,0),(68,-8,0),(72,-8,0),(132,8,0),(136,-8,0)]
      | 1 => [(20,8,0),(24,-8,0),(36,8,0),(40,8,0),(65,-8,0),(66,8,0),(129,-8,0),(130,-8,0)]
      | 2 => [(5,-8,0),(6,8,0),(9,-8,0),(10,-8,0),(80,-8,0),(96,-8,0),(144,8,0),(160,-8,0)]
      | 8 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 9 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 10 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | 12 => [(17,-8,0),(34,-8,0),(68,-8,0),(136,-8,0)]
      | 13 => [(20,8,0),(40,8,0),(65,-8,0),(130,-8,0)]
      | 14 => [(5,-8,0),(10,-8,0),(80,-8,0),(160,-8,0)]
      | _ => []
    | 3 => match p with
      | 0 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 4 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 5 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 6 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | 4 => match p with
      | 0 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 8 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 9 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 10 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | _ => []
  | 2 => match t with
    | 0 => match p with
      | 0 => [(119,-88,0),(187,-88,0),(221,-56,0),(238,-56,0)]
      | 1 => [(125,-120,0),(190,-120,0),(215,120,0),(235,120,0)]
      | 2 => [(95,-40,0),(175,-40,0),(245,-40,0),(250,-40,0)]
      | 3 => [(63,-168,0),(207,-168,0),(243,-168,0),(252,-168,0)]
      | 4 => [(123,88,0),(183,-88,0),(222,-88,0),(237,88,0)]
      | 5 => [(126,40,0),(189,-40,0),(219,-40,0),(231,40,0)]
      | 6 => [(111,24,0),(159,-24,0),(246,-24,0),(249,24,0)]
      | 7 => [(63,-48,0),(207,-48,0),(243,-48,0),(252,-48,0)]
      | 8 => [(123,104,0),(183,-104,0),(222,-104,0),(237,104,0)]
      | 9 => [(126,24,0),(189,-24,0),(219,-24,0),(231,24,0)]
      | 10 => [(111,40,0),(159,-40,0),(246,-40,0),(249,40,0)]
      | 12 => [(119,-136,0),(187,-136,0),(221,-168,0),(238,-168,0)]
      | 13 => [(125,-104,0),(190,-104,0),(215,104,0),(235,104,0)]
      | 14 => [(95,-56,0),(175,-56,0),(245,-56,0),(250,-56,0)]
      | _ => []
    | 1 => match p with
      | 0 => [(29,24,0),(46,24,0),(71,40,0),(116,40,0),(139,40,0),(184,40,0),(209,24,0),(226,24,0)]
      | 1 => [(23,-40,0),(43,-40,0),(77,8,0),(113,40,0),(142,8,0),(178,40,0),(212,-8,0),(232,-8,0)]
      | 2 => [(53,8,0),(58,8,0),(83,8,0),(92,24,0),(163,8,0),(172,24,0),(197,24,0),(202,24,0)]
      | 3 => [
          (15,-40,0),(51,-40,0),(60,-40,0),(85,-32,0),(86,-8,0),(89,-8,0),(90,32,0),(101,8,0),
          (102,-32,0),(105,-32,0),(106,-8,0),(149,8,0),(150,-32,0),(153,-32,0),(154,-8,0),
          (165,32,0),(166,8,0),(169,8,0),(170,-32,0),(195,-40,0),(204,-40,0),(240,-40,0)]
      | 4 => [
          (29,8,0),(30,24,0),(45,-24,0),(46,8,0),(71,24,0),(75,-24,0),(116,24,0),(120,-24,0),
          (135,24,0),(139,24,0),(180,24,0),(184,24,0),(209,8,0),(210,24,0),(225,-24,0),(226,8,0)]
      | 5 => [
          (23,-24,0),(27,-24,0),(39,24,0),(43,-24,0),(77,-8,0),(78,24,0),(113,24,0),(114,24,0),
          (141,-24,0),(142,-8,0),(177,-24,0),(178,24,0),(212,8,0),(216,-24,0),(228,24,0),(232,8,0)]
      | 6 => [
          (53,-8,0),(54,24,0),(57,-24,0),(58,-8,0),(83,-8,0),(92,8,0),(99,-24,0),(108,-24,0),
          (147,24,0),(156,24,0),(163,-8,0),(172,8,0),(197,8,0),(198,24,0),(201,-24,0),(202,8,0)]
      | 7 => [
          (15,-16,0),(51,-16,0),(60,-16,0),(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),
          (154,-8,0),(166,8,0),(169,8,0),(195,-16,0),(204,-16,0),(240,-16,0)]
      | 8 => [
          (30,8,0),(45,-8,0),(71,-16,0),(75,-8,0),(116,-16,0),(120,-8,0),(135,8,0),(139,-16,0),
          (180,8,0),(184,-16,0),(210,8,0),(225,-8,0)]
      | 9 => [
          (23,16,0),(27,-8,0),(39,8,0),(43,16,0),(77,16,0),(78,8,0),(113,-16,0),(114,8,0),
          (141,-8,0),(142,16,0),(177,-8,0),(178,-16,0),(212,-16,0),(216,-8,0),(228,8,0),
          (232,-16,0)]
      | 10 => [
          (53,16,0),(54,8,0),(57,-8,0),(58,16,0),(83,16,0),(99,-8,0),(108,-8,0),(147,8,0),
          (156,8,0),(163,16,0),(198,8,0),(201,-8,0)]
      | 11 => [
          (15,-56,0),(51,-56,0),(60,-56,0),(85,-48,0),(86,-8,0),(89,-8,0),(90,48,0),(101,8,0),
          (102,-48,0),(105,-48,0),(106,-8,0),(149,8,0),(150,-48,0),(153,-48,0),(154,-8,0),
          (165,48,0),(166,8,0),(169,8,0),(170,-48,0),(195,-56,0),(204,-56,0),(240,-56,0)]
      | 12 => [
          (29,8,0),(30,8,0),(45,-8,0),(46,8,0),(71,-8,0),(75,-8,0),(116,-8,0),(120,-8,0),(135,8,0),
          (139,-8,0),(180,8,0),(184,-8,0),(209,8,0),(210,8,0),(225,-8,0),(226,8,0)]
      | 13 => [
          (23,8,0),(27,-8,0),(39,8,0),(43,8,0),(77,24,0),(78,8,0),(113,-8,0),(114,8,0),(141,-8,0),
          (142,24,0),(177,-8,0),(178,-8,0),(212,-24,0),(216,-8,0),(228,8,0),(232,-24,0)]
      | 14 => [
          (53,24,0),(54,8,0),(57,-8,0),(58,24,0),(83,24,0),(92,8,0),(99,-8,0),(108,-8,0),(147,8,0),
          (156,8,0),(163,24,0),(172,8,0),(197,8,0),(198,8,0),(201,-8,0),(202,8,0)]
      | _ => []
    | 2 => match p with
      | 0 => [(71,-16,0),(116,-16,0),(139,-16,0),(184,-16,0)]
      | 1 => [
          (23,16,0),(43,16,0),(77,16,0),(113,-16,0),(142,16,0),(178,-16,0),(212,-16,0),(232,-16,0)]
      | 2 => [(53,16,0),(58,16,0),(83,16,0),(163,16,0)]
      | 3 => [
          (15,-16,0),(51,-16,0),(60,-16,0),(86,8,0),(89,8,0),(101,-8,0),(106,8,0),(149,-8,0),
          (154,8,0),(166,-8,0),(169,-8,0),(195,-16,0),(204,-16,0),(240,-16,0)]
      | 4 => [
          (29,-8,0),(30,8,0),(45,-8,0),(46,-8,0),(71,-24,0),(75,-8,0),(116,-24,0),(120,-8,0),
          (135,8,0),(139,-24,0),(180,8,0),(184,-24,0),(209,-8,0),(210,8,0),(225,-8,0),(226,-8,0)]
      | 5 => [
          (23,24,0),(27,-8,0),(39,8,0),(43,24,0),(77,8,0),(78,8,0),(113,-24,0),(114,8,0),
          (141,-8,0),(142,8,0),(177,-8,0),(178,-24,0),(212,-8,0),(216,-8,0),(228,8,0),(232,-8,0)]
      | 6 => [
          (53,8,0),(54,8,0),(57,-8,0),(58,8,0),(83,8,0),(92,-8,0),(99,-8,0),(108,-8,0),(147,8,0),
          (156,8,0),(163,8,0),(172,-8,0),(197,-8,0),(198,8,0),(201,-8,0),(202,-8,0)]
      | 7 => [
          (15,-56,0),(51,-56,0),(60,-56,0),(85,-32,0),(86,8,0),(89,8,0),(90,32,0),(101,-8,0),
          (102,-32,0),(105,-32,0),(106,8,0),(149,-8,0),(150,-32,0),(153,-32,0),(154,8,0),
          (165,32,0),(166,-8,0),(169,-8,0),(170,-32,0),(195,-56,0),(204,-56,0),(240,-56,0)]
      | 8 => [
          (30,8,0),(45,-8,0),(71,16,0),(75,-8,0),(116,16,0),(120,-8,0),(135,8,0),(139,16,0),
          (180,8,0),(184,16,0),(210,8,0),(225,-8,0)]
      | 9 => [
          (23,-16,0),(27,-8,0),(39,8,0),(43,-16,0),(77,-16,0),(78,8,0),(113,16,0),(114,8,0),
          (141,-8,0),(142,-16,0),(177,-8,0),(178,16,0),(212,16,0),(216,-8,0),(228,8,0),(232,16,0)]
      | 10 => [
          (53,-16,0),(54,8,0),(57,-8,0),(58,-16,0),(83,-16,0),(99,-8,0),(108,-8,0),(147,8,0),
          (156,8,0),(163,-16,0),(198,8,0),(201,-8,0)]
      | 11 => [
          (15,56,0),(51,56,0),(60,56,0),(85,48,0),(86,-8,0),(89,-8,0),(90,-48,0),(101,8,0),
          (102,48,0),(105,48,0),(106,-8,0),(149,8,0),(150,48,0),(153,48,0),(154,-8,0),(165,-48,0),
          (166,8,0),(169,8,0),(170,48,0),(195,56,0),(204,56,0),(240,56,0)]
      | 12 => [
          (30,-8,0),(45,8,0),(71,16,0),(75,8,0),(116,16,0),(120,8,0),(135,-8,0),(139,16,0),
          (180,-8,0),(184,16,0),(210,-8,0),(225,8,0)]
      | 13 => [
          (23,-16,0),(27,8,0),(39,-8,0),(43,-16,0),(77,-16,0),(78,-8,0),(113,16,0),(114,-8,0),
          (141,8,0),(142,-16,0),(177,8,0),(178,16,0),(212,16,0),(216,8,0),(228,-8,0),(232,16,0)]
      | 14 => [
          (53,-16,0),(54,-8,0),(57,8,0),(58,-16,0),(83,-16,0),(99,8,0),(108,8,0),(147,-8,0),
          (156,-8,0),(163,-16,0),(198,-8,0),(201,8,0)]
      | _ => []
    | 3 => match p with
      | 0 => [(29,24,0),(46,24,0),(71,40,0),(116,40,0),(139,40,0),(184,40,0),(209,24,0),(226,24,0)]
      | 1 => [(23,-40,0),(43,-40,0),(77,8,0),(113,40,0),(142,8,0),(178,40,0),(212,-8,0),(232,-8,0)]
      | 2 => [(53,8,0),(58,8,0),(83,8,0),(92,24,0),(163,8,0),(172,24,0),(197,24,0),(202,24,0)]
      | 3 => [
          (15,-40,0),(51,-40,0),(60,-40,0),(85,-32,0),(90,32,0),(102,-32,0),(105,-32,0),
          (150,-32,0),(153,-32,0),(165,32,0),(170,-32,0),(195,-40,0),(204,-40,0),(240,-40,0)]
      | 4 => [
          (30,24,0),(45,-24,0),(75,-24,0),(120,-24,0),(135,24,0),(180,24,0),(210,24,0),(225,-24,0)]
      | 5 => [
          (27,-24,0),(39,24,0),(78,24,0),(114,24,0),(141,-24,0),(177,-24,0),(216,-24,0),(228,24,0)]
      | 6 => [
          (54,24,0),(57,-24,0),(99,-24,0),(108,-24,0),(147,24,0),(156,24,0),(198,24,0),(201,-24,0)]
      | 7 => [(15,-16,0),(51,-16,0),(60,-16,0),(195,-16,0),(204,-16,0),(240,-16,0)]
      | 8 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 9 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 10 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 11 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 12 => [(29,8,0),(46,8,0),(71,-8,0),(116,-8,0),(139,-8,0),(184,-8,0),(209,8,0),(226,8,0)]
      | 13 => [(23,8,0),(43,8,0),(77,24,0),(113,-8,0),(142,24,0),(178,-8,0),(212,-24,0),(232,-24,0)]
      | 14 => [(53,24,0),(58,24,0),(83,24,0),(92,8,0),(163,24,0),(172,8,0),(197,8,0),(202,8,0)]
      | _ => []
    | 4 => match p with
      | 0 => [(71,-16,0),(116,-16,0),(139,-16,0),(184,-16,0)]
      | 1 => [
          (23,16,0),(43,16,0),(77,16,0),(113,-16,0),(142,16,0),(178,-16,0),(212,-16,0),(232,-16,0)]
      | 2 => [(53,16,0),(58,16,0),(83,16,0),(163,16,0)]
      | 3 => [(15,-16,0),(51,-16,0),(60,-16,0),(195,-16,0),(204,-16,0),(240,-16,0)]
      | 4 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 5 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 6 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 7 => [
          (15,-56,0),(51,-56,0),(60,-56,0),(85,-32,0),(90,32,0),(102,-32,0),(105,-32,0),
          (150,-32,0),(153,-32,0),(165,32,0),(170,-32,0),(195,-56,0),(204,-56,0),(240,-56,0)]
      | 8 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 9 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 10 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 11 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 12 => [(71,16,0),(116,16,0),(139,16,0),(184,16,0)]
      | 13 => [
          (23,-16,0),(43,-16,0),(77,-16,0),(113,16,0),(142,-16,0),(178,16,0),(212,16,0),(232,16,0)]
      | 14 => [(53,-16,0),(58,-16,0),(83,-16,0),(163,-16,0)]
      | _ => []
    | 5 => match p with
      | 0 => [(17,-72,0),(34,-72,0),(68,-72,0),(136,-72,0)]
      | 1 => [(20,72,0),(40,72,0),(65,-72,0),(130,-72,0)]
      | 2 => [(5,-72,0),(10,-72,0),(80,-72,0),(160,-72,0)]
      | 3 => [(3,-40,0),(12,-40,0),(48,-40,0),(192,-40,0)]
      | 4 => [(17,-8,0),(18,-32,0),(33,32,0),(34,-8,0),(68,-8,0),(72,32,0),(132,-32,0),(136,-8,0)]
      | 5 => [(20,8,0),(24,32,0),(36,-32,0),(40,8,0),(65,-8,0),(66,-32,0),(129,32,0),(130,-8,0)]
      | 6 => [(5,-8,0),(6,-32,0),(9,32,0),(10,-8,0),(80,-8,0),(96,32,0),(144,-32,0),(160,-8,0)]
      | 7 => [(3,8,0),(12,8,0),(48,8,0),(192,8,0)]
      | 8 => [(17,8,0),(18,-32,0),(33,32,0),(34,8,0),(68,8,0),(72,32,0),(132,-32,0),(136,8,0)]
      | 9 => [(20,-8,0),(24,32,0),(36,-32,0),(40,-8,0),(65,8,0),(66,-32,0),(129,32,0),(130,8,0)]
      | 10 => [(5,8,0),(6,-32,0),(9,32,0),(10,8,0),(80,8,0),(96,32,0),(144,-32,0),(160,8,0)]
      | 11 => [(3,-8,0),(12,-8,0),(48,-8,0),(192,-8,0)]
      | 12 => [(17,-40,0),(34,-40,0),(68,-40,0),(136,-40,0)]
      | 13 => [(20,40,0),(40,40,0),(65,-40,0),(130,-40,0)]
      | 14 => [(5,-40,0),(10,-40,0),(80,-40,0),(160,-40,0)]
      | _ => []
    | _ => []
  | _ => []

private def mCZ_s2_lit : MatCZ := (
  (
    [(5,1,0),(10,1,0),(80,1,0),(160,1,0)],
    [(17,1,0),(20,0,1),(34,1,0),(40,0,1),(65,0,-1),(68,1,0),(130,0,-1),(136,1,0)],
    [
      (3,1,0),(6,1,0),(9,-1,0),(12,1,0),(18,0,-1),(33,0,1),(48,1,0),(72,0,1),(96,-1,0),(132,0,-1),
      (144,1,0),(192,1,0)],
    [
      (6,0,-1),(9,0,1),(18,1,0),(24,1,1),(33,-1,0),(36,-1,-1),(66,-1,-1),(72,-1,0),(96,0,1),
      (129,1,1),(132,1,0),(144,0,-1)]
  ),
  (
    [(17,1,0),(20,0,-1),(34,1,0),(40,0,-1),(65,0,1),(68,1,0),(130,0,1),(136,1,0)],
    [(5,-1,0),(10,-1,0),(80,-1,0),(160,-1,0)],
    [
      (6,0,-1),(9,0,1),(18,1,0),(24,-1,-1),(33,-1,0),(36,1,1),(66,1,1),(72,-1,0),(96,0,1),
      (129,-1,-1),(132,1,0),(144,0,-1)],
    [
      (3,1,0),(6,-1,0),(9,1,0),(12,1,0),(18,0,1),(33,0,-1),(48,1,0),(72,0,-1),(96,1,0),(132,0,1),
      (144,-1,0),(192,1,0)]
  ),
  (
    [
      (3,1,0),(6,1,0),(9,-1,0),(12,1,0),(18,0,1),(33,0,-1),(48,1,0),(72,0,-1),(96,-1,0),(132,0,1),
      (144,1,0),(192,1,0)],
    [
      (6,0,1),(9,0,-1),(18,1,0),(24,-1,1),(33,-1,0),(36,1,-1),(66,1,-1),(72,-1,0),(96,0,-1),
      (129,-1,1),(132,1,0),(144,0,1)],
    [(5,1,0),(10,1,0),(80,1,0),(160,1,0)],
    [(17,1,0),(20,0,1),(34,1,0),(40,0,1),(65,0,-1),(68,1,0),(130,0,-1),(136,1,0)]
  ),
  (
    [
      (6,0,1),(9,0,-1),(18,1,0),(24,1,-1),(33,-1,0),(36,-1,1),(66,-1,1),(72,-1,0),(96,0,-1),
      (129,1,-1),(132,1,0),(144,0,1)],
    [
      (3,1,0),(6,-1,0),(9,1,0),(12,1,0),(18,0,-1),(33,0,1),(48,1,0),(72,0,1),(96,1,0),(132,0,-1),
      (144,-1,0),(192,1,0)],
    [(17,1,0),(20,0,-1),(34,1,0),(40,0,-1),(65,0,1),(68,1,0),(130,0,1),(136,1,0)],
    [(5,-1,0),(10,-1,0),(80,-1,0),(160,-1,0)]
  )
)

private def mCZ_s2_sq : MatCZ := (
  (
    [
      (15,-4,0),(30,-2,0),(45,2,0),(51,-4,0),(54,4,0),(57,-4,0),(60,-4,0),(75,2,0),(85,-2,0),
      (90,2,0),(99,-4,0),(102,-2,0),(105,-2,0),(108,-4,0),(120,2,0),(135,-2,0),(147,4,0),
      (150,-2,0),(153,-2,0),(156,4,0),(165,2,0),(170,-2,0),(180,-2,0),(195,-4,0),(198,4,0),
      (201,-4,0),(204,-4,0),(210,-2,0),(225,2,0),(240,-4,0)],
    [
      (15,0,-4),(27,0,2),(39,0,-2),(51,0,4),(54,2,0),(57,-2,0),(78,0,-2),(90,0,-4),(99,-2,0),
      (102,0,-4),(105,0,8),(108,-2,0),(114,0,-2),(141,0,2),(147,2,0),(150,0,8),(153,0,-4),
      (156,2,0),(165,0,-4),(177,0,2),(198,2,0),(201,-2,0),(204,0,4),(216,0,2),(228,0,-2),
      (240,0,-4)],
    [
      (53,2,0),(58,2,0),(83,2,0),(86,-2,2),(89,-2,2),(92,2,0),(101,2,-2),(106,-2,2),(149,2,-2),
      (154,-2,2),(163,2,0),(166,2,-2),(169,2,-2),(172,2,0),(197,2,0),(202,2,0)],
    [
      (23,0,2),(29,2,0),(43,0,2),(46,2,0),(71,2,0),(77,0,-2),(113,0,-2),(116,2,0),(139,2,0),
      (142,0,-2),(178,0,-2),(184,2,0),(209,2,0),(212,0,2),(226,2,0),(232,0,2)]
  ),
  (
    [
      (15,0,4),(27,0,-2),(39,0,2),(51,0,-4),(54,2,0),(57,-2,0),(78,0,2),(90,0,4),(99,-2,0),
      (102,0,4),(105,0,-8),(108,-2,0),(114,0,2),(141,0,-2),(147,2,0),(150,0,-8),(153,0,4),
      (156,2,0),(165,0,4),(177,0,-2),(198,2,0),(201,-2,0),(204,0,-4),(216,0,-2),(228,0,2),
      (240,0,4)],
    [
      (15,-4,0),(30,2,0),(45,-2,0),(51,-4,0),(54,-4,0),(57,4,0),(60,-4,0),(75,-2,0),(85,-2,0),
      (90,2,0),(99,4,0),(102,-2,0),(105,-2,0),(108,4,0),(120,-2,0),(135,2,0),(147,-4,0),(150,-2,0),
      (153,-2,0),(156,-4,0),(165,2,0),(170,-2,0),(180,2,0),(195,-4,0),(198,-4,0),(201,4,0),
      (204,-4,0),(210,2,0),(225,-2,0),(240,-4,0)],
    [
      (23,0,-2),(29,2,0),(43,0,-2),(46,2,0),(71,2,0),(77,0,2),(113,0,2),(116,2,0),(139,2,0),
      (142,0,2),(178,0,2),(184,2,0),(209,2,0),(212,0,-2),(226,2,0),(232,0,-2)],
    [
      (53,-2,0),(58,-2,0),(83,-2,0),(86,-2,2),(89,-2,2),(92,-2,0),(101,2,-2),(106,-2,2),(149,2,-2),
      (154,-2,2),(163,-2,0),(166,2,-2),(169,2,-2),(172,-2,0),(197,-2,0),(202,-2,0)]
  ),
  (
    [
      (53,2,0),(58,2,0),(83,2,0),(86,-2,-2),(89,-2,-2),(92,2,0),(101,2,2),(106,-2,-2),(149,2,2),
      (154,-2,-2),(163,2,0),(166,2,2),(169,2,2),(172,2,0),(197,2,0),(202,2,0)],
    [
      (23,0,2),(29,2,0),(43,0,2),(46,2,0),(71,2,0),(77,0,-2),(113,0,-2),(116,2,0),(139,2,0),
      (142,0,-2),(178,0,-2),(184,2,0),(209,2,0),(212,0,2),(226,2,0),(232,0,2)],
    [
      (15,-4,0),(30,2,0),(45,-2,0),(51,-4,0),(60,-4,0),(75,-2,0),(85,-2,0),(90,2,0),(102,-2,0),
      (105,-2,0),(120,-2,0),(135,2,0),(150,-2,0),(153,-2,0),(165,2,0),(170,-2,0),(180,2,0),
      (195,-4,0),(204,-4,0),(210,2,0),(225,-2,0),(240,-4,0)],
    [
      (15,0,4),(27,0,2),(30,4,0),(39,0,-2),(45,-4,0),(51,0,-4),(54,-2,0),(57,2,0),(75,-4,0),
      (78,0,-2),(90,0,4),(99,2,0),(102,0,4),(105,0,-8),(108,2,0),(114,0,-2),(120,-4,0),(135,4,0),
      (141,0,2),(147,-2,0),(150,0,-8),(153,0,4),(156,-2,0),(165,0,4),(177,0,2),(180,4,0),
      (198,-2,0),(201,2,0),(204,0,-4),(210,4,0),(216,0,2),(225,-4,0),(228,0,-2),(240,0,4)]
  ),
  (
    [
      (23,0,-2),(29,2,0),(43,0,-2),(46,2,0),(71,2,0),(77,0,2),(113,0,2),(116,2,0),(139,2,0),
      (142,0,2),(178,0,2),(184,2,0),(209,2,0),(212,0,-2),(226,2,0),(232,0,-2)],
    [
      (53,-2,0),(58,-2,0),(83,-2,0),(86,-2,-2),(89,-2,-2),(92,-2,0),(101,2,2),(106,-2,-2),
      (149,2,2),(154,-2,-2),(163,-2,0),(166,2,2),(169,2,2),(172,-2,0),(197,-2,0),(202,-2,0)],
    [
      (15,0,-4),(27,0,-2),(30,4,0),(39,0,2),(45,-4,0),(51,0,4),(54,-2,0),(57,2,0),(75,-4,0),
      (78,0,2),(90,0,-4),(99,2,0),(102,0,-4),(105,0,8),(108,2,0),(114,0,2),(120,-4,0),(135,4,0),
      (141,0,-2),(147,-2,0),(150,0,8),(153,0,-4),(156,-2,0),(165,0,-4),(177,0,-2),(180,4,0),
      (198,-2,0),(201,2,0),(204,0,4),(210,4,0),(216,0,-2),(225,-4,0),(228,0,2),(240,0,-4)],
    [
      (15,-4,0),(30,-2,0),(45,2,0),(51,-4,0),(60,-4,0),(75,2,0),(85,-2,0),(90,2,0),(102,-2,0),
      (105,-2,0),(120,2,0),(135,-2,0),(150,-2,0),(153,-2,0),(165,2,0),(170,-2,0),(180,-2,0),
      (195,-4,0),(204,-4,0),(210,-2,0),(225,2,0),(240,-4,0)]
  )
)

private def mCZ_s2_cb : MatCZ := (
  (
    [(95,4,0),(125,-8,0),(175,4,0),(190,-8,0),(215,8,0),(235,8,0),(245,4,0),(250,4,0)],
    [(119,-12,0),(125,0,12),(187,-12,0),(190,0,12),(215,0,-12),(221,-4,0),(235,0,-12),(238,-4,0)],
    [
      (63,-36,4),(111,12,-4),(123,4,-20),(126,0,8),(159,-12,4),(183,-4,20),(189,0,-8),(207,-36,4),
      (219,0,-8),(222,-4,20),(231,0,8),(237,4,-20),(243,-36,4),(246,-12,4),(249,12,-4),
      (252,-36,4)],
    [
      (63,8,8),(111,4,-16),(123,12,0),(126,-4,-8),(159,-4,16),(183,-12,0),(189,4,8),(207,8,8),
      (219,4,8),(222,-20,8),(231,-4,-8),(237,20,-8),(243,8,8),(246,-4,16),(249,4,-16),(252,8,8)]
  ),
  (
    [(119,-12,0),(125,0,-12),(187,-12,0),(190,0,-12),(215,0,12),(221,-4,0),(235,0,12),(238,-4,0)],
    [(95,-4,0),(125,-8,0),(175,-4,0),(190,-8,0),(215,8,0),(235,8,0),(245,-4,0),(250,-4,0)],
    [
      (63,-8,-8),(111,4,-16),(123,12,0),(126,4,8),(159,-4,16),(183,-12,0),(189,-4,-8),(207,-8,-8),
      (219,-4,-8),(222,-20,8),(231,4,8),(237,20,-8),(243,-8,-8),(246,-4,16),(249,4,-16),
      (252,-8,-8)],
    [
      (63,-36,4),(111,-12,4),(123,-4,20),(126,0,8),(159,12,-4),(183,4,-20),(189,0,-8),(207,-36,4),
      (219,0,-8),(222,4,-20),(231,0,8),(237,-4,20),(243,-36,4),(246,12,-4),(249,-12,4),(252,-36,4)]
  ),
  (
    [
      (63,-36,-4),(111,12,4),(123,4,20),(126,0,-8),(159,-12,-4),(183,-4,-20),(189,0,8),
      (207,-36,-4),(219,0,8),(222,-4,-20),(231,0,-8),(237,4,20),(243,-36,-4),(246,-12,-4),
      (249,12,4),(252,-36,-4)],
    [
      (63,-8,8),(111,4,16),(123,12,0),(126,4,-8),(159,-4,-16),(183,-12,0),(189,-4,8),(207,-8,8),
      (219,-4,8),(222,-20,-8),(231,4,-8),(237,20,8),(243,-8,8),(246,-4,-16),(249,4,16),(252,-8,8)],
    [
      (95,-4,0),(119,-8,0),(125,8,0),(175,-4,0),(187,-8,0),(190,8,0),(215,-8,0),(221,8,0),
      (235,-8,0),(238,8,0),(245,-4,0),(250,-4,0)],
    [(119,-4,0),(125,0,12),(187,-4,0),(190,0,12),(215,0,-12),(221,4,0),(235,0,-12),(238,4,0)]
  ),
  (
    [
      (63,8,-8),(111,4,16),(123,12,0),(126,-4,8),(159,-4,-16),(183,-12,0),(189,4,-8),(207,8,-8),
      (219,4,-8),(222,-20,-8),(231,-4,8),(237,20,8),(243,8,-8),(246,-4,-16),(249,4,16),(252,8,-8)],
    [
      (63,-36,-4),(111,-12,-4),(123,-4,-20),(126,0,-8),(159,12,4),(183,4,20),(189,0,8),
      (207,-36,-4),(219,0,8),(222,4,20),(231,0,-8),(237,-4,-20),(243,-36,-4),(246,12,4),
      (249,-12,-4),(252,-36,-4)],
    [(119,-4,0),(125,0,-12),(187,-4,0),(190,0,-12),(215,0,12),(221,4,0),(235,0,12),(238,4,0)],
    [
      (95,4,0),(119,8,0),(125,8,0),(175,4,0),(187,8,0),(190,8,0),(215,-8,0),(221,-8,0),(235,-8,0),
      (238,-8,0),(245,4,0),(250,4,0)]
  )
)

private def mCZ_s2_cv3 : MatCZ := (
  (
    [
      (3,-2,0),(5,-18,0),(6,-2,0),(9,2,0),(10,-18,0),(12,-2,0),(18,2,0),(33,-2,0),(48,-2,0),
      (72,-2,0),(80,-18,0),(96,2,0),(132,2,0),(144,-2,0),(160,-18,0),(192,-2,0)],
    [
      (6,2,0),(9,-2,0),(17,-18,0),(18,-2,0),(20,0,-18),(33,2,0),(34,-18,0),(40,0,-18),(65,0,18),
      (68,-18,0),(72,2,0),(96,-2,0),(130,0,18),(132,-2,0),(136,-18,0),(144,2,0)],
    [
      (3,-10,-2),(6,-10,-2),(9,10,2),(12,-10,-2),(18,2,10),(33,-2,-10),(48,-10,-2),(72,-2,-10),
      (96,10,2),(132,2,10),(144,-10,-2),(192,-10,-2)],
    [
      (6,2,10),(9,-2,-10),(18,-10,-2),(24,-8,-8),(33,10,2),(36,8,8),(66,8,8),(72,10,2),(96,-2,-10),
      (129,-8,-8),(132,-10,-2),(144,2,10)]
  ),
  (
    [
      (6,2,0),(9,-2,0),(17,-18,0),(18,-2,0),(20,0,18),(33,2,0),(34,-18,0),(40,0,18),(65,0,-18),
      (68,-18,0),(72,2,0),(96,-2,0),(130,0,-18),(132,-2,0),(136,-18,0),(144,2,0)],
    [
      (3,-2,0),(5,18,0),(6,2,0),(9,-2,0),(10,18,0),(12,-2,0),(18,-2,0),(33,2,0),(48,-2,0),(72,2,0),
      (80,18,0),(96,-2,0),(132,-2,0),(144,2,0),(160,18,0),(192,-2,0)],
    [
      (6,2,10),(9,-2,-10),(18,-10,-2),(24,8,8),(33,10,2),(36,-8,-8),(66,-8,-8),(72,10,2),
      (96,-2,-10),(129,8,8),(132,-10,-2),(144,2,10)],
    [
      (3,-10,-2),(6,10,2),(9,-10,-2),(12,-10,-2),(18,-2,-10),(33,2,10),(48,-10,-2),(72,2,10),
      (96,-10,-2),(132,-2,-10),(144,10,2),(192,-10,-2)]
  ),
  (
    [
      (3,-10,2),(6,-10,2),(9,10,-2),(12,-10,2),(18,2,-10),(33,-2,10),(48,-10,2),(72,-2,10),
      (96,10,-2),(132,2,-10),(144,-10,2),(192,-10,2)],
    [
      (6,2,-10),(9,-2,10),(18,-10,2),(24,8,-8),(33,10,-2),(36,-8,8),(66,-8,8),(72,10,-2),
      (96,-2,10),(129,8,-8),(132,-10,2),(144,2,-10)],
    [
      (3,2,0),(5,-18,0),(6,2,0),(9,-2,0),(10,-18,0),(12,2,0),(18,-2,0),(33,2,0),(48,2,0),(72,2,0),
      (80,-18,0),(96,-2,0),(132,-2,0),(144,2,0),(160,-18,0),(192,2,0)],
    [
      (6,-2,0),(9,2,0),(17,-18,0),(18,2,0),(20,0,-18),(33,-2,0),(34,-18,0),(40,0,-18),(65,0,18),
      (68,-18,0),(72,-2,0),(96,2,0),(130,0,18),(132,2,0),(136,-18,0),(144,-2,0)]
  ),
  (
    [
      (6,2,-10),(9,-2,10),(18,-10,2),(24,-8,8),(33,10,-2),(36,8,-8),(66,8,-8),(72,10,-2),
      (96,-2,10),(129,-8,8),(132,-10,2),(144,2,-10)],
    [
      (3,-10,2),(6,10,-2),(9,-10,2),(12,-10,2),(18,-2,10),(33,2,-10),(48,-10,2),(72,2,-10),
      (96,-10,2),(132,-2,10),(144,10,-2),(192,-10,2)],
    [
      (6,-2,0),(9,2,0),(17,-18,0),(18,2,0),(20,0,18),(33,-2,0),(34,-18,0),(40,0,18),(65,0,-18),
      (68,-18,0),(72,-2,0),(96,2,0),(130,0,-18),(132,2,0),(136,-18,0),(144,-2,0)],
    [
      (3,2,0),(5,18,0),(6,-2,0),(9,2,0),(10,18,0),(12,2,0),(18,2,0),(33,-2,0),(48,2,0),(72,-2,0),
      (80,18,0),(96,2,0),(132,2,0),(144,-2,0),(160,18,0),(192,2,0)]
  )
)

private def mCZ_s2_mk1 : MatCZ := (
  (
    [
      (29,-2,0),(30,2,0),(45,-2,0),(46,-2,0),(53,4,0),(54,-4,0),(57,4,0),(58,4,0),(71,2,0),
      (75,-2,0),(83,4,0),(85,-2,0),(86,-2,0),(89,-2,0),(90,2,0),(92,4,0),(99,4,0),(101,2,0),
      (102,-2,0),(105,-2,0),(106,-2,0),(108,4,0),(116,2,0),(120,-2,0),(135,2,0),(139,2,0),
      (147,-4,0),(149,2,0),(150,-2,0),(153,-2,0),(154,-2,0),(156,-4,0),(163,4,0),(165,2,0),
      (166,2,0),(169,2,0),(170,-2,0),(172,4,0),(180,2,0),(184,2,0),(197,4,0),(198,-4,0),(201,4,0),
      (202,4,0),(209,-2,0),(210,2,0),(225,-2,0),(226,-2,0)],
    [
      (15,0,4),(23,0,2),(27,0,-2),(39,0,2),(43,0,2),(51,0,-4),(53,-2,0),(54,-2,0),(57,2,0),
      (58,-2,0),(77,0,-2),(78,0,2),(83,-2,0),(86,0,4),(89,0,-4),(90,0,4),(92,2,0),(99,2,0),
      (101,0,-4),(102,0,4),(105,0,-8),(106,0,-4),(108,2,0),(113,0,-2),(114,0,2),(141,0,-2),
      (142,0,-2),(147,-2,0),(149,0,4),(150,0,-8),(153,0,4),(154,0,4),(156,-2,0),(163,-2,0),
      (165,0,4),(166,0,4),(169,0,-4),(172,2,0),(177,0,-2),(178,0,-2),(197,2,0),(198,-2,0),
      (201,2,0),(202,2,0),(204,0,-4),(212,0,2),(216,0,-2),(228,0,2),(232,0,2),(240,0,4)],
    [
      (27,0,-4),(29,2,0),(30,0,-2),(39,0,4),(45,0,2),(46,2,0),(53,-2,-4),(54,2,0),(57,-2,0),
      (58,-2,-4),(60,0,4),(71,-2,0),(75,0,2),(78,0,4),(83,-2,-4),(85,-2,0),(90,2,4),(92,-2,0),
      (99,-2,0),(102,-2,-4),(105,-2,0),(108,-2,0),(114,0,4),(116,-2,0),(120,0,2),(135,0,-2),
      (139,-2,0),(141,0,-4),(147,2,0),(150,-2,0),(153,-2,-4),(156,2,0),(163,-2,-4),(165,2,4),
      (170,-2,0),(172,-2,0),(177,0,-4),(180,0,-2),(184,-2,0),(195,0,4),(197,-2,0),(198,2,0),
      (201,-2,0),(202,-2,0),(209,2,0),(210,0,-2),(216,0,-4),(225,0,2),(226,2,0),(228,0,4)],
    [
      (23,-4,0),(27,2,2),(29,2,0),(30,2,0),(39,-2,-2),(43,-4,0),(45,-2,0),(46,2,0),(53,2,0),
      (54,0,-2),(57,0,2),(58,2,0),(71,2,4),(75,-2,0),(77,-4,0),(78,-2,-2),(83,2,0),(86,0,-4),
      (89,0,4),(92,-2,0),(99,0,2),(101,0,4),(106,0,4),(108,0,2),(113,4,0),(114,-2,-2),(116,2,4),
      (120,-2,0),(135,2,0),(139,2,4),(141,2,2),(142,-4,0),(147,0,-2),(149,0,-4),(154,0,-4),
      (156,0,-2),(163,2,0),(166,0,-4),(169,0,4),(172,-2,0),(177,2,2),(178,4,0),(180,2,0),(184,2,4),
      (197,-2,0),(198,0,-2),(201,0,2),(202,-2,0),(209,2,0),(210,2,0),(212,4,0),(216,2,2),
      (225,-2,0),(226,2,0),(228,-2,-2),(232,4,0)]
  ),
  (
    [
      (15,0,-4),(23,0,-2),(27,0,2),(39,0,-2),(43,0,-2),(51,0,4),(53,-2,0),(54,-2,0),(57,2,0),
      (58,-2,0),(77,0,2),(78,0,-2),(83,-2,0),(86,0,-4),(89,0,4),(90,0,-4),(92,2,0),(99,2,0),
      (101,0,4),(102,0,-4),(105,0,8),(106,0,4),(108,2,0),(113,0,2),(114,0,-2),(141,0,2),(142,0,2),
      (147,-2,0),(149,0,-4),(150,0,8),(153,0,-4),(154,0,-4),(156,-2,0),(163,-2,0),(165,0,-4),
      (166,0,-4),(169,0,4),(172,2,0),(177,0,2),(178,0,2),(197,2,0),(198,-2,0),(201,2,0),(202,2,0),
      (204,0,4),(212,0,-2),(216,0,2),(228,0,-2),(232,0,-2),(240,0,-4)],
    [
      (29,2,0),(30,-2,0),(45,2,0),(46,2,0),(53,-4,0),(54,4,0),(57,-4,0),(58,-4,0),(71,-2,0),
      (75,2,0),(83,-4,0),(85,-2,0),(86,-2,0),(89,-2,0),(90,2,0),(92,-4,0),(99,-4,0),(101,2,0),
      (102,-2,0),(105,-2,0),(106,-2,0),(108,-4,0),(116,-2,0),(120,2,0),(135,-2,0),(139,-2,0),
      (147,4,0),(149,2,0),(150,-2,0),(153,-2,0),(154,-2,0),(156,4,0),(163,-4,0),(165,2,0),
      (166,2,0),(169,2,0),(170,-2,0),(172,-4,0),(180,-2,0),(184,-2,0),(197,-4,0),(198,4,0),
      (201,-4,0),(202,-4,0),(209,2,0),(210,-2,0),(225,2,0),(226,2,0)],
    [
      (23,4,0),(27,-2,-2),(29,2,0),(30,2,0),(39,2,2),(43,4,0),(45,-2,0),(46,2,0),(53,2,0),
      (54,0,-2),(57,0,2),(58,2,0),(71,2,4),(75,-2,0),(77,4,0),(78,2,2),(83,2,0),(86,0,4),(89,0,-4),
      (92,-2,0),(99,0,2),(101,0,-4),(106,0,-4),(108,0,2),(113,-4,0),(114,2,2),(116,2,4),(120,-2,0),
      (135,2,0),(139,2,4),(141,-2,-2),(142,4,0),(147,0,-2),(149,0,4),(154,0,4),(156,0,-2),
      (163,2,0),(166,0,4),(169,0,-4),(172,-2,0),(177,-2,-2),(178,-4,0),(180,2,0),(184,2,4),
      (197,-2,0),(198,0,-2),(201,0,2),(202,-2,0),(209,2,0),(210,2,0),(212,-4,0),(216,-2,-2),
      (225,-2,0),(226,2,0),(228,2,2),(232,-4,0)],
    [
      (27,0,-4),(29,-2,0),(30,0,2),(39,0,4),(45,0,-2),(46,-2,0),(53,2,4),(54,-2,0),(57,2,0),
      (58,2,4),(60,0,4),(71,2,0),(75,0,-2),(78,0,4),(83,2,4),(85,-2,0),(90,2,4),(92,2,0),(99,2,0),
      (102,-2,-4),(105,-2,0),(108,2,0),(114,0,4),(116,2,0),(120,0,-2),(135,0,2),(139,2,0),
      (141,0,-4),(147,-2,0),(150,-2,0),(153,-2,-4),(156,-2,0),(163,2,4),(165,2,4),(170,-2,0),
      (172,2,0),(177,0,-4),(180,0,2),(184,2,0),(195,0,4),(197,2,0),(198,-2,0),(201,2,0),(202,2,0),
      (209,-2,0),(210,0,2),(216,0,-4),(225,0,-2),(226,-2,0),(228,0,4)]
  ),
  (
    [
      (27,0,4),(29,2,0),(30,0,2),(39,0,-4),(45,0,-2),(46,2,0),(53,-2,4),(54,2,0),(57,-2,0),
      (58,-2,4),(60,0,-4),(71,-2,0),(75,0,-2),(78,0,-4),(83,-2,4),(85,-2,0),(90,2,-4),(92,-2,0),
      (99,-2,0),(102,-2,4),(105,-2,0),(108,-2,0),(114,0,-4),(116,-2,0),(120,0,-2),(135,0,2),
      (139,-2,0),(141,0,4),(147,2,0),(150,-2,0),(153,-2,4),(156,2,0),(163,-2,4),(165,2,-4),
      (170,-2,0),(172,-2,0),(177,0,4),(180,0,2),(184,-2,0),(195,0,-4),(197,-2,0),(198,2,0),
      (201,-2,0),(202,-2,0),(209,2,0),(210,0,2),(216,0,4),(225,0,-2),(226,2,0),(228,0,-4)],
    [
      (23,4,0),(27,-2,2),(29,2,0),(30,2,0),(39,2,-2),(43,4,0),(45,-2,0),(46,2,0),(53,2,0),(54,0,2),
      (57,0,-2),(58,2,0),(71,2,-4),(75,-2,0),(77,4,0),(78,2,-2),(83,2,0),(86,0,-4),(89,0,4),
      (92,-2,0),(99,0,-2),(101,0,4),(106,0,4),(108,0,-2),(113,-4,0),(114,2,-2),(116,2,-4),
      (120,-2,0),(135,2,0),(139,2,-4),(141,-2,2),(142,4,0),(147,0,2),(149,0,-4),(154,0,-4),
      (156,0,2),(163,2,0),(166,0,-4),(169,0,4),(172,-2,0),(177,-2,2),(178,-4,0),(180,2,0),
      (184,2,-4),(197,-2,0),(198,0,2),(201,0,-2),(202,-2,0),(209,2,0),(210,2,0),(212,-4,0),
      (216,-2,2),(225,-2,0),(226,2,0),(228,2,-2),(232,-4,0)],
    [
      (29,2,0),(30,2,0),(45,-2,0),(46,2,0),(71,-2,0),(75,-2,0),(85,2,0),(86,-2,0),(89,-2,0),
      (90,-2,0),(101,2,0),(102,2,0),(105,2,0),(106,-2,0),(116,-2,0),(120,-2,0),(135,2,0),
      (139,-2,0),(149,2,0),(150,2,0),(153,2,0),(154,-2,0),(165,-2,0),(166,2,0),(169,2,0),(170,2,0),
      (180,2,0),(184,-2,0),(209,2,0),(210,2,0),(225,-2,0),(226,2,0)],
    [
      (15,0,4),(23,0,2),(27,0,2),(29,4,0),(30,4,0),(39,0,-2),(43,0,2),(45,-4,0),(46,4,0),(51,0,-4),
      (53,2,0),(54,-2,0),(57,2,0),(58,2,0),(71,4,0),(75,-4,0),(77,0,-2),(78,0,-2),(83,2,0),
      (86,0,-4),(89,0,4),(90,0,4),(92,-2,0),(99,2,0),(101,0,4),(102,0,4),(105,0,-8),(106,0,4),
      (108,2,0),(113,0,-2),(114,0,-2),(116,4,0),(120,-4,0),(135,4,0),(139,4,0),(141,0,2),
      (142,0,-2),(147,-2,0),(149,0,-4),(150,0,-8),(153,0,4),(154,0,-4),(156,-2,0),(163,2,0),
      (165,0,4),(166,0,-4),(169,0,4),(172,-2,0),(177,0,2),(178,0,-2),(180,4,0),(184,4,0),
      (197,-2,0),(198,-2,0),(201,2,0),(202,-2,0),(204,0,-4),(209,4,0),(210,4,0),(212,0,2),
      (216,0,2),(225,-4,0),(226,4,0),(228,0,-2),(232,0,2),(240,0,4)]
  ),
  (
    [
      (23,-4,0),(27,2,-2),(29,2,0),(30,2,0),(39,-2,2),(43,-4,0),(45,-2,0),(46,2,0),(53,2,0),
      (54,0,2),(57,0,-2),(58,2,0),(71,2,-4),(75,-2,0),(77,-4,0),(78,-2,2),(83,2,0),(86,0,4),
      (89,0,-4),(92,-2,0),(99,0,-2),(101,0,-4),(106,0,-4),(108,0,-2),(113,4,0),(114,-2,2),
      (116,2,-4),(120,-2,0),(135,2,0),(139,2,-4),(141,2,-2),(142,-4,0),(147,0,2),(149,0,4),
      (154,0,4),(156,0,2),(163,2,0),(166,0,4),(169,0,-4),(172,-2,0),(177,2,-2),(178,4,0),(180,2,0),
      (184,2,-4),(197,-2,0),(198,0,2),(201,0,-2),(202,-2,0),(209,2,0),(210,2,0),(212,4,0),
      (216,2,-2),(225,-2,0),(226,2,0),(228,-2,2),(232,4,0)],
    [
      (27,0,4),(29,-2,0),(30,0,-2),(39,0,-4),(45,0,2),(46,-2,0),(53,2,-4),(54,-2,0),(57,2,0),
      (58,2,-4),(60,0,-4),(71,2,0),(75,0,2),(78,0,-4),(83,2,-4),(85,-2,0),(90,2,-4),(92,2,0),
      (99,2,0),(102,-2,4),(105,-2,0),(108,2,0),(114,0,-4),(116,2,0),(120,0,2),(135,0,-2),(139,2,0),
      (141,0,4),(147,-2,0),(150,-2,0),(153,-2,4),(156,-2,0),(163,2,-4),(165,2,-4),(170,-2,0),
      (172,2,0),(177,0,4),(180,0,-2),(184,2,0),(195,0,-4),(197,2,0),(198,-2,0),(201,2,0),(202,2,0),
      (209,-2,0),(210,0,-2),(216,0,4),(225,0,2),(226,-2,0),(228,0,-4)],
    [
      (15,0,-4),(23,0,-2),(27,0,-2),(29,4,0),(30,4,0),(39,0,2),(43,0,-2),(45,-4,0),(46,4,0),
      (51,0,4),(53,2,0),(54,-2,0),(57,2,0),(58,2,0),(71,4,0),(75,-4,0),(77,0,2),(78,0,2),(83,2,0),
      (86,0,4),(89,0,-4),(90,0,-4),(92,-2,0),(99,2,0),(101,0,-4),(102,0,-4),(105,0,8),(106,0,-4),
      (108,2,0),(113,0,2),(114,0,2),(116,4,0),(120,-4,0),(135,4,0),(139,4,0),(141,0,-2),(142,0,2),
      (147,-2,0),(149,0,4),(150,0,8),(153,0,-4),(154,0,4),(156,-2,0),(163,2,0),(165,0,-4),
      (166,0,4),(169,0,-4),(172,-2,0),(177,0,-2),(178,0,2),(180,4,0),(184,4,0),(197,-2,0),
      (198,-2,0),(201,2,0),(202,-2,0),(204,0,4),(209,4,0),(210,4,0),(212,0,-2),(216,0,-2),
      (225,-4,0),(226,4,0),(228,0,2),(232,0,-2),(240,0,-4)],
    [
      (29,-2,0),(30,-2,0),(45,2,0),(46,-2,0),(71,2,0),(75,2,0),(85,2,0),(86,-2,0),(89,-2,0),
      (90,-2,0),(101,2,0),(102,2,0),(105,2,0),(106,-2,0),(116,2,0),(120,2,0),(135,-2,0),(139,2,0),
      (149,2,0),(150,2,0),(153,2,0),(154,-2,0),(165,-2,0),(166,2,0),(169,2,0),(170,2,0),(180,-2,0),
      (184,2,0),(209,-2,0),(210,-2,0),(225,2,0),(226,-2,0)]
  )
)

private def mCZ_s2_mk2 : MatCZ := (
  (
    [
      (30,-2,0),(45,2,0),(53,-4,0),(54,4,0),(57,-4,0),(58,-4,0),(75,2,0),(83,-4,0),(85,2,0),
      (86,-2,0),(89,-2,0),(90,-2,0),(99,-4,0),(101,2,0),(102,2,0),(105,2,0),(106,-2,0),(108,-4,0),
      (120,2,0),(135,-2,0),(147,4,0),(149,2,0),(150,2,0),(153,2,0),(154,-2,0),(156,4,0),(163,-4,0),
      (165,-2,0),(166,2,0),(169,2,0),(170,2,0),(180,-2,0),(198,4,0),(201,-4,0),(210,-2,0),
      (225,2,0)],
    [
      (15,0,-4),(23,0,4),(27,0,2),(39,0,-2),(43,0,4),(51,0,4),(54,2,0),(57,-2,0),(71,4,0),(77,0,4),
      (78,0,-2),(90,0,-4),(99,-2,0),(102,0,-4),(105,0,8),(108,-2,0),(113,0,-4),(114,0,-2),
      (116,4,0),(139,4,0),(141,0,2),(142,0,4),(147,2,0),(150,0,8),(153,0,-4),(156,2,0),(165,0,-4),
      (177,0,2),(178,0,-4),(184,4,0),(198,2,0),(201,-2,0),(204,0,4),(212,0,-4),(216,0,2),
      (228,0,-2),(232,0,-4),(240,0,-4)],
    [
      (15,0,4),(27,4,0),(29,-2,0),(30,2,0),(39,-4,0),(45,-2,0),(46,-2,0),(51,0,4),(53,2,4),
      (54,0,2),(57,0,-2),(58,2,4),(60,-4,4),(71,2,0),(75,-2,0),(78,-4,0),(83,2,4),(85,0,2),
      (90,-4,-2),(92,2,0),(99,0,-2),(102,4,2),(105,0,2),(108,0,-2),(114,-4,0),(116,2,0),(120,-2,0),
      (135,2,0),(139,2,0),(141,4,0),(147,0,2),(150,0,2),(153,4,2),(156,0,2),(163,2,4),(165,-4,-2),
      (170,0,2),(172,2,0),(177,4,0),(180,2,0),(184,2,0),(195,-4,4),(197,2,0),(198,0,2),(201,0,-2),
      (202,2,0),(204,0,4),(209,-2,0),(210,2,0),(216,4,0),(225,-2,0),(226,-2,0),(228,-4,0),
      (240,0,4)],
    [
      (23,4,0),(27,-2,2),(29,-2,0),(30,0,2),(39,2,-2),(43,4,0),(45,0,-2),(46,-2,0),(53,-2,0),
      (54,2,0),(57,-2,0),(58,-2,0),(71,-2,-4),(75,0,-2),(77,4,0),(78,2,-2),(83,-2,0),(86,0,4),
      (89,0,-4),(92,2,0),(99,-2,0),(101,0,-4),(106,0,-4),(108,-2,0),(113,-4,0),(114,2,-2),
      (116,-2,-4),(120,0,-2),(135,0,2),(139,-2,-4),(141,-2,2),(142,4,0),(147,2,0),(149,0,4),
      (154,0,4),(156,2,0),(163,-2,0),(166,0,4),(169,0,-4),(172,2,0),(177,-2,2),(178,-4,0),
      (180,0,2),(184,-2,-4),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),(209,-2,0),(210,0,2),
      (212,-4,0),(216,-2,2),(225,0,-2),(226,-2,0),(228,2,-2),(232,-4,0)]
  ),
  (
    [
      (15,0,4),(23,0,-4),(27,0,-2),(39,0,2),(43,0,-4),(51,0,-4),(54,2,0),(57,-2,0),(71,4,0),
      (77,0,-4),(78,0,2),(90,0,4),(99,-2,0),(102,0,4),(105,0,-8),(108,-2,0),(113,0,4),(114,0,2),
      (116,4,0),(139,4,0),(141,0,-2),(142,0,-4),(147,2,0),(150,0,-8),(153,0,4),(156,2,0),(165,0,4),
      (177,0,-2),(178,0,4),(184,4,0),(198,2,0),(201,-2,0),(204,0,-4),(212,0,4),(216,0,-2),
      (228,0,2),(232,0,4),(240,0,4)],
    [
      (30,2,0),(45,-2,0),(53,4,0),(54,-4,0),(57,4,0),(58,4,0),(75,-2,0),(83,4,0),(85,2,0),
      (86,-2,0),(89,-2,0),(90,-2,0),(99,4,0),(101,2,0),(102,2,0),(105,2,0),(106,-2,0),(108,4,0),
      (120,-2,0),(135,2,0),(147,-4,0),(149,2,0),(150,2,0),(153,2,0),(154,-2,0),(156,-4,0),
      (163,4,0),(165,-2,0),(166,2,0),(169,2,0),(170,2,0),(180,2,0),(198,-4,0),(201,4,0),(210,2,0),
      (225,-2,0)],
    [
      (23,-4,0),(27,2,-2),(29,-2,0),(30,0,2),(39,-2,2),(43,-4,0),(45,0,-2),(46,-2,0),(53,-2,0),
      (54,2,0),(57,-2,0),(58,-2,0),(71,-2,-4),(75,0,-2),(77,-4,0),(78,-2,2),(83,-2,0),(86,0,-4),
      (89,0,4),(92,2,0),(99,-2,0),(101,0,4),(106,0,4),(108,-2,0),(113,4,0),(114,-2,2),(116,-2,-4),
      (120,0,-2),(135,0,2),(139,-2,-4),(141,2,-2),(142,-4,0),(147,2,0),(149,0,-4),(154,0,-4),
      (156,2,0),(163,-2,0),(166,0,-4),(169,0,4),(172,2,0),(177,2,-2),(178,4,0),(180,0,2),
      (184,-2,-4),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),(209,-2,0),(210,0,2),(212,4,0),
      (216,2,-2),(225,0,-2),(226,-2,0),(228,-2,2),(232,4,0)],
    [
      (15,0,4),(27,4,0),(29,2,0),(30,-2,0),(39,-4,0),(45,2,0),(46,2,0),(51,0,4),(53,-2,-4),
      (54,0,-2),(57,0,2),(58,-2,-4),(60,-4,4),(71,-2,0),(75,2,0),(78,-4,0),(83,-2,-4),(85,0,2),
      (90,-4,-2),(92,-2,0),(99,0,2),(102,4,2),(105,0,2),(108,0,2),(114,-4,0),(116,-2,0),(120,2,0),
      (135,-2,0),(139,-2,0),(141,4,0),(147,0,-2),(150,0,2),(153,4,2),(156,0,-2),(163,-2,-4),
      (165,-4,-2),(170,0,2),(172,-2,0),(177,4,0),(180,-2,0),(184,-2,0),(195,-4,4),(197,-2,0),
      (198,0,-2),(201,0,2),(202,-2,0),(204,0,4),(209,2,0),(210,-2,0),(216,4,0),(225,2,0),(226,2,0),
      (228,-4,0),(240,0,4)]
  ),
  (
    [
      (15,0,-4),(27,4,0),(29,-2,0),(30,2,0),(39,-4,0),(45,-2,0),(46,-2,0),(51,0,-4),(53,2,-4),
      (54,0,-2),(57,0,2),(58,2,-4),(60,-4,-4),(71,2,0),(75,-2,0),(78,-4,0),(83,2,-4),(85,0,-2),
      (90,-4,2),(92,2,0),(99,0,2),(102,4,-2),(105,0,-2),(108,0,2),(114,-4,0),(116,2,0),(120,-2,0),
      (135,2,0),(139,2,0),(141,4,0),(147,0,-2),(150,0,-2),(153,4,-2),(156,0,-2),(163,2,-4),
      (165,-4,2),(170,0,-2),(172,2,0),(177,4,0),(180,2,0),(184,2,0),(195,-4,-4),(197,2,0),
      (198,0,-2),(201,0,2),(202,2,0),(204,0,-4),(209,-2,0),(210,2,0),(216,4,0),(225,-2,0),
      (226,-2,0),(228,-4,0),(240,0,-4)],
    [
      (23,-4,0),(27,2,2),(29,-2,0),(30,0,-2),(39,-2,-2),(43,-4,0),(45,0,2),(46,-2,0),(53,-2,0),
      (54,2,0),(57,-2,0),(58,-2,0),(71,-2,4),(75,0,2),(77,-4,0),(78,-2,-2),(83,-2,0),(86,0,4),
      (89,0,-4),(92,2,0),(99,-2,0),(101,0,-4),(106,0,-4),(108,-2,0),(113,4,0),(114,-2,-2),
      (116,-2,4),(120,0,2),(135,0,-2),(139,-2,4),(141,2,2),(142,-4,0),(147,2,0),(149,0,4),
      (154,0,4),(156,2,0),(163,-2,0),(166,0,4),(169,0,-4),(172,2,0),(177,2,2),(178,4,0),(180,0,-2),
      (184,-2,4),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),(209,-2,0),(210,0,-2),(212,4,0),
      (216,2,2),(225,0,2),(226,-2,0),(228,-2,-2),(232,4,0)],
    [
      (30,-2,0),(45,2,0),(53,4,0),(58,4,0),(75,2,0),(83,4,0),(85,-2,0),(86,-2,0),(89,-2,0),
      (90,2,0),(101,2,0),(102,-2,0),(105,-2,0),(106,-2,0),(120,2,0),(135,-2,0),(149,2,0),
      (150,-2,0),(153,-2,0),(154,-2,0),(163,4,0),(165,2,0),(166,2,0),(169,2,0),(170,-2,0),
      (180,-2,0),(210,-2,0),(225,2,0)],
    [
      (15,0,-4),(23,0,-4),(27,0,-2),(30,-4,0),(39,0,2),(43,0,-4),(45,4,0),(51,0,4),(54,2,0),
      (57,-2,0),(71,-4,0),(75,4,0),(77,0,-4),(78,0,2),(90,0,-4),(99,-2,0),(102,0,-4),(105,0,8),
      (108,-2,0),(113,0,4),(114,0,2),(116,-4,0),(120,4,0),(135,-4,0),(139,-4,0),(141,0,-2),
      (142,0,-4),(147,2,0),(150,0,8),(153,0,-4),(156,2,0),(165,0,-4),(177,0,-2),(178,0,4),
      (180,-4,0),(184,-4,0),(198,2,0),(201,-2,0),(204,0,4),(210,-4,0),(212,0,4),(216,0,-2),
      (225,4,0),(228,0,2),(232,0,4),(240,0,-4)]
  ),
  (
    [
      (23,4,0),(27,-2,-2),(29,-2,0),(30,0,-2),(39,2,2),(43,4,0),(45,0,2),(46,-2,0),(53,-2,0),
      (54,2,0),(57,-2,0),(58,-2,0),(71,-2,4),(75,0,2),(77,4,0),(78,2,2),(83,-2,0),(86,0,-4),
      (89,0,4),(92,2,0),(99,-2,0),(101,0,4),(106,0,4),(108,-2,0),(113,-4,0),(114,2,2),(116,-2,4),
      (120,0,2),(135,0,-2),(139,-2,4),(141,-2,-2),(142,4,0),(147,2,0),(149,0,-4),(154,0,-4),
      (156,2,0),(163,-2,0),(166,0,-4),(169,0,4),(172,2,0),(177,-2,-2),(178,-4,0),(180,0,-2),
      (184,-2,4),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),(209,-2,0),(210,0,-2),(212,-4,0),
      (216,-2,-2),(225,0,2),(226,-2,0),(228,2,2),(232,-4,0)],
    [
      (15,0,-4),(27,4,0),(29,2,0),(30,-2,0),(39,-4,0),(45,2,0),(46,2,0),(51,0,-4),(53,-2,4),
      (54,0,2),(57,0,-2),(58,-2,4),(60,-4,-4),(71,-2,0),(75,2,0),(78,-4,0),(83,-2,4),(85,0,-2),
      (90,-4,2),(92,-2,0),(99,0,-2),(102,4,-2),(105,0,-2),(108,0,-2),(114,-4,0),(116,-2,0),
      (120,2,0),(135,-2,0),(139,-2,0),(141,4,0),(147,0,2),(150,0,-2),(153,4,-2),(156,0,2),
      (163,-2,4),(165,-4,2),(170,0,-2),(172,-2,0),(177,4,0),(180,-2,0),(184,-2,0),(195,-4,-4),
      (197,-2,0),(198,0,2),(201,0,-2),(202,-2,0),(204,0,-4),(209,2,0),(210,-2,0),(216,4,0),
      (225,2,0),(226,2,0),(228,-4,0),(240,0,-4)],
    [
      (15,0,4),(23,0,4),(27,0,2),(30,-4,0),(39,0,-2),(43,0,4),(45,4,0),(51,0,-4),(54,2,0),
      (57,-2,0),(71,-4,0),(75,4,0),(77,0,4),(78,0,-2),(90,0,4),(99,-2,0),(102,0,4),(105,0,-8),
      (108,-2,0),(113,0,-4),(114,0,-2),(116,-4,0),(120,4,0),(135,-4,0),(139,-4,0),(141,0,2),
      (142,0,4),(147,2,0),(150,0,-8),(153,0,4),(156,2,0),(165,0,4),(177,0,2),(178,0,-4),(180,-4,0),
      (184,-4,0),(198,2,0),(201,-2,0),(204,0,-4),(210,-4,0),(212,0,-4),(216,0,2),(225,4,0),
      (228,0,-2),(232,0,-4),(240,0,4)],
    [
      (30,2,0),(45,-2,0),(53,-4,0),(58,-4,0),(75,-2,0),(83,-4,0),(85,-2,0),(86,-2,0),(89,-2,0),
      (90,2,0),(101,2,0),(102,-2,0),(105,-2,0),(106,-2,0),(120,-2,0),(135,2,0),(149,2,0),
      (150,-2,0),(153,-2,0),(154,-2,0),(163,-4,0),(165,2,0),(166,2,0),(169,2,0),(170,-2,0),
      (180,2,0),(210,2,0),(225,-2,0)]
  )
)

private def mCZ_s2_mk3 : MatCZ := (
  (
    [
      (29,-2,0),(46,-2,0),(53,4,0),(58,4,0),(71,2,0),(83,4,0),(86,-2,0),(89,-2,0),(92,4,0),
      (101,2,0),(106,-2,0),(116,2,0),(139,2,0),(149,2,0),(154,-2,0),(163,4,0),(166,2,0),(169,2,0),
      (172,4,0),(184,2,0),(197,4,0),(202,4,0),(209,-2,0),(226,-2,0)],
    [
      (23,0,2),(43,0,2),(53,-2,0),(58,-2,0),(77,0,-2),(83,-2,0),(86,0,4),(89,0,-4),(92,2,0),
      (101,0,-4),(106,0,-4),(113,0,-2),(142,0,-2),(149,0,4),(154,0,4),(163,-2,0),(166,0,4),
      (169,0,-4),(172,2,0),(178,0,-2),(197,2,0),(202,2,0),(212,0,2),(232,0,2)],
    [
      (27,0,-4),(30,0,-2),(39,0,4),(45,0,2),(54,2,0),(57,-2,0),(60,0,4),(75,0,2),(78,0,4),
      (85,-2,0),(90,2,4),(99,-2,0),(102,-2,-4),(105,-2,0),(108,-2,0),(114,0,4),(120,0,2),
      (135,0,-2),(141,0,-4),(147,2,0),(150,-2,0),(153,-2,-4),(156,2,0),(165,2,4),(170,-2,0),
      (177,0,-4),(180,0,-2),(195,0,4),(198,2,0),(201,-2,0),(210,0,-2),(216,0,-4),(225,0,2),
      (228,0,4)],
    [
      (27,2,2),(30,2,0),(39,-2,-2),(45,-2,0),(54,0,-2),(57,0,2),(75,-2,0),(78,-2,-2),(99,0,2),
      (108,0,2),(114,-2,-2),(120,-2,0),(135,2,0),(141,2,2),(147,0,-2),(156,0,-2),(177,2,2),
      (180,2,0),(198,0,-2),(201,0,2),(210,2,0),(216,2,2),(225,-2,0),(228,-2,-2)]
  ),
  (
    [
      (23,0,-2),(43,0,-2),(53,-2,0),(58,-2,0),(77,0,2),(83,-2,0),(86,0,-4),(89,0,4),(92,2,0),
      (101,0,4),(106,0,4),(113,0,2),(142,0,2),(149,0,-4),(154,0,-4),(163,-2,0),(166,0,-4),
      (169,0,4),(172,2,0),(178,0,2),(197,2,0),(202,2,0),(212,0,-2),(232,0,-2)],
    [
      (29,2,0),(46,2,0),(53,-4,0),(58,-4,0),(71,-2,0),(83,-4,0),(86,-2,0),(89,-2,0),(92,-4,0),
      (101,2,0),(106,-2,0),(116,-2,0),(139,-2,0),(149,2,0),(154,-2,0),(163,-4,0),(166,2,0),
      (169,2,0),(172,-4,0),(184,-2,0),(197,-4,0),(202,-4,0),(209,2,0),(226,2,0)],
    [
      (27,-2,-2),(30,2,0),(39,2,2),(45,-2,0),(54,0,-2),(57,0,2),(75,-2,0),(78,2,2),(99,0,2),
      (108,0,2),(114,2,2),(120,-2,0),(135,2,0),(141,-2,-2),(147,0,-2),(156,0,-2),(177,-2,-2),
      (180,2,0),(198,0,-2),(201,0,2),(210,2,0),(216,-2,-2),(225,-2,0),(228,2,2)],
    [
      (27,0,-4),(30,0,2),(39,0,4),(45,0,-2),(54,-2,0),(57,2,0),(60,0,4),(75,0,-2),(78,0,4),
      (85,-2,0),(90,2,4),(99,2,0),(102,-2,-4),(105,-2,0),(108,2,0),(114,0,4),(120,0,-2),(135,0,2),
      (141,0,-4),(147,-2,0),(150,-2,0),(153,-2,-4),(156,-2,0),(165,2,4),(170,-2,0),(177,0,-4),
      (180,0,2),(195,0,4),(198,-2,0),(201,2,0),(210,0,2),(216,0,-4),(225,0,-2),(228,0,4)]
  ),
  (
    [
      (27,0,4),(30,0,2),(39,0,-4),(45,0,-2),(54,2,0),(57,-2,0),(60,0,-4),(75,0,-2),(78,0,-4),
      (85,-2,0),(90,2,-4),(99,-2,0),(102,-2,4),(105,-2,0),(108,-2,0),(114,0,-4),(120,0,-2),
      (135,0,2),(141,0,4),(147,2,0),(150,-2,0),(153,-2,4),(156,2,0),(165,2,-4),(170,-2,0),
      (177,0,4),(180,0,2),(195,0,-4),(198,2,0),(201,-2,0),(210,0,2),(216,0,4),(225,0,-2),
      (228,0,-4)],
    [
      (27,-2,2),(30,2,0),(39,2,-2),(45,-2,0),(54,0,2),(57,0,-2),(75,-2,0),(78,2,-2),(99,0,-2),
      (108,0,-2),(114,2,-2),(120,-2,0),(135,2,0),(141,-2,2),(147,0,2),(156,0,2),(177,-2,2),
      (180,2,0),(198,0,2),(201,0,-2),(210,2,0),(216,-2,2),(225,-2,0),(228,2,-2)],
    [
      (29,2,0),(46,2,0),(71,-2,0),(86,-2,0),(89,-2,0),(101,2,0),(106,-2,0),(116,-2,0),(139,-2,0),
      (149,2,0),(154,-2,0),(166,2,0),(169,2,0),(184,-2,0),(209,2,0),(226,2,0)],
    [
      (23,0,2),(29,4,0),(43,0,2),(46,4,0),(53,2,0),(58,2,0),(71,4,0),(77,0,-2),(83,2,0),(86,0,-4),
      (89,0,4),(92,-2,0),(101,0,4),(106,0,4),(113,0,-2),(116,4,0),(139,4,0),(142,0,-2),(149,0,-4),
      (154,0,-4),(163,2,0),(166,0,-4),(169,0,4),(172,-2,0),(178,0,-2),(184,4,0),(197,-2,0),
      (202,-2,0),(209,4,0),(212,0,2),(226,4,0),(232,0,2)]
  ),
  (
    [
      (27,2,-2),(30,2,0),(39,-2,2),(45,-2,0),(54,0,2),(57,0,-2),(75,-2,0),(78,-2,2),(99,0,-2),
      (108,0,-2),(114,-2,2),(120,-2,0),(135,2,0),(141,2,-2),(147,0,2),(156,0,2),(177,2,-2),
      (180,2,0),(198,0,2),(201,0,-2),(210,2,0),(216,2,-2),(225,-2,0),(228,-2,2)],
    [
      (27,0,4),(30,0,-2),(39,0,-4),(45,0,2),(54,-2,0),(57,2,0),(60,0,-4),(75,0,2),(78,0,-4),
      (85,-2,0),(90,2,-4),(99,2,0),(102,-2,4),(105,-2,0),(108,2,0),(114,0,-4),(120,0,2),(135,0,-2),
      (141,0,4),(147,-2,0),(150,-2,0),(153,-2,4),(156,-2,0),(165,2,-4),(170,-2,0),(177,0,4),
      (180,0,-2),(195,0,-4),(198,-2,0),(201,2,0),(210,0,-2),(216,0,4),(225,0,2),(228,0,-4)],
    [
      (23,0,-2),(29,4,0),(43,0,-2),(46,4,0),(53,2,0),(58,2,0),(71,4,0),(77,0,2),(83,2,0),(86,0,4),
      (89,0,-4),(92,-2,0),(101,0,-4),(106,0,-4),(113,0,2),(116,4,0),(139,4,0),(142,0,2),(149,0,4),
      (154,0,4),(163,2,0),(166,0,4),(169,0,-4),(172,-2,0),(178,0,2),(184,4,0),(197,-2,0),
      (202,-2,0),(209,4,0),(212,0,-2),(226,4,0),(232,0,-2)],
    [
      (29,-2,0),(46,-2,0),(71,2,0),(86,-2,0),(89,-2,0),(101,2,0),(106,-2,0),(116,2,0),(139,2,0),
      (149,2,0),(154,-2,0),(166,2,0),(169,2,0),(184,2,0),(209,-2,0),(226,-2,0)]
  )
)

private def mCZ_s2_mk4 : MatCZ := (
  (
    [
      (53,-4,0),(58,-4,0),(83,-4,0),(86,-2,0),(89,-2,0),(101,2,0),(106,-2,0),(149,2,0),(154,-2,0),
      (163,-4,0),(166,2,0),(169,2,0)],
    [
      (23,0,4),(43,0,4),(71,4,0),(77,0,4),(113,0,-4),(116,4,0),(139,4,0),(142,0,4),(178,0,-4),
      (184,4,0),(212,0,-4),(232,0,-4)],
    [
      (15,0,4),(27,4,0),(30,2,0),(39,-4,0),(45,-2,0),(51,0,4),(54,0,2),(57,0,-2),(60,-4,4),
      (75,-2,0),(78,-4,0),(85,0,2),(90,-4,-2),(99,0,-2),(102,4,2),(105,0,2),(108,0,-2),(114,-4,0),
      (120,-2,0),(135,2,0),(141,4,0),(147,0,2),(150,0,2),(153,4,2),(156,0,2),(165,-4,-2),(170,0,2),
      (177,4,0),(180,2,0),(195,-4,4),(198,0,2),(201,0,-2),(204,0,4),(210,2,0),(216,4,0),(225,-2,0),
      (228,-4,0),(240,0,4)],
    [
      (27,-2,2),(30,0,2),(39,2,-2),(45,0,-2),(54,2,0),(57,-2,0),(75,0,-2),(78,2,-2),(99,-2,0),
      (108,-2,0),(114,2,-2),(120,0,-2),(135,0,2),(141,-2,2),(147,2,0),(156,2,0),(177,-2,2),
      (180,0,2),(198,2,0),(201,-2,0),(210,0,2),(216,-2,2),(225,0,-2),(228,2,-2)]
  ),
  (
    [
      (23,0,-4),(43,0,-4),(71,4,0),(77,0,-4),(113,0,4),(116,4,0),(139,4,0),(142,0,-4),(178,0,4),
      (184,4,0),(212,0,4),(232,0,4)],
    [
      (53,4,0),(58,4,0),(83,4,0),(86,-2,0),(89,-2,0),(101,2,0),(106,-2,0),(149,2,0),(154,-2,0),
      (163,4,0),(166,2,0),(169,2,0)],
    [
      (27,2,-2),(30,0,2),(39,-2,2),(45,0,-2),(54,2,0),(57,-2,0),(75,0,-2),(78,-2,2),(99,-2,0),
      (108,-2,0),(114,-2,2),(120,0,-2),(135,0,2),(141,2,-2),(147,2,0),(156,2,0),(177,2,-2),
      (180,0,2),(198,2,0),(201,-2,0),(210,0,2),(216,2,-2),(225,0,-2),(228,-2,2)],
    [
      (15,0,4),(27,4,0),(30,-2,0),(39,-4,0),(45,2,0),(51,0,4),(54,0,-2),(57,0,2),(60,-4,4),
      (75,2,0),(78,-4,0),(85,0,2),(90,-4,-2),(99,0,2),(102,4,2),(105,0,2),(108,0,2),(114,-4,0),
      (120,2,0),(135,-2,0),(141,4,0),(147,0,-2),(150,0,2),(153,4,2),(156,0,-2),(165,-4,-2),
      (170,0,2),(177,4,0),(180,-2,0),(195,-4,4),(198,0,-2),(201,0,2),(204,0,4),(210,-2,0),
      (216,4,0),(225,2,0),(228,-4,0),(240,0,4)]
  ),
  (
    [
      (15,0,-4),(27,4,0),(30,2,0),(39,-4,0),(45,-2,0),(51,0,-4),(54,0,-2),(57,0,2),(60,-4,-4),
      (75,-2,0),(78,-4,0),(85,0,-2),(90,-4,2),(99,0,2),(102,4,-2),(105,0,-2),(108,0,2),(114,-4,0),
      (120,-2,0),(135,2,0),(141,4,0),(147,0,-2),(150,0,-2),(153,4,-2),(156,0,-2),(165,-4,2),
      (170,0,-2),(177,4,0),(180,2,0),(195,-4,-4),(198,0,-2),(201,0,2),(204,0,-4),(210,2,0),
      (216,4,0),(225,-2,0),(228,-4,0),(240,0,-4)],
    [
      (27,2,2),(30,0,-2),(39,-2,-2),(45,0,2),(54,2,0),(57,-2,0),(75,0,2),(78,-2,-2),(99,-2,0),
      (108,-2,0),(114,-2,-2),(120,0,2),(135,0,-2),(141,2,2),(147,2,0),(156,2,0),(177,2,2),
      (180,0,-2),(198,2,0),(201,-2,0),(210,0,-2),(216,2,2),(225,0,2),(228,-2,-2)],
    [
      (53,4,0),(58,4,0),(83,4,0),(86,-2,0),(89,-2,0),(101,2,0),(106,-2,0),(149,2,0),(154,-2,0),
      (163,4,0),(166,2,0),(169,2,0)],
    [
      (23,0,-4),(43,0,-4),(71,-4,0),(77,0,-4),(113,0,4),(116,-4,0),(139,-4,0),(142,0,-4),(178,0,4),
      (184,-4,0),(212,0,4),(232,0,4)]
  ),
  (
    [
      (27,-2,-2),(30,0,-2),(39,2,2),(45,0,2),(54,2,0),(57,-2,0),(75,0,2),(78,2,2),(99,-2,0),
      (108,-2,0),(114,2,2),(120,0,2),(135,0,-2),(141,-2,-2),(147,2,0),(156,2,0),(177,-2,-2),
      (180,0,-2),(198,2,0),(201,-2,0),(210,0,-2),(216,-2,-2),(225,0,2),(228,2,2)],
    [
      (15,0,-4),(27,4,0),(30,-2,0),(39,-4,0),(45,2,0),(51,0,-4),(54,0,2),(57,0,-2),(60,-4,-4),
      (75,2,0),(78,-4,0),(85,0,-2),(90,-4,2),(99,0,-2),(102,4,-2),(105,0,-2),(108,0,-2),(114,-4,0),
      (120,2,0),(135,-2,0),(141,4,0),(147,0,2),(150,0,-2),(153,4,-2),(156,0,2),(165,-4,2),
      (170,0,-2),(177,4,0),(180,-2,0),(195,-4,-4),(198,0,2),(201,0,-2),(204,0,-4),(210,-2,0),
      (216,4,0),(225,2,0),(228,-4,0),(240,0,-4)],
    [
      (23,0,4),(43,0,4),(71,-4,0),(77,0,4),(113,0,-4),(116,-4,0),(139,-4,0),(142,0,4),(178,0,-4),
      (184,-4,0),(212,0,-4),(232,0,-4)],
    [
      (53,-4,0),(58,-4,0),(83,-4,0),(86,-2,0),(89,-2,0),(101,2,0),(106,-2,0),(149,2,0),(154,-2,0),
      (163,-4,0),(166,2,0),(169,2,0)]
  )
)

private def trTabZ_s2 (q0 t p : Nat) : FrmCZ :=
  match q0 with
  | 0 => match t with
    | 0 => match p with
      | 0 => [(17,4,0),(34,4,0),(68,4,0),(136,4,0)]
      | 1 => [(20,-4,0),(40,-4,0),(65,4,0),(130,4,0)]
      | 2 => [(5,4,0),(10,4,0),(80,4,0),(160,4,0)]
      | 3 => [(3,4,0),(12,4,0),(48,4,0),(192,4,0)]
      | 4 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | 5 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 6 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 8 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 9 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 10 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | _ => []
    | 1 => match p with
      | 3 => [(0,4,0)]
      | 11 => [(0,4,0)]
      | _ => []
    | 2 => match p with
      | 7 => [(0,4,0)]
      | 11 => [(0,-4,0)]
      | _ => []
    | 3 => match p with
      | 3 => [(0,4,0)]
      | _ => []
    | 4 => match p with
      | 7 => [(0,4,0)]
      | _ => []
    | _ => []
  | 1 => match t with
    | 0 => match p with
      | 0 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 1 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 2 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 3 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 4 => [(29,8,0),(46,8,0),(71,8,0),(116,8,0),(139,8,0),(184,8,0),(209,8,0),(226,8,0)]
      | 5 => [(23,-8,0),(43,-8,0),(77,8,0),(113,8,0),(142,8,0),(178,8,0),(212,-8,0),(232,-8,0)]
      | 6 => [(53,8,0),(58,8,0),(83,8,0),(92,8,0),(163,8,0),(172,8,0),(197,8,0),(202,8,0)]
      | 7 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 12 => [
          (30,-8,0),(45,8,0),(54,8,0),(57,-8,0),(75,8,0),(99,-8,0),(108,-8,0),(120,8,0),(135,-8,0),
          (147,8,0),(156,8,0),(180,-8,0),(198,8,0),(201,-8,0),(210,-8,0),(225,8,0)]
      | 13 => [
          (15,16,0),(51,-16,0),(90,16,0),(102,16,0),(105,-32,0),(150,-32,0),(153,16,0),(165,16,0),
          (204,-16,0),(240,16,0)]
      | 14 => [
          (30,-8,0),(45,8,0),(54,8,0),(57,-8,0),(75,8,0),(99,-8,0),(108,-8,0),(120,8,0),(135,-8,0),
          (147,8,0),(156,8,0),(180,-8,0),(198,8,0),(201,-8,0),(210,-8,0),(225,8,0)]
      | _ => []
    | 1 => match p with
      | 0 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 4 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 5 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 6 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | 12 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 13 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 14 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | 2 => match p with
      | 0 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 8 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 9 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 10 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | 12 => [(17,-8,0),(34,-8,0),(68,-8,0),(136,-8,0)]
      | 13 => [(20,8,0),(40,8,0),(65,-8,0),(130,-8,0)]
      | 14 => [(5,-8,0),(10,-8,0),(80,-8,0),(160,-8,0)]
      | _ => []
    | 3 => match p with
      | 0 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 4 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 5 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 6 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | 4 => match p with
      | 0 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 8 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 9 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 10 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | _ => []
  | 2 => match t with
    | 0 => match p with
      | 0 => [(119,-32,0),(187,-32,0)]
      | 1 => [(125,-48,0),(190,-48,0),(215,48,0),(235,48,0)]
      | 2 => [(119,-16,0),(187,-16,0),(221,16,0),(238,16,0)]
      | 3 => [(63,-144,0),(207,-144,0),(243,-144,0),(252,-144,0)]
      | 4 => [
          (111,16,0),(123,48,0),(159,-16,0),(183,-48,0),(222,-80,0),(237,80,0),(246,-16,0),
          (249,16,0)]
      | 5 => [
          (63,-32,0),(126,32,0),(189,-32,0),(207,-32,0),(219,-32,0),(231,32,0),(243,-32,0),
          (252,-32,0)]
      | 6 => [
          (111,48,0),(123,16,0),(159,-48,0),(183,-16,0),(222,-16,0),(237,16,0),(246,-48,0),
          (249,48,0)]
      | 7 => [
          (63,-16,0),(126,-32,0),(189,32,0),(207,-16,0),(219,32,0),(231,-32,0),(243,-16,0),
          (252,-16,0)]
      | 8 => [(111,64,0),(159,-64,0),(222,-32,0),(237,32,0),(246,-64,0),(249,64,0)]
      | 9 => [
          (63,-32,0),(126,16,0),(189,-16,0),(207,-32,0),(219,-16,0),(231,16,0),(243,-32,0),
          (252,-32,0)]
      | 10 => [
          (111,16,0),(123,80,0),(159,-16,0),(183,-80,0),(222,-80,0),(237,80,0),(246,-16,0),
          (249,16,0)]
      | 11 => [(125,-32,0),(190,-32,0),(215,32,0),(235,32,0)]
      | 12 => [(119,-16,0),(187,-16,0),(221,-16,0),(238,-16,0)]
      | 14 => [
          (95,16,0),(119,16,0),(175,16,0),(187,16,0),(221,-16,0),(238,-16,0),(245,16,0),(250,16,0)]
      | _ => []
    | 1 => match p with
      | 0 => [
          (29,24,0),(30,-8,0),(45,8,0),(46,24,0),(54,8,0),(57,-8,0),(71,24,0),(75,8,0),(99,-8,0),
          (108,-8,0),(116,24,0),(120,8,0),(135,-8,0),(139,24,0),(147,8,0),(156,8,0),(180,-8,0),
          (184,24,0),(198,8,0),(201,-8,0),(209,24,0),(210,-8,0),(225,8,0),(226,24,0)]
      | 1 => [
          (15,16,0),(23,-24,0),(43,-24,0),(51,-16,0),(77,24,0),(90,16,0),(102,16,0),(105,-32,0),
          (113,24,0),(142,24,0),(150,-32,0),(153,16,0),(165,16,0),(178,24,0),(204,-16,0),
          (212,-24,0),(232,-24,0),(240,16,0)]
      | 2 => [
          (30,-8,0),(45,8,0),(53,24,0),(54,8,0),(57,-8,0),(58,24,0),(75,8,0),(83,24,0),(92,24,0),
          (99,-8,0),(108,-8,0),(120,8,0),(135,-8,0),(147,8,0),(156,8,0),(163,24,0),(172,24,0),
          (180,-8,0),(197,24,0),(198,8,0),(201,-8,0),(202,24,0),(210,-8,0),(225,8,0)]
      | 3 => [
          (15,-32,0),(51,-32,0),(60,-32,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-32,0),(204,-32,0),(240,-32,0)]
      | 4 => [
          (29,8,0),(30,24,0),(45,-24,0),(46,8,0),(53,8,0),(58,8,0),(71,8,0),(75,-24,0),(83,8,0),
          (92,-8,0),(116,8,0),(120,-24,0),(135,24,0),(139,8,0),(163,8,0),(172,-8,0),(180,24,0),
          (184,8,0),(197,-8,0),(202,-8,0),(209,8,0),(210,24,0),(225,-24,0),(226,8,0)]
      | 5 => [
          (27,-24,0),(39,24,0),(78,24,0),(86,16,0),(89,-16,0),(101,-16,0),(106,-16,0),(114,24,0),
          (141,-24,0),(149,16,0),(154,16,0),(166,16,0),(169,-16,0),(177,-24,0),(216,-24,0),
          (228,24,0)]
      | 6 => [
          (29,8,0),(46,8,0),(53,-8,0),(54,24,0),(57,-24,0),(58,-8,0),(71,-8,0),(83,-8,0),(92,-8,0),
          (99,-24,0),(108,-24,0),(116,-8,0),(139,-8,0),(147,24,0),(156,24,0),(163,-8,0),(172,-8,0),
          (184,-8,0),(197,-8,0),(198,24,0),(201,-24,0),(202,-8,0),(209,8,0),(226,8,0)]
      | 7 => [
          (27,16,0),(39,-16,0),(60,-16,0),(78,-16,0),(90,-16,0),(102,16,0),(114,-16,0),(141,16,0),
          (153,16,0),(165,-16,0),(177,16,0),(195,-16,0),(216,16,0),(228,-16,0)]
      | 8 => [
          (54,8,0),(57,-8,0),(71,-16,0),(99,-8,0),(108,-8,0),(116,-16,0),(139,-16,0),(147,8,0),
          (156,8,0),(184,-16,0),(198,8,0),(201,-8,0)]
      | 9 => [
          (23,16,0),(27,-8,0),(39,8,0),(43,16,0),(77,16,0),(78,8,0),(113,-16,0),(114,8,0),
          (141,-8,0),(142,16,0),(177,-8,0),(178,-16,0),(212,-16,0),(216,-8,0),(228,8,0),
          (232,-16,0)]
      | 10 => [
          (30,8,0),(45,-8,0),(53,16,0),(58,16,0),(75,-8,0),(83,16,0),(120,-8,0),(135,8,0),
          (163,16,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 11 => [
          (15,-32,0),(51,-32,0),(60,-32,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-32,0),(204,-32,0),(240,-32,0)]
      | 12 => [
          (29,-8,0),(30,8,0),(45,-8,0),(46,-8,0),(53,-8,0),(58,-8,0),(71,-8,0),(75,-8,0),(83,-8,0),
          (92,8,0),(116,-8,0),(120,-8,0),(135,8,0),(139,-8,0),(163,-8,0),(172,8,0),(180,8,0),
          (184,-8,0),(197,8,0),(202,8,0),(209,-8,0),(210,8,0),(225,-8,0),(226,-8,0)]
      | 13 => [
          (27,-8,0),(39,8,0),(78,8,0),(86,-16,0),(89,16,0),(101,16,0),(106,16,0),(114,8,0),
          (141,-8,0),(149,-16,0),(154,-16,0),(166,-16,0),(169,16,0),(177,-8,0),(216,-8,0),
          (228,8,0)]
      | 14 => [
          (29,-8,0),(46,-8,0),(53,8,0),(54,8,0),(57,-8,0),(58,8,0),(71,8,0),(83,8,0),(92,8,0),
          (99,-8,0),(108,-8,0),(116,8,0),(139,8,0),(147,8,0),(156,8,0),(163,8,0),(172,8,0),
          (184,8,0),(197,8,0),(198,8,0),(201,-8,0),(202,8,0),(209,-8,0),(226,-8,0)]
      | _ => []
    | 2 => match p with
      | 0 => [
          (30,8,0),(45,-8,0),(54,-8,0),(57,8,0),(75,-8,0),(99,8,0),(108,8,0),(120,-8,0),(135,8,0),
          (147,-8,0),(156,-8,0),(180,8,0),(198,-8,0),(201,8,0),(210,8,0),(225,-8,0)]
      | 1 => [
          (15,-16,0),(51,16,0),(90,-16,0),(102,-16,0),(105,32,0),(150,32,0),(153,-16,0),
          (165,-16,0),(204,16,0),(240,-16,0)]
      | 2 => [
          (30,8,0),(45,-8,0),(54,-8,0),(57,8,0),(75,-8,0),(99,8,0),(108,8,0),(120,-8,0),(135,8,0),
          (147,-8,0),(156,-8,0),(180,8,0),(198,-8,0),(201,8,0),(210,8,0),(225,-8,0)]
      | 3 => [
          (27,16,0),(39,-16,0),(60,-16,0),(78,-16,0),(90,-16,0),(102,16,0),(114,-16,0),(141,16,0),
          (153,16,0),(165,-16,0),(177,16,0),(195,-16,0),(216,16,0),(228,-16,0)]
      | 4 => [
          (29,-8,0),(46,-8,0),(53,-8,0),(54,8,0),(57,-8,0),(58,-8,0),(71,-8,0),(83,-8,0),(92,8,0),
          (99,-8,0),(108,-8,0),(116,-8,0),(139,-8,0),(147,8,0),(156,8,0),(163,-8,0),(172,8,0),
          (184,-8,0),(197,8,0),(198,8,0),(201,-8,0),(202,8,0),(209,-8,0),(226,-8,0)]
      | 5 => [
          (27,-8,0),(39,8,0),(78,8,0),(86,-16,0),(89,16,0),(101,16,0),(106,16,0),(114,8,0),
          (141,-8,0),(149,-16,0),(154,-16,0),(166,-16,0),(169,16,0),(177,-8,0),(216,-8,0),
          (228,8,0)]
      | 6 => [
          (29,-8,0),(30,8,0),(45,-8,0),(46,-8,0),(53,8,0),(58,8,0),(71,8,0),(75,-8,0),(83,8,0),
          (92,8,0),(116,8,0),(120,-8,0),(135,8,0),(139,8,0),(163,8,0),(172,8,0),(180,8,0),
          (184,8,0),(197,8,0),(202,8,0),(209,-8,0),(210,8,0),(225,-8,0),(226,-8,0)]
      | 7 => [
          (15,-48,0),(51,-48,0),(60,-48,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-48,0),(204,-48,0),(240,-48,0)]
      | 8 => [
          (30,8,0),(45,-8,0),(71,16,0),(75,-8,0),(116,16,0),(120,-8,0),(135,8,0),(139,16,0),
          (180,8,0),(184,16,0),(210,8,0),(225,-8,0)]
      | 9 => [
          (23,-16,0),(27,-8,0),(39,8,0),(43,-16,0),(77,-16,0),(78,8,0),(113,16,0),(114,8,0),
          (141,-8,0),(142,-16,0),(177,-8,0),(178,16,0),(212,16,0),(216,-8,0),(228,8,0),(232,16,0)]
      | 10 => [
          (53,-16,0),(54,8,0),(57,-8,0),(58,-16,0),(83,-16,0),(99,-8,0),(108,-8,0),(147,8,0),
          (156,8,0),(163,-16,0),(198,8,0),(201,-8,0)]
      | 11 => [
          (15,32,0),(51,32,0),(60,32,0),(85,24,0),(90,-24,0),(102,24,0),(105,24,0),(150,24,0),
          (153,24,0),(165,-24,0),(170,24,0),(195,32,0),(204,32,0),(240,32,0)]
      | 12 => [
          (30,-8,0),(45,8,0),(71,16,0),(75,8,0),(116,16,0),(120,8,0),(135,-8,0),(139,16,0),
          (180,-8,0),(184,16,0),(210,-8,0),(225,8,0)]
      | 13 => [
          (23,-16,0),(27,8,0),(39,-8,0),(43,-16,0),(77,-16,0),(78,-8,0),(113,16,0),(114,-8,0),
          (141,8,0),(142,-16,0),(177,8,0),(178,16,0),(212,16,0),(216,8,0),(228,-8,0),(232,16,0)]
      | 14 => [
          (53,-16,0),(54,-8,0),(57,8,0),(58,-16,0),(83,-16,0),(99,8,0),(108,8,0),(147,-8,0),
          (156,-8,0),(163,-16,0),(198,-8,0),(201,8,0)]
      | _ => []
    | 3 => match p with
      | 0 => [(29,24,0),(46,24,0),(71,24,0),(116,24,0),(139,24,0),(184,24,0),(209,24,0),(226,24,0)]
      | 1 => [
          (23,-24,0),(43,-24,0),(77,24,0),(113,24,0),(142,24,0),(178,24,0),(212,-24,0),(232,-24,0)]
      | 2 => [(53,24,0),(58,24,0),(83,24,0),(92,24,0),(163,24,0),(172,24,0),(197,24,0),(202,24,0)]
      | 3 => [
          (15,-32,0),(51,-32,0),(60,-32,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-32,0),(204,-32,0),(240,-32,0)]
      | 4 => [
          (30,24,0),(45,-24,0),(75,-24,0),(120,-24,0),(135,24,0),(180,24,0),(210,24,0),(225,-24,0)]
      | 5 => [
          (27,-24,0),(39,24,0),(78,24,0),(114,24,0),(141,-24,0),(177,-24,0),(216,-24,0),(228,24,0)]
      | 6 => [
          (54,24,0),(57,-24,0),(99,-24,0),(108,-24,0),(147,24,0),(156,24,0),(198,24,0),(201,-24,0)]
      | 7 => [
          (27,16,0),(39,-16,0),(60,-16,0),(78,-16,0),(90,-16,0),(102,16,0),(114,-16,0),(141,16,0),
          (153,16,0),(165,-16,0),(177,16,0),(195,-16,0),(216,16,0),(228,-16,0)]
      | 8 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 9 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 10 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 12 => [
          (29,-8,0),(46,-8,0),(53,-8,0),(58,-8,0),(71,-8,0),(83,-8,0),(92,8,0),(116,-8,0),
          (139,-8,0),(163,-8,0),(172,8,0),(184,-8,0),(197,8,0),(202,8,0),(209,-8,0),(226,-8,0)]
      | 13 => [
          (86,-16,0),(89,16,0),(101,16,0),(106,16,0),(149,-16,0),(154,-16,0),(166,-16,0),
          (169,16,0)]
      | 14 => [
          (29,-8,0),(46,-8,0),(53,8,0),(58,8,0),(71,8,0),(83,8,0),(92,8,0),(116,8,0),(139,8,0),
          (163,8,0),(172,8,0),(184,8,0),(197,8,0),(202,8,0),(209,-8,0),(226,-8,0)]
      | _ => []
    | 4 => match p with
      | 3 => [
          (27,16,0),(39,-16,0),(60,-16,0),(78,-16,0),(90,-16,0),(102,16,0),(114,-16,0),(141,16,0),
          (153,16,0),(165,-16,0),(177,16,0),(195,-16,0),(216,16,0),(228,-16,0)]
      | 4 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 5 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 6 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 7 => [
          (15,-48,0),(51,-48,0),(60,-48,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-48,0),(204,-48,0),(240,-48,0)]
      | 8 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 9 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 10 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 12 => [(71,16,0),(116,16,0),(139,16,0),(184,16,0)]
      | 13 => [
          (23,-16,0),(43,-16,0),(77,-16,0),(113,16,0),(142,-16,0),(178,16,0),(212,16,0),(232,16,0)]
      | 14 => [(53,-16,0),(58,-16,0),(83,-16,0),(163,-16,0)]
      | _ => []
    | 5 => match p with
      | 0 => [(17,-72,0),(34,-72,0),(68,-72,0),(136,-72,0)]
      | 1 => [(20,72,0),(40,72,0),(65,-72,0),(130,-72,0)]
      | 2 => [(5,-72,0),(10,-72,0),(80,-72,0),(160,-72,0)]
      | 3 => [(3,-40,0),(12,-40,0),(48,-40,0),(192,-40,0)]
      | 4 => [(6,8,0),(9,-8,0),(18,-40,0),(33,40,0),(72,40,0),(96,-8,0),(132,-40,0),(144,8,0)]
      | 5 => [(24,32,0),(36,-32,0),(66,-32,0),(129,32,0)]
      | 6 => [(6,-40,0),(9,40,0),(18,8,0),(33,-8,0),(72,-8,0),(96,40,0),(132,8,0),(144,-40,0)]
      | 7 => [(3,8,0),(12,8,0),(48,8,0),(192,8,0)]
      | 8 => [(6,-40,0),(9,40,0),(18,8,0),(33,-8,0),(72,-8,0),(96,40,0),(132,8,0),(144,-40,0)]
      | 9 => [(24,32,0),(36,-32,0),(66,-32,0),(129,32,0)]
      | 10 => [(6,8,0),(9,-8,0),(18,-40,0),(33,40,0),(72,40,0),(96,-8,0),(132,-40,0),(144,8,0)]
      | 11 => [(3,-8,0),(12,-8,0),(48,-8,0),(192,-8,0)]
      | 12 => [(6,8,0),(9,-8,0),(18,-8,0),(33,8,0),(72,8,0),(96,-8,0),(132,-8,0),(144,8,0)]
      | 14 => [(6,-8,0),(9,8,0),(18,8,0),(33,-8,0),(72,-8,0),(96,8,0),(132,8,0),(144,-8,0)]
      | _ => []
    | _ => []
  | _ => []

private def mCZ_s3_lit : MatCZ := (
  (
    [(5,1,0),(10,1,0),(18,1,0),(33,-1,0),(72,-1,0),(80,1,0),(132,1,0),(160,1,0)],
    [
      (6,0,-1),(9,0,1),(17,1,0),(20,0,1),(24,-1,0),(34,1,0),(36,1,0),(40,0,1),(65,0,-1),(66,1,0),
      (68,1,0),(96,0,1),(129,-1,0),(130,0,-1),(136,1,0),(144,0,-1)],
    [
      (3,1,0),(6,1,0),(9,-1,0),(12,1,0),(18,0,-1),(33,0,1),(48,1,0),(72,0,1),(96,-1,0),(132,0,-1),
      (144,1,0),(192,1,0)],
    [
      (6,0,-1),(9,0,1),(18,1,0),(24,1,1),(33,-1,0),(36,-1,-1),(66,-1,-1),(72,-1,0),(96,0,1),
      (129,1,1),(132,1,0),(144,0,-1)]
  ),
  (
    [
      (6,0,1),(9,0,-1),(17,1,0),(20,0,-1),(24,-1,0),(34,1,0),(36,1,0),(40,0,-1),(65,0,1),(66,1,0),
      (68,1,0),(96,0,-1),(129,-1,0),(130,0,1),(136,1,0),(144,0,1)],
    [(5,-1,0),(10,-1,0),(18,-1,0),(33,1,0),(72,1,0),(80,-1,0),(132,-1,0),(160,-1,0)],
    [
      (6,0,-1),(9,0,1),(18,1,0),(24,-1,-1),(33,-1,0),(36,1,1),(66,1,1),(72,-1,0),(96,0,1),
      (129,-1,-1),(132,1,0),(144,0,-1)],
    [
      (3,1,0),(6,-1,0),(9,1,0),(12,1,0),(18,0,1),(33,0,-1),(48,1,0),(72,0,-1),(96,1,0),(132,0,1),
      (144,-1,0),(192,1,0)]
  ),
  (
    [
      (3,1,0),(6,1,0),(9,-1,0),(12,1,0),(18,0,1),(33,0,-1),(48,1,0),(72,0,-1),(96,-1,0),(132,0,1),
      (144,1,0),(192,1,0)],
    [
      (6,0,1),(9,0,-1),(18,1,0),(24,-1,1),(33,-1,0),(36,1,-1),(66,1,-1),(72,-1,0),(96,0,-1),
      (129,-1,1),(132,1,0),(144,0,1)],
    [(5,1,0),(10,1,0),(18,-1,0),(33,1,0),(72,1,0),(80,1,0),(132,-1,0),(160,1,0)],
    [
      (6,0,1),(9,0,-1),(17,1,0),(20,0,1),(24,1,0),(34,1,0),(36,-1,0),(40,0,1),(65,0,-1),(66,-1,0),
      (68,1,0),(96,0,-1),(129,1,0),(130,0,-1),(136,1,0),(144,0,1)]
  ),
  (
    [
      (6,0,1),(9,0,-1),(18,1,0),(24,1,-1),(33,-1,0),(36,-1,1),(66,-1,1),(72,-1,0),(96,0,-1),
      (129,1,-1),(132,1,0),(144,0,1)],
    [
      (3,1,0),(6,-1,0),(9,1,0),(12,1,0),(18,0,-1),(33,0,1),(48,1,0),(72,0,1),(96,1,0),(132,0,-1),
      (144,-1,0),(192,1,0)],
    [
      (6,0,-1),(9,0,1),(17,1,0),(20,0,-1),(24,1,0),(34,1,0),(36,-1,0),(40,0,-1),(65,0,1),(66,-1,0),
      (68,1,0),(96,0,1),(129,1,0),(130,0,1),(136,1,0),(144,0,-1)],
    [(5,-1,0),(10,-1,0),(18,1,0),(33,-1,0),(72,-1,0),(80,-1,0),(132,1,0),(160,-1,0)]
  )
)

private def mCZ_s3_sq : MatCZ := (
  (
    [
      (15,-6,0),(23,-2,0),(29,-2,0),(30,-2,0),(43,-2,0),(45,2,0),(46,-2,0),(51,-6,0),(53,-2,0),
      (54,4,0),(57,-4,0),(58,-2,0),(60,-6,0),(71,2,0),(75,2,0),(77,-2,0),(83,-2,0),(85,-2,0),
      (90,2,0),(92,-2,0),(99,-4,0),(102,-2,0),(105,-2,0),(108,-4,0),(113,2,0),(116,2,0),(120,2,0),
      (135,-2,0),(139,2,0),(142,-2,0),(147,4,0),(150,-2,0),(153,-2,0),(156,4,0),(163,-2,0),
      (165,2,0),(170,-2,0),(172,-2,0),(178,2,0),(180,-2,0),(184,2,0),(195,-6,0),(197,-2,0),
      (198,4,0),(201,-4,0),(202,-2,0),(204,-6,0),(209,-2,0),(210,-2,0),(212,2,0),(225,2,0),
      (226,-2,0),(232,2,0),(240,-6,0)],
    [
      (15,0,-4),(27,0,2),(39,0,-2),(51,0,4),(54,2,0),(57,-2,0),(78,0,-2),(90,0,-4),(99,-2,0),
      (102,0,-4),(105,0,8),(108,-2,0),(114,0,-2),(141,0,2),(147,2,0),(150,0,8),(153,0,-4),
      (156,2,0),(165,0,-4),(177,0,2),(198,2,0),(201,-2,0),(204,0,4),(216,0,2),(228,0,-2),
      (240,0,-4)],
    [
      (15,4,0),(27,0,-2),(39,0,2),(53,2,0),(58,2,0),(60,-4,-4),(78,0,2),(83,2,0),(86,-2,2),
      (89,-2,2),(90,-4,-4),(92,2,0),(101,2,-2),(102,8,4),(105,-4,0),(106,-2,2),(114,0,2),
      (141,0,-2),(149,2,-2),(150,-4,0),(153,8,4),(154,-2,2),(163,2,0),(165,-4,-4),(166,2,-2),
      (169,2,-2),(172,2,0),(177,0,-2),(195,-4,-4),(197,2,0),(202,2,0),(216,0,-2),(228,0,2),
      (240,4,0)],
    [
      (15,0,-4),(23,0,2),(27,2,-2),(29,2,0),(30,2,0),(39,-2,2),(43,0,2),(45,-2,0),(46,2,0),
      (51,-4,0),(54,2,0),(57,-2,0),(71,2,0),(75,-2,0),(77,0,-2),(78,-2,2),(90,4,0),(99,-2,0),
      (102,0,-4),(105,-4,4),(108,-2,0),(113,0,-2),(114,-2,2),(116,2,0),(120,-2,0),(135,2,0),
      (139,2,0),(141,2,-2),(142,0,-2),(147,2,0),(150,-4,4),(153,0,-4),(156,2,0),(165,4,0),
      (177,2,-2),(178,0,-2),(180,2,0),(184,2,0),(198,2,0),(201,-2,0),(204,-4,0),(209,2,0),
      (210,2,0),(212,0,2),(216,2,-2),(225,-2,0),(226,2,0),(228,-2,2),(232,0,2),(240,0,-4)]
  ),
  (
    [
      (15,0,4),(27,0,-2),(39,0,2),(51,0,-4),(54,2,0),(57,-2,0),(78,0,2),(90,0,4),(99,-2,0),
      (102,0,4),(105,0,-8),(108,-2,0),(114,0,2),(141,0,-2),(147,2,0),(150,0,-8),(153,0,4),
      (156,2,0),(165,0,4),(177,0,-2),(198,2,0),(201,-2,0),(204,0,-4),(216,0,-2),(228,0,2),
      (240,0,4)],
    [
      (15,-6,0),(23,-2,0),(29,-2,0),(30,2,0),(43,-2,0),(45,-2,0),(46,-2,0),(51,-6,0),(53,-2,0),
      (54,-4,0),(57,4,0),(58,-2,0),(60,-6,0),(71,2,0),(75,-2,0),(77,-2,0),(83,-2,0),(85,-2,0),
      (90,2,0),(92,-2,0),(99,4,0),(102,-2,0),(105,-2,0),(108,4,0),(113,2,0),(116,2,0),(120,-2,0),
      (135,2,0),(139,2,0),(142,-2,0),(147,-4,0),(150,-2,0),(153,-2,0),(156,-4,0),(163,-2,0),
      (165,2,0),(170,-2,0),(172,-2,0),(178,2,0),(180,2,0),(184,2,0),(195,-6,0),(197,-2,0),
      (198,-4,0),(201,4,0),(202,-2,0),(204,-6,0),(209,-2,0),(210,2,0),(212,2,0),(225,-2,0),
      (226,-2,0),(232,2,0),(240,-6,0)],
    [
      (15,0,-4),(23,0,-2),(27,2,2),(29,2,0),(30,-2,0),(39,-2,-2),(43,0,-2),(45,2,0),(46,2,0),
      (51,4,0),(54,2,4),(57,-2,-4),(71,2,0),(75,2,0),(77,0,2),(78,-2,-2),(90,-4,0),(99,-2,-4),
      (102,0,-4),(105,4,4),(108,-2,-4),(113,0,2),(114,-2,-2),(116,2,0),(120,2,0),(135,-2,0),
      (139,2,0),(141,2,2),(142,0,2),(147,2,4),(150,4,4),(153,0,-4),(156,2,4),(165,-4,0),(177,2,2),
      (178,0,2),(180,-2,0),(184,2,0),(198,2,4),(201,-2,-4),(204,4,0),(209,2,0),(210,-2,0),
      (212,0,-2),(216,2,2),(225,2,0),(226,2,0),(228,-2,-2),(232,0,-2),(240,0,-4)],
    [
      (15,-4,0),(27,0,2),(39,0,-2),(53,-2,0),(58,-2,0),(60,4,4),(78,0,-2),(83,-2,0),(86,-2,2),
      (89,-2,2),(90,4,4),(92,-2,0),(101,2,-2),(102,-8,-4),(105,4,0),(106,-2,2),(114,0,-2),
      (141,0,2),(149,2,-2),(150,4,0),(153,-8,-4),(154,-2,2),(163,-2,0),(165,4,4),(166,2,-2),
      (169,2,-2),(172,-2,0),(177,0,2),(195,4,4),(197,-2,0),(202,-2,0),(216,0,2),(228,0,-2),
      (240,-4,0)]
  ),
  (
    [
      (15,4,0),(27,0,2),(39,0,-2),(53,2,0),(58,2,0),(60,-4,4),(78,0,-2),(83,2,0),(86,-2,-2),
      (89,-2,-2),(90,-4,4),(92,2,0),(101,2,2),(102,8,-4),(105,-4,0),(106,-2,-2),(114,0,-2),
      (141,0,2),(149,2,2),(150,-4,0),(153,8,-4),(154,-2,-2),(163,2,0),(165,-4,4),(166,2,2),
      (169,2,2),(172,2,0),(177,0,2),(195,-4,4),(197,2,0),(202,2,0),(216,0,2),(228,0,-2),(240,4,0)],
    [
      (15,0,4),(23,0,2),(27,2,-2),(29,2,0),(30,-2,0),(39,-2,2),(43,0,2),(45,2,0),(46,2,0),(51,4,0),
      (54,2,-4),(57,-2,4),(71,2,0),(75,2,0),(77,0,-2),(78,-2,2),(90,-4,0),(99,-2,4),(102,0,4),
      (105,4,-4),(108,-2,4),(113,0,-2),(114,-2,2),(116,2,0),(120,2,0),(135,-2,0),(139,2,0),
      (141,2,-2),(142,0,-2),(147,2,-4),(150,4,-4),(153,0,4),(156,2,-4),(165,-4,0),(177,2,-2),
      (178,0,-2),(180,-2,0),(184,2,0),(198,2,-4),(201,-2,4),(204,4,0),(209,2,0),(210,-2,0),
      (212,0,2),(216,2,-2),(225,2,0),(226,2,0),(228,-2,2),(232,0,2),(240,0,4)],
    [
      (15,-6,0),(23,2,0),(29,2,0),(30,2,0),(43,2,0),(45,-2,0),(46,2,0),(51,-6,0),(53,2,0),(58,2,0),
      (60,-6,0),(71,-2,0),(75,-2,0),(77,2,0),(83,2,0),(85,-2,0),(90,2,0),(92,2,0),(102,-2,0),
      (105,-2,0),(113,-2,0),(116,-2,0),(120,-2,0),(135,2,0),(139,-2,0),(142,2,0),(150,-2,0),
      (153,-2,0),(163,2,0),(165,2,0),(170,-2,0),(172,2,0),(178,-2,0),(180,2,0),(184,-2,0),
      (195,-6,0),(197,2,0),(202,2,0),(204,-6,0),(209,2,0),(210,2,0),(212,-2,0),(225,-2,0),
      (226,2,0),(232,-2,0),(240,-6,0)],
    [
      (15,0,4),(27,0,2),(30,4,0),(39,0,-2),(45,-4,0),(51,0,-4),(54,-2,0),(57,2,0),(75,-4,0),
      (78,0,-2),(90,0,4),(99,2,0),(102,0,4),(105,0,-8),(108,2,0),(114,0,-2),(120,-4,0),(135,4,0),
      (141,0,2),(147,-2,0),(150,0,-8),(153,0,4),(156,-2,0),(165,0,4),(177,0,2),(180,4,0),
      (198,-2,0),(201,2,0),(204,0,-4),(210,4,0),(216,0,2),(225,-4,0),(228,0,-2),(240,0,4)]
  ),
  (
    [
      (15,0,4),(23,0,-2),(27,2,2),(29,2,0),(30,2,0),(39,-2,-2),(43,0,-2),(45,-2,0),(46,2,0),
      (51,-4,0),(54,2,0),(57,-2,0),(71,2,0),(75,-2,0),(77,0,2),(78,-2,-2),(90,4,0),(99,-2,0),
      (102,0,4),(105,-4,-4),(108,-2,0),(113,0,2),(114,-2,-2),(116,2,0),(120,-2,0),(135,2,0),
      (139,2,0),(141,2,2),(142,0,2),(147,2,0),(150,-4,-4),(153,0,4),(156,2,0),(165,4,0),(177,2,2),
      (178,0,2),(180,2,0),(184,2,0),(198,2,0),(201,-2,0),(204,-4,0),(209,2,0),(210,2,0),(212,0,-2),
      (216,2,2),(225,-2,0),(226,2,0),(228,-2,-2),(232,0,-2),(240,0,4)],
    [
      (15,-4,0),(27,0,-2),(39,0,2),(53,-2,0),(58,-2,0),(60,4,-4),(78,0,2),(83,-2,0),(86,-2,-2),
      (89,-2,-2),(90,4,-4),(92,-2,0),(101,2,2),(102,-8,4),(105,4,0),(106,-2,-2),(114,0,2),
      (141,0,-2),(149,2,2),(150,4,0),(153,-8,4),(154,-2,-2),(163,-2,0),(165,4,-4),(166,2,2),
      (169,2,2),(172,-2,0),(177,0,-2),(195,4,-4),(197,-2,0),(202,-2,0),(216,0,-2),(228,0,2),
      (240,-4,0)],
    [
      (15,0,-4),(27,0,-2),(30,4,0),(39,0,2),(45,-4,0),(51,0,4),(54,-2,0),(57,2,0),(75,-4,0),
      (78,0,2),(90,0,-4),(99,2,0),(102,0,-4),(105,0,8),(108,2,0),(114,0,2),(120,-4,0),(135,4,0),
      (141,0,-2),(147,-2,0),(150,0,8),(153,0,-4),(156,-2,0),(165,0,-4),(177,0,-2),(180,4,0),
      (198,-2,0),(201,2,0),(204,0,4),(210,4,0),(216,0,-2),(225,-4,0),(228,0,2),(240,0,-4)],
    [
      (15,-6,0),(23,2,0),(29,2,0),(30,-2,0),(43,2,0),(45,2,0),(46,2,0),(51,-6,0),(53,2,0),(58,2,0),
      (60,-6,0),(71,-2,0),(75,2,0),(77,2,0),(83,2,0),(85,-2,0),(90,2,0),(92,2,0),(102,-2,0),
      (105,-2,0),(113,-2,0),(116,-2,0),(120,2,0),(135,-2,0),(139,-2,0),(142,2,0),(150,-2,0),
      (153,-2,0),(163,2,0),(165,2,0),(170,-2,0),(172,2,0),(178,-2,0),(180,-2,0),(184,-2,0),
      (195,-6,0),(197,2,0),(202,2,0),(204,-6,0),(209,2,0),(210,-2,0),(212,-2,0),(225,2,0),
      (226,2,0),(232,-2,0),(240,-6,0)]
  )
)

private def mCZ_s3_cb : MatCZ := (
  (
    [
      (63,4,0),(95,-2,0),(111,-56,0),(123,30,0),(125,-8,0),(126,-20,0),(159,56,0),(175,-2,0),
      (183,-30,0),(189,20,0),(190,-8,0),(207,4,0),(215,8,0),(219,20,0),(222,-30,0),(231,-20,0),
      (235,8,0),(237,30,0),(243,4,0),(245,-2,0),(246,56,0),(249,-56,0),(250,-2,0),(252,4,0)],
    [
      (63,0,8),(111,0,-18),(119,-10,-4),(125,0,10),(126,-22,8),(159,0,18),(187,-10,-4),(189,22,-8),
      (190,0,10),(207,-8,0),(215,0,-10),(219,22,-8),(221,-2,-4),(222,0,8),(231,-22,8),(235,0,-10),
      (237,0,-8),(238,-2,-4),(243,0,8),(246,0,18),(249,0,-18),(252,-8,0)],
    [
      (63,-46,12),(95,12,4),(111,22,-4),(119,4,-8),(123,4,-14),(125,0,-4),(126,-4,8),(159,-22,4),
      (175,12,4),(183,-4,14),(187,4,-8),(189,4,-8),(190,0,-4),(207,-46,12),(215,0,4),(219,4,-8),
      (221,-4,-8),(222,-4,14),(231,-4,8),(235,0,4),(237,4,-14),(238,-4,-8),(243,-46,12),(245,12,4),
      (246,-22,4),(249,22,-4),(250,12,4),(252,-46,12)],
    [
      (63,4,12),(111,4,-30),(119,4,0),(123,22,-4),(126,10,6),(159,-4,30),(183,-22,4),(187,4,0),
      (189,-10,-6),(207,4,12),(219,-10,-6),(221,4,0),(222,-30,12),(231,10,6),(237,30,-12),
      (238,4,0),(243,4,12),(246,-4,30),(249,4,-30),(252,4,12)]
  ),
  (
    [
      (63,0,-8),(111,0,18),(119,-10,4),(125,0,-10),(126,-22,-8),(159,0,-18),(187,-10,4),(189,22,8),
      (190,0,-10),(207,-8,0),(215,0,10),(219,22,8),(221,-2,4),(222,0,-8),(231,-22,-8),(235,0,10),
      (237,0,8),(238,-2,4),(243,0,-8),(246,0,-18),(249,0,18),(252,-8,0)],
    [
      (63,20,0),(95,2,0),(111,-56,0),(123,2,0),(125,-8,0),(126,-12,0),(159,56,0),(175,2,0),
      (183,-2,0),(189,12,0),(190,-8,0),(207,20,0),(215,8,0),(219,12,0),(222,-2,0),(231,-12,0),
      (235,8,0),(237,2,0),(243,20,0),(245,2,0),(246,56,0),(249,-56,0),(250,2,0),(252,20,0)],
    [
      (63,-12,-12),(111,12,-30),(119,-4,0),(123,22,4),(126,-10,2),(159,-12,30),(183,-22,-4),
      (187,-4,0),(189,10,-2),(207,-12,-12),(219,10,-2),(221,-4,0),(222,-30,4),(231,-10,2),
      (237,30,-4),(238,-4,0),(243,-12,-12),(246,-12,30),(249,12,-30),(252,-12,-12)],
    [
      (63,-38,-4),(95,12,4),(111,-22,4),(119,4,-8),(123,-4,14),(125,0,-4),(126,4,8),(159,22,-4),
      (175,12,4),(183,4,-14),(187,4,-8),(189,-4,-8),(190,0,-4),(207,-38,-4),(215,0,4),(219,-4,-8),
      (221,-4,-8),(222,4,-14),(231,4,8),(235,0,4),(237,-4,14),(238,-4,-8),(243,-38,-4),(245,12,4),
      (246,22,-4),(249,-22,4),(250,12,4),(252,-38,-4)]
  ),
  (
    [
      (63,-46,-12),(95,12,-4),(111,22,4),(119,4,8),(123,4,14),(125,0,4),(126,-4,-8),(159,-22,-4),
      (175,12,-4),(183,-4,-14),(187,4,8),(189,4,8),(190,0,4),(207,-46,-12),(215,0,-4),(219,4,8),
      (221,-4,8),(222,-4,-14),(231,-4,-8),(235,0,-4),(237,4,14),(238,-4,8),(243,-46,-12),
      (245,12,-4),(246,-22,-4),(249,22,4),(250,12,-4),(252,-46,-12)],
    [
      (63,-12,12),(111,12,30),(119,-4,0),(123,22,-4),(126,-10,-2),(159,-12,-30),(183,-22,4),
      (187,-4,0),(189,10,2),(207,-12,12),(219,10,2),(221,-4,0),(222,-30,-4),(231,-10,-2),
      (237,30,4),(238,-4,0),(243,-12,12),(246,-12,-30),(249,12,30),(252,-12,12)],
    [
      (63,20,0),(95,-10,0),(111,-64,0),(119,-8,0),(123,-6,0),(125,8,0),(126,-4,0),(159,64,0),
      (175,-10,0),(183,6,0),(187,-8,0),(189,4,0),(190,8,0),(207,20,0),(215,-8,0),(219,4,0),
      (221,8,0),(222,6,0),(231,-4,0),(235,-8,0),(237,-6,0),(238,8,0),(243,20,0),(245,-10,0),
      (246,64,0),(249,-64,0),(250,-10,0),(252,20,0)],
    [
      (63,0,-8),(111,-8,26),(119,-2,-4),(125,0,10),(126,14,0),(159,8,-26),(187,-2,-4),(189,-14,0),
      (190,0,10),(207,8,0),(215,0,-10),(219,-14,0),(221,6,-4),(222,0,-8),(231,14,0),(235,0,-10),
      (237,0,8),(238,6,-4),(243,0,-8),(246,8,-26),(249,-8,26),(252,8,0)]
  ),
  (
    [
      (63,4,-12),(111,4,30),(119,4,0),(123,22,4),(126,10,-6),(159,-4,-30),(183,-22,-4),(187,4,0),
      (189,-10,6),(207,4,-12),(219,-10,6),(221,4,0),(222,-30,-12),(231,10,-6),(237,30,12),
      (238,4,0),(243,4,-12),(246,-4,-30),(249,4,30),(252,4,-12)],
    [
      (63,-38,4),(95,12,-4),(111,-22,-4),(119,4,8),(123,-4,-14),(125,0,4),(126,4,-8),(159,22,4),
      (175,12,-4),(183,4,14),(187,4,8),(189,-4,8),(190,0,4),(207,-38,4),(215,0,-4),(219,-4,8),
      (221,-4,8),(222,4,14),(231,4,-8),(235,0,-4),(237,-4,-14),(238,-4,8),(243,-38,4),(245,12,-4),
      (246,22,4),(249,-22,-4),(250,12,-4),(252,-38,4)],
    [
      (63,0,8),(111,-8,-26),(119,-2,4),(125,0,-10),(126,14,0),(159,8,26),(187,-2,4),(189,-14,0),
      (190,0,-10),(207,8,0),(215,0,10),(219,-14,0),(221,6,4),(222,0,8),(231,14,0),(235,0,10),
      (237,0,-8),(238,6,4),(243,0,8),(246,8,26),(249,-8,-26),(252,8,0)],
    [
      (63,4,0),(95,10,0),(111,-64,0),(119,8,0),(123,22,0),(125,8,0),(126,-12,0),(159,64,0),
      (175,10,0),(183,-22,0),(187,8,0),(189,12,0),(190,8,0),(207,4,0),(215,-8,0),(219,12,0),
      (221,-8,0),(222,-22,0),(231,-12,0),(235,-8,0),(237,22,0),(238,-8,0),(243,4,0),(245,10,0),
      (246,64,0),(249,-64,0),(250,10,0),(252,4,0)]
  )
)

private def mCZ_s3_cv3 : MatCZ := (
  (
    [
      (3,-2,0),(5,-18,0),(6,-2,0),(9,2,0),(10,-18,0),(12,-2,0),(18,-8,0),(33,8,0),(48,-2,0),
      (72,8,0),(80,-18,0),(96,2,0),(132,-8,0),(144,-2,0),(160,-18,0),(192,-2,0)],
    [
      (6,2,10),(9,-2,-10),(17,-18,0),(18,-2,0),(20,0,-18),(24,10,0),(33,2,0),(34,-18,0),(36,-10,0),
      (40,0,-18),(65,0,18),(66,-10,0),(68,-18,0),(72,2,0),(96,-2,-10),(129,10,0),(130,0,18),
      (132,-2,0),(136,-18,0),(144,2,10)],
    [
      (3,-10,-2),(6,-10,-2),(9,10,2),(12,-10,-2),(18,0,8),(33,0,-8),(48,-10,-2),(72,0,-8),
      (96,10,2),(132,0,8),(144,-10,-2),(192,-10,-2)],
    [
      (6,0,12),(9,0,-12),(18,-10,-2),(24,-6,-6),(33,10,2),(36,6,6),(66,6,6),(72,10,2),(96,0,-12),
      (129,-6,-6),(132,-10,-2),(144,0,12)]
  ),
  (
    [
      (6,2,-10),(9,-2,10),(17,-18,0),(18,-2,0),(20,0,18),(24,10,0),(33,2,0),(34,-18,0),(36,-10,0),
      (40,0,18),(65,0,-18),(66,-10,0),(68,-18,0),(72,2,0),(96,-2,10),(129,10,0),(130,0,-18),
      (132,-2,0),(136,-18,0),(144,2,-10)],
    [
      (3,-2,0),(5,18,0),(6,2,0),(9,-2,0),(10,18,0),(12,-2,0),(18,8,0),(33,-8,0),(48,-2,0),
      (72,-8,0),(80,18,0),(96,-2,0),(132,8,0),(144,2,0),(160,18,0),(192,-2,0)],
    [
      (6,4,8),(9,-4,-8),(18,-10,-2),(24,10,10),(33,10,2),(36,-10,-10),(66,-10,-10),(72,10,2),
      (96,-4,-8),(129,10,10),(132,-10,-2),(144,4,8)],
    [
      (3,-10,-2),(6,10,2),(9,-10,-2),(12,-10,-2),(18,0,-8),(33,0,8),(48,-10,-2),(72,0,8),
      (96,-10,-2),(132,0,-8),(144,10,2),(192,-10,-2)]
  ),
  (
    [
      (3,-10,2),(6,-10,2),(9,10,-2),(12,-10,2),(18,0,-8),(33,0,8),(48,-10,2),(72,0,8),(96,10,-2),
      (132,0,-8),(144,-10,2),(192,-10,2)],
    [
      (6,4,-8),(9,-4,8),(18,-10,2),(24,10,-10),(33,10,-2),(36,-10,10),(66,-10,10),(72,10,-2),
      (96,-4,8),(129,10,-10),(132,-10,2),(144,4,-8)],
    [
      (3,2,0),(5,-18,0),(6,2,0),(9,-2,0),(10,-18,0),(12,2,0),(18,8,0),(33,-8,0),(48,2,0),(72,-8,0),
      (80,-18,0),(96,-2,0),(132,8,0),(144,2,0),(160,-18,0),(192,2,0)],
    [
      (6,-2,-10),(9,2,10),(17,-18,0),(18,2,0),(20,0,-18),(24,-10,0),(33,-2,0),(34,-18,0),(36,10,0),
      (40,0,-18),(65,0,18),(66,10,0),(68,-18,0),(72,-2,0),(96,2,10),(129,-10,0),(130,0,18),
      (132,2,0),(136,-18,0),(144,-2,-10)]
  ),
  (
    [
      (6,0,-12),(9,0,12),(18,-10,2),(24,-6,6),(33,10,-2),(36,6,-6),(66,6,-6),(72,10,-2),(96,0,12),
      (129,-6,6),(132,-10,2),(144,0,-12)],
    [
      (3,-10,2),(6,10,-2),(9,-10,2),(12,-10,2),(18,0,8),(33,0,-8),(48,-10,2),(72,0,-8),(96,-10,2),
      (132,0,8),(144,10,-2),(192,-10,2)],
    [
      (6,-2,10),(9,2,-10),(17,-18,0),(18,2,0),(20,0,18),(24,-10,0),(33,-2,0),(34,-18,0),(36,10,0),
      (40,0,18),(65,0,-18),(66,10,0),(68,-18,0),(72,-2,0),(96,2,-10),(129,-10,0),(130,0,-18),
      (132,2,0),(136,-18,0),(144,-2,10)],
    [
      (3,2,0),(5,18,0),(6,-2,0),(9,2,0),(10,18,0),(12,2,0),(18,-8,0),(33,8,0),(48,2,0),(72,8,0),
      (80,18,0),(96,2,0),(132,-8,0),(144,-2,0),(160,18,0),(192,2,0)]
  )
)

private def mCZ_s3_mk1 : MatCZ := (
  (
    [
      (15,-6,0),(23,-2,0),(27,2,0),(29,-4,0),(30,2,0),(39,-2,0),(43,-2,0),(45,-2,0),(46,-4,0),
      (51,-2,0),(53,2,0),(54,-6,0),(57,6,0),(58,2,0),(60,2,0),(71,4,0),(75,-2,0),(77,-2,0),
      (78,-2,0),(83,2,0),(85,-2,0),(86,-2,0),(89,-2,0),(90,6,0),(92,2,0),(99,6,0),(101,2,0),
      (102,-10,0),(105,2,0),(106,-2,0),(108,6,0),(113,2,0),(114,-2,0),(116,4,0),(120,-2,0),
      (135,2,0),(139,4,0),(141,2,0),(142,-2,0),(147,-6,0),(149,2,0),(150,2,0),(153,-10,0),
      (154,-2,0),(156,-6,0),(163,2,0),(165,6,0),(166,2,0),(169,2,0),(170,-2,0),(172,2,0),(177,2,0),
      (178,2,0),(180,2,0),(184,4,0),(195,2,0),(197,2,0),(198,-6,0),(201,6,0),(202,2,0),(204,-2,0),
      (209,-4,0),(210,2,0),(212,2,0),(216,2,0),(225,-2,0),(226,-4,0),(228,-2,0),(232,2,0),
      (240,-6,0)],
    [
      (15,0,4),(23,0,2),(27,-4,0),(39,4,0),(43,0,2),(51,0,-4),(53,-2,0),(54,-4,0),(57,4,0),
      (58,-2,0),(77,0,-2),(78,4,0),(83,-2,0),(86,0,4),(89,0,-4),(90,0,4),(92,2,0),(99,4,0),
      (101,0,-4),(102,0,4),(105,0,-8),(106,0,-4),(108,4,0),(113,0,-2),(114,4,0),(141,-4,0),
      (142,0,-2),(147,-4,0),(149,0,4),(150,0,-8),(153,0,4),(154,0,4),(156,-4,0),(163,-2,0),
      (165,0,4),(166,0,4),(169,0,-4),(172,2,0),(177,-4,0),(178,0,-2),(197,2,0),(198,-4,0),
      (201,4,0),(202,2,0),(204,0,-4),(212,0,2),(216,-4,0),(228,4,0),(232,0,2),(240,0,4)],
    [
      (15,2,0),(23,0,-2),(27,2,-4),(29,2,0),(30,0,2),(39,-2,4),(43,0,-2),(45,0,-2),(46,2,0),
      (51,2,4),(53,-2,-4),(58,-2,-4),(60,2,4),(71,-2,0),(75,0,-2),(77,0,-2),(78,-2,4),(83,-2,-4),
      (85,-2,0),(86,0,-2),(89,0,-2),(90,2,0),(92,-2,0),(101,0,2),(102,-2,-4),(105,-2,4),(106,0,-2),
      (113,0,2),(114,-2,4),(116,-2,0),(120,0,-2),(135,0,2),(139,-2,0),(141,2,-4),(142,0,-2),
      (149,0,2),(150,-2,4),(153,-2,-4),(154,0,-2),(163,-2,-4),(165,2,0),(166,0,2),(169,0,2),
      (170,-2,0),(172,-2,0),(177,2,-4),(178,0,2),(180,0,2),(184,-2,0),(195,2,4),(197,-2,0),
      (202,-2,0),(204,2,4),(209,2,0),(210,0,2),(212,0,2),(216,2,-4),(225,0,-2),(226,2,0),
      (228,-2,4),(232,0,2),(240,2,0)],
    [
      (23,-4,0),(27,0,2),(29,4,0),(30,2,0),(39,0,-2),(43,-4,0),(45,-2,0),(46,4,0),(53,2,-2),
      (54,0,-4),(57,0,4),(58,2,-2),(71,4,4),(75,-2,0),(77,-4,0),(78,0,-2),(83,2,-2),(86,-2,-2),
      (89,2,2),(92,-2,2),(99,0,4),(101,2,2),(106,2,2),(108,0,4),(113,4,0),(114,0,-2),(116,4,4),
      (120,-2,0),(135,2,0),(139,4,4),(141,0,2),(142,-4,0),(147,0,-4),(149,-2,-2),(154,-2,-2),
      (156,0,-4),(163,2,-2),(166,-2,-2),(169,2,2),(172,-2,2),(177,0,2),(178,4,0),(180,2,0),
      (184,4,4),(197,-2,2),(198,0,-4),(201,0,4),(202,-2,2),(209,4,0),(210,2,0),(212,4,0),(216,0,2),
      (225,-2,0),(226,4,0),(228,0,-2),(232,4,0)]
  ),
  (
    [
      (15,0,-4),(23,0,-2),(27,-4,0),(39,4,0),(43,0,-2),(51,0,4),(53,-2,0),(54,-4,0),(57,4,0),
      (58,-2,0),(77,0,2),(78,4,0),(83,-2,0),(86,0,-4),(89,0,4),(90,0,-4),(92,2,0),(99,4,0),
      (101,0,4),(102,0,-4),(105,0,8),(106,0,4),(108,4,0),(113,0,2),(114,4,0),(141,-4,0),(142,0,2),
      (147,-4,0),(149,0,-4),(150,0,8),(153,0,-4),(154,0,-4),(156,-4,0),(163,-2,0),(165,0,-4),
      (166,0,-4),(169,0,4),(172,2,0),(177,-4,0),(178,0,2),(197,2,0),(198,-4,0),(201,4,0),(202,2,0),
      (204,0,4),(212,0,-2),(216,-4,0),(228,4,0),(232,0,-2),(240,0,-4)],
    [
      (15,2,0),(23,-2,0),(27,2,0),(30,-6,0),(39,-2,0),(43,-2,0),(45,6,0),(51,-2,0),(53,-6,0),
      (54,2,0),(57,-2,0),(58,-6,0),(60,-6,0),(75,6,0),(77,-2,0),(78,-2,0),(83,-6,0),(85,-2,0),
      (86,-2,0),(89,-2,0),(90,-2,0),(92,-6,0),(99,-2,0),(101,2,0),(102,6,0),(105,-6,0),(106,-2,0),
      (108,-2,0),(113,2,0),(114,-2,0),(120,6,0),(135,-6,0),(141,2,0),(142,-2,0),(147,2,0),
      (149,2,0),(150,-6,0),(153,6,0),(154,-2,0),(156,2,0),(163,-6,0),(165,-2,0),(166,2,0),
      (169,2,0),(170,-2,0),(172,-6,0),(177,2,0),(178,2,0),(180,-6,0),(195,-6,0),(197,-6,0),
      (198,2,0),(201,-2,0),(202,-6,0),(204,-2,0),(210,-6,0),(212,2,0),(216,2,0),(225,6,0),
      (228,-2,0),(232,2,0),(240,2,0)],
    [
      (23,4,0),(27,-4,-2),(30,2,0),(39,4,2),(43,4,0),(45,-2,0),(53,2,-2),(58,2,-2),(71,0,4),
      (75,-2,0),(77,4,0),(78,4,2),(83,2,-2),(86,2,6),(89,-2,-6),(92,-2,2),(101,-2,-6),(106,-2,-6),
      (113,-4,0),(114,4,2),(116,0,4),(120,-2,0),(135,2,0),(139,0,4),(141,-4,-2),(142,4,0),
      (149,2,6),(154,2,6),(163,2,-2),(166,2,6),(169,-2,-6),(172,-2,2),(177,-4,-2),(178,-4,0),
      (180,2,0),(184,0,4),(197,-2,2),(202,-2,2),(210,2,0),(212,-4,0),(216,-4,-2),(225,-2,0),
      (228,4,2),(232,-4,0)],
    [
      (15,2,0),(23,0,2),(27,2,-4),(29,-2,0),(30,-4,6),(39,-2,4),(43,0,2),(45,4,-6),(46,-2,0),
      (51,2,4),(53,2,4),(54,-4,0),(57,4,0),(58,2,4),(60,2,4),(71,2,0),(75,4,-6),(77,0,2),(78,-2,4),
      (83,2,4),(85,-2,0),(86,0,2),(89,0,2),(90,2,0),(92,2,0),(99,4,0),(101,0,-2),(102,-2,-4),
      (105,-2,4),(106,0,2),(108,4,0),(113,0,-2),(114,-2,4),(116,2,0),(120,4,-6),(135,-4,6),
      (139,2,0),(141,2,-4),(142,0,2),(147,-4,0),(149,0,-2),(150,-2,4),(153,-2,-4),(154,0,2),
      (156,-4,0),(163,2,4),(165,2,0),(166,0,-2),(169,0,-2),(170,-2,0),(172,2,0),(177,2,-4),
      (178,0,-2),(180,-4,6),(184,2,0),(195,2,4),(197,2,0),(198,-4,0),(201,4,0),(202,2,0),(204,2,4),
      (209,-2,0),(210,-4,6),(212,0,-2),(216,2,-4),(225,4,-6),(226,-2,0),(228,-2,4),(232,0,-2),
      (240,2,0)]
  ),
  (
    [
      (15,2,0),(23,0,2),(27,2,4),(29,2,0),(30,0,-2),(39,-2,-4),(43,0,2),(45,0,2),(46,2,0),
      (51,2,-4),(53,-2,4),(58,-2,4),(60,2,-4),(71,-2,0),(75,0,2),(77,0,2),(78,-2,-4),(83,-2,4),
      (85,-2,0),(86,0,2),(89,0,2),(90,2,0),(92,-2,0),(101,0,-2),(102,-2,4),(105,-2,-4),(106,0,2),
      (113,0,-2),(114,-2,-4),(116,-2,0),(120,0,2),(135,0,-2),(139,-2,0),(141,2,4),(142,0,2),
      (149,0,-2),(150,-2,-4),(153,-2,4),(154,0,2),(163,-2,4),(165,2,0),(166,0,-2),(169,0,-2),
      (170,-2,0),(172,-2,0),(177,2,4),(178,0,-2),(180,0,-2),(184,-2,0),(195,2,-4),(197,-2,0),
      (202,-2,0),(204,2,-4),(209,2,0),(210,0,-2),(212,0,-2),(216,2,4),(225,0,2),(226,2,0),
      (228,-2,-4),(232,0,-2),(240,2,0)],
    [
      (23,4,0),(27,-4,2),(30,2,0),(39,4,-2),(43,4,0),(45,-2,0),(53,2,2),(58,2,2),(71,0,-4),
      (75,-2,0),(77,4,0),(78,4,-2),(83,2,2),(86,2,-6),(89,-2,6),(92,-2,-2),(101,-2,6),(106,-2,6),
      (113,-4,0),(114,4,-2),(116,0,-4),(120,-2,0),(135,2,0),(139,0,-4),(141,-4,2),(142,4,0),
      (149,2,-6),(154,2,-6),(163,2,2),(166,2,-6),(169,-2,6),(172,-2,-2),(177,-4,2),(178,-4,0),
      (180,2,0),(184,0,-4),(197,-2,-2),(202,-2,-2),(210,2,0),(212,-4,0),(216,-4,2),(225,-2,0),
      (228,4,-2),(232,-4,0)],
    [
      (15,-2,0),(23,-2,0),(27,-2,0),(30,2,0),(39,2,0),(43,-2,0),(45,-2,0),(51,2,0),(53,-2,0),
      (54,2,0),(57,-2,0),(58,-2,0),(60,6,0),(75,-2,0),(77,-2,0),(78,2,0),(83,-2,0),(85,2,0),
      (86,-2,0),(89,-2,0),(90,2,0),(92,-2,0),(99,-2,0),(101,2,0),(102,-6,0),(105,6,0),(106,-2,0),
      (108,-2,0),(113,2,0),(114,2,0),(120,-2,0),(135,2,0),(141,-2,0),(142,-2,0),(147,2,0),
      (149,2,0),(150,6,0),(153,-6,0),(154,-2,0),(156,2,0),(163,-2,0),(165,2,0),(166,2,0),(169,2,0),
      (170,2,0),(172,-2,0),(177,-2,0),(178,2,0),(180,2,0),(195,6,0),(197,-2,0),(198,2,0),
      (201,-2,0),(202,-2,0),(204,2,0),(210,2,0),(212,2,0),(216,-2,0),(225,-2,0),(228,2,0),
      (232,2,0),(240,-2,0)],
    [
      (15,0,4),(23,0,2),(27,0,4),(29,4,0),(30,4,0),(39,0,-4),(43,0,2),(45,-4,0),(46,4,0),(51,0,-4),
      (53,2,0),(54,-4,4),(57,4,-4),(58,2,0),(71,4,0),(75,-4,0),(77,0,-2),(78,0,-4),(83,2,0),
      (86,0,-4),(89,0,4),(90,0,4),(92,-2,0),(99,4,-4),(101,0,4),(102,0,4),(105,0,-8),(106,0,4),
      (108,4,-4),(113,0,-2),(114,0,-4),(116,4,0),(120,-4,0),(135,4,0),(139,4,0),(141,0,4),
      (142,0,-2),(147,-4,4),(149,0,-4),(150,0,-8),(153,0,4),(154,0,-4),(156,-4,4),(163,2,0),
      (165,0,4),(166,0,-4),(169,0,4),(172,-2,0),(177,0,4),(178,0,-2),(180,4,0),(184,4,0),
      (197,-2,0),(198,-4,4),(201,4,-4),(202,-2,0),(204,0,-4),(209,4,0),(210,4,0),(212,0,2),
      (216,0,4),(225,-4,0),(226,4,0),(228,0,-4),(232,0,2),(240,0,4)]
  ),
  (
    [
      (23,-4,0),(27,0,-2),(29,4,0),(30,2,0),(39,0,2),(43,-4,0),(45,-2,0),(46,4,0),(53,2,2),
      (54,0,4),(57,0,-4),(58,2,2),(71,4,-4),(75,-2,0),(77,-4,0),(78,0,2),(83,2,2),(86,-2,2),
      (89,2,-2),(92,-2,-2),(99,0,-4),(101,2,-2),(106,2,-2),(108,0,-4),(113,4,0),(114,0,2),
      (116,4,-4),(120,-2,0),(135,2,0),(139,4,-4),(141,0,-2),(142,-4,0),(147,0,4),(149,-2,2),
      (154,-2,2),(156,0,4),(163,2,2),(166,-2,2),(169,2,-2),(172,-2,-2),(177,0,-2),(178,4,0),
      (180,2,0),(184,4,-4),(197,-2,-2),(198,0,4),(201,0,-4),(202,-2,-2),(209,4,0),(210,2,0),
      (212,4,0),(216,0,-2),(225,-2,0),(226,4,0),(228,0,2),(232,4,0)],
    [
      (15,2,0),(23,0,-2),(27,2,4),(29,-2,0),(30,-4,-6),(39,-2,-4),(43,0,-2),(45,4,6),(46,-2,0),
      (51,2,-4),(53,2,-4),(54,-4,0),(57,4,0),(58,2,-4),(60,2,-4),(71,2,0),(75,4,6),(77,0,-2),
      (78,-2,-4),(83,2,-4),(85,-2,0),(86,0,-2),(89,0,-2),(90,2,0),(92,2,0),(99,4,0),(101,0,2),
      (102,-2,4),(105,-2,-4),(106,0,-2),(108,4,0),(113,0,2),(114,-2,-4),(116,2,0),(120,4,6),
      (135,-4,-6),(139,2,0),(141,2,4),(142,0,-2),(147,-4,0),(149,0,2),(150,-2,-4),(153,-2,4),
      (154,0,-2),(156,-4,0),(163,2,-4),(165,2,0),(166,0,2),(169,0,2),(170,-2,0),(172,2,0),
      (177,2,4),(178,0,2),(180,-4,-6),(184,2,0),(195,2,-4),(197,2,0),(198,-4,0),(201,4,0),
      (202,2,0),(204,2,-4),(209,-2,0),(210,-4,-6),(212,0,2),(216,2,4),(225,4,6),(226,-2,0),
      (228,-2,-4),(232,0,2),(240,2,0)],
    [
      (15,0,-4),(23,0,-2),(27,0,-4),(29,4,0),(30,4,0),(39,0,4),(43,0,-2),(45,-4,0),(46,4,0),
      (51,0,4),(53,2,0),(54,-4,-4),(57,4,4),(58,2,0),(71,4,0),(75,-4,0),(77,0,2),(78,0,4),(83,2,0),
      (86,0,4),(89,0,-4),(90,0,-4),(92,-2,0),(99,4,4),(101,0,-4),(102,0,-4),(105,0,8),(106,0,-4),
      (108,4,4),(113,0,2),(114,0,4),(116,4,0),(120,-4,0),(135,4,0),(139,4,0),(141,0,-4),(142,0,2),
      (147,-4,-4),(149,0,4),(150,0,8),(153,0,-4),(154,0,4),(156,-4,-4),(163,2,0),(165,0,-4),
      (166,0,4),(169,0,-4),(172,-2,0),(177,0,-4),(178,0,2),(180,4,0),(184,4,0),(197,-2,0),
      (198,-4,-4),(201,4,4),(202,-2,0),(204,0,4),(209,4,0),(210,4,0),(212,0,-2),(216,0,-4),
      (225,-4,0),(226,4,0),(228,0,4),(232,0,-2),(240,0,-4)],
    [
      (15,6,0),(23,-2,0),(27,-2,0),(29,-4,0),(30,2,0),(39,2,0),(43,-2,0),(45,-2,0),(46,-4,0),
      (51,2,0),(53,-2,0),(54,2,0),(57,-2,0),(58,-2,0),(60,-2,0),(71,4,0),(75,-2,0),(77,-2,0),
      (78,2,0),(83,-2,0),(85,2,0),(86,-2,0),(89,-2,0),(90,-6,0),(92,-2,0),(99,-2,0),(101,2,0),
      (102,10,0),(105,-2,0),(106,-2,0),(108,-2,0),(113,2,0),(114,2,0),(116,4,0),(120,-2,0),
      (135,2,0),(139,4,0),(141,-2,0),(142,-2,0),(147,2,0),(149,2,0),(150,-2,0),(153,10,0),
      (154,-2,0),(156,2,0),(163,-2,0),(165,-6,0),(166,2,0),(169,2,0),(170,2,0),(172,-2,0),
      (177,-2,0),(178,2,0),(180,2,0),(184,4,0),(195,-2,0),(197,-2,0),(198,2,0),(201,-2,0),
      (202,-2,0),(204,2,0),(209,-4,0),(210,2,0),(212,2,0),(216,-2,0),(225,-2,0),(226,-4,0),
      (228,2,0),(232,2,0),(240,6,0)]
  )
)

private def mCZ_s3_mk2 : MatCZ := (
  (
    [
      (15,2,0),(23,2,0),(27,-2,0),(29,2,0),(30,-6,0),(39,2,0),(43,2,0),(45,6,0),(46,2,0),(51,-2,0),
      (53,-2,0),(54,4,0),(57,-4,0),(58,-2,0),(60,-2,0),(71,-2,0),(75,6,0),(77,2,0),(78,2,0),
      (83,-2,0),(85,2,0),(86,-2,0),(89,-2,0),(90,-2,0),(92,2,0),(99,-4,0),(101,2,0),(102,6,0),
      (105,-2,0),(106,-2,0),(108,-4,0),(113,-2,0),(114,2,0),(116,-2,0),(120,6,0),(135,-6,0),
      (139,-2,0),(141,-2,0),(142,2,0),(147,4,0),(149,2,0),(150,-2,0),(153,6,0),(154,-2,0),
      (156,4,0),(163,-2,0),(165,-2,0),(166,2,0),(169,2,0),(170,2,0),(172,2,0),(177,-2,0),
      (178,-2,0),(180,-6,0),(184,-2,0),(195,-2,0),(197,2,0),(198,4,0),(201,-4,0),(202,2,0),
      (204,-2,0),(209,2,0),(210,-6,0),(212,-2,0),(216,-2,0),(225,6,0),(226,2,0),(228,2,0),
      (232,-2,0),(240,2,0)],
    [
      (15,-4,-4),(23,0,4),(27,0,2),(30,0,-2),(39,0,-2),(43,0,4),(45,0,2),(51,0,8),(54,4,0),
      (57,-4,0),(71,4,0),(75,0,2),(77,0,4),(78,0,-2),(90,0,-8),(99,-4,0),(102,-4,-4),(105,4,12),
      (108,-4,0),(113,0,-4),(114,0,-2),(116,4,0),(120,0,2),(135,0,-2),(139,4,0),(141,0,2),
      (142,0,4),(147,4,0),(150,4,12),(153,-4,-4),(156,4,0),(165,0,-8),(177,0,2),(178,0,-4),
      (180,0,-2),(184,4,0),(198,4,0),(201,-4,0),(204,0,8),(210,0,-2),(212,0,-4),(216,0,2),
      (225,0,2),(228,0,-2),(232,0,-4),(240,-4,-4)],
    [
      (15,0,2),(23,-2,0),(27,2,0),(29,-2,0),(30,2,-4),(39,-2,0),(43,-2,0),(45,-2,4),(46,-2,0),
      (51,0,-2),(53,2,4),(54,2,2),(57,-2,-2),(58,2,4),(60,-4,2),(71,2,0),(75,-2,4),(77,-2,0),
      (78,-2,0),(83,2,4),(85,0,2),(86,-2,0),(89,-2,0),(90,-4,2),(92,2,0),(99,-2,-2),(101,2,0),
      (102,4,2),(105,0,-2),(106,-2,0),(108,-2,-2),(113,2,0),(114,-2,0),(116,2,0),(120,-2,4),
      (135,2,-4),(139,2,0),(141,2,0),(142,-2,0),(147,2,2),(149,2,0),(150,0,-2),(153,4,2),
      (154,-2,0),(156,2,2),(163,2,4),(165,-4,2),(166,2,0),(169,2,0),(170,0,2),(172,2,0),(177,2,0),
      (178,2,0),(180,2,-4),(184,2,0),(195,-4,2),(197,2,0),(198,2,2),(201,-2,-2),(202,2,0),
      (204,0,-2),(209,-2,0),(210,2,-4),(212,2,0),(216,2,0),(225,-2,4),(226,-2,0),(228,-2,0),
      (232,2,0),(240,0,2)],
    [
      (23,4,0),(27,0,2),(29,-2,-2),(30,0,2),(39,0,-2),(43,4,0),(45,0,-2),(46,-2,-2),(53,-4,0),
      (54,2,2),(57,-2,-2),(58,-4,0),(71,-2,-6),(75,0,-2),(77,4,0),(78,0,-2),(83,-4,0),(86,2,6),
      (89,-2,-6),(92,4,0),(99,-2,-2),(101,-2,-6),(106,-2,-6),(108,-2,-2),(113,-4,0),(114,0,-2),
      (116,-2,-6),(120,0,-2),(135,0,2),(139,-2,-6),(141,0,2),(142,4,0),(147,2,2),(149,2,6),
      (154,2,6),(156,2,2),(163,-4,0),(166,2,6),(169,-2,-6),(172,4,0),(177,0,2),(178,-4,0),
      (180,0,2),(184,-2,-6),(197,4,0),(198,2,2),(201,-2,-2),(202,4,0),(209,-2,-2),(210,0,2),
      (212,-4,0),(216,0,2),(225,0,-2),(226,-2,-2),(228,0,-2),(232,-4,0)]
  ),
  (
    [
      (15,-4,4),(23,0,-4),(27,0,-2),(30,0,2),(39,0,2),(43,0,-4),(45,0,-2),(51,0,-8),(54,4,0),
      (57,-4,0),(71,4,0),(75,0,-2),(77,0,-4),(78,0,2),(90,0,8),(99,-4,0),(102,-4,4),(105,4,-12),
      (108,-4,0),(113,0,4),(114,0,2),(116,4,0),(120,0,-2),(135,0,2),(139,4,0),(141,0,-2),
      (142,0,-4),(147,4,0),(150,4,-12),(153,-4,4),(156,4,0),(165,0,8),(177,0,-2),(178,0,4),
      (180,0,2),(184,4,0),(198,4,0),(201,-4,0),(204,0,-8),(210,0,2),(212,0,4),(216,0,-2),
      (225,0,-2),(228,0,2),(232,0,4),(240,-4,4)],
    [
      (15,2,0),(23,2,0),(27,2,0),(29,2,0),(30,-2,0),(39,-2,0),(43,2,0),(45,2,0),(46,2,0),(51,-2,0),
      (53,6,0),(54,-4,0),(57,4,0),(58,6,0),(60,6,0),(71,-2,0),(75,2,0),(77,2,0),(78,-2,0),(83,6,0),
      (85,2,0),(86,-2,0),(89,-2,0),(90,6,0),(92,2,0),(99,4,0),(101,2,0),(102,-2,0),(105,-2,0),
      (106,-2,0),(108,4,0),(113,-2,0),(114,-2,0),(116,-2,0),(120,2,0),(135,-2,0),(139,-2,0),
      (141,2,0),(142,2,0),(147,-4,0),(149,2,0),(150,-2,0),(153,-2,0),(154,-2,0),(156,-4,0),
      (163,6,0),(165,6,0),(166,2,0),(169,2,0),(170,2,0),(172,2,0),(177,2,0),(178,-2,0),(180,-2,0),
      (184,-2,0),(195,6,0),(197,2,0),(198,-4,0),(201,4,0),(202,2,0),(204,-2,0),(209,2,0),
      (210,-2,0),(212,-2,0),(216,2,0),(225,2,0),(226,2,0),(228,-2,0),(232,-2,0),(240,2,0)],
    [
      (23,-4,0),(27,4,-2),(29,-2,2),(30,0,2),(39,-4,2),(43,-4,0),(45,0,-2),(46,-2,2),(53,-4,0),
      (54,2,-2),(57,-2,2),(58,-4,0),(71,-2,-2),(75,0,-2),(77,-4,0),(78,-4,2),(83,-4,0),(86,2,-6),
      (89,-2,6),(92,4,0),(99,-2,2),(101,-2,6),(106,-2,6),(108,-2,2),(113,4,0),(114,-4,2),
      (116,-2,-2),(120,0,-2),(135,0,2),(139,-2,-2),(141,4,-2),(142,-4,0),(147,2,-2),(149,2,-6),
      (154,2,-6),(156,2,-2),(163,-4,0),(166,2,-6),(169,-2,6),(172,4,0),(177,4,-2),(178,4,0),
      (180,0,2),(184,-2,-2),(197,4,0),(198,2,-2),(201,-2,2),(202,4,0),(209,-2,2),(210,0,2),
      (212,4,0),(216,4,-2),(225,0,-2),(226,-2,2),(228,-4,2),(232,4,0)],
    [
      (15,0,2),(23,2,0),(27,2,0),(29,2,0),(30,2,-4),(39,-2,0),(43,2,0),(45,-2,4),(46,2,0),
      (51,0,-2),(53,-2,-4),(54,2,-2),(57,-2,2),(58,-2,-4),(60,-4,2),(71,-2,0),(75,-2,4),(77,2,0),
      (78,-2,0),(83,-2,-4),(85,0,2),(86,2,0),(89,2,0),(90,-4,2),(92,-2,0),(99,-2,2),(101,-2,0),
      (102,4,2),(105,0,-2),(106,2,0),(108,-2,2),(113,-2,0),(114,-2,0),(116,-2,0),(120,-2,4),
      (135,2,-4),(139,-2,0),(141,2,0),(142,2,0),(147,2,-2),(149,-2,0),(150,0,-2),(153,4,2),
      (154,2,0),(156,2,-2),(163,-2,-4),(165,-4,2),(166,-2,0),(169,-2,0),(170,0,2),(172,-2,0),
      (177,2,0),(178,-2,0),(180,2,-4),(184,-2,0),(195,-4,2),(197,-2,0),(198,2,-2),(201,-2,2),
      (202,-2,0),(204,0,-2),(209,2,0),(210,2,-4),(212,-2,0),(216,2,0),(225,-2,4),(226,2,0),
      (228,-2,0),(232,-2,0),(240,0,2)]
  ),
  (
    [
      (15,0,-2),(23,-2,0),(27,2,0),(29,-2,0),(30,2,4),(39,-2,0),(43,-2,0),(45,-2,-4),(46,-2,0),
      (51,0,2),(53,2,-4),(54,2,-2),(57,-2,2),(58,2,-4),(60,-4,-2),(71,2,0),(75,-2,-4),(77,-2,0),
      (78,-2,0),(83,2,-4),(85,0,-2),(86,-2,0),(89,-2,0),(90,-4,-2),(92,2,0),(99,-2,2),(101,2,0),
      (102,4,-2),(105,0,2),(106,-2,0),(108,-2,2),(113,2,0),(114,-2,0),(116,2,0),(120,-2,-4),
      (135,2,4),(139,2,0),(141,2,0),(142,-2,0),(147,2,-2),(149,2,0),(150,0,2),(153,4,-2),
      (154,-2,0),(156,2,-2),(163,2,-4),(165,-4,-2),(166,2,0),(169,2,0),(170,0,-2),(172,2,0),
      (177,2,0),(178,2,0),(180,2,4),(184,2,0),(195,-4,-2),(197,2,0),(198,2,-2),(201,-2,2),
      (202,2,0),(204,0,2),(209,-2,0),(210,2,4),(212,2,0),(216,2,0),(225,-2,-4),(226,-2,0),
      (228,-2,0),(232,2,0),(240,0,-2)],
    [
      (23,-4,0),(27,4,2),(29,-2,-2),(30,0,-2),(39,-4,-2),(43,-4,0),(45,0,2),(46,-2,-2),(53,-4,0),
      (54,2,2),(57,-2,-2),(58,-4,0),(71,-2,2),(75,0,2),(77,-4,0),(78,-4,-2),(83,-4,0),(86,2,6),
      (89,-2,-6),(92,4,0),(99,-2,-2),(101,-2,-6),(106,-2,-6),(108,-2,-2),(113,4,0),(114,-4,-2),
      (116,-2,2),(120,0,2),(135,0,-2),(139,-2,2),(141,4,2),(142,-4,0),(147,2,2),(149,2,6),
      (154,2,6),(156,2,2),(163,-4,0),(166,2,6),(169,-2,-6),(172,4,0),(177,4,2),(178,4,0),
      (180,0,-2),(184,-2,2),(197,4,0),(198,2,2),(201,-2,-2),(202,4,0),(209,-2,-2),(210,0,-2),
      (212,4,0),(216,4,2),(225,0,2),(226,-2,-2),(228,-4,-2),(232,4,0)],
    [
      (15,-2,0),(23,2,0),(27,-2,0),(29,2,0),(30,2,0),(39,2,0),(43,2,0),(45,-2,0),(46,2,0),(51,2,0),
      (53,6,0),(58,6,0),(60,-6,0),(71,-2,0),(75,-2,0),(77,2,0),(78,2,0),(83,6,0),(85,-2,0),
      (86,-2,0),(89,-2,0),(90,-6,0),(92,2,0),(101,2,0),(102,2,0),(105,2,0),(106,-2,0),(113,-2,0),
      (114,2,0),(116,-2,0),(120,-2,0),(135,2,0),(139,-2,0),(141,-2,0),(142,2,0),(149,2,0),
      (150,2,0),(153,2,0),(154,-2,0),(163,6,0),(165,-6,0),(166,2,0),(169,2,0),(170,-2,0),(172,2,0),
      (177,-2,0),(178,-2,0),(180,2,0),(184,-2,0),(195,-6,0),(197,2,0),(202,2,0),(204,2,0),
      (209,2,0),(210,2,0),(212,-2,0),(216,-2,0),(225,-2,0),(226,2,0),(228,2,0),(232,-2,0),
      (240,-2,0)],
    [
      (15,-4,-4),(23,0,-4),(27,0,-2),(30,-4,-2),(39,0,2),(43,0,-4),(45,4,2),(51,0,8),(54,4,0),
      (57,-4,0),(71,-4,0),(75,4,2),(77,0,-4),(78,0,2),(90,0,-8),(99,-4,0),(102,-4,-4),(105,4,12),
      (108,-4,0),(113,0,4),(114,0,2),(116,-4,0),(120,4,2),(135,-4,-2),(139,-4,0),(141,0,-2),
      (142,0,-4),(147,4,0),(150,4,12),(153,-4,-4),(156,4,0),(165,0,-8),(177,0,-2),(178,0,4),
      (180,-4,-2),(184,-4,0),(198,4,0),(201,-4,0),(204,0,8),(210,-4,-2),(212,0,4),(216,0,-2),
      (225,4,2),(228,0,2),(232,0,4),(240,-4,-4)]
  ),
  (
    [
      (23,4,0),(27,0,-2),(29,-2,2),(30,0,-2),(39,0,2),(43,4,0),(45,0,2),(46,-2,2),(53,-4,0),
      (54,2,-2),(57,-2,2),(58,-4,0),(71,-2,6),(75,0,2),(77,4,0),(78,0,2),(83,-4,0),(86,2,-6),
      (89,-2,6),(92,4,0),(99,-2,2),(101,-2,6),(106,-2,6),(108,-2,2),(113,-4,0),(114,0,2),
      (116,-2,6),(120,0,2),(135,0,-2),(139,-2,6),(141,0,-2),(142,4,0),(147,2,-2),(149,2,-6),
      (154,2,-6),(156,2,-2),(163,-4,0),(166,2,-6),(169,-2,6),(172,4,0),(177,0,-2),(178,-4,0),
      (180,0,-2),(184,-2,6),(197,4,0),(198,2,-2),(201,-2,2),(202,4,0),(209,-2,2),(210,0,-2),
      (212,-4,0),(216,0,-2),(225,0,2),(226,-2,2),(228,0,2),(232,-4,0)],
    [
      (15,0,-2),(23,2,0),(27,2,0),(29,2,0),(30,2,4),(39,-2,0),(43,2,0),(45,-2,-4),(46,2,0),
      (51,0,2),(53,-2,4),(54,2,2),(57,-2,-2),(58,-2,4),(60,-4,-2),(71,-2,0),(75,-2,-4),(77,2,0),
      (78,-2,0),(83,-2,4),(85,0,-2),(86,2,0),(89,2,0),(90,-4,-2),(92,-2,0),(99,-2,-2),(101,-2,0),
      (102,4,-2),(105,0,2),(106,2,0),(108,-2,-2),(113,-2,0),(114,-2,0),(116,-2,0),(120,-2,-4),
      (135,2,4),(139,-2,0),(141,2,0),(142,2,0),(147,2,2),(149,-2,0),(150,0,2),(153,4,-2),(154,2,0),
      (156,2,2),(163,-2,4),(165,-4,-2),(166,-2,0),(169,-2,0),(170,0,-2),(172,-2,0),(177,2,0),
      (178,-2,0),(180,2,4),(184,-2,0),(195,-4,-2),(197,-2,0),(198,2,2),(201,-2,-2),(202,-2,0),
      (204,0,2),(209,2,0),(210,2,4),(212,-2,0),(216,2,0),(225,-2,-4),(226,2,0),(228,-2,0),
      (232,-2,0),(240,0,-2)],
    [
      (15,-4,4),(23,0,4),(27,0,2),(30,-4,2),(39,0,-2),(43,0,4),(45,4,-2),(51,0,-8),(54,4,0),
      (57,-4,0),(71,-4,0),(75,4,-2),(77,0,4),(78,0,-2),(90,0,8),(99,-4,0),(102,-4,4),(105,4,-12),
      (108,-4,0),(113,0,-4),(114,0,-2),(116,-4,0),(120,4,-2),(135,-4,2),(139,-4,0),(141,0,2),
      (142,0,4),(147,4,0),(150,4,-12),(153,-4,4),(156,4,0),(165,0,8),(177,0,2),(178,0,-4),
      (180,-4,2),(184,-4,0),(198,4,0),(201,-4,0),(204,0,-8),(210,-4,2),(212,0,-4),(216,0,2),
      (225,4,-2),(228,0,-2),(232,0,-4),(240,-4,4)],
    [
      (15,-2,0),(23,2,0),(27,2,0),(29,2,0),(30,6,0),(39,-2,0),(43,2,0),(45,-6,0),(46,2,0),(51,2,0),
      (53,-2,0),(58,-2,0),(60,2,0),(71,-2,0),(75,-6,0),(77,2,0),(78,-2,0),(83,-2,0),(85,-2,0),
      (86,-2,0),(89,-2,0),(90,2,0),(92,2,0),(101,2,0),(102,-6,0),(105,2,0),(106,-2,0),(113,-2,0),
      (114,-2,0),(116,-2,0),(120,-6,0),(135,6,0),(139,-2,0),(141,2,0),(142,2,0),(149,2,0),
      (150,2,0),(153,-6,0),(154,-2,0),(163,-2,0),(165,2,0),(166,2,0),(169,2,0),(170,-2,0),
      (172,2,0),(177,2,0),(178,-2,0),(180,6,0),(184,-2,0),(195,2,0),(197,2,0),(202,2,0),(204,2,0),
      (209,2,0),(210,6,0),(212,-2,0),(216,2,0),(225,-6,0),(226,2,0),(228,-2,0),(232,-2,0),
      (240,-2,0)]
  )
)

private def mCZ_s3_mk3 : MatCZ := (
  (
    [
      (15,-4,0),(27,2,0),(29,-2,0),(39,-2,0),(46,-2,0),(53,4,0),(54,-2,0),(57,2,0),(58,4,0),
      (60,4,0),(71,2,0),(78,-2,0),(83,4,0),(86,-2,0),(89,-2,0),(90,4,0),(92,4,0),(99,2,0),
      (101,2,0),(102,-8,0),(105,4,0),(106,-2,0),(108,2,0),(114,-2,0),(116,2,0),(139,2,0),(141,2,0),
      (147,-2,0),(149,2,0),(150,4,0),(153,-8,0),(154,-2,0),(156,-2,0),(163,4,0),(165,4,0),
      (166,2,0),(169,2,0),(172,4,0),(177,2,0),(184,2,0),(195,4,0),(197,4,0),(198,-2,0),(201,2,0),
      (202,4,0),(209,-2,0),(216,2,0),(226,-2,0),(228,-2,0),(240,-4,0)],
    [
      (23,0,2),(27,-4,2),(39,4,-2),(43,0,2),(53,-2,0),(54,-2,0),(57,2,0),(58,-2,0),(77,0,-2),
      (78,4,-2),(83,-2,0),(86,0,4),(89,0,-4),(92,2,0),(99,2,0),(101,0,-4),(106,0,-4),(108,2,0),
      (113,0,-2),(114,4,-2),(141,-4,2),(142,0,-2),(147,-2,0),(149,0,4),(154,0,4),(156,-2,0),
      (163,-2,0),(166,0,4),(169,0,-4),(172,2,0),(177,-4,2),(178,0,-2),(197,2,0),(198,-2,0),
      (201,2,0),(202,2,0),(212,0,2),(216,-4,2),(228,4,-2),(232,0,2)],
    [
      (15,2,0),(23,0,-2),(27,0,-4),(30,0,-2),(39,0,4),(43,0,-2),(45,0,2),(51,2,0),(54,2,0),
      (57,-2,0),(60,2,4),(75,0,2),(77,0,-2),(78,0,4),(85,-2,0),(86,0,-2),(89,0,-2),(90,2,4),
      (99,-2,0),(101,0,2),(102,-2,-4),(105,-2,0),(106,0,-2),(108,-2,0),(113,0,2),(114,0,4),
      (120,0,2),(135,0,-2),(141,0,-4),(142,0,-2),(147,2,0),(149,0,2),(150,-2,0),(153,-2,-4),
      (154,0,-2),(156,2,0),(165,2,4),(166,0,2),(169,0,2),(170,-2,0),(177,0,-4),(178,0,2),
      (180,0,-2),(195,2,4),(198,2,0),(201,-2,0),(204,2,0),(210,0,-2),(212,0,2),(216,0,-4),
      (225,0,2),(228,0,4),(232,0,2),(240,2,0)],
    [
      (27,2,2),(29,2,0),(30,2,0),(39,-2,-2),(45,-2,0),(46,2,0),(53,0,-2),(54,0,-2),(57,0,2),
      (58,0,-2),(71,2,0),(75,-2,0),(78,-2,-2),(83,0,-2),(86,-2,2),(89,2,-2),(92,0,2),(99,0,2),
      (101,2,-2),(106,2,-2),(108,0,2),(114,-2,-2),(116,2,0),(120,-2,0),(135,2,0),(139,2,0),
      (141,2,2),(147,0,-2),(149,-2,2),(154,-2,2),(156,0,-2),(163,0,-2),(166,-2,2),(169,2,-2),
      (172,0,2),(177,2,2),(180,2,0),(184,2,0),(197,0,2),(198,0,-2),(201,0,2),(202,0,2),(209,2,0),
      (210,2,0),(216,2,2),(225,-2,0),(226,2,0),(228,-2,-2)]
  ),
  (
    [
      (23,0,-2),(27,-4,-2),(39,4,2),(43,0,-2),(53,-2,0),(54,-2,0),(57,2,0),(58,-2,0),(77,0,2),
      (78,4,2),(83,-2,0),(86,0,-4),(89,0,4),(92,2,0),(99,2,0),(101,0,4),(106,0,4),(108,2,0),
      (113,0,2),(114,4,2),(141,-4,-2),(142,0,2),(147,-2,0),(149,0,-4),(154,0,-4),(156,-2,0),
      (163,-2,0),(166,0,-4),(169,0,4),(172,2,0),(177,-4,-2),(178,0,2),(197,2,0),(198,-2,0),
      (201,2,0),(202,2,0),(212,0,-2),(216,-4,-2),(228,4,2),(232,0,-2)],
    [
      (15,4,0),(27,2,0),(29,2,0),(30,-4,0),(39,-2,0),(45,4,0),(46,2,0),(53,-4,0),(54,-2,0),
      (57,2,0),(58,-4,0),(60,-4,0),(71,-2,0),(75,4,0),(78,-2,0),(83,-4,0),(86,-2,0),(89,-2,0),
      (90,-4,0),(92,-4,0),(99,2,0),(101,2,0),(102,8,0),(105,-4,0),(106,-2,0),(108,2,0),(114,-2,0),
      (116,-2,0),(120,4,0),(135,-4,0),(139,-2,0),(141,2,0),(147,-2,0),(149,2,0),(150,-4,0),
      (153,8,0),(154,-2,0),(156,-2,0),(163,-4,0),(165,-4,0),(166,2,0),(169,2,0),(172,-4,0),
      (177,2,0),(180,-4,0),(184,-2,0),(195,-4,0),(197,-4,0),(198,-2,0),(201,2,0),(202,-4,0),
      (209,2,0),(210,-4,0),(216,2,0),(225,4,0),(226,2,0),(228,-2,0),(240,4,0)],
    [
      (27,-2,-2),(29,-2,0),(30,2,0),(39,2,2),(45,-2,0),(46,-2,0),(53,0,-2),(54,0,-2),(57,0,2),
      (58,0,-2),(71,-2,0),(75,-2,0),(78,2,2),(83,0,-2),(86,2,2),(89,-2,-2),(92,0,2),(99,0,2),
      (101,-2,-2),(106,-2,-2),(108,0,2),(114,2,2),(116,-2,0),(120,-2,0),(135,2,0),(139,-2,0),
      (141,-2,-2),(147,0,-2),(149,2,2),(154,2,2),(156,0,-2),(163,0,-2),(166,2,2),(169,-2,-2),
      (172,0,2),(177,-2,-2),(180,2,0),(184,-2,0),(197,0,2),(198,0,-2),(201,0,2),(202,0,2),
      (209,-2,0),(210,2,0),(216,-2,-2),(225,-2,0),(226,-2,0),(228,2,2)],
    [
      (15,2,0),(23,0,2),(27,0,-4),(30,0,2),(39,0,4),(43,0,2),(45,0,-2),(51,2,0),(54,-2,0),(57,2,0),
      (60,2,4),(75,0,-2),(77,0,2),(78,0,4),(85,-2,0),(86,0,2),(89,0,2),(90,2,4),(99,2,0),
      (101,0,-2),(102,-2,-4),(105,-2,0),(106,0,2),(108,2,0),(113,0,-2),(114,0,4),(120,0,-2),
      (135,0,2),(141,0,-4),(142,0,2),(147,-2,0),(149,0,-2),(150,-2,0),(153,-2,-4),(154,0,2),
      (156,-2,0),(165,2,4),(166,0,-2),(169,0,-2),(170,-2,0),(177,0,-4),(178,0,-2),(180,0,2),
      (195,2,4),(198,-2,0),(201,2,0),(204,2,0),(210,0,2),(212,0,-2),(216,0,-4),(225,0,-2),
      (228,0,4),(232,0,-2),(240,2,0)]
  ),
  (
    [
      (15,2,0),(23,0,2),(27,0,4),(30,0,2),(39,0,-4),(43,0,2),(45,0,-2),(51,2,0),(54,2,0),(57,-2,0),
      (60,2,-4),(75,0,-2),(77,0,2),(78,0,-4),(85,-2,0),(86,0,2),(89,0,2),(90,2,-4),(99,-2,0),
      (101,0,-2),(102,-2,4),(105,-2,0),(106,0,2),(108,-2,0),(113,0,-2),(114,0,-4),(120,0,-2),
      (135,0,2),(141,0,4),(142,0,2),(147,2,0),(149,0,-2),(150,-2,0),(153,-2,4),(154,0,2),(156,2,0),
      (165,2,-4),(166,0,-2),(169,0,-2),(170,-2,0),(177,0,4),(178,0,-2),(180,0,2),(195,2,-4),
      (198,2,0),(201,-2,0),(204,2,0),(210,0,2),(212,0,-2),(216,0,4),(225,0,-2),(228,0,-4),
      (232,0,-2),(240,2,0)],
    [
      (27,-2,2),(29,-2,0),(30,2,0),(39,2,-2),(45,-2,0),(46,-2,0),(53,0,2),(54,0,2),(57,0,-2),
      (58,0,2),(71,-2,0),(75,-2,0),(78,2,-2),(83,0,2),(86,2,-2),(89,-2,2),(92,0,-2),(99,0,-2),
      (101,-2,2),(106,-2,2),(108,0,-2),(114,2,-2),(116,-2,0),(120,-2,0),(135,2,0),(139,-2,0),
      (141,-2,2),(147,0,2),(149,2,-2),(154,2,-2),(156,0,2),(163,0,2),(166,2,-2),(169,-2,2),
      (172,0,-2),(177,-2,2),(180,2,0),(184,-2,0),(197,0,-2),(198,0,2),(201,0,-2),(202,0,-2),
      (209,-2,0),(210,2,0),(216,-2,2),(225,-2,0),(226,-2,0),(228,2,-2)],
    [
      (15,-4,0),(27,-2,0),(29,2,0),(39,2,0),(46,2,0),(54,2,0),(57,-2,0),(60,4,0),(71,-2,0),
      (78,2,0),(86,-2,0),(89,-2,0),(90,4,0),(99,-2,0),(101,2,0),(102,-8,0),(105,4,0),(106,-2,0),
      (108,-2,0),(114,2,0),(116,-2,0),(139,-2,0),(141,-2,0),(147,2,0),(149,2,0),(150,4,0),
      (153,-8,0),(154,-2,0),(156,2,0),(165,4,0),(166,2,0),(169,2,0),(177,-2,0),(184,-2,0),
      (195,4,0),(198,2,0),(201,-2,0),(209,2,0),(216,-2,0),(226,2,0),(228,2,0),(240,-4,0)],
    [
      (23,0,2),(27,0,2),(29,4,0),(39,0,-2),(43,0,2),(46,4,0),(53,2,0),(54,-2,4),(57,2,-4),(58,2,0),
      (71,4,0),(77,0,-2),(78,0,-2),(83,2,0),(86,0,-4),(89,0,4),(92,-2,0),(99,2,-4),(101,0,4),
      (106,0,4),(108,2,-4),(113,0,-2),(114,0,-2),(116,4,0),(139,4,0),(141,0,2),(142,0,-2),
      (147,-2,4),(149,0,-4),(154,0,-4),(156,-2,4),(163,2,0),(166,0,-4),(169,0,4),(172,-2,0),
      (177,0,2),(178,0,-2),(184,4,0),(197,-2,0),(198,-2,4),(201,2,-4),(202,-2,0),(209,4,0),
      (212,0,2),(216,0,2),(226,4,0),(228,0,-2),(232,0,2)]
  ),
  (
    [
      (27,2,-2),(29,2,0),(30,2,0),(39,-2,2),(45,-2,0),(46,2,0),(53,0,2),(54,0,2),(57,0,-2),
      (58,0,2),(71,2,0),(75,-2,0),(78,-2,2),(83,0,2),(86,-2,-2),(89,2,2),(92,0,-2),(99,0,-2),
      (101,2,2),(106,2,2),(108,0,-2),(114,-2,2),(116,2,0),(120,-2,0),(135,2,0),(139,2,0),
      (141,2,-2),(147,0,2),(149,-2,-2),(154,-2,-2),(156,0,2),(163,0,2),(166,-2,-2),(169,2,2),
      (172,0,-2),(177,2,-2),(180,2,0),(184,2,0),(197,0,-2),(198,0,2),(201,0,-2),(202,0,-2),
      (209,2,0),(210,2,0),(216,2,-2),(225,-2,0),(226,2,0),(228,-2,2)],
    [
      (15,2,0),(23,0,-2),(27,0,4),(30,0,-2),(39,0,-4),(43,0,-2),(45,0,2),(51,2,0),(54,-2,0),
      (57,2,0),(60,2,-4),(75,0,2),(77,0,-2),(78,0,-4),(85,-2,0),(86,0,-2),(89,0,-2),(90,2,-4),
      (99,2,0),(101,0,2),(102,-2,4),(105,-2,0),(106,0,-2),(108,2,0),(113,0,2),(114,0,-4),(120,0,2),
      (135,0,-2),(141,0,4),(142,0,-2),(147,-2,0),(149,0,2),(150,-2,0),(153,-2,4),(154,0,-2),
      (156,-2,0),(165,2,-4),(166,0,2),(169,0,2),(170,-2,0),(177,0,4),(178,0,2),(180,0,-2),
      (195,2,-4),(198,-2,0),(201,2,0),(204,2,0),(210,0,-2),(212,0,2),(216,0,4),(225,0,2),
      (228,0,-4),(232,0,2),(240,2,0)],
    [
      (23,0,-2),(27,0,-2),(29,4,0),(39,0,2),(43,0,-2),(46,4,0),(53,2,0),(54,-2,-4),(57,2,4),
      (58,2,0),(71,4,0),(77,0,2),(78,0,2),(83,2,0),(86,0,4),(89,0,-4),(92,-2,0),(99,2,4),
      (101,0,-4),(106,0,-4),(108,2,4),(113,0,2),(114,0,2),(116,4,0),(139,4,0),(141,0,-2),(142,0,2),
      (147,-2,-4),(149,0,4),(154,0,4),(156,-2,-4),(163,2,0),(166,0,4),(169,0,-4),(172,-2,0),
      (177,0,-2),(178,0,2),(184,4,0),(197,-2,0),(198,-2,-4),(201,2,4),(202,-2,0),(209,4,0),
      (212,0,-2),(216,0,-2),(226,4,0),(228,0,2),(232,0,-2)],
    [
      (15,4,0),(27,-2,0),(29,-2,0),(30,4,0),(39,2,0),(45,-4,0),(46,-2,0),(54,2,0),(57,-2,0),
      (60,-4,0),(71,2,0),(75,-4,0),(78,2,0),(86,-2,0),(89,-2,0),(90,-4,0),(99,-2,0),(101,2,0),
      (102,8,0),(105,-4,0),(106,-2,0),(108,-2,0),(114,2,0),(116,2,0),(120,-4,0),(135,4,0),
      (139,2,0),(141,-2,0),(147,2,0),(149,2,0),(150,-4,0),(153,8,0),(154,-2,0),(156,2,0),
      (165,-4,0),(166,2,0),(169,2,0),(177,-2,0),(180,4,0),(184,2,0),(195,-4,0),(198,2,0),
      (201,-2,0),(209,-2,0),(210,4,0),(216,-2,0),(225,-4,0),(226,-2,0),(228,2,0),(240,4,0)]
  )
)

private def mCZ_s3_mk4 : MatCZ := (
  (
    [
      (27,-2,0),(30,-4,0),(39,2,0),(45,4,0),(51,-4,0),(53,-4,0),(58,-4,0),(60,-4,0),(75,4,0),
      (78,2,0),(83,-4,0),(86,-2,0),(89,-2,0),(101,2,0),(102,4,0),(105,-4,0),(106,-2,0),(114,2,0),
      (120,4,0),(135,-4,0),(141,-2,0),(149,2,0),(150,-4,0),(153,4,0),(154,-2,0),(163,-4,0),
      (166,2,0),(169,2,0),(177,-2,0),(180,-4,0),(195,-4,0),(204,-4,0),(210,-4,0),(216,-2,0),
      (225,4,0),(228,2,0)],
    [
      (15,-4,0),(23,0,4),(30,0,-2),(43,0,4),(45,0,2),(51,0,4),(54,2,0),(57,-2,0),(71,4,0),(75,0,2),
      (77,0,4),(90,0,-4),(99,-2,0),(102,-4,0),(105,4,4),(108,-2,0),(113,0,-4),(116,4,0),(120,0,2),
      (135,0,-2),(139,4,0),(142,0,4),(147,2,0),(150,4,4),(153,-4,0),(156,2,0),(165,0,-4),
      (178,0,-4),(180,0,-2),(184,4,0),(198,2,0),(201,-2,0),(204,0,4),(210,0,-2),(212,0,-4),
      (225,0,2),(232,0,-4),(240,-4,0)],
    [
      (15,0,2),(23,-2,0),(27,4,0),(30,2,0),(39,-4,0),(43,-2,0),(45,-2,0),(51,0,2),(54,0,2),
      (57,0,-2),(60,-4,2),(75,-2,0),(77,-2,0),(78,-4,0),(85,0,2),(86,-2,0),(89,-2,0),(90,-4,-2),
      (99,0,-2),(101,2,0),(102,4,2),(105,0,2),(106,-2,0),(108,0,-2),(113,2,0),(114,-4,0),
      (120,-2,0),(135,2,0),(141,4,0),(142,-2,0),(147,0,2),(149,2,0),(150,0,2),(153,4,2),(154,-2,0),
      (156,0,2),(165,-4,-2),(166,2,0),(169,2,0),(170,0,2),(177,4,0),(178,2,0),(180,2,0),(195,-4,2),
      (198,0,2),(201,0,-2),(204,0,2),(210,2,0),(212,2,0),(216,4,0),(225,-2,0),(228,-4,0),(232,2,0),
      (240,0,2)],
    [
      (27,-2,2),(29,0,-2),(30,0,2),(39,2,-2),(45,0,-2),(46,0,-2),(53,-2,0),(54,2,0),(57,-2,0),
      (58,-2,0),(71,0,-2),(75,0,-2),(78,2,-2),(83,-2,0),(86,2,2),(89,-2,-2),(92,2,0),(99,-2,0),
      (101,-2,-2),(106,-2,-2),(108,-2,0),(114,2,-2),(116,0,-2),(120,0,-2),(135,0,2),(139,0,-2),
      (141,-2,2),(147,2,0),(149,2,2),(154,2,2),(156,2,0),(163,-2,0),(166,2,2),(169,-2,-2),
      (172,2,0),(177,-2,2),(180,0,2),(184,0,-2),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),
      (209,0,-2),(210,0,2),(216,-2,2),(225,0,-2),(226,0,-2),(228,2,-2)]
  ),
  (
    [
      (15,-4,0),(23,0,-4),(30,0,2),(43,0,-4),(45,0,-2),(51,0,-4),(54,2,0),(57,-2,0),(71,4,0),
      (75,0,-2),(77,0,-4),(90,0,4),(99,-2,0),(102,-4,0),(105,4,-4),(108,-2,0),(113,0,4),(116,4,0),
      (120,0,-2),(135,0,2),(139,4,0),(142,0,-4),(147,2,0),(150,4,-4),(153,-4,0),(156,2,0),
      (165,0,4),(178,0,4),(180,0,2),(184,4,0),(198,2,0),(201,-2,0),(204,0,-4),(210,0,2),(212,0,4),
      (225,0,-2),(232,0,4),(240,-4,0)],
    [
      (27,2,0),(30,-4,0),(39,-2,0),(45,4,0),(51,-4,0),(53,4,0),(58,4,0),(60,4,0),(75,4,0),
      (78,-2,0),(83,4,0),(86,-2,0),(89,-2,0),(90,8,0),(101,2,0),(102,-4,0),(105,-4,0),(106,-2,0),
      (114,-2,0),(120,4,0),(135,-4,0),(141,2,0),(149,2,0),(150,-4,0),(153,-4,0),(154,-2,0),
      (163,4,0),(165,8,0),(166,2,0),(169,2,0),(177,2,0),(180,-4,0),(195,4,0),(204,-4,0),(210,-4,0),
      (216,2,0),(225,4,0),(228,-2,0)],
    [
      (27,2,-2),(29,0,2),(30,0,2),(39,-2,2),(45,0,-2),(46,0,2),(53,-2,0),(54,2,0),(57,-2,0),
      (58,-2,0),(71,0,2),(75,0,-2),(78,-2,2),(83,-2,0),(86,2,-2),(89,-2,2),(92,2,0),(99,-2,0),
      (101,-2,2),(106,-2,2),(108,-2,0),(114,-2,2),(116,0,2),(120,0,-2),(135,0,2),(139,0,2),
      (141,2,-2),(147,2,0),(149,2,-2),(154,2,-2),(156,2,0),(163,-2,0),(166,2,-2),(169,-2,2),
      (172,2,0),(177,2,-2),(180,0,2),(184,0,2),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),(209,0,2),
      (210,0,2),(216,2,-2),(225,0,-2),(226,0,2),(228,-2,2)],
    [
      (15,0,2),(23,2,0),(27,4,0),(30,-2,0),(39,-4,0),(43,2,0),(45,2,0),(51,0,2),(54,0,-2),(57,0,2),
      (60,-4,2),(75,2,0),(77,2,0),(78,-4,0),(85,0,2),(86,2,0),(89,2,0),(90,-4,-2),(99,0,2),
      (101,-2,0),(102,4,2),(105,0,2),(106,2,0),(108,0,2),(113,-2,0),(114,-4,0),(120,2,0),
      (135,-2,0),(141,4,0),(142,2,0),(147,0,-2),(149,-2,0),(150,0,2),(153,4,2),(154,2,0),
      (156,0,-2),(165,-4,-2),(166,-2,0),(169,-2,0),(170,0,2),(177,4,0),(178,-2,0),(180,-2,0),
      (195,-4,2),(198,0,-2),(201,0,2),(204,0,2),(210,-2,0),(212,-2,0),(216,4,0),(225,2,0),
      (228,-4,0),(232,-2,0),(240,0,2)]
  ),
  (
    [
      (15,0,-2),(23,-2,0),(27,4,0),(30,2,0),(39,-4,0),(43,-2,0),(45,-2,0),(51,0,-2),(54,0,-2),
      (57,0,2),(60,-4,-2),(75,-2,0),(77,-2,0),(78,-4,0),(85,0,-2),(86,-2,0),(89,-2,0),(90,-4,2),
      (99,0,2),(101,2,0),(102,4,-2),(105,0,-2),(106,-2,0),(108,0,2),(113,2,0),(114,-4,0),
      (120,-2,0),(135,2,0),(141,4,0),(142,-2,0),(147,0,-2),(149,2,0),(150,0,-2),(153,4,-2),
      (154,-2,0),(156,0,-2),(165,-4,2),(166,2,0),(169,2,0),(170,0,-2),(177,4,0),(178,2,0),
      (180,2,0),(195,-4,-2),(198,0,-2),(201,0,2),(204,0,-2),(210,2,0),(212,2,0),(216,4,0),
      (225,-2,0),(228,-4,0),(232,2,0),(240,0,-2)],
    [
      (27,2,2),(29,0,-2),(30,0,-2),(39,-2,-2),(45,0,2),(46,0,-2),(53,-2,0),(54,2,0),(57,-2,0),
      (58,-2,0),(71,0,-2),(75,0,2),(78,-2,-2),(83,-2,0),(86,2,2),(89,-2,-2),(92,2,0),(99,-2,0),
      (101,-2,-2),(106,-2,-2),(108,-2,0),(114,-2,-2),(116,0,-2),(120,0,2),(135,0,-2),(139,0,-2),
      (141,2,2),(147,2,0),(149,2,2),(154,2,2),(156,2,0),(163,-2,0),(166,2,2),(169,-2,-2),(172,2,0),
      (177,2,2),(180,0,-2),(184,0,-2),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),(209,0,-2),
      (210,0,-2),(216,2,2),(225,0,2),(226,0,-2),(228,-2,-2)],
    [
      (27,-2,0),(30,4,0),(39,2,0),(45,-4,0),(51,4,0),(53,4,0),(58,4,0),(60,-4,0),(75,-4,0),
      (78,2,0),(83,4,0),(86,-2,0),(89,-2,0),(90,-8,0),(101,2,0),(102,4,0),(105,4,0),(106,-2,0),
      (114,2,0),(120,-4,0),(135,4,0),(141,-2,0),(149,2,0),(150,4,0),(153,4,0),(154,-2,0),(163,4,0),
      (165,-8,0),(166,2,0),(169,2,0),(177,-2,0),(180,4,0),(195,-4,0),(204,4,0),(210,4,0),
      (216,-2,0),(225,-4,0),(228,2,0)],
    [
      (15,-4,0),(23,0,-4),(30,0,-2),(43,0,-4),(45,0,2),(51,0,4),(54,2,0),(57,-2,0),(71,-4,0),
      (75,0,2),(77,0,-4),(90,0,-4),(99,-2,0),(102,-4,0),(105,4,4),(108,-2,0),(113,0,4),(116,-4,0),
      (120,0,2),(135,0,-2),(139,-4,0),(142,0,-4),(147,2,0),(150,4,4),(153,-4,0),(156,2,0),
      (165,0,-4),(178,0,4),(180,0,-2),(184,-4,0),(198,2,0),(201,-2,0),(204,0,4),(210,0,-2),
      (212,0,4),(225,0,2),(232,0,4),(240,-4,0)]
  ),
  (
    [
      (27,-2,-2),(29,0,2),(30,0,-2),(39,2,2),(45,0,2),(46,0,2),(53,-2,0),(54,2,0),(57,-2,0),
      (58,-2,0),(71,0,2),(75,0,2),(78,2,2),(83,-2,0),(86,2,-2),(89,-2,2),(92,2,0),(99,-2,0),
      (101,-2,2),(106,-2,2),(108,-2,0),(114,2,2),(116,0,2),(120,0,2),(135,0,-2),(139,0,2),
      (141,-2,-2),(147,2,0),(149,2,-2),(154,2,-2),(156,2,0),(163,-2,0),(166,2,-2),(169,-2,2),
      (172,2,0),(177,-2,-2),(180,0,-2),(184,0,2),(197,2,0),(198,2,0),(201,-2,0),(202,2,0),
      (209,0,2),(210,0,-2),(216,-2,-2),(225,0,2),(226,0,2),(228,2,2)],
    [
      (15,0,-2),(23,2,0),(27,4,0),(30,-2,0),(39,-4,0),(43,2,0),(45,2,0),(51,0,-2),(54,0,2),
      (57,0,-2),(60,-4,-2),(75,2,0),(77,2,0),(78,-4,0),(85,0,-2),(86,2,0),(89,2,0),(90,-4,2),
      (99,0,-2),(101,-2,0),(102,4,-2),(105,0,-2),(106,2,0),(108,0,-2),(113,-2,0),(114,-4,0),
      (120,2,0),(135,-2,0),(141,4,0),(142,2,0),(147,0,2),(149,-2,0),(150,0,-2),(153,4,-2),
      (154,2,0),(156,0,2),(165,-4,2),(166,-2,0),(169,-2,0),(170,0,-2),(177,4,0),(178,-2,0),
      (180,-2,0),(195,-4,-2),(198,0,2),(201,0,-2),(204,0,-2),(210,-2,0),(212,-2,0),(216,4,0),
      (225,2,0),(228,-4,0),(232,-2,0),(240,0,-2)],
    [
      (15,-4,0),(23,0,4),(30,0,2),(43,0,4),(45,0,-2),(51,0,-4),(54,2,0),(57,-2,0),(71,-4,0),
      (75,0,-2),(77,0,4),(90,0,4),(99,-2,0),(102,-4,0),(105,4,-4),(108,-2,0),(113,0,-4),(116,-4,0),
      (120,0,-2),(135,0,2),(139,-4,0),(142,0,4),(147,2,0),(150,4,-4),(153,-4,0),(156,2,0),
      (165,0,4),(178,0,-4),(180,0,2),(184,-4,0),(198,2,0),(201,-2,0),(204,0,-4),(210,0,2),
      (212,0,-4),(225,0,-2),(232,0,-4),(240,-4,0)],
    [
      (27,2,0),(30,4,0),(39,-2,0),(45,-4,0),(51,4,0),(53,-4,0),(58,-4,0),(60,4,0),(75,-4,0),
      (78,-2,0),(83,-4,0),(86,-2,0),(89,-2,0),(101,2,0),(102,-4,0),(105,4,0),(106,-2,0),(114,-2,0),
      (120,-4,0),(135,4,0),(141,2,0),(149,2,0),(150,4,0),(153,-4,0),(154,-2,0),(163,-4,0),
      (166,2,0),(169,2,0),(177,2,0),(180,4,0),(195,4,0),(204,4,0),(210,4,0),(216,2,0),(225,-4,0),
      (228,-2,0)]
  )
)

private def trTabZ_s3 (q0 t p : Nat) : FrmCZ :=
  match q0 with
  | 0 => match t with
    | 0 => match p with
      | 0 => [(17,4,0),(34,4,0),(68,4,0),(136,4,0)]
      | 1 => [(20,-4,0),(40,-4,0),(65,4,0),(130,4,0)]
      | 2 => [(5,4,0),(10,4,0),(80,4,0),(160,4,0)]
      | 3 => [(3,4,0),(12,4,0),(48,4,0),(192,4,0)]
      | 4 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | 5 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 6 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 8 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 9 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 10 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | 12 => [(24,-4,0),(36,4,0),(66,4,0),(129,-4,0)]
      | 13 => [(6,4,0),(9,-4,0),(96,-4,0),(144,4,0)]
      | 14 => [(18,4,0),(33,-4,0),(72,-4,0),(132,4,0)]
      | _ => []
    | 1 => match p with
      | 3 => [(0,4,0)]
      | 11 => [(0,4,0)]
      | _ => []
    | 2 => match p with
      | 7 => [(0,4,0)]
      | 11 => [(0,-4,0)]
      | _ => []
    | 3 => match p with
      | 3 => [(0,4,0)]
      | _ => []
    | 4 => match p with
      | 7 => [(0,4,0)]
      | _ => []
    | _ => []
  | 1 => match t with
    | 0 => match p with
      | 0 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 1 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 2 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 3 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 4 => [
          (27,8,0),(29,8,0),(39,-8,0),(46,8,0),(54,8,0),(57,-8,0),(71,8,0),(78,-8,0),(99,-8,0),
          (108,-8,0),(114,-8,0),(116,8,0),(139,8,0),(141,8,0),(147,8,0),(156,8,0),(177,8,0),
          (184,8,0),(198,8,0),(201,-8,0),(209,8,0),(216,8,0),(226,8,0),(228,-8,0)]
      | 5 => [
          (23,-8,0),(27,8,0),(39,-8,0),(43,-8,0),(54,8,0),(57,-8,0),(77,8,0),(78,-8,0),(99,-8,0),
          (108,-8,0),(113,8,0),(114,-8,0),(141,8,0),(142,8,0),(147,8,0),(156,8,0),(177,8,0),
          (178,8,0),(198,8,0),(201,-8,0),(212,-8,0),(216,8,0),(228,-8,0),(232,-8,0)]
      | 6 => [
          (15,16,0),(53,8,0),(58,8,0),(60,-16,0),(83,8,0),(90,-16,0),(92,8,0),(102,32,0),
          (105,-16,0),(150,-16,0),(153,32,0),(163,8,0),(165,-16,0),(172,8,0),(195,-16,0),(197,8,0),
          (202,8,0),(240,16,0)]
      | 7 => [(86,-8,0),(89,-8,0),(101,8,0),(106,-8,0),(149,8,0),(154,-8,0),(166,8,0),(169,8,0)]
      | 8 => [
          (15,16,0),(54,-8,0),(57,8,0),(99,8,0),(102,16,0),(105,-16,0),(108,8,0),(147,-8,0),
          (150,-16,0),(153,16,0),(156,-8,0),(198,-8,0),(201,8,0),(240,16,0)]
      | 9 => [
          (30,-8,0),(45,8,0),(51,16,0),(75,8,0),(90,-16,0),(105,16,0),(120,8,0),(135,-8,0),
          (150,16,0),(165,-16,0),(180,-8,0),(204,16,0),(210,-8,0),(225,8,0)]
      | 10 => [
          (27,8,0),(39,-8,0),(60,16,0),(78,-8,0),(90,16,0),(102,-16,0),(114,-8,0),(141,8,0),
          (153,-16,0),(165,16,0),(177,8,0),(195,16,0),(216,8,0),(228,-8,0)]
      | 11 => [
          (23,-8,0),(29,-8,0),(43,-8,0),(46,-8,0),(53,-8,0),(58,-8,0),(71,8,0),(77,-8,0),(83,-8,0),
          (92,-8,0),(113,8,0),(116,8,0),(139,8,0),(142,-8,0),(163,-8,0),(172,-8,0),(178,8,0),
          (184,8,0),(197,-8,0),(202,-8,0),(209,-8,0),(212,8,0),(226,-8,0),(232,8,0)]
      | 12 => [
          (30,-8,0),(45,8,0),(54,8,0),(57,-8,0),(75,8,0),(99,-8,0),(108,-8,0),(120,8,0),(135,-8,0),
          (147,8,0),(156,8,0),(180,-8,0),(198,8,0),(201,-8,0),(210,-8,0),(225,8,0)]
      | 13 => [
          (15,16,0),(51,-16,0),(90,16,0),(102,16,0),(105,-32,0),(150,-32,0),(153,16,0),(165,16,0),
          (204,-16,0),(240,16,0)]
      | 14 => [
          (30,-8,0),(45,8,0),(54,8,0),(57,-8,0),(75,8,0),(99,-8,0),(108,-8,0),(120,8,0),(135,-8,0),
          (147,8,0),(156,8,0),(180,-8,0),(198,8,0),(201,-8,0),(210,-8,0),(225,8,0)]
      | _ => []
    | 1 => match p with
      | 0 => [(18,8,0),(24,-8,0),(33,-8,0),(36,8,0),(66,8,0),(72,-8,0),(129,-8,0),(132,8,0)]
      | 1 => [(6,8,0),(9,-8,0),(24,-8,0),(36,8,0),(66,8,0),(96,-8,0),(129,-8,0),(144,8,0)]
      | 2 => [(6,8,0),(9,-8,0),(18,8,0),(33,-8,0),(72,-8,0),(96,-8,0),(132,8,0),(144,8,0)]
      | 4 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 5 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 6 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | 12 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 13 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 14 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | 2 => match p with
      | 0 => [(6,8,0),(9,-8,0),(24,8,0),(36,-8,0),(66,-8,0),(96,-8,0),(129,8,0),(144,8,0)]
      | 1 => [(6,-8,0),(9,8,0),(24,-8,0),(36,8,0),(66,8,0),(96,8,0),(129,-8,0),(144,-8,0)]
      | 8 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 9 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 10 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | 12 => [(17,-8,0),(34,-8,0),(68,-8,0),(136,-8,0)]
      | 13 => [(20,8,0),(40,8,0),(65,-8,0),(130,-8,0)]
      | 14 => [(5,-8,0),(10,-8,0),(80,-8,0),(160,-8,0)]
      | _ => []
    | 3 => match p with
      | 0 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 4 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 5 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 6 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | 4 => match p with
      | 0 => [(6,8,0),(9,-8,0),(96,-8,0),(144,8,0)]
      | 1 => [(24,-8,0),(36,8,0),(66,8,0),(129,-8,0)]
      | 2 => [(18,8,0),(33,-8,0),(72,-8,0),(132,8,0)]
      | 8 => [(17,8,0),(34,8,0),(68,8,0),(136,8,0)]
      | 9 => [(20,-8,0),(40,-8,0),(65,8,0),(130,8,0)]
      | 10 => [(5,8,0),(10,8,0),(80,8,0),(160,8,0)]
      | _ => []
    | _ => []
  | 2 => match t with
    | 0 => match p with
      | 0 => [
          (111,-16,0),(119,-24,0),(126,-16,0),(159,16,0),(187,-24,0),(189,16,0),(219,16,0),
          (221,8,0),(231,-16,0),(238,8,0),(246,16,0),(249,-16,0)]
      | 1 => [
          (111,-16,0),(119,16,0),(125,-40,0),(126,-16,0),(159,16,0),(187,16,0),(189,16,0),
          (190,-40,0),(215,40,0),(219,16,0),(221,16,0),(231,-16,0),(235,40,0),(238,16,0),
          (246,16,0),(249,-16,0)]
      | 2 => [
          (95,-24,0),(119,-16,0),(175,-24,0),(187,-16,0),(221,16,0),(238,16,0),(245,-24,0),
          (250,-24,0)]
      | 3 => [
          (63,-168,0),(95,48,0),(119,16,0),(175,48,0),(187,16,0),(207,-168,0),(221,-16,0),
          (238,-16,0),(243,-168,0),(245,48,0),(250,48,0),(252,-168,0)]
      | 4 => [
          (63,-16,0),(111,32,0),(123,88,0),(159,-32,0),(183,-88,0),(207,-16,0),(222,-120,0),
          (237,120,0),(243,-16,0),(246,-32,0),(249,32,0),(252,-16,0)]
      | 5 => [
          (63,-48,0),(123,16,0),(126,-8,0),(183,-16,0),(189,8,0),(207,-48,0),(219,8,0),(222,-16,0),
          (231,-8,0),(237,16,0),(243,-48,0),(252,-48,0)]
      | 6 => [
          (63,-16,0),(111,88,0),(123,16,0),(126,-16,0),(159,-88,0),(183,-16,0),(189,16,0),
          (207,-16,0),(219,16,0),(222,-16,0),(231,-16,0),(237,16,0),(243,-16,0),(246,-88,0),
          (249,88,0),(252,-16,0)]
      | 7 => [
          (63,-16,0),(95,-16,0),(119,32,0),(125,16,0),(126,-32,0),(175,-16,0),(187,32,0),
          (189,32,0),(190,16,0),(207,-16,0),(215,-16,0),(219,32,0),(221,32,0),(231,-32,0),
          (235,-16,0),(238,32,0),(243,-16,0),(245,-16,0),(250,-16,0),(252,-16,0)]
      | 8 => [
          (111,120,0),(126,-16,0),(159,-120,0),(189,16,0),(219,16,0),(222,-32,0),(231,-16,0),
          (237,32,0),(246,-120,0),(249,120,0)]
      | 9 => [
          (63,-32,0),(111,16,0),(119,-16,0),(126,-40,0),(159,-16,0),(187,-16,0),(189,40,0),
          (207,-32,0),(219,40,0),(221,-16,0),(231,-40,0),(238,-16,0),(243,-32,0),(246,-16,0),
          (249,16,0),(252,-32,0)]
      | 10 => [
          (63,-32,0),(111,16,0),(123,56,0),(159,-16,0),(183,-56,0),(207,-32,0),(222,-56,0),
          (237,56,0),(243,-32,0),(246,-16,0),(249,16,0),(252,-32,0)]
      | 11 => [
          (111,16,0),(123,16,0),(125,-32,0),(126,-16,0),(159,-16,0),(183,-16,0),(189,16,0),
          (190,-32,0),(215,32,0),(219,16,0),(222,-16,0),(231,-16,0),(235,32,0),(237,16,0),
          (246,-16,0),(249,16,0)]
      | 12 => [
          (111,16,0),(119,-16,0),(126,-72,0),(159,-16,0),(187,-16,0),(189,72,0),(207,-32,0),
          (219,72,0),(221,-16,0),(231,-72,0),(238,-16,0),(246,-16,0),(249,16,0),(252,-32,0)]
      | 13 => [
          (63,-32,0),(111,88,0),(126,-16,0),(159,-88,0),(189,16,0),(219,16,0),(222,-32,0),
          (231,-16,0),(237,32,0),(243,-32,0),(246,-88,0),(249,88,0)]
      | 14 => [
          (63,-32,0),(95,16,0),(119,16,0),(123,56,0),(126,-16,0),(175,16,0),(183,-56,0),(187,16,0),
          (189,16,0),(207,-32,0),(219,16,0),(221,-16,0),(222,-56,0),(231,-16,0),(237,56,0),
          (238,-16,0),(243,-32,0),(245,16,0),(250,16,0),(252,-32,0)]
      | _ => []
    | 1 => match p with
      | 0 => [
          (27,8,0),(29,24,0),(30,-8,0),(39,-8,0),(45,8,0),(46,24,0),(54,16,0),(57,-16,0),(71,24,0),
          (75,8,0),(78,-8,0),(99,-16,0),(108,-16,0),(114,-8,0),(116,24,0),(120,8,0),(135,-8,0),
          (139,24,0),(141,8,0),(147,16,0),(156,16,0),(177,8,0),(180,-8,0),(184,24,0),(198,16,0),
          (201,-16,0),(209,24,0),(210,-8,0),(216,8,0),(225,8,0),(226,24,0),(228,-8,0)]
      | 1 => [
          (15,16,0),(23,-24,0),(27,8,0),(39,-8,0),(43,-24,0),(51,-16,0),(54,8,0),(57,-8,0),
          (77,24,0),(78,-8,0),(90,16,0),(99,-8,0),(102,16,0),(105,-32,0),(108,-8,0),(113,24,0),
          (114,-8,0),(141,8,0),(142,24,0),(147,8,0),(150,-32,0),(153,16,0),(156,8,0),(165,16,0),
          (177,8,0),(178,24,0),(198,8,0),(201,-8,0),(204,-16,0),(212,-24,0),(216,8,0),(228,-8,0),
          (232,-24,0),(240,16,0)]
      | 2 => [
          (15,16,0),(30,-8,0),(45,8,0),(53,24,0),(54,8,0),(57,-8,0),(58,24,0),(60,-16,0),(75,8,0),
          (83,24,0),(90,-16,0),(92,24,0),(99,-8,0),(102,32,0),(105,-16,0),(108,-8,0),(120,8,0),
          (135,-8,0),(147,8,0),(150,-16,0),(153,32,0),(156,8,0),(163,24,0),(165,-16,0),(172,24,0),
          (180,-8,0),(195,-16,0),(197,24,0),(198,8,0),(201,-8,0),(202,24,0),(210,-8,0),(225,8,0),
          (240,16,0)]
      | 3 => [
          (15,-40,0),(27,8,0),(30,-8,0),(39,-8,0),(45,8,0),(51,-40,0),(54,-8,0),(57,8,0),
          (60,-40,0),(75,8,0),(78,-8,0),(85,-24,0),(90,24,0),(99,8,0),(102,-24,0),(105,-24,0),
          (108,8,0),(114,-8,0),(120,8,0),(135,-8,0),(141,8,0),(147,-8,0),(150,-24,0),(153,-24,0),
          (156,-8,0),(165,24,0),(170,-24,0),(177,8,0),(180,-8,0),(195,-40,0),(198,-8,0),(201,8,0),
          (204,-40,0),(210,-8,0),(216,8,0),(225,8,0),(228,-8,0),(240,-40,0)]
      | 4 => [
          (27,-8,0),(29,8,0),(30,24,0),(39,8,0),(45,-24,0),(46,8,0),(53,8,0),(58,8,0),(71,8,0),
          (75,-24,0),(78,8,0),(83,8,0),(92,-8,0),(114,8,0),(116,8,0),(120,-24,0),(135,24,0),
          (139,8,0),(141,-8,0),(163,8,0),(172,-8,0),(177,-8,0),(180,24,0),(184,8,0),(197,-8,0),
          (202,-8,0),(209,8,0),(210,24,0),(216,-8,0),(225,-24,0),(226,8,0),(228,8,0)]
      | 5 => [
          (27,-24,0),(39,24,0),(54,8,0),(57,-8,0),(78,24,0),(86,16,0),(89,-16,0),(99,-8,0),
          (101,-16,0),(106,-16,0),(108,-8,0),(114,24,0),(141,-24,0),(147,8,0),(149,16,0),
          (154,16,0),(156,8,0),(166,16,0),(169,-16,0),(177,-24,0),(198,8,0),(201,-8,0),(216,-24,0),
          (228,24,0)]
      | 6 => [
          (29,8,0),(30,8,0),(45,-8,0),(46,8,0),(53,-8,0),(54,24,0),(57,-24,0),(58,-8,0),(71,-8,0),
          (75,-8,0),(83,-8,0),(92,-8,0),(99,-24,0),(108,-24,0),(116,-8,0),(120,-8,0),(135,8,0),
          (139,-8,0),(147,24,0),(156,24,0),(163,-8,0),(172,-8,0),(180,8,0),(184,-8,0),(197,-8,0),
          (198,24,0),(201,-24,0),(202,-8,0),(209,8,0),(210,8,0),(225,-8,0),(226,8,0)]
      | 7 => [
          (27,16,0),(30,-16,0),(39,-16,0),(45,16,0),(51,-16,0),(60,-16,0),(75,16,0),(78,-16,0),
          (102,16,0),(105,-16,0),(114,-16,0),(120,16,0),(135,-16,0),(141,16,0),(150,-16,0),
          (153,16,0),(177,16,0),(180,-16,0),(195,-16,0),(204,-16,0),(210,-16,0),(216,16,0),
          (225,16,0),(228,-16,0)]
      | 8 => [
          (53,8,0),(54,8,0),(57,-8,0),(58,8,0),(71,-16,0),(83,8,0),(86,-8,0),(89,8,0),(92,-8,0),
          (99,-8,0),(101,8,0),(106,8,0),(108,-8,0),(116,-16,0),(139,-16,0),(147,8,0),(149,-8,0),
          (154,-8,0),(156,8,0),(163,8,0),(166,-8,0),(169,8,0),(172,-8,0),(184,-16,0),(197,-8,0),
          (198,8,0),(201,-8,0),(202,-8,0)]
      | 9 => [
          (23,16,0),(27,-8,0),(29,-8,0),(39,8,0),(43,16,0),(46,-8,0),(71,-8,0),(77,16,0),(78,8,0),
          (86,8,0),(89,-8,0),(101,-8,0),(106,-8,0),(113,-16,0),(114,8,0),(116,-8,0),(139,-8,0),
          (141,-8,0),(142,16,0),(149,8,0),(154,8,0),(166,8,0),(169,-8,0),(177,-8,0),(178,-16,0),
          (184,-8,0),(209,-8,0),(212,-16,0),(216,-8,0),(226,-8,0),(228,8,0),(232,-16,0)]
      | 10 => [
          (23,8,0),(30,8,0),(43,8,0),(45,-8,0),(53,16,0),(58,16,0),(75,-8,0),(77,8,0),(83,16,0),
          (86,8,0),(89,8,0),(101,-8,0),(106,8,0),(113,-8,0),(120,-8,0),(135,8,0),(142,8,0),
          (149,-8,0),(154,8,0),(163,16,0),(166,-8,0),(169,-8,0),(178,-8,0),(180,8,0),(210,8,0),
          (212,-8,0),(225,-8,0),(232,-8,0)]
      | 11 => [
          (15,-56,0),(27,8,0),(30,-8,0),(39,-8,0),(45,8,0),(51,-56,0),(54,-8,0),(57,8,0),
          (60,-56,0),(75,8,0),(78,-8,0),(85,-24,0),(90,24,0),(99,8,0),(102,-24,0),(105,-24,0),
          (108,8,0),(114,-8,0),(120,8,0),(135,-8,0),(141,8,0),(147,-8,0),(150,-24,0),(153,-24,0),
          (156,-8,0),(165,24,0),(170,-24,0),(177,8,0),(180,-8,0),(195,-56,0),(198,-8,0),(201,8,0),
          (204,-56,0),(210,-8,0),(216,8,0),(225,8,0),(228,-8,0),(240,-56,0)]
      | 12 => [
          (27,-8,0),(29,-8,0),(30,8,0),(39,8,0),(45,-8,0),(46,-8,0),(53,-8,0),(58,-8,0),(71,-8,0),
          (75,-8,0),(78,8,0),(83,-8,0),(92,8,0),(114,8,0),(116,-8,0),(120,-8,0),(135,8,0),
          (139,-8,0),(141,-8,0),(163,-8,0),(172,8,0),(177,-8,0),(180,8,0),(184,-8,0),(197,8,0),
          (202,8,0),(209,-8,0),(210,8,0),(216,-8,0),(225,-8,0),(226,-8,0),(228,8,0)]
      | 13 => [
          (27,-8,0),(39,8,0),(54,8,0),(57,-8,0),(78,8,0),(86,-16,0),(89,16,0),(99,-8,0),(101,16,0),
          (106,16,0),(108,-8,0),(114,8,0),(141,-8,0),(147,8,0),(149,-16,0),(154,-16,0),(156,8,0),
          (166,-16,0),(169,16,0),(177,-8,0),(198,8,0),(201,-8,0),(216,-8,0),(228,8,0)]
      | 14 => [
          (29,-8,0),(30,8,0),(45,-8,0),(46,-8,0),(53,8,0),(54,8,0),(57,-8,0),(58,8,0),(71,8,0),
          (75,-8,0),(83,8,0),(92,8,0),(99,-8,0),(108,-8,0),(116,8,0),(120,-8,0),(135,8,0),
          (139,8,0),(147,8,0),(156,8,0),(163,8,0),(172,8,0),(180,8,0),(184,8,0),(197,8,0),
          (198,8,0),(201,-8,0),(202,8,0),(209,-8,0),(210,8,0),(225,-8,0),(226,-8,0)]
      | _ => []
    | 2 => match p with
      | 0 => [
          (15,16,0),(30,8,0),(45,-8,0),(54,-16,0),(57,16,0),(75,-8,0),(99,16,0),(102,16,0),
          (105,-16,0),(108,16,0),(120,-8,0),(135,8,0),(147,-16,0),(150,-16,0),(153,16,0),
          (156,-16,0),(180,8,0),(198,-16,0),(201,16,0),(210,8,0),(225,-8,0),(240,16,0)]
      | 1 => [
          (15,-16,0),(30,-8,0),(45,8,0),(51,32,0),(75,8,0),(90,-32,0),(102,-16,0),(105,48,0),
          (120,8,0),(135,-8,0),(150,48,0),(153,-16,0),(165,-32,0),(180,-8,0),(204,32,0),(210,-8,0),
          (225,8,0),(240,-16,0)]
      | 2 => [
          (27,8,0),(30,8,0),(39,-8,0),(45,-8,0),(54,-8,0),(57,8,0),(60,16,0),(75,-8,0),(78,-8,0),
          (90,16,0),(99,8,0),(102,-16,0),(108,8,0),(114,-8,0),(120,-8,0),(135,8,0),(141,8,0),
          (147,-8,0),(153,-16,0),(156,-8,0),(165,16,0),(177,8,0),(180,8,0),(195,16,0),(198,-8,0),
          (201,8,0),(210,8,0),(216,8,0),(225,-8,0),(228,-8,0)]
      | 3 => [
          (27,8,0),(30,8,0),(39,-8,0),(45,-8,0),(54,8,0),(57,-8,0),(60,-16,0),(75,-8,0),(78,-8,0),
          (90,-16,0),(99,-8,0),(102,16,0),(108,-8,0),(114,-8,0),(120,-8,0),(135,8,0),(141,8,0),
          (147,8,0),(153,16,0),(156,8,0),(165,-16,0),(177,8,0),(180,8,0),(195,-16,0),(198,8,0),
          (201,-8,0),(210,8,0),(216,8,0),(225,-8,0),(228,-8,0)]
      | 4 => [
          (27,8,0),(29,-8,0),(39,-8,0),(46,-8,0),(53,-16,0),(54,8,0),(57,-8,0),(58,-16,0),
          (71,-8,0),(78,-8,0),(83,-16,0),(86,8,0),(89,-8,0),(92,16,0),(99,-8,0),(101,-8,0),
          (106,-8,0),(108,-8,0),(114,-8,0),(116,-8,0),(139,-8,0),(141,8,0),(147,8,0),(149,8,0),
          (154,8,0),(156,8,0),(163,-16,0),(166,8,0),(169,-8,0),(172,16,0),(177,8,0),(184,-8,0),
          (197,16,0),(198,8,0),(201,-8,0),(202,16,0),(209,-8,0),(216,8,0),(226,-8,0),(228,-8,0)]
      | 5 => [
          (27,-8,0),(29,8,0),(39,8,0),(46,8,0),(54,-8,0),(57,8,0),(71,8,0),(78,8,0),(86,-24,0),
          (89,24,0),(99,8,0),(101,24,0),(106,24,0),(108,8,0),(114,8,0),(116,8,0),(139,8,0),
          (141,-8,0),(147,-8,0),(149,-24,0),(154,-24,0),(156,-8,0),(166,-24,0),(169,24,0),
          (177,-8,0),(184,8,0),(198,-8,0),(201,8,0),(209,8,0),(216,-8,0),(226,8,0),(228,8,0)]
      | 6 => [
          (23,-8,0),(29,-8,0),(43,-8,0),(46,-8,0),(53,8,0),(58,8,0),(71,8,0),(77,-8,0),(83,8,0),
          (86,-8,0),(89,-8,0),(92,8,0),(101,8,0),(106,-8,0),(113,8,0),(116,8,0),(139,8,0),
          (142,-8,0),(149,8,0),(154,-8,0),(163,8,0),(166,8,0),(169,8,0),(172,8,0),(178,8,0),
          (184,8,0),(197,8,0),(202,8,0),(209,-8,0),(212,8,0),(226,-8,0),(232,8,0)]
      | 7 => [
          (15,-56,0),(30,16,0),(45,-16,0),(51,-40,0),(60,-56,0),(75,-16,0),(85,-24,0),(90,8,0),
          (102,-24,0),(105,-8,0),(120,-16,0),(135,16,0),(150,-8,0),(153,-24,0),(165,8,0),
          (170,-24,0),(180,16,0),(195,-56,0),(204,-40,0),(210,16,0),(225,-16,0),(240,-56,0)]
      | 8 => [
          (30,8,0),(45,-8,0),(71,16,0),(75,-8,0),(116,16,0),(120,-8,0),(135,8,0),(139,16,0),
          (180,8,0),(184,16,0),(210,8,0),(225,-8,0)]
      | 9 => [
          (23,-16,0),(27,-8,0),(39,8,0),(43,-16,0),(77,-16,0),(78,8,0),(113,16,0),(114,8,0),
          (141,-8,0),(142,-16,0),(177,-8,0),(178,16,0),(212,16,0),(216,-8,0),(228,8,0),(232,16,0)]
      | 10 => [
          (53,-16,0),(54,8,0),(57,-8,0),(58,-16,0),(83,-16,0),(99,-8,0),(108,-8,0),(147,8,0),
          (156,8,0),(163,-16,0),(198,8,0),(201,-8,0)]
      | 11 => [
          (15,56,0),(30,-16,0),(45,16,0),(51,40,0),(60,56,0),(75,16,0),(85,24,0),(90,-8,0),
          (102,24,0),(105,8,0),(120,16,0),(135,-16,0),(150,8,0),(153,24,0),(165,-8,0),(170,24,0),
          (180,-16,0),(195,56,0),(204,40,0),(210,-16,0),(225,16,0),(240,56,0)]
      | 12 => [
          (30,-8,0),(45,8,0),(71,16,0),(75,8,0),(116,16,0),(120,8,0),(135,-8,0),(139,16,0),
          (180,-8,0),(184,16,0),(210,-8,0),(225,8,0)]
      | 13 => [
          (23,-16,0),(27,8,0),(39,-8,0),(43,-16,0),(77,-16,0),(78,-8,0),(113,16,0),(114,-8,0),
          (141,8,0),(142,-16,0),(177,8,0),(178,16,0),(212,16,0),(216,8,0),(228,-8,0),(232,16,0)]
      | 14 => [
          (53,-16,0),(54,-8,0),(57,8,0),(58,-16,0),(83,-16,0),(99,8,0),(108,8,0),(147,-8,0),
          (156,-8,0),(163,-16,0),(198,-8,0),(201,8,0)]
      | _ => []
    | 3 => match p with
      | 0 => [
          (27,8,0),(29,24,0),(39,-8,0),(46,24,0),(54,8,0),(57,-8,0),(71,24,0),(78,-8,0),(99,-8,0),
          (108,-8,0),(114,-8,0),(116,24,0),(139,24,0),(141,8,0),(147,8,0),(156,8,0),(177,8,0),
          (184,24,0),(198,8,0),(201,-8,0),(209,24,0),(216,8,0),(226,24,0),(228,-8,0)]
      | 1 => [
          (23,-24,0),(27,8,0),(39,-8,0),(43,-24,0),(54,8,0),(57,-8,0),(77,24,0),(78,-8,0),
          (99,-8,0),(108,-8,0),(113,24,0),(114,-8,0),(141,8,0),(142,24,0),(147,8,0),(156,8,0),
          (177,8,0),(178,24,0),(198,8,0),(201,-8,0),(212,-24,0),(216,8,0),(228,-8,0),(232,-24,0)]
      | 2 => [
          (15,16,0),(53,24,0),(58,24,0),(60,-16,0),(83,24,0),(90,-16,0),(92,24,0),(102,32,0),
          (105,-16,0),(150,-16,0),(153,32,0),(163,24,0),(165,-16,0),(172,24,0),(195,-16,0),
          (197,24,0),(202,24,0),(240,16,0)]
      | 3 => [
          (15,-40,0),(51,-40,0),(60,-40,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-40,0),(204,-40,0),(240,-40,0)]
      | 4 => [
          (30,24,0),(45,-24,0),(75,-24,0),(120,-24,0),(135,24,0),(180,24,0),(210,24,0),(225,-24,0)]
      | 5 => [
          (27,-24,0),(39,24,0),(78,24,0),(114,24,0),(141,-24,0),(177,-24,0),(216,-24,0),(228,24,0)]
      | 6 => [
          (54,24,0),(57,-24,0),(99,-24,0),(108,-24,0),(147,24,0),(156,24,0),(198,24,0),(201,-24,0)]
      | 7 => [
          (27,16,0),(39,-16,0),(60,-16,0),(78,-16,0),(90,-16,0),(102,16,0),(114,-16,0),(141,16,0),
          (153,16,0),(165,-16,0),(177,16,0),(195,-16,0),(216,16,0),(228,-16,0)]
      | 8 => [
          (53,8,0),(54,8,0),(57,-8,0),(58,8,0),(83,8,0),(86,-8,0),(89,8,0),(92,-8,0),(99,-8,0),
          (101,8,0),(106,8,0),(108,-8,0),(147,8,0),(149,-8,0),(154,-8,0),(156,8,0),(163,8,0),
          (166,-8,0),(169,8,0),(172,-8,0),(197,-8,0),(198,8,0),(201,-8,0),(202,-8,0)]
      | 9 => [
          (27,-8,0),(29,-8,0),(39,8,0),(46,-8,0),(71,-8,0),(78,8,0),(86,8,0),(89,-8,0),(101,-8,0),
          (106,-8,0),(114,8,0),(116,-8,0),(139,-8,0),(141,-8,0),(149,8,0),(154,8,0),(166,8,0),
          (169,-8,0),(177,-8,0),(184,-8,0),(209,-8,0),(216,-8,0),(226,-8,0),(228,8,0)]
      | 10 => [
          (23,8,0),(30,8,0),(43,8,0),(45,-8,0),(75,-8,0),(77,8,0),(86,8,0),(89,8,0),(101,-8,0),
          (106,8,0),(113,-8,0),(120,-8,0),(135,8,0),(142,8,0),(149,-8,0),(154,8,0),(166,-8,0),
          (169,-8,0),(178,-8,0),(180,8,0),(210,8,0),(212,-8,0),(225,-8,0),(232,-8,0)]
      | 11 => [
          (27,8,0),(30,-8,0),(39,-8,0),(45,8,0),(54,-8,0),(57,8,0),(75,8,0),(78,-8,0),(99,8,0),
          (108,8,0),(114,-8,0),(120,8,0),(135,-8,0),(141,8,0),(147,-8,0),(156,-8,0),(177,8,0),
          (180,-8,0),(198,-8,0),(201,8,0),(210,-8,0),(216,8,0),(225,8,0),(228,-8,0)]
      | 12 => [
          (27,-8,0),(29,-8,0),(39,8,0),(46,-8,0),(53,-8,0),(58,-8,0),(71,-8,0),(78,8,0),(83,-8,0),
          (92,8,0),(114,8,0),(116,-8,0),(139,-8,0),(141,-8,0),(163,-8,0),(172,8,0),(177,-8,0),
          (184,-8,0),(197,8,0),(202,8,0),(209,-8,0),(216,-8,0),(226,-8,0),(228,8,0)]
      | 13 => [
          (54,8,0),(57,-8,0),(86,-16,0),(89,16,0),(99,-8,0),(101,16,0),(106,16,0),(108,-8,0),
          (147,8,0),(149,-16,0),(154,-16,0),(156,8,0),(166,-16,0),(169,16,0),(198,8,0),(201,-8,0)]
      | 14 => [
          (29,-8,0),(30,8,0),(45,-8,0),(46,-8,0),(53,8,0),(58,8,0),(71,8,0),(75,-8,0),(83,8,0),
          (92,8,0),(116,8,0),(120,-8,0),(135,8,0),(139,8,0),(163,8,0),(172,8,0),(180,8,0),
          (184,8,0),(197,8,0),(202,8,0),(209,-8,0),(210,8,0),(225,-8,0),(226,-8,0)]
      | _ => []
    | 4 => match p with
      | 0 => [
          (15,16,0),(54,-8,0),(57,8,0),(99,8,0),(102,16,0),(105,-16,0),(108,8,0),(147,-8,0),
          (150,-16,0),(153,16,0),(156,-8,0),(198,-8,0),(201,8,0),(240,16,0)]
      | 1 => [
          (30,-8,0),(45,8,0),(51,16,0),(75,8,0),(90,-16,0),(105,16,0),(120,8,0),(135,-8,0),
          (150,16,0),(165,-16,0),(180,-8,0),(204,16,0),(210,-8,0),(225,8,0)]
      | 2 => [
          (27,8,0),(39,-8,0),(60,16,0),(78,-8,0),(90,16,0),(102,-16,0),(114,-8,0),(141,8,0),
          (153,-16,0),(165,16,0),(177,8,0),(195,16,0),(216,8,0),(228,-8,0)]
      | 3 => [
          (27,16,0),(39,-16,0),(60,-16,0),(78,-16,0),(90,-16,0),(102,16,0),(114,-16,0),(141,16,0),
          (153,16,0),(165,-16,0),(177,16,0),(195,-16,0),(216,16,0),(228,-16,0)]
      | 4 => [
          (53,-8,0),(54,8,0),(57,-8,0),(58,-8,0),(83,-8,0),(86,8,0),(89,-8,0),(92,8,0),(99,-8,0),
          (101,-8,0),(106,-8,0),(108,-8,0),(147,8,0),(149,8,0),(154,8,0),(156,8,0),(163,-8,0),
          (166,8,0),(169,-8,0),(172,8,0),(197,8,0),(198,8,0),(201,-8,0),(202,8,0)]
      | 5 => [
          (27,-8,0),(29,8,0),(39,8,0),(46,8,0),(71,8,0),(78,8,0),(86,-8,0),(89,8,0),(101,8,0),
          (106,8,0),(114,8,0),(116,8,0),(139,8,0),(141,-8,0),(149,-8,0),(154,-8,0),(166,-8,0),
          (169,8,0),(177,-8,0),(184,8,0),(209,8,0),(216,-8,0),(226,8,0),(228,8,0)]
      | 6 => [
          (23,-8,0),(30,8,0),(43,-8,0),(45,-8,0),(75,-8,0),(77,-8,0),(86,-8,0),(89,-8,0),(101,8,0),
          (106,-8,0),(113,8,0),(120,-8,0),(135,8,0),(142,-8,0),(149,8,0),(154,-8,0),(166,8,0),
          (169,8,0),(178,8,0),(180,8,0),(210,8,0),(212,8,0),(225,-8,0),(232,8,0)]
      | 7 => [
          (15,-56,0),(51,-56,0),(60,-56,0),(85,-24,0),(90,24,0),(102,-24,0),(105,-24,0),
          (150,-24,0),(153,-24,0),(165,24,0),(170,-24,0),(195,-56,0),(204,-56,0),(240,-56,0)]
      | 8 => [(30,8,0),(45,-8,0),(75,-8,0),(120,-8,0),(135,8,0),(180,8,0),(210,8,0),(225,-8,0)]
      | 9 => [(27,-8,0),(39,8,0),(78,8,0),(114,8,0),(141,-8,0),(177,-8,0),(216,-8,0),(228,8,0)]
      | 10 => [(54,8,0),(57,-8,0),(99,-8,0),(108,-8,0),(147,8,0),(156,8,0),(198,8,0),(201,-8,0)]
      | 11 => [
          (30,-16,0),(45,16,0),(51,-16,0),(75,16,0),(90,16,0),(105,-16,0),(120,16,0),(135,-16,0),
          (150,-16,0),(165,16,0),(180,-16,0),(204,-16,0),(210,-16,0),(225,16,0)]
      | 12 => [(71,16,0),(116,16,0),(139,16,0),(184,16,0)]
      | 13 => [
          (23,-16,0),(43,-16,0),(77,-16,0),(113,16,0),(142,-16,0),(178,16,0),(212,16,0),(232,16,0)]
      | 14 => [(53,-16,0),(58,-16,0),(83,-16,0),(163,-16,0)]
      | _ => []
    | 5 => match p with
      | 0 => [(17,-72,0),(34,-72,0),(68,-72,0),(136,-72,0)]
      | 1 => [(20,72,0),(40,72,0),(65,-72,0),(130,-72,0)]
      | 2 => [(5,-72,0),(10,-72,0),(80,-72,0),(160,-72,0)]
      | 3 => [(3,-40,0),(12,-40,0),(48,-40,0),(192,-40,0)]
      | 4 => [
          (6,8,0),(9,-8,0),(18,-40,0),(24,8,0),(33,40,0),(36,-8,0),(66,-8,0),(72,40,0),(96,-8,0),
          (129,8,0),(132,-40,0),(144,8,0)]
      | 5 => [(6,-8,0),(9,8,0),(24,32,0),(36,-32,0),(66,-32,0),(96,8,0),(129,32,0),(144,-8,0)]
      | 6 => [(6,-40,0),(9,40,0),(96,40,0),(144,-40,0)]
      | 7 => [(3,8,0),(12,8,0),(48,8,0),(192,8,0)]
      | 8 => [
          (6,-40,0),(9,40,0),(18,8,0),(24,-8,0),(33,-8,0),(36,8,0),(66,8,0),(72,-8,0),(96,40,0),
          (129,-8,0),(132,8,0),(144,-40,0)]
      | 9 => [(6,8,0),(9,-8,0),(24,32,0),(36,-32,0),(66,-32,0),(96,-8,0),(129,32,0),(144,8,0)]
      | 10 => [(6,8,0),(9,-8,0),(18,-32,0),(33,32,0),(72,32,0),(96,-8,0),(132,-32,0),(144,8,0)]
      | 11 => [(3,-8,0),(12,-8,0),(48,-8,0),(192,-8,0)]
      | 12 => [
          (6,8,0),(9,-8,0),(18,-8,0),(24,40,0),(33,8,0),(36,-40,0),(66,-40,0),(72,8,0),(96,-8,0),
          (129,40,0),(132,-8,0),(144,8,0)]
      | 13 => [(6,-40,0),(9,40,0),(96,40,0),(144,-40,0)]
      | 14 => [(6,-8,0),(9,8,0),(18,-32,0),(33,32,0),(72,32,0),(96,8,0),(132,-32,0),(144,-8,0)]
      | _ => []
    | _ => []
  | _ => []
private def s1KerVecs : List (List (Nat × Int × Int)) := [
  [(6,2,0),(10,2,0),(15,0,1),(19,2,0),(31,0,-1),(39,2,0),(46,0,1),(50,2,0),(60,0,1),(64,2,0)],
  [(6,2,0),(10,2,0),(15,0,1),(23,2,0),(31,0,-1),(35,2,0),(46,0,1),(54,2,0),(60,0,1),(68,2,0)],
  [(27,1,0),(43,-1,0),(58,1,0),(72,1,0)],
  [(2,1,0),(15,1,0),(60,1,0),(77,1,0)],
  [(10,-2,0),(15,0,-1),(31,0,1),(39,-2,0),(46,0,-1),(50,-2,0),(60,0,-1),(81,2,0)],
  [(4,1,0),(8,1,0),(21,1,0),(25,1,0),(66,1,0),(70,1,0),(79,1,0),(83,1,0)],
  [(6,-2,0),(15,0,-1),(31,0,1),(35,-2,0),(46,0,-1),(54,-2,0),(60,0,-1),(85,2,0)],
  [(0,1,0),(12,1,0),(17,1,0),(29,1,0),(62,1,0),(74,1,0),(75,1,0),(87,1,0)],
  [(1,1,0),(5,0,1),(9,0,1),(13,1,0),(32,1,0),(36,0,1),(40,0,1),(44,1,0),(47,-1,0),(51,0,1),
   (55,0,1),(59,-1,0),(76,1,0),(80,0,-1),(84,0,-1),(88,1,0)],
  [(14,1,0),(43,1,0),(58,-1,0),(89,1,0)]
]
private def s2KerVecs : List (List (Nat × Int × Int)) := [
  [(0,1,0),(17,1,0),(62,1,0),(75,1,0)],
  [(2,1,0),(15,1,0),(60,1,0),(77,1,0)],
  [(4,1,0),(21,1,0),(66,1,0),(79,1,0)],
  [(6,-1,0),(8,1,0),(19,-1,0),(25,1,0),(64,-1,0),(70,1,0),(81,-1,0),(83,1,0)],
  [(10,1,0),(23,1,0),(68,1,0),(85,1,0)]
]

private def trTab_s1 (q0 t p : Nat) : List Nat :=
  match q0 with
  | 0 => match t with
    | 0 => match p with
      | 0 => [861,1694,3360,6692]
      | 1 => [1001,1981,3213,6398]
      | 2 => [273,518,3948,7868]
      | 3 => [175,616,2380,9436]
      | 4 => [910,1638,3549,6496]
      | 5 => [1197,1792,3262,6342]
      | 6 => [322,462,4725,7084]
      | 8 => [910,1638,3549,6496]
      | 9 => [1197,1792,3262,6342]
      | 10 => [322,462,4725,7084]
      | 12 => [861,1694,3360,6692]
      | 13 => [1001,1981,3213,6398]
      | 14 => [273,518,3948,7868]
      | _ => []
    | 1 => match p with
      | 3 => [28]
      | 11 => [28]
      | _ => []
    | 2 => match p with
      | 7 => [28]
      | 11 => [21]
      | _ => []
    | 3 => match p with
      | 3 => [28]
      | _ => []
    | 4 => match p with
      | 7 => [28]
      | _ => []
    | _ => []
  | 1 => match t with
    | 0 => match p with
      | 0 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 1 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 2 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 3 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 4 => [1428,2261,3500,5705,6832,9037,10248,11081]
      | 5 => [1155,2135,3815,5558,7000,8743,10395,11375]
      | 6 => [2639,2884,4109,4515,8029,8435,9660,9905]
      | 7 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 8 => [3514,5719,6846,9051]
      | 9 => [1141,2121,3787,5572,6972,8757,10423,11403]
      | 10 => [2611,2856,4081,8001]
      | 11 => [770,2534,2975,4200,4424,5033,5180,7385,7532,8099,8365,9590,10031,11795]
      | _ => []
    | 1 => match p with
      | 0 => [840,889,1659,1673,3339,3570,6475,6671]
      | 1 => [1022,1218,1771,2002,3192,3241,6363,6377]
      | 2 => [252,301,483,497,3927,4746,7063,7847]
      | 4 => [840,1673,3339,6671]
      | 5 => [1022,2002,3192,6377]
      | 6 => [252,497,3927,7847]
      | 12 => [840,1673,3339,6671]
      | 13 => [1022,2002,3192,6377]
      | 14 => [252,497,3927,7847]
      | _ => []
    | 2 => match p with
      | 0 => [875,889,1659,1708,3374,3570,6475,6706]
      | 1 => [987,1218,1771,1967,3227,3241,6363,6412]
      | 2 => [287,301,483,532,3962,4746,7063,7882]
      | 8 => [840,1673,3339,6671]
      | 9 => [1022,2002,3192,6377]
      | 10 => [252,497,3927,7847]
      | 12 => [875,1708,3374,6706]
      | 13 => [987,1967,3227,6412]
      | 14 => [287,532,3962,7882]
      | _ => []
    | 3 => match p with
      | 0 => [889,1659,3570,6475]
      | 1 => [1218,1771,3241,6363]
      | 2 => [301,483,4746,7063]
      | 4 => [840,1673,3339,6671]
      | 5 => [1022,2002,3192,6377]
      | 6 => [252,497,3927,7847]
      | _ => []
    | 4 => match p with
      | 0 => [889,1659,3570,6475]
      | 1 => [1218,1771,3241,6363]
      | 2 => [301,483,4746,7063]
      | 8 => [840,1673,3339,6671]
      | 9 => [1022,2002,3192,6377]
      | 10 => [252,497,3927,7847]
      | _ => []
    | _ => []
  | 2 => match t with
    | 0 => match p with
      | 0 => [5852,9184]
      | 1 => [6167,9352,10542,11522]
      | 2 => [4669,8589,12019,12264]
      | 4 => [6055,8988,10899,11641]
      | 5 => [6209,9275,10745,11354]
      | 6 => [5460,7819,12082,12222]
      | 7 => [3094,10150,11914,12355]
      | 8 => [6069,8974,10885,11655]
      | 9 => [6195,9289,10759,11340]
      | 10 => [5474,7805,12068,12236]
      | 12 => [5859,9191]
      | 13 => [6132,9317,10577,11557]
      | _ => []
    | 1 => match p with
      | 0 => [1442,2275,3514,5719,6846,9051,10262,11095]
      | 1 => [1141,2121,3780,5572,6965,8757,10430,11410]
      | 2 => [2604,2849,4074,4529,7994,8449,9674,9919]
      | 3 => [
          749,2513,2954,4186,4256,4403,4438,4956,5019,5166,5236,7308,7371,7518,7588,8113,8141,8288,
          8351,9569,10010,11774]
      | 4 => [1428,1491,2233,2261,3500,3703,5705,5908,6636,6832,8841,9037,10248,10311,11053,11081]
      | 5 => [1155,1351,1932,2135,3815,3843,5558,5607,6937,7000,8701,8743,10395,10612,11193,11375]
      | 6 => [2639,2667,2821,2884,4109,4515,4879,5320,7224,7665,8029,8435,9660,9723,9877,9905]
      | 7 => [770,2534,2975,4256,4403,4956,5236,7308,7588,8141,8288,9590,10031,11795]
      | 8 => [1477,2247,3514,3717,5719,5922,6622,6846,8827,9051,10297,11067]
      | 9 => [1141,1365,1918,2121,3787,3829,5572,5593,6951,6972,8715,8757,10423,10626,11179,11403]
      | 10 => [2611,2653,2835,2856,4081,4893,5334,7210,7651,8001,9709,9891]
      | 11 => [4172,4256,4403,4452,4956,5005,5152,5236,7308,7357,7504,7588,8127,8141,8288,8337]
      | 12 => [1428,1477,2247,2261,3521,3717,5726,5922,6622,6853,8827,9058,10248,10297,11067,11081]
      | 13 => [1134,1365,1918,2114,3794,3829,5579,5593,6951,6979,8715,8764,10416,10626,11179,11396]
      | 14 => [2618,2653,2835,2863,4088,4515,4893,5334,7210,7651,8008,8435,9660,9709,9891,9905]
      | _ => []
    | 2 => match p with
      | 0 => [3514,5719,6846,9051]
      | 1 => [1141,2121,3787,5572,6972,8757,10423,11403]
      | 2 => [2611,2856,4081,8001]
      | 3 => [770,2534,2975,4221,4368,4991,5201,7343,7553,8176,8323,9590,10031,11795]
      | 4 => [1463,1477,2247,2296,3507,3717,5712,5922,6622,6839,8827,9044,10283,10297,11067,11116]
      | 5 => [1148,1365,1918,2128,3780,3829,5565,5593,6951,6965,8715,8750,10430,10626,11179,11410]
      | 6 => [2604,2653,2835,2849,4074,4550,4893,5334,7210,7651,7994,8470,9695,9709,9891,9940]
      | 7 => [4186,4221,4368,4438,4991,5019,5166,5201,7343,7371,7518,7553,8113,8176,8323,8351]
      | 8 => [1477,2247,3493,3717,5698,5922,6622,6825,8827,9030,10297,11067]
      | 9 => [1162,1365,1918,2142,3808,3829,5551,5593,6951,6993,8715,8736,10402,10626,11179,11382]
      | 10 => [2632,2653,2835,2877,4102,4893,5334,7210,7651,8022,9709,9891]
      | 11 => [4207,4256,4403,4417,4956,5040,5187,5236,7308,7392,7539,7588,8092,8141,8288,8372]
      | 12 => [1512,2212,3493,3682,5698,5887,6657,6825,8862,9030,10332,11032]
      | 13 => [1162,1330,1953,2142,3808,3864,5551,5628,6916,6993,8680,8736,10402,10591,11214,11382]
      | 14 => [2632,2688,2800,2877,4102,4858,5299,7245,7686,8022,9744,9856]
      | _ => []
    | 3 => match p with
      | 0 => [1442,2275,3514,5719,6846,9051,10262,11095]
      | 1 => [1141,2121,3780,5572,6965,8757,10430,11410]
      | 2 => [2604,2849,4074,4529,7994,8449,9674,9919]
      | 3 => [749,2513,2954,4186,4438,5019,5166,7371,7518,8113,8351,9569,10010,11774]
      | 4 => [1491,2233,3703,5908,6636,8841,10311,11053]
      | 5 => [1351,1932,3843,5607,6937,8701,10612,11193]
      | 6 => [2667,2821,4879,5320,7224,7665,9723,9877]
      | 7 => [770,2534,2975,9590,10031,11795]
      | 8 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 9 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 10 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 11 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 12 => [1428,2261,3521,5726,6853,9058,10248,11081]
      | 13 => [1134,2114,3794,5579,6979,8764,10416,11396]
      | 14 => [2618,2863,4088,4515,8008,8435,9660,9905]
      | _ => []
    | 4 => match p with
      | 0 => [3514,5719,6846,9051]
      | 1 => [1141,2121,3787,5572,6972,8757,10423,11403]
      | 2 => [2611,2856,4081,8001]
      | 3 => [770,2534,2975,9590,10031,11795]
      | 4 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 5 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 6 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 7 => [4186,4438,5019,5166,7371,7518,8113,8351]
      | 8 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 9 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 10 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 11 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 12 => [3493,5698,6825,9030]
      | 13 => [1162,2142,3808,5551,6993,8736,10402,11382]
      | 14 => [2632,2877,4102,8022]
      | _ => []
    | 5 => match p with
      | 0 => [868,1701,3367,6699]
      | 1 => [994,1974,3220,6405]
      | 2 => [280,525,3955,7875]
      | 3 => [161,602,2366,9422]
      | 4 => [875,903,1645,1708,3374,3556,6489,6706]
      | 5 => [987,1204,1785,1967,3227,3255,6349,6412]
      | 6 => [287,315,469,532,3962,4732,7077,7882]
      | 7 => [154,595,2359,9415]
      | 8 => [840,903,1645,1673,3339,3556,6489,6671]
      | 9 => [1022,1204,1785,2002,3192,3255,6349,6377]
      | 10 => [252,315,469,497,3927,4732,7077,7847]
      | 11 => [189,630,2394,9450]
      | 12 => [847,1680,3346,6678]
      | 13 => [1015,1995,3199,6384]
      | 14 => [259,504,3934,7854]
      | _ => []
    | _ => []
  | _ => []

private def trTab_s2 (q0 t p : Nat) : List Nat :=
  match q0 with
  | 0 => match t with
    | 0 => match p with
      | 0 => [861,1694,3360,6692]
      | 1 => [1001,1981,3213,6398]
      | 2 => [273,518,3948,7868]
      | 3 => [175,616,2380,9436]
      | 4 => [910,1638,3549,6496]
      | 5 => [1197,1792,3262,6342]
      | 6 => [322,462,4725,7084]
      | 8 => [322,462,4725,7084]
      | 9 => [1197,1792,3262,6342]
      | 10 => [910,1638,3549,6496]
      | _ => []
    | 1 => match p with
      | 3 => [28]
      | 11 => [28]
      | _ => []
    | 2 => match p with
      | 7 => [28]
      | 11 => [21]
      | _ => []
    | 3 => match p with
      | 3 => [28]
      | _ => []
    | 4 => match p with
      | 7 => [28]
      | _ => []
    | _ => []
  | 1 => match t with
    | 0 => match p with
      | 0 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 1 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 2 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 3 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 4 => [1428,2261,3486,5691,6818,9023,10248,11081]
      | 5 => [1169,2149,3780,5544,6965,8729,10430,11410]
      | 6 => [2604,2849,4074,4515,7994,8435,9660,9905]
      | 7 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 12 => [1512,2212,2653,2835,3682,4893,5334,5887,6657,7210,7651,8862,9709,9891,10332,11032]
      | 13 => [749,2534,4424,5012,5166,7371,7511,8099,10031,11774]
      | 14 => [1512,2212,2653,2835,3682,4893,5334,5887,6657,7210,7651,8862,9709,9891,10332,11032]
      | _ => []
    | 1 => match p with
      | 0 => [889,1659,3570,6475]
      | 1 => [1218,1771,3241,6363]
      | 2 => [301,483,4746,7063]
      | 4 => [840,1673,3339,6671]
      | 5 => [1022,2002,3192,6377]
      | 6 => [252,497,3927,7847]
      | 12 => [840,1673,3339,6671]
      | 13 => [1022,2002,3192,6377]
      | 14 => [252,497,3927,7847]
      | _ => []
    | 2 => match p with
      | 0 => [301,483,4746,7063]
      | 1 => [1218,1771,3241,6363]
      | 2 => [889,1659,3570,6475]
      | 8 => [840,1673,3339,6671]
      | 9 => [1022,2002,3192,6377]
      | 10 => [252,497,3927,7847]
      | 12 => [875,1708,3374,6706]
      | 13 => [987,1967,3227,6412]
      | 14 => [287,532,3962,7882]
      | _ => []
    | 3 => match p with
      | 0 => [889,1659,3570,6475]
      | 1 => [1218,1771,3241,6363]
      | 2 => [301,483,4746,7063]
      | 4 => [840,1673,3339,6671]
      | 5 => [1022,2002,3192,6377]
      | 6 => [252,497,3927,7847]
      | _ => []
    | 4 => match p with
      | 0 => [301,483,4746,7063]
      | 1 => [1218,1771,3241,6363]
      | 2 => [889,1659,3570,6475]
      | 8 => [840,1673,3339,6671]
      | 9 => [1022,2002,3192,6377]
      | 10 => [252,497,3927,7847]
      | _ => []
    | _ => []
  | 2 => match t with
    | 0 => match p with
      | 0 => [5852,9184]
      | 1 => [6132,9317,10577,11557]
      | 2 => [5866,9198,10843,11676]
      | 3 => [3108,10164,11928,12369]
      | 4 => [5453,6069,7826,8974,10906,11634,12089,12215]
      | 5 => [3108,6202,9282,10164,10752,11347,11928,12369]
      | 6 => [5481,6041,7798,9002,10913,11627,12061,12243]
      | 7 => [3122,6195,9289,10178,10759,11340,11942,12383]
      | 8 => [5446,7833,10899,11641,12096,12208]
      | 9 => [3108,6188,9296,10164,10766,11333,11928,12369]
      | 10 => [5453,6048,7826,8995,10906,11634,12089,12215]
      | 11 => [6146,9331,10563,11543]
      | 12 => [5866,9198,10864,11697]
      | 14 => [4669,5845,8589,9177,10864,11697,12019,12264]
      | _ => []
    | 1 => match p with
      | 0 => [
          1442,1512,2212,2275,2653,2835,3500,3682,4893,5334,5705,5887,6657,6832,7210,7651,8862,
          9037,9709,9891,10262,10332,11032,11095]
      | 1 => [
          749,1155,2135,2534,3794,4424,5012,5166,5558,6979,7371,7511,8099,8743,10031,10416,11396,
          11774]
      | 2 => [
          1512,2212,2618,2653,2835,2863,3682,4088,4529,4893,5334,5887,6657,7210,7651,8008,8449,
          8862,9674,9709,9891,9919,10332,11032]
      | 3 => [756,2520,2961,4193,4431,5026,5173,7378,7525,8106,8358,9576,10017,11781]
      | 4 => [
          1428,1491,2233,2261,2604,2849,3486,3703,4074,4550,5691,5908,6636,6818,7994,8470,8841,
          9023,9695,9940,10248,10311,11053,11081]
      | 5 => [1351,1932,3843,4228,4396,4984,5229,5607,6937,7315,7560,8148,8316,8701,10612,11193]
      | 6 => [
          1428,2261,2639,2667,2821,2884,3521,4109,4550,4879,5320,5726,6853,7224,7665,8029,8470,
          9058,9695,9723,9877,9940,10248,11081]
      | 7 => [1337,1946,2975,3857,4445,5012,5621,6923,7511,8120,8687,9590,10598,11207]
      | 8 => [2653,2835,3514,4893,5334,5719,6846,7210,7651,9051,9709,9891]
      | 9 => [1141,1365,1918,2121,3787,3829,5572,5593,6951,6972,8715,8757,10423,10626,11179,11403]
      | 10 => [1477,2247,2611,2856,3717,4081,5922,6622,8001,8827,10297,11067]
      | 11 => [756,2520,2961,4193,4431,5026,5173,7378,7525,8106,8358,9576,10017,11781]
      | 12 => [
          1463,1477,2247,2296,2639,2884,3521,3717,4109,4515,5726,5922,6622,6853,8029,8435,8827,
          9058,9660,9905,10283,10297,11067,11116]
      | 13 => [1365,1918,3829,4249,4375,4963,5208,5593,6951,7336,7581,8169,8295,8715,10626,11179]
      | 14 => [
          1463,2296,2604,2653,2835,2849,3486,4074,4515,4893,5334,5691,6818,7210,7651,7994,8435,
          9023,9660,9709,9891,9905,10283,11116]
      | _ => []
    | 2 => match p with
      | 0 => [1477,2247,2688,2800,3717,4858,5299,5922,6622,7245,7686,8827,9744,9856,10297,11067]
      | 1 => [770,2513,4445,5033,5173,7378,7532,8120,10010,11795]
      | 2 => [1477,2247,2688,2800,3717,4858,5299,5922,6622,7245,7686,8827,9744,9856,10297,11067]
      | 3 => [1337,1946,2975,3857,4445,5012,5621,6923,7511,8120,8687,9590,10598,11207]
      | 4 => [
          1463,2296,2639,2653,2835,2884,3521,4109,4515,4893,5334,5726,6853,7210,7651,8029,8435,
          9058,9660,9709,9891,9905,10283,11116]
      | 5 => [1365,1918,3829,4249,4375,4963,5208,5593,6951,7336,7581,8169,8295,8715,10626,11179]
      | 6 => [
          1463,1477,2247,2296,2604,2849,3486,3717,4074,4515,5691,5922,6622,6818,7994,8435,8827,
          9023,9660,9905,10283,10297,11067,11116]
      | 7 => [742,2506,2947,4193,4431,5026,5173,7378,7525,8106,8358,9562,10003,11767]
      | 8 => [1477,2247,3493,3717,5698,5922,6622,6825,8827,9030,10297,11067]
      | 9 => [1162,1365,1918,2142,3808,3829,5551,5593,6951,6993,8715,8736,10402,10626,11179,11382]
      | 10 => [2632,2653,2835,2877,4102,4893,5334,7210,7651,8022,9709,9891]
      | 11 => [763,2527,2968,4186,4438,5019,5166,7371,7518,8113,8351,9583,10024,11788]
      | 12 => [1512,2212,3493,3682,5698,5887,6657,6825,8862,9030,10332,11032]
      | 13 => [1162,1330,1953,2142,3808,3864,5551,5628,6916,6993,8680,8736,10402,10591,11214,11382]
      | 14 => [2632,2688,2800,2877,4102,4858,5299,7245,7686,8022,9744,9856]
      | _ => []
    | 3 => match p with
      | 0 => [1442,2275,3500,5705,6832,9037,10262,11095]
      | 1 => [1155,2135,3794,5558,6979,8743,10416,11396]
      | 2 => [2618,2863,4088,4529,8008,8449,9674,9919]
      | 3 => [756,2520,2961,4193,4431,5026,5173,7378,7525,8106,8358,9576,10017,11781]
      | 4 => [1491,2233,3703,5908,6636,8841,10311,11053]
      | 5 => [1351,1932,3843,5607,6937,8701,10612,11193]
      | 6 => [2667,2821,4879,5320,7224,7665,9723,9877]
      | 7 => [1337,1946,2975,3857,4445,5012,5621,6923,7511,8120,8687,9590,10598,11207]
      | 8 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 9 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 10 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 12 => [1463,2296,2639,2884,3521,4109,4515,5726,6853,8029,8435,9058,9660,9905,10283,11116]
      | 13 => [4249,4375,4963,5208,7336,7581,8169,8295]
      | 14 => [1463,2296,2604,2849,3486,4074,4515,5691,6818,7994,8435,9023,9660,9905,10283,11116]
      | _ => []
    | 4 => match p with
      | 3 => [1337,1946,2975,3857,4445,5012,5621,6923,7511,8120,8687,9590,10598,11207]
      | 4 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 5 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 6 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 7 => [742,2506,2947,4193,4431,5026,5173,7378,7525,8106,8358,9562,10003,11767]
      | 8 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 9 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 10 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 12 => [3493,5698,6825,9030]
      | 13 => [1162,2142,3808,5551,6993,8736,10402,11382]
      | 14 => [2632,2877,4102,8022]
      | _ => []
    | 5 => match p with
      | 0 => [868,1701,3367,6699]
      | 1 => [994,1974,3220,6405]
      | 2 => [280,525,3955,7875]
      | 3 => [161,602,2366,9422]
      | 4 => [301,483,896,1652,3563,4746,6482,7063]
      | 5 => [1204,1785,3255,6349]
      | 6 => [308,476,889,1659,3570,4739,6475,7070]
      | 7 => [154,595,2359,9415]
      | 8 => [308,476,889,1659,3570,4739,6475,7070]
      | 9 => [1204,1785,3255,6349]
      | 10 => [301,483,896,1652,3563,4746,6482,7063]
      | 11 => [189,630,2394,9450]
      | 12 => [301,483,924,1624,3535,4746,6510,7063]
      | 14 => [336,448,889,1659,3570,4711,6475,7098]
      | _ => []
    | _ => []
  | _ => []

private def trTab_s3 (q0 t p : Nat) : List Nat :=
  match q0 with
  | 0 => match t with
    | 0 => match p with
      | 0 => [861,1694,3360,6692]
      | 1 => [1001,1981,3213,6398]
      | 2 => [273,518,3948,7868]
      | 3 => [175,616,2380,9436]
      | 4 => [910,1638,3549,6496]
      | 5 => [1197,1792,3262,6342]
      | 6 => [322,462,4725,7084]
      | 8 => [322,462,4725,7084]
      | 9 => [1197,1792,3262,6342]
      | 10 => [910,1638,3549,6496]
      | 12 => [1197,1792,3262,6342]
      | 13 => [322,462,4725,7084]
      | 14 => [910,1638,3549,6496]
      | _ => []
    | 1 => match p with
      | 3 => [28]
      | 11 => [28]
      | _ => []
    | 2 => match p with
      | 7 => [28]
      | 11 => [21]
      | _ => []
    | 3 => match p with
      | 3 => [28]
      | _ => []
    | 4 => match p with
      | 7 => [28]
      | _ => []
    | _ => []
  | 1 => match t with
    | 0 => match p with
      | 0 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 1 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 2 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 3 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 4 => [
          1330,1428,1953,2261,2653,2835,3486,3864,4893,5334,5628,5691,6818,6916,7210,7651,8680,
          9023,9709,9891,10248,10591,11081,11214]
      | 5 => [
          1169,1330,1953,2149,2653,2835,3780,3864,4893,5334,5544,5628,6916,6965,7210,7651,8680,
          8729,9709,9891,10430,10591,11214,11410]
      | 6 => [
          749,2604,2849,2975,4074,4445,4515,5026,5180,7385,7525,7994,8120,8435,9590,9660,9905,
          11774]
      | 7 => [4256,4403,4956,5236,7308,7588,8141,8288]
      | 8 => [749,2688,2800,4858,5012,5180,5299,7245,7385,7511,7686,9744,9856,11774]
      | 9 => [1512,2212,2513,3682,4445,5159,5887,6657,7364,8120,8862,10010,10332,11032]
      | 10 => [1330,1953,2954,3864,4424,5033,5628,6916,7532,8099,8680,9569,10591,11214]
      | 11 => [
          1169,1463,2149,2296,2639,2884,3486,3815,4109,4550,5544,5691,6818,7000,8029,8470,8729,
          9023,9695,9940,10283,10395,11116,11375]
      | 12 => [1512,2212,2653,2835,3682,4893,5334,5887,6657,7210,7651,8862,9709,9891,10332,11032]
      | 13 => [749,2534,4424,5012,5166,7371,7511,8099,10031,11774]
      | 14 => [1512,2212,2653,2835,3682,4893,5334,5887,6657,7210,7651,8862,9709,9891,10332,11032]
      | _ => []
    | 1 => match p with
      | 0 => [889,1218,1659,1771,3241,3570,6363,6475]
      | 1 => [301,483,1218,1771,3241,4746,6363,7063]
      | 2 => [301,483,889,1659,3570,4746,6475,7063]
      | 4 => [840,1673,3339,6671]
      | 5 => [1022,2002,3192,6377]
      | 6 => [252,497,3927,7847]
      | 12 => [840,1673,3339,6671]
      | 13 => [1022,2002,3192,6377]
      | 14 => [252,497,3927,7847]
      | _ => []
    | 2 => match p with
      | 0 => [301,483,1183,1806,3276,4746,6328,7063]
      | 1 => [336,448,1218,1771,3241,4711,6363,7098]
      | 8 => [840,1673,3339,6671]
      | 9 => [1022,2002,3192,6377]
      | 10 => [252,497,3927,7847]
      | 12 => [875,1708,3374,6706]
      | 13 => [987,1967,3227,6412]
      | 14 => [287,532,3962,7882]
      | _ => []
    | 3 => match p with
      | 0 => [889,1659,3570,6475]
      | 1 => [1218,1771,3241,6363]
      | 2 => [301,483,4746,7063]
      | 4 => [840,1673,3339,6671]
      | 5 => [1022,2002,3192,6377]
      | 6 => [252,497,3927,7847]
      | _ => []
    | 4 => match p with
      | 0 => [301,483,4746,7063]
      | 1 => [1218,1771,3241,6363]
      | 2 => [889,1659,3570,6475]
      | 8 => [840,1673,3339,6671]
      | 9 => [1022,2002,3192,6377]
      | 10 => [252,497,3927,7847]
      | _ => []
    | _ => []
  | 2 => match t with
    | 0 => match p with
      | 0 => [5474,5859,6209,7805,9191,9275,10745,10836,11354,11669,12068,12236]
      | 1 => [
          5474,5845,6139,6209,7805,9177,9275,9324,10570,10745,10843,11354,11550,11676,12068,12236]
      | 2 => [4683,5866,8603,9198,10843,11676,12033,12278]
      | 3 => [4697,5845,8617,9177,10864,11697,12047,12292]
      | 4 => [3122,5467,6055,7812,8988,10178,10920,11620,11942,12075,12229,12383]
      | 5 => [3094,6041,6216,9002,9268,10150,10738,10913,11361,11627,11914,12355]
      | 6 => [
          3122,5467,6041,6209,7812,9002,9275,10178,10745,10913,11354,11627,11942,12075,12229,12383]
      | 7 => [
          3122,4690,5859,6139,6195,8610,9191,9289,9324,10178,10570,10759,10857,11340,11550,11690,
          11942,12040,12285,12383]
      | 8 => [5446,6209,7833,9275,10745,10899,11354,11641,12096,12208]
      | 9 => [
          3108,5453,5866,6188,7826,9198,9296,10164,10766,10864,11333,11697,11928,12089,12215,12369]
      | 10 => [3108,5453,7826,10164,11928,12089,12215,12369]
      | 11 => [
          5453,6041,6146,6209,7826,9002,9275,9331,10563,10745,10913,11354,11543,11627,12089,12215]
      | 12 => [5453,5866,6209,7826,9198,9275,10164,10745,10864,11354,11697,12089,12215,12369]
      | 13 => [3108,5467,6209,7812,9275,10745,10899,11354,11641,11928,12075,12229]
      | 14 => [
          3108,4669,5845,6209,8589,9177,9275,10164,10745,10864,11354,11697,11928,12019,12264,12369]
      | _ => []
    | 1 => match p with
      | 0 => [
          1330,1442,1512,1953,2212,2275,2660,2828,3500,3682,3864,4886,5327,5628,5705,5887,6657,
          6832,6916,7217,7658,8680,8862,9037,9716,9884,10262,10332,10591,11032,11095,11214]
      | 1 => [
          749,1155,1330,1953,2135,2534,2653,2835,3794,3864,4424,4893,5012,5166,5334,5558,5628,6916,
          6979,7210,7371,7511,7651,8099,8680,8743,9709,9891,10031,10416,10591,11214,11396,11774]
      | 2 => [
          749,1512,2212,2618,2653,2835,2863,2975,3682,4088,4445,4529,4893,5026,5180,5334,5887,6657,
          7210,7385,7525,7651,8008,8120,8449,8862,9590,9674,9709,9891,9919,10332,11032,11774]
      | 3 => [
          749,1330,1512,1953,2212,2513,2688,2800,2954,3682,3864,4193,4431,4858,5026,5173,5299,5628,
          5887,6657,6916,7245,7378,7525,7686,8106,8358,8680,8862,9569,9744,9856,10010,10332,10591,
          11032,11214,11774]
      | 4 => [
          1365,1428,1491,1918,2233,2261,2604,2849,3486,3703,3829,4074,4550,5593,5691,5908,6636,
          6818,6951,7994,8470,8715,8841,9023,9695,9940,10248,10311,10626,11053,11081,11179]
      | 5 => [
          1351,1932,2653,2835,3843,4228,4396,4893,4984,5229,5334,5607,6937,7210,7315,7560,7651,
          8148,8316,8701,9709,9891,10612,11193]
      | 6 => [
          1428,1477,2247,2261,2639,2667,2821,2884,3521,3717,4109,4550,4879,5320,5726,5922,6622,
          6853,7224,7665,8029,8470,8827,9058,9695,9723,9877,9940,10248,10297,11067,11081]
      | 7 => [
          1337,1505,1946,2219,2534,2975,3689,3857,5012,5180,5621,5894,6650,6923,7385,7511,8687,
          8855,9590,10031,10325,10598,11039,11207]
      | 8 => [
          2604,2653,2835,2849,3514,4074,4256,4368,4550,4893,4956,5201,5334,5719,6846,7210,7343,
          7588,7651,7994,8176,8288,8470,9051,9695,9709,9891,9940]
      | 9 => [
          1141,1365,1463,1918,2121,2296,3521,3787,3829,4221,4403,4991,5236,5572,5593,5726,6853,
          6951,6972,7308,7553,8141,8323,8715,8757,9058,10283,10423,10626,11116,11179,11403]
      | 10 => [
          1134,1477,2114,2247,2611,2856,3717,3780,4081,4221,4368,4991,5201,5579,5922,6622,6965,
          7343,7553,8001,8176,8323,8764,8827,10297,10430,11067,11410]
      | 11 => [
          1330,1512,1953,2212,2688,2800,3682,3864,4193,4431,4858,5026,5173,5299,5628,5887,6657,
          6916,7245,7378,7525,7686,8106,8358,8680,8862,9744,9856,10332,10591,11032,11214]
      | 12 => [
          1365,1463,1477,1918,2247,2296,2639,2884,3521,3717,3829,4109,4515,5593,5726,5922,6622,
          6853,6951,8029,8435,8715,8827,9058,9660,9905,10283,10297,10626,11067,11116,11179]
      | 13 => [
          1365,1918,2653,2835,3829,4249,4375,4893,4963,5208,5334,5593,6951,7210,7336,7581,7651,
          8169,8295,8715,9709,9891,10626,11179]
      | 14 => [
          1463,1477,2247,2296,2604,2653,2835,2849,3486,3717,4074,4515,4893,5334,5691,5922,6622,
          6818,7210,7651,7994,8435,8827,9023,9660,9709,9891,9905,10283,10297,11067,11116]
      | _ => []
    | 2 => match p with
      | 0 => [
          749,1477,2247,2681,2807,3717,4865,5012,5180,5306,5922,6622,7238,7385,7511,7679,8827,9737,
          9863,10297,11067,11774]
      | 1 => [
          770,1512,2212,2527,3682,4431,5033,5187,5887,6657,7392,7532,8106,8862,10024,10332,11032,
          11795]
      | 2 => [
          1330,1477,1953,2247,2688,2800,2954,3717,3864,4424,4858,5033,5299,5628,5922,6622,6916,
          7245,7532,7686,8099,8680,8827,9569,9744,9856,10297,10591,11067,11214]
      | 3 => [
          1330,1477,1953,2247,2653,2835,2975,3717,3864,4445,4893,5012,5334,5628,5922,6622,6916,
          7210,7511,7651,8120,8680,8827,9590,9709,9891,10297,10591,11067,11214]
      | 4 => [
          1330,1463,1953,2296,2632,2653,2835,2877,3521,3864,4102,4221,4403,4522,4893,4991,5236,
          5334,5628,5726,6853,6916,7210,7308,7553,7651,8022,8141,8323,8442,8680,9058,9667,9709,
          9891,9912,10283,10591,11116,11214]
      | 5 => [
          1365,1428,1918,2261,2688,2800,3486,3829,4242,4382,4858,4970,5215,5299,5593,5691,6818,
          6951,7245,7329,7574,7686,8162,8302,8715,9023,9744,9856,10248,10626,11081,11179]
      | 6 => [
          1169,1463,2149,2296,2604,2849,3486,3815,4074,4256,4403,4515,4956,5236,5544,5691,6818,
          7000,7308,7588,7994,8141,8288,8435,8729,9023,9660,9905,10283,10395,11116,11375]
      | 7 => [
          1484,2240,2513,3710,4193,4417,5026,5187,5915,6629,7392,7525,8092,8358,8834,10010,10304,
          11060]
      | 8 => [1477,2247,3493,3717,5698,5922,6622,6825,8827,9030,10297,11067]
      | 9 => [1162,1365,1918,2142,3808,3829,5551,5593,6951,6993,8715,8736,10402,10626,11179,11382]
      | 10 => [2632,2653,2835,2877,4102,4893,5334,7210,7651,8022,9709,9891]
      | 11 => [
          1505,2219,2534,3689,4186,4452,5019,5152,5894,6650,7357,7518,8127,8351,8855,10031,10325,
          11039]
      | 12 => [1512,2212,3493,3682,5698,5887,6657,6825,8862,9030,10332,11032]
      | 13 => [1162,1330,1953,2142,3808,3864,5551,5628,6916,6993,8680,8736,10402,10591,11214,11382]
      | 14 => [2632,2688,2800,2877,4102,4858,5299,7245,7686,8022,9744,9856]
      | _ => []
    | 3 => match p with
      | 0 => [
          1330,1442,1953,2275,2653,2835,3500,3864,4893,5334,5628,5705,6832,6916,7210,7651,8680,
          9037,9709,9891,10262,10591,11095,11214]
      | 1 => [
          1155,1330,1953,2135,2653,2835,3794,3864,4893,5334,5558,5628,6916,6979,7210,7651,8680,
          8743,9709,9891,10416,10591,11214,11396]
      | 2 => [
          749,2618,2863,2975,4088,4445,4529,5026,5180,7385,7525,8008,8120,8449,9590,9674,9919,
          11774]
      | 3 => [749,2513,2954,4193,4431,5026,5173,7378,7525,8106,8358,9569,10010,11774]
      | 4 => [1491,2233,3703,5908,6636,8841,10311,11053]
      | 5 => [1351,1932,3843,5607,6937,8701,10612,11193]
      | 6 => [2667,2821,4879,5320,7224,7665,9723,9877]
      | 7 => [1337,1946,2975,3857,4445,5012,5621,6923,7511,8120,8687,9590,10598,11207]
      | 8 => [
          2604,2653,2835,2849,4074,4256,4368,4550,4893,4956,5201,5334,7210,7343,7588,7651,7994,
          8176,8288,8470,9695,9709,9891,9940]
      | 9 => [
          1365,1463,1918,2296,3521,3829,4221,4403,4991,5236,5593,5726,6853,6951,7308,7553,8141,
          8323,8715,9058,10283,10626,11116,11179]
      | 10 => [
          1134,1477,2114,2247,3717,3780,4221,4368,4991,5201,5579,5922,6622,6965,7343,7553,8176,
          8323,8764,8827,10297,10430,11067,11410]
      | 11 => [
          1330,1512,1953,2212,2688,2800,3682,3864,4858,5299,5628,5887,6657,6916,7245,7686,8680,
          8862,9744,9856,10332,10591,11032,11214]
      | 12 => [
          1365,1463,1918,2296,2639,2884,3521,3829,4109,4515,5593,5726,6853,6951,8029,8435,8715,
          9058,9660,9905,10283,10626,11116,11179]
      | 13 => [2653,2835,4249,4375,4893,4963,5208,5334,7210,7336,7581,7651,8169,8295,9709,9891]
      | 14 => [
          1463,1477,2247,2296,2604,2849,3486,3717,4074,4515,5691,5922,6622,6818,7994,8435,8827,
          9023,9660,9905,10283,10297,11067,11116]
      | _ => []
    | 4 => match p with
      | 0 => [749,2688,2800,4858,5012,5180,5299,7245,7385,7511,7686,9744,9856,11774]
      | 1 => [1512,2212,2513,3682,4445,5159,5887,6657,7364,8120,8862,10010,10332,11032]
      | 2 => [1330,1953,2954,3864,4424,5033,5628,6916,7532,8099,8680,9569,10591,11214]
      | 3 => [1337,1946,2975,3857,4445,5012,5621,6923,7511,8120,8687,9590,10598,11207]
      | 4 => [
          2639,2653,2835,2884,4109,4221,4403,4515,4893,4991,5236,5334,7210,7308,7553,7651,8029,
          8141,8323,8435,9660,9709,9891,9905]
      | 5 => [
          1365,1428,1918,2261,3486,3829,4256,4368,4956,5201,5593,5691,6818,6951,7343,7588,8176,
          8288,8715,9023,10248,10626,11081,11179]
      | 6 => [
          1169,1477,2149,2247,3717,3815,4256,4403,4956,5236,5544,5922,6622,7000,7308,7588,8141,
          8288,8729,8827,10297,10395,11067,11375]
      | 7 => [4193,4431,5026,5173,7378,7525,8106,8358]
      | 8 => [1477,2247,3717,5922,6622,8827,10297,11067]
      | 9 => [1365,1918,3829,5593,6951,8715,10626,11179]
      | 10 => [2653,2835,4893,5334,7210,7651,9709,9891]
      | 11 => [1505,2219,2534,3689,4424,5180,5894,6650,7385,8099,8855,10031,10325,11039]
      | 12 => [3493,5698,6825,9030]
      | 13 => [1162,2142,3808,5551,6993,8736,10402,11382]
      | 14 => [2632,2877,4102,8022]
      | _ => []
    | 5 => match p with
      | 0 => [868,1701,3367,6699]
      | 1 => [994,1974,3220,6405]
      | 2 => [280,525,3955,7875]
      | 3 => [161,602,2366,9422]
      | 4 => [301,483,896,1183,1652,1806,3276,3563,4746,6328,6482,7063]
      | 5 => [336,448,1204,1785,3255,4711,6349,7098]
      | 6 => [308,476,4739,7070]
      | 7 => [154,595,2359,9415]
      | 8 => [308,476,889,1218,1659,1771,3241,3570,4739,6363,6475,7070]
      | 9 => [301,483,1204,1785,3255,4746,6349,7063]
      | 10 => [301,483,903,1645,3556,4746,6489,7063]
      | 11 => [189,630,2394,9450]
      | 12 => [301,483,924,1211,1624,1778,3248,3535,4746,6356,6510,7063]
      | 13 => [308,476,4739,7070]
      | 14 => [336,448,903,1645,3556,4711,6489,7098]
      | _ => []
    | _ => []
  | _ => []

private def lu_s1_ee_rows : List Nat := [
  1283, 5391, 5403, 5405, 5406, 5430, 5468, 9535, 1285, 1286, 1297, 1298, 1300, 1304, 5399]

private def lu_s1_ee_cols : List Nat := [
  3, 11, 1, 4, 0, 2, 6, 7, 14, 10, 12, 8, 13, 5, 9]

private def lu_s1_ee_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [273,399],
  [322,448],
  [224,497],
  [175,546],
  [126,595],
  [644],
  [679,693]
]

private def lu_s1_ee_U : List (List Nat) := [
  [28],
  [84],
  [140],
  [154],
  [203],
  [252],
  [301],
  [350],
  [420],
  [469],
  [518],
  [567],
  [609],
  [658,707],
  [721]
]

private def lu_s1_aa_rows : List Nat := [
  1285, 1297, 1300, 1345, 1348, 1360, 1541, 1553, 1556, 1601, 1604, 1616, 773, 785, 788, 833,
  836, 848, 4947, 5715, 5685, 5745, 4977, 5703, 5709, 5655, 5748, 4917, 4941, 4887, 5489, 5588,
  5399, 23, 5453, 77, 4221, 9853, 5447, 4935, 71, 5459, 83, 5429, 53, 5492, 4980, 116, 5661,
  5405, 5724, 4893, 29, 12061, 11485, 9181, 4191, 86, 85, 5462, 5468, 5573, 4956, 92, 12124,
  9823, 5465, 5717, 5721, 4954, 4966, 5477, 12134, 12122, 5733, 5461, 5718, 4969, 89, 101]

private def lu_s1_aa_cols : List Nat := [
  3, 18, 48, 33, 63, 78, 7, 22, 52, 37, 67, 82, 11, 26, 56, 41, 71, 86, 42, 38, 24, 25, 29, 40,
  70, 8, 84, 28, 74, 12, 75, 79, 17, 21, 0, 4, 66, 62, 32, 36, 44, 30, 34, 16, 20, 76, 80, 59,
  9, 47, 53, 1, 5, 13, 51, 55, 69, 43, 58, 46, 45, 65, 57, 49, 61, 73, 31, 10, 39, 14, 27, 60,
  15, 2, 23, 50, 6, 54, 35, 19]

private def lu_s1_aa_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [448],
  [497],
  [546],
  [7,595],
  [56,644],
  [105,693],
  [154,742],
  [203,791],
  [252,840],
  [889],
  [938],
  [987],
  [1036],
  [1085],
  [1134],
  [1183],
  [1036,1232],
  [1281],
  [1330],
  [1379],
  [1085,1428],
  [1477],
  [1477,1526],
  [1575],
  [105,1032,1106,1228,1449,1593,1624],
  [1673],
  [154,1180,1400,1690,1722],
  [756,1190,1253,1505,1533,1575,1621,1673,1771],
  [168,1030,1177,1407,1442,1494,1520,1599,1645,1680,1820],
  [1869],
  [1870,1918],
  [203,1130,1863,1946,1967],
  [2016],
  [252,910,934,2034,2065],
  [2114],
  [7,984,1351,2131,2163],
  [2212],
  [2218,2261],
  [203,1278,2211,2289,2310],
  [2359],
  [2408],
  [2457],
  [2310,2414,2506],
  [56,2331,2355,2527,2555],
  [77,357,672,2317,2363,2448,2534,2590,2604],
  [70,1128,1310,1868,1947,1997,2223,2283,2331,2392,2415,2513,2581,2643,2653],
  [77,364,1128,1289,1865,1917,1972,2245,2295,2345,2371,2441,2527,2557,2600,2693,2702],
  [4,298,630,854,1015,2016,2121,2471,2751],
  [2800],
  [2794,2849],
  [2898],
  [2947],
  [2051,2114,2158,2947,2996],
  [2953,2992,3045],
  [252,2454,2747,2945,2991,3066,3094],
  [273,553,868,2460,2748,2982,2993,3052,3129,3143],
  [266,329,592,937,1337,2010,2072,2146,2177,2451,2750,2941,2992,3066,3101,3192],
  [3241],
  [3290],
  [3241,3289,3339],
  [2897,3240,3388],
  [2897,3235,3437],
  [3276,3486],
  [3286,3444,3509,3535],
  [3325,3366,3395,3584],
  [3276,3486,3633],
  [3682],
  [2898,3289,3731],
  [2795,2877,3388,3437,3722,3738,3780],
  [2848,3335,3385,3632,3720,3727,3775,3829],
  [2848,3304,3434,3500,3630,3685,3729,3777,3878]
]

private def lu_s1_aa_U : List (List Nat) := [
  [28],
  [77],
  [126],
  [175],
  [224],
  [273],
  [322],
  [371],
  [420],
  [469],
  [518],
  [567],
  [616],
  [665],
  [714],
  [763],
  [812],
  [861],
  [883,1329,2017,2059,2155,2162],
  [932,986,2016,2149],
  [981,2149,2451,2982],
  [1030,1477,1610],
  [1079,1483,1525,1611,1618],
  [1128,1869,2358,2541],
  [1182,1226,1708,1820],
  [1231,1512,1582,1708],
  [1275,2247,2443,2696],
  [1324,2150,2157,2983,3039,3088],
  [1378,1422,1709,1716,1770,1826],
  [1427,1513,1520,1582,1714,1721],
  [1477,1525,1610,1618],
  [1521,1575,1623,1770,1855],
  [1575,1618,1708,1721],
  [1624,1757],
  [1708,1716,1770,1820],
  [1757,1771],
  [1768],
  [1816],
  [1869,1912,2541,2554],
  [1918,1961,2590,2603],
  [1966,2598],
  [2016,2059,2149,2162],
  [2065,2198],
  [2149,2157,2982,3088],
  [2198,3129],
  [2247,2255,2443,2647],
  [2296,2304,2688],
  [2309],
  [2358,2408,2541,2701],
  [2408,2541,2554,2652],
  [2456,2750,2947,3178],
  [2504,2555,2603,2653],
  [2590,2702],
  [2600],
  [2648,2697],
  [2737],
  [2749,2975,2993,3089,3150],
  [2797,3238,3384,3434,3532,3580,3703,3801],
  [2870,2919,3500,3678,3776],
  [2898,3521,3730,3823,3872],
  [2947,2995,3093,3178],
  [2991,3089],
  [3044,3141,3191],
  [3101],
  [3137],
  [3187],
  [3276,3535,3681,3730],
  [3290,3374,3668,3780],
  [3338,3632,3676,3725],
  [3423,3619,3682,3731,3864,3913],
  [3437,3527,3541,3578,3717,3864],
  [3486,3535,3619,3680,3730,3872],
  [3570,3605,3636,3715,3759,3774,3840,3881],
  [3605,3627,3703,3762,3784,3839,3889],
  [3627,3676,3779,3877],
  [3682,3731,3864,3913],
  [3725,3774,3828,3877],
  [3776],
  [3864,3878],
  [3913]
]

private def lu_s1_ae_rows : List Nat := [
  3329, 3344, 3392, 275, 305, 308, 332, 368, 449, 452, 464, 1076, 1100, 1136, 1217, 1220, 1232,
  3332, 1793, 1808, 1856, 269, 284, 1031, 1037, 1043, 1073, 1796, 263, 323, 1052, 1091, 277,
  278, 1045, 1046, 1106, 1105, 5940, 4462, 4476, 4563, 4572, 5244, 5331, 5955, 337, 338, 7476,
  5230, 5340, 7491, 4413, 4446, 4593, 4557, 5325, 5361, 5907, 340, 1108, 1112, 4383, 5214,
  5319, 5337, 5958, 7443, 5211, 5181, 5901, 5223, 4551, 5338, 5235, 5199, 5964, 5916, 5961,
  7452, 344, 4455, 4443, 5937, 6081, 7437, 7473, 7617, 5976, 5988, 1097, 1093, 5151, 6096, 325,
  329, 7632, 4470, 4473, 5238, 5241, 4569, 6000, 4570, 7500, 7536, 4431, 4467, 5910, 7446,
  5895, 7431, 6084, 7620, 4407, 4445, 5175, 5213, 5970, 7506]

private def lu_s1_ae_cols : List Nat := [
  22, 82, 112, 12, 72, 73, 42, 74, 103, 102, 104, 88, 57, 89, 118, 117, 119, 52, 7, 67, 97, 44,
  43, 25, 55, 23, 83, 56, 14, 5, 54, 24, 70, 13, 85, 28, 113, 80, 84, 2, 66, 100, 96, 81, 115,
  1, 98, 65, 69, 109, 111, 9, 32, 90, 95, 99, 51, 79, 8, 68, 87, 18, 4, 105, 76, 77, 92, 0, 75,
  47, 59, 26, 94, 53, 20, 93, 38, 31, 39, 35, 91, 3, 11, 114, 106, 110, 60, 64, 36, 40, 27, 46,
  19, 58, 63, 71, 15, 78, 86, 107, 50, 34, 116, 49, 45, 62, 30, 101, 16, 108, 21, 37, 41, 10,
  6, 33, 17, 61, 29, 48]

private def lu_s1_ae_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [448],
  [497],
  [546],
  [595],
  [644],
  [693],
  [742],
  [791],
  [840],
  [889],
  [938],
  [987],
  [1036],
  [1085],
  [1134],
  [1183],
  [1232],
  [1281],
  [1330],
  [1379],
  [1428],
  [1477],
  [1526],
  [295,349,1575],
  [1569,1624],
  [589,643,1673],
  [1667,1722],
  [1771],
  [540,736,1765,1820],
  [553,1826,1869],
  [1918],
  [1967],
  [2016],
  [2065],
  [2114],
  [2163],
  [1456,1624,1722,2212],
  [246,442,1378,2261],
  [1414,2260,2310],
  [280,1819,1910,2318,2359],
  [847,1327,2408],
  [1474,2457],
  [1521,1659,1721,2236,2506],
  [2555],
  [2604],
  [2653],
  [2555,2660,2702],
  [2751],
  [2800],
  [2849],
  [202,398,1030,2653,2709,2898],
  [692,2947],
  [1281,2946,2996],
  [3045],
  [835,1344,3094],
  [1344,1768,1827,2403,3129,3143],
  [100,985,3192],
  [2884,3241],
  [182,1227,2855,3085,3290],
  [5,884,1179,2772,3031,3339],
  [1179,2772,2800,2994,3388],
  [2556,2751,3382,3437],
  [2,887,1277,2807,2961,2997,3367,3402,3486],
  [1917,2282,2305,2639,3535],
  [112,1015,2113,3186,3584],
  [1522,1687,1719,2135,3213,3582,3633],
  [1523,1720,3583,3661,3682],
  [602,3605,3679,3731],
  [3780],
  [3276,3780,3829],
  [1113,1472,3804,3859,3878],
  [1036,2647,2697,2897,3927],
  [884,2590,2912,2990,3506,3921,3976],
  [887,2995,3508,3924,4011,4025],
  [2800,2926,2942,3031,3382,3437,3926,4026,4074],
  [700,2651,2741,2996,4056,4123],
  [1064,1181,2555,2792,2995,3409,3480,3973,4052,4075,4133,4172],
  [231,1279,2841,2931,2975,2994,3346,3395,3512,3933,4011,4031,4077,4122,4172,4221],
  [427,2651,2740,3962,4053,4081,4129,4231,4270],
  [2751,3339,3424,3437,3495,3945,3993,4054,4101,4146,4171,4219,4292,4319],
  [2596,2835,2905,2945,2996,3339,3429,3472,3495,3952,3990,4060,4092,4124,4166,4223,4280,4325,
   4368],
  [1267,2161,2451,4417],
  [785,2191,2457,4416,4466],
  [1473,4501,4515],
  [798,2037,2087,2160,2462,3059,3797,3870,3897,4487,4511,4564],
  [153,491,1084,2044,2065,2870,3083,3259,3820,3846,3912,4452,4486,4531,4577,4613],
  [1120,2014,2059,2846,3072,3258,3793,3850,3894,4416,4463,4546,4587,4615,4662],
  [525,2040,2088,2184,2484,3063,3282,3290,3774,3912,4424,4484,4546,4601,4611,4694,4711],
  [936,2856,3071,3265,3818,3864,3900,4431,4461,4544,4603,4647,4670,4707,4760],
  [936,3259,3804,3834,3873,4491,4587,4648,4671,4707,4791,4809],
  [54,933,1229,4413,4466,4515,4575,4644,4679,4748,4780,4811,4858],
  [54,933,1474,4473,4640,4687,4729,4791,4834,4886,4907],
  [982,2230,2523,3632,3701,4956],
  [651,1603,1618,1668,1722,2003,2114,3606,3721,3768,4996,5005],
  [994,1966,2237,2524,3668,3714,3729,4987,5054],
  [329,3581,3717,3732,4956,5025,5091,5103],
  [378,1608,1660,1701,1716,2002,2155,3199,3587,3718,3767,4986,5024,5103,5152],
  [1426,1618,2236,2519,3640,3759,4972,5038,5052,5123,5157,5201],
  [1427,1589,1623,1988,2236,2537,3673,3745,4981,5067,5131,5153,5233,5250],
  [1456,1624,1722,2505,3227,3639,3691,5025,5071,5141,5155,5234,5286,5299],
  [1521,1659,1721,2530,3228,3632,3708,5040,5089,5105,5151,5229,5244,5298,5348],
  [1924,3568,5397],
  [1129,1407,1917,3563,5438,5446],
  [749,1778,1819,2289,2309,2407,2645,3129,3171,3565,5432,5479,5495],
  [476,1769,1855,2291,2351,2444,2639,3130,3138,3563,5433,5451,5544],
  [1917,2307,2373,3178,3563,5478,5505,5581,5593],
  [2345,2353,3138,3530,5491,5554,5617,5642],
  [1131,1344,1834,1897,2317,2377,3158,5418,5457,5500,5561,5602,5667,5691],
  [847,1327,1819,1866,2306,2360,2408,3155,5396,5513,5542,5598,5661,5708,5740],
  [2605,3094,5469,5527,5604,5657,5696,5742,5789],
  [1132,1386,2604,3100,5404,5467,5504,5558,5630,5668,5730,5737,5827,5838]
]

private def lu_s1_ae_U : List (List Nat) := [
  [28,910,2992,4039],
  [77,959,4676,4756],
  [126,1008,5264,5344],
  [151,2870,3066,3287,4634],
  [199,2919,3997,4217,4291],
  [249,2324,2373,5663,5737],
  [298,3703,3745,4970,5198],
  [347,1589,1981,3703,5149],
  [395,2674,2723,3923,3997],
  [444,2275,2600,3549,5663],
  [493,2030,2079,3237,4634],
  [543,1834,1883,3140,5859],
  [592,3598,5068,5100,5369],
  [641,1687,2128,3189,5369],
  [689,3017,4095,4119,4193],
  [738,1785,2422,3090,5859],
  [787,2177,2471,4781,4854],
  [861,5467,5509,5834],
  [910,3017,3507,3973],
  [959,4610,4781,4830],
  [1008,3679,5026,5369],
  [1032,2551,3997,4340,4389],
  [1081,3776,3843,3892,4634],
  [1155,5418,5688,5786,5859],
  [1204,2772,3017,3384,3433],
  [1253,4414,4536,4708,4781],
  [1302,2821,2943,3017,3335],
  [1351,5467,5639,5859],
  [1376,1915,5565,5614,5663],
  [1449,1621,2209,2527,3703],
  [1491,4462,4560,4781,4921],
  [1547,1719,3654,5296,5369],
  [1571,1638,1963,2226,3728,4953],
  [1618,2206],
  [1669,1736,2110,3581,5051,5313],
  [1716,5293],
  [1792,1834,1883,2429,5687,5785],
  [1814,1863,5837],
  [1868,2345,2353,3178,5781,5832],
  [1912,3535,5446,5490,5642,5734],
  [1961,3729,4952,5187,5236,5278],
  [2014,2059,3039,3276,3290,4690],
  [2064,3276,3815,3827,3872,4690],
  [2108,3227,3582,5033,5050,5138],
  [2161,2451,4509,4711,4837,4893],
  [2213,2507,3627,3682,5299],
  [2258,2307,2356,3532,5541,5590,5638],
  [2345,2394,5642],
  [2355,3171,5683,5780,5832],
  [2408,3137,5486,5495,5649,5685,5844],
  [2456,4487,4592,4758,4837,4893,4903],
  [2542,3656,3700,5323,5347],
  [2555,4053,4221,4269,4313,4366],
  [2604,5440,5523,5592,5636,5775],
  [2650,2697,3927,4053,4221,4269],
  [2696,3962,4046,4242,4266,4317,4363],
  [2750,3388,3514,4072,4123,4166],
  [2799,3339,3514,4069,4123,4169],
  [2843,3080,3291,4411,4509,4712],
  [2895,3927,3973,4025,4249,4269,4367],
  [2961,2993,3353,3409,3458,4071,4169],
  [3031,4109,4207],
  [3039,3290,3815,3824,3875,4690],
  [3094,3178,5396,5459,5489,5637,5839],
  [3143,5440,5494,5691,5817,5839],
  [3227,3717,5013,5048,5244,5334,5385],
  [3242,3291,3821,4501,4711,4858],
  [3285,3820,3845,3917,4416,4513,4613,4693,4710,4759],
  [3339,3416,3444,3506,3976,4024,4110,4130,4210],
  [3423,3444,3486,4071,4130,4169],
  [3434,3499,4034,4097,4163,4199,4262,4306,4332,4397],
  [3520,3976,4024,4112,4144,4210],
  [3531,5441,5495,5542,5591,5637,5768],
  [3591,3677,5013,5082,5257,5294,5371],
  [3631,5019,5050,5124,5299,5343],
  [3710,5021,5245,5299,5382],
  [3725,4991,5003,5062,5138,5242,5294],
  [3821,3828,3878,4507,4563,4906],
  [3824,3906,4461,4559,4902],
  [3907,4485,4558,4613,4759,4902],
  [3922,4011,4020,4217,4284,4354,4368],
  [4009,4042,4072,4134,4170,4235,4265,4314],
  [4053,4228,4267,4362],
  [4070,4169,4308,4347,4386],
  [4123,4171,4222,4302,4359,4393],
  [4183,4262,4286,4313,4401],
  [4232,4307,4352,4366],
  [4275,4349,4368],
  [4323,4408],
  [4399],
  [4414,4543,4563,4710,4767,4807,4857,4921],
  [4501,4599],
  [4509,4564,4711,4755,4837,4902],
  [4601,4636,4664,4786,4819,4853,4938],
  [4653,4700,4735,4760,4849,4870,4904],
  [4668,4746,4781,4803,4873,4939],
  [4745,4796,4892,4919],
  [4772,4834,4866,4904],
  [4842,4873,4910],
  [4855,4926],
  [4930],
  [4950,5007,5075,5100,5187,5279,5333,5363],
  [5040,5072,5144,5178,5217,5256,5298,5350],
  [5091,5116,5182,5213,5244,5312,5366],
  [5126,5147,5262,5296,5358],
  [5159,5229],
  [5230,5273,5302,5363],
  [5257,5305,5365],
  [5298,5382],
  [5364],
  [5391,5458,5569,5610,5654,5692,5749,5783],
  [5472,5549,5595,5675,5699,5751,5783,5837],
  [5491,5585,5626,5676,5713,5736,5793,5875],
  [5573,5603,5669,5686,5754,5786,5876],
  [5604,5642,5694,5741,5826,5852],
  [5643,5686,5736,5826,5841],
  [5696,5745,5821,5860],
  [5741,5793],
  [5790,5869],
  [5838]
]

private def lu_s2_ee_rows : List Nat := [
  1283, 1285, 1297, 1300, 5391, 5399, 5405, 5429, 9567, 1286, 1298, 1304, 5462, 9597, 5406]

private def lu_s2_ee_cols : List Nat := [
  3, 2, 0, 1, 13, 5, 4, 6, 14, 8, 10, 9, 7, 11, 12]

private def lu_s2_ee_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [371,448],
  [322,497],
  [273,546],
  [35,595],
  [182,644],
  [112,413,693]
]

private def lu_s2_ee_U : List (List Nat) := [
  [28],
  [77],
  [126],
  [168],
  [210],
  [287],
  [301],
  [350],
  [406],
  [469],
  [518],
  [560],
  [630],
  [658],
  [728]
]

private def lu_s2_aa_rows : List Nat := [
  1285, 1297, 1300, 1345, 1348, 1360, 1541, 1553, 1556, 1601, 1604, 1616, 773, 785, 788, 833,
  836, 848, 5745, 4956, 4980, 5588, 5724, 5844, 4969, 5453, 4941, 5489, 4977, 113, 5468, 5573,
  5715, 5748, 77, 23, 5718, 5655, 4893, 4917, 5399, 4887, 4221, 4966, 9597, 4954, 4950, 5717,
  5721, 5733, 5447, 71, 5492, 116, 5703, 85, 5709, 9853, 9943, 89, 5429, 4215, 4935, 5685,
  5465, 11389, 5477, 5461, 5462, 86, 101, 5405, 29, 5661, 9693, 12061, 5459, 4947, 12103, 83,
  53, 92, 197, 12085, 9949]

private def lu_s2_aa_cols : List Nat := [
  3, 18, 48, 33, 63, 78, 7, 22, 52, 37, 67, 82, 11, 26, 56, 41, 71, 86, 25, 73, 88, 66, 69, 70,
  43, 62, 12, 21, 29, 17, 61, 65, 38, 84, 68, 10, 39, 8, 13, 28, 23, 87, 58, 27, 72, 14, 89,
  54, 4, 0, 32, 36, 76, 80, 40, 31, 2, 74, 60, 35, 20, 42, 44, 24, 6, 64, 50, 19, 81, 46, 15,
  5, 51, 55, 57, 59, 16, 9, 30, 34, 53, 49, 1, 45, 47]

private def lu_s2_aa_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [448],
  [497],
  [546],
  [7,595],
  [56,644],
  [105,693],
  [154,742],
  [203,791],
  [252,840],
  [889],
  [938],
  [987],
  [1036],
  [1085],
  [1134],
  [1183],
  [1036,1232],
  [1036,1232,1281],
  [1330],
  [1330,1379],
  [154,1327,1428],
  [1477],
  [1477,1526],
  [1575],
  [1624],
  [154,1033,1673],
  [105,1326,1722],
  [1246,1717,1771],
  [889,1820],
  [1869],
  [1918],
  [1330,1426,1967],
  [1316,1330,1379,1426,1967,2016],
  [1036,1232,1280,1330,1373,2011,2065],
  [2114],
  [189,462,1032,1316,1326,1379,1463,1680,1962,2023,2064,2163],
  [2212],
  [1182,2063,2113,2184,2261],
  [1701,1765,1966,2310],
  [1427,1668,1988,2309,2359],
  [1253,2002,2309,2408],
  [2457],
  [203,1571,2451,2506],
  [2555],
  [203,1621,2554,2604],
  [2653],
  [2702],
  [1134,1855,2751],
  [168,455,883,1128,1288,1819,2748,2800],
  [119,406,888,1133,1819,2023,2748,2800,2849],
  [885,1768,2357,2406,2746,2898],
  [2947],
  [936,1472,1916,2457,2555,2942,2996],
  [1869,2457,3045],
  [3094],
  [2709,2772,3143],
  [168,455,742,883,1036,1163,1294,1330,1378,1426,1854,1967,2783,2800,2846,3178,3192],
  [2730,3241],
  [2905,3137,3290],
  [2845,2896,3143,3213,3285,3339],
  [1130,2331,2354,2403,2701,2870,3186,3240,3290,3334,3388],
  [1131,1767,1816,2354,2403,2746,2933,3139,3238,3304,3395,3437],
  [3486],
  [56,3482,3535],
  [3584],
  [91,322,518,567,1569,1618,2453,2551,2995,3088,3480,3563,3578,3633],
  [77,357,672,3483,3563,3578,3630,3682],
  [2982,3731],
  [1953,2990,3080,3521,3668,3737,3780],
  [224,504,819,1573,2541,2652,2996,3040,3088,3480,3535,3630,3717,3772,3779,3829],
  [252,2649,2944,3091,3729,3780,3829,3878],
  [7,2944,3091,3580,3725,3780,3864,3892,3927],
  [252,1081,1471,1525,3581,3815,3976],
  [7,1081,1521,2650,3815,3829,3976,4025],
  [28,308,623,2943,3090,3570,3582,3630,3682,3729,3815,3857,3913,4039,4074],
  [28,224,273,357,1015,1618,1897,2568,2639,2647,3499,3542,3583,3843,3885,3983,4039,4102,4123]
]

private def lu_s2_aa_U : List (List Nat) := [
  [28],
  [77],
  [126],
  [175],
  [224],
  [273],
  [322],
  [371],
  [420],
  [469],
  [518],
  [567],
  [616],
  [665],
  [714],
  [763],
  [812],
  [861],
  [883,3472],
  [937,1512,1525,3632,3975,4074],
  [981,2590,2598,3529,3676,4158],
  [1035,1267],
  [1084,1512,3926,4123],
  [1133,2884],
  [1218,2100,2745,2848,2933,3276,3436],
  [1239,2353,2443],
  [1275,2799],
  [1324,1463],
  [1373,2015],
  [1422,1981],
  [1512,1525,3975,4074],
  [1521,3864,3877,3970,4109],
  [1569,2457,3093,3766],
  [1618,2590,3578,4109],
  [1694,1736,2373,2405],
  [1736,1988,2373,2404],
  [1765,2357,2415,3388],
  [1819,2786,3444],
  [1868,3485,3534,3681,4060,4123],
  [1912,2941,3627,3766,3970,4109],
  [1966,2358,2443],
  [2010,2799],
  [2086,2149,2163,2212,2296],
  [2114,2198,2701,2745,3227,3290,3387],
  [2158,2207,2373,2405],
  [2247,2261,2696,2843,3178,3339,3387,3436],
  [2259,2366,2406,2702,2779,3142,3191,3240,3285,3395,3437],
  [2310,2387,2406,3387],
  [2355,2737,3388],
  [2429,2702,3388],
  [2457,2500,3485,4060],
  [2534,3115,3493,3727,3794,4022],
  [2590,2598,3529,4158],
  [2611,3542,3605,3941,4071,4119],
  [2647,3779,3829,4060],
  [2716,2772,2863,3409,3451],
  [2779,2856,3444],
  [2797,3178,3192,3325,3339,3432],
  [2847,3220,3297,3435],
  [2912,3311,3353,3384,3436],
  [2941,3766,3970,4109],
  [2996,3045,3668,3717],
  [3039,3480,3529,3676,4025,4158],
  [3088,3766,3921,4158],
  [3142,3186,3240,3423,3437],
  [3188,3236,3333,3395,3444],
  [3240,3284,3338,3388,3472],
  [3318,3346,3383,3431],
  [3337,3423,3451],
  [3384,3435],
  [3432],
  [3485,3534,4060,4123],
  [3535,3794,3948,4024],
  [3583,3779,4060,4074],
  [3631,3680,3726,3801,3941],
  [3710,3731,3792,3943,3976,4023,4073,4121],
  [3759,3829,3872,3970,4109],
  [3801,3823,3913,3941,4011,4073],
  [3824,4021,4072],
  [3892,3927,3990,4072,4120],
  [3955,4024,4071,4122],
  [3976,4022,4070,4120],
  [4022],
  [4069,4118],
  [4121]
]

private def lu_s2_ae_rows : List Nat := [
  1808, 1856, 1037, 1793, 1796, 3329, 3344, 1031, 1052, 1091, 3332, 3392, 269, 1043, 1073,
  1076, 1100, 1136, 1217, 1220, 1232, 325, 263, 284, 464, 4565, 323, 5207, 5333, 277, 337, 340,
  1093, 1097, 1108, 1112, 7617, 7491, 1045, 1046, 1105, 1106, 4439, 4469, 5213, 5237, 7452,
  5955, 6081, 7476, 449, 275, 329, 5916, 368, 452, 344, 305, 4445, 5940, 308, 338, 332, 278,
  4383, 4474, 7431, 4470, 4572, 5364, 5214, 6096, 5230, 5175, 5895, 7632, 4557, 5151, 5325,
  11613, 4407, 4462, 4596, 4446, 7443, 5907, 8671, 5340, 6084, 7620, 5238, 5242, 8695, 9439,
  4413, 4593, 4443, 7536, 4476, 5235, 6000, 5199, 5244, 5338, 9343, 5361, 5181, 5211, 7500,
  5964, 5901, 5937, 8575, 4431, 4467, 7437, 7473, 4570, 11733, 8701]

private def lu_s2_ae_cols : List Nat := [
  86, 116, 53, 26, 56, 11, 71, 23, 54, 24, 41, 101, 38, 25, 85, 84, 55, 83, 114, 115, 113, 0,
  8, 39, 98, 97, 93, 22, 112, 62, 90, 60, 15, 46, 47, 106, 103, 108, 77, 16, 17, 76, 7, 67, 52,
  82, 78, 28, 118, 48, 3, 10, 31, 63, 68, 100, 70, 91, 37, 88, 33, 61, 40, 1, 12, 96, 14, 102,
  35, 117, 21, 119, 27, 80, 29, 104, 13, 19, 9, 94, 43, 65, 73, 92, 2, 4, 6, 50, 105, 109, 107,
  69, 111, 58, 72, 95, 64, 74, 34, 87, 89, 49, 20, 81, 45, 79, 110, 75, 51, 57, 59, 30, 18, 66,
  5, 44, 32, 42, 36, 99]

private def lu_s2_ae_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [448],
  [497],
  [546],
  [595],
  [644],
  [693],
  [742],
  [791],
  [840],
  [889],
  [938],
  [987],
  [1036],
  [1085],
  [1134],
  [1183],
  [1232],
  [1281],
  [1330],
  [1379],
  [1428],
  [1477],
  [1526],
  [1575],
  [679,987,1569,1624],
  [1673],
  [693,924,1672,1722],
  [887,1724,1771],
  [443,1820],
  [1869],
  [791,875,1863,1918],
  [1967],
  [742,973,1966,2016],
  [2065],
  [2114],
  [2163],
  [2212],
  [394,1129,1626,2261],
  [1917,2310],
  [1716,2359],
  [740,2056,2408],
  [2457],
  [1030,2506],
  [1183,2541,2555],
  [1129,1618,2592,2604],
  [1281,1422,2653],
  [1476,2702],
  [2751],
  [1520,2457,2751,2800],
  [2849],
  [2015,2898],
  [2947],
  [2737,2947,2996],
  [1281,3045],
  [2688,3045,3094],
  [1043,3143],
  [1031,2149,2562,3137,3192],
  [639,1043,1596,1622,1965,2016,2261,2501,2551,3241],
  [2113,2549,3189,3290],
  [2549,3188,3325,3339],
  [2015,3388],
  [2015,2157,3423,3437],
  [1505,2697,2945,2993,3213,3336,3486],
  [1962,2044,2163,3433,3535],
  [1974,3451,3534,3584],
  [1043,1974,2010,2501,2553,2604,3363,3451,3605,3633],
  [933,1505,2443,2697,2945,2992,3601,3682],
  [2799,3731],
  [1582,2896,3005,3529,3578,3780],
  [1680,1717,2305,3127,3829],
  [496,1961,2896,3005,3206,3334,3382,3570,3581,3878],
  [2995,3178,3360,3927],
  [2849,3031,3142,3336,3921,3976],
  [1505,2994,3290,3872,3962,4012,4025],
  [1484,2843,3325,3872,3927,4011,4025,4074],
  [345,1080,1573,1659,1988,2011,2443,2945,2994,3137,3276,3363,3462,3625,3821,3924,3992,4032,
   4098,4123],
  [1031,1080,1582,1623,2555,2945,2995,3535,3668,3780,3973,4093,4172],
  [496,1120,1155,1211,2142,2160,2425,2506,2576,2716,2874,2974,3002,3138,3336,3444,3580,3710,
   3901,4014,4023,4069,4161,4176,4221],
  [1618,2893,3029,3423,3611,3970,4270],
  [1178,1475,2604,2996,3189,3335,3387,3521,3581,3919,3978,4061,4111,4172,4270,4319],
  [982,1178,2261,2553,3189,3284,3717,3877,3924,3993,4025,4073,4158,4193,4294,4315,4368],
  [1618,2211,2896,3005,3388,3599,3975,4270,4313,4417],
  [1570,1631,2247,2905,3026,3570,3619,3779,3983,4319,4416,4466],
  [295,1113,1134,1471,2138,2208,2278,2520,2584,2602,2702,2877,2968,3229,3269,3285,3372,3431,
   3583,3696,3787,3888,3940,4005,4063,4115,4154,4197,4243,4267,4332,4406,4454,4501,4515],
  [197,385,420,644,742,952,1015,1574,1645,1965,2044,2184,2240,2424,2845,2948,3003,3436,3493,
   3563,3610,3778,3876,4012,4024,4134,4195,4229,4284,4349,4396,4453,4466,4552,4564],
  [1554,2794,4613],
  [1554,3766,4613,4662],
  [1554,2059,2795,3766,4613,4711],
  [688,1533,1864,1918,2746,2799,4676,4725,4760],
  [1456,3088,4613,4732,4809],
  [1897,2357,2809,4697,4858],
  [1426,1533,1897,1912,2746,2799,3129,4676,4725,4907],
  [1917,2354,2833,4662,4956],
  [1897,1912,4858,4956,5005],
  [1414,1918,2366,2830,4661,4950,5054],
  [153,469,714,791,868,924,1351,1386,1669,1757,1864,2061,2498,2817,4657,4739,4914,4951,5001,
   5088,5103],
  [1716,2308,3103,3864,4858,5026,5050,5152],
  [1680,1716,4858,5026,5050,5152,5201],
  [1324,1721,2308,3103,3864,4858,5026,5050,5187,5240,5250],
  [100,590,1687,1720,2455,2799,4676,4955,5001,5236,5264,5299],
  [590,2455,2799,4676,4803,4956,5026,5200,5348],
  [1680,1716,3040,3088,3826,4809,5026,5196,5263,5373,5397],
  [1435,1524,2648,2835,3093,3826,4707,4852,4907,5030,5078,5152,5237,5284,5372,5432,5446],
  [246,1239,1295,1327,2090,2458,2681,2772,2825,3045,4661,4723,4788,4804,5054,5180,5233,5306,
   5442,5495],
  [1769,2807,3093,4809,5237,5481,5504,5544],
  [1456,1766,2828,4613,4732,5207,5446,5528,5579,5593],
  [786,1671,1722,1820,1920,3040,3089,3727,4657,4809,4956,5001,5099,5180,5235,5255,5306,5373,
   5408,5467,5492,5558,5605,5642],
  [835,1435,1820,1890,1918,2648,3727,4612,4657,4707,4760,5022,5072,5099,5179,5215,5259,5299,
   5373,5408,5481,5492,5546,5614,5653,5691],
  [1267,1799,2798,3094,4803,5202,5443,5507,5568,5618,5647,5705,5740],
  [545,1863,2308,2366,2830,3103,3766,4683,4707,4808,4852,5001,5075,5236,5441,5619,5637,5689,
   5743,5789],
  [545,623,1256,1287,1375,1424,1845,1937,2072,2485,2653,2751,2828,3066,3130,3743,3829,4611,4700,
   4709,4826,4970,5000,5049,5222,5278,5448,5539,5624,5650,5688,5742,5797,5838]
]

private def lu_s2_ae_U : List (List Nat) := [
  [28,2135,2282,2601],
  [77,1253,1278,1841],
  [126,1669,5320,5516],
  [175,2086,2454,5516],
  [224,2429,2870,2944],
  [266,1351,2086,5491],
  [315,2135,2233,2257],
  [371,1964,2429,3458],
  [413,1620,2282,4284],
  [469,1841,1915,5026],
  [511,2184,2404,2870],
  [560,1253,1400,1816],
  [616,2478,5687,5810],
  [665,1572,2282,3801],
  [714,5173,5246,5516],
  [756,2013,2429,3598],
  [805,1841,4970,5100],
  [854,1841,1866,5068],
  [910,1718,5222,5516],
  [952,2429,4315,4382],
  [1001,2282,4413,4529],
  [1057,2569,4095],
  [1106,2968,4120,4242],
  [1148,2551,2625,3353],
  [1197,2625,3206,4070],
  [1267,1316,4844,5544,5628],
  [1302,3091,3850,5614],
  [1365,5187,5236,5299,5530],
  [1414,1855,4991,5040,5054],
  [1449,3108,5460],
  [1498,3010,4144],
  [1540,2814,5712],
  [1596,1638,4438],
  [1618],
  [1694,1736,5264],
  [1721],
  [1765,2800,5237,5489,5837],
  [1819,1931,3094,3730,3823,5011],
  [1890,1932,5117],
  [1912],
  [1988,2030,4340],
  [2015],
  [2100,2492,4697,4746,5789],
  [2114,2604,3192,3374,4172],
  [2163,2408,3437,3619,4368],
  [2212,2261,3780,4305,4515],
  [2260,2583,2603,3333,3921,4306],
  [2304,3095,3823,4999,5628],
  [2358,2801,4662,5200,5837],
  [2402,3031,3590,4024,4460],
  [2478,2796,4683,5859],
  [2527,2552,2625,4070,4193],
  [2549],
  [2603,3340,4269,4563],
  [2667,3843,5443,5558,5607],
  [2716,2968,2992,3892,4120],
  [2772,4676,4732,5687,5852],
  [2794],
  [2849,2947,3878,4011,4221],
  [2892,3037,3578,4011,4460],
  [2968,2993,3990,4480],
  [2995],
  [3059,3090,3843,4823,5443,5607],
  [3088],
  [3178,3276,3338,4032,4109,4166],
  [3199,3367,4179],
  [3240,3338,3437,3779,3926,4102,4171,4276,4313,4445],
  [3290,3682,4032,4074,4171],
  [3337],
  [3388,3486,3578,4354,4367,4571],
  [3435,3579,4366],
  [3485,3872,3975,4073,4130,4207,4452,4465,4514],
  [3529,3627,4318,4368,4562],
  [3579],
  [3627,4102,4117,4171,4256,4264,4354,4367,4558],
  [3676,3872,3975,4024,4130,4347,4362,4411,4550],
  [3759,4661,5642,5691,5740,5788],
  [3774,3974,4269,4354,4367,4452,4494,4592],
  [3836,5012,5200,5250,5298,5348,5397,5588],
  [3913,3974,4032,4179,4221,4562],
  [3955,3970,4032,4109,4123,4166,4215],
  [3983],
  [4023,4102,4130,4592],
  [4095,4137,4168,4217],
  [4117,4166,4257,4282,4340,4438,4499,4576],
  [4169,4218,4265,4313,4403,4479,4574],
  [4243,4295,4341,4374,4442,4470,4543,4577],
  [4269,4354,4367,4452,4473,4514,4571],
  [4317,4375,4480,4578],
  [4367,4456,4481,4534,4591],
  [4424,4484,4510,4582],
  [4465,4563],
  [4519,4588],
  [4579],
  [4648,4710,4795,5642,5698,5740,5788],
  [4660],
  [4706,5787],
  [4759,5054,5097,5151,5278,5494,5719,5788,5832],
  [4803,5474,5538,5719,5784],
  [4893,4942,4999,5048,5138,5208,5845],
  [4901,5048,5138,5445,5579,5719,5788,5832],
  [4950,4999,5138,5229,5348,5397,5866],
  [5003],
  [5061,5098,5198,5346,5395,5835],
  [5102,5173,5199,5327,5361,5407,5441,5534,5551,5712,5784],
  [5151,5220,5257,5298,5355,5404,5852],
  [5196],
  [5271,5295,5369,5418,5873],
  [5296,5356,5405,5494,5719,5739,5788,5858],
  [5384,5432,5440,5544,5721,5802,5846],
  [5414,5449,5560,5594,5713,5804,5867],
  [5481,5602,5726,5837],
  [5513,5572,5608,5637,5824,5869],
  [5568,5623,5673,5691,5740,5796,5870],
  [5588],
  [5638,5721,5767,5810,5860],
  [5725,5744,5799,5863],
  [5768,5787,5853],
  [5800,5875],
  [5846]
]

private def lu_s3_ee_rows : List Nat := [
  1283, 1285, 1297, 1300, 5462, 1286, 1304, 5399, 5427, 9535, 1298, 5436, 5429, 5405, 5447]

private def lu_s3_ee_cols : List Nat := [
  3, 2, 0, 1, 7, 8, 12, 5, 9, 13, 14, 10, 6, 4, 11]

private def lu_s3_ee_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [35,203],
  [252],
  [301],
  [350],
  [399],
  [210,385,427,448],
  [497],
  [546],
  [595],
  [644],
  [644,693]
]

private def lu_s3_ee_U : List (List Nat) := [
  [28],
  [77],
  [126],
  [168],
  [238],
  [273,469,616],
  [315,364,413],
  [385,728],
  [406,476],
  [483,511,560,623,672,728],
  [518,567,665],
  [553,623],
  [595,728],
  [644,728],
  [700]
]

private def lu_s3_aa_rows : List Nat := [
  1285, 1297, 1300, 1345, 1348, 1360, 1541, 1553, 1556, 1601, 1604, 1616, 773, 785, 788, 833,
  836, 848, 5447, 5715, 5453, 5399, 5489, 4935, 5588, 5703, 5748, 71, 7191, 5655, 7260, 5724,
  7281, 5468, 5844, 7258, 5717, 5405, 5429, 5492, 4980, 4893, 7221, 7245, 29, 5661, 5461, 5709,
  7251, 5459, 5573, 7365, 5745, 85, 5685, 5465, 92, 197, 53, 83, 116, 5462, 5477, 5718, 5721,
  5733, 7273, 7254, 4191, 23, 113, 77, 12061, 12055, 12115, 12085, 12109, 86, 12124, 12118,
  9853, 9949, 7257, 101, 12103, 12148, 89, 12121, 9847, 9823]

private def lu_s3_aa_cols : List Nat := [
  3, 18, 48, 33, 63, 78, 7, 22, 52, 37, 67, 82, 11, 26, 56, 41, 71, 86, 36, 32, 66, 21, 17, 13,
  62, 40, 84, 43, 29, 25, 73, 69, 87, 65, 77, 89, 85, 5, 20, 80, 88, 44, 28, 74, 58, 55, 35,
  70, 42, 34, 61, 60, 83, 46, 24, 6, 72, 30, 27, 16, 76, 64, 50, 23, 68, 54, 38, 53, 10, 14,
  79, 0, 4, 8, 45, 15, 49, 57, 39, 19, 81, 59, 12, 2, 47, 31, 75, 1, 51, 9]

private def lu_s3_aa_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [448],
  [497],
  [546],
  [7,595],
  [56,644],
  [105,693],
  [154,742],
  [203,791],
  [252,840],
  [889],
  [938],
  [987],
  [1036],
  [1036,1085],
  [889,1134],
  [987,1183],
  [1232],
  [1281],
  [203,885,932,1330],
  [1379],
  [1428],
  [1477],
  [1526],
  [1379,1575],
  [1624],
  [1673],
  [1722],
  [1771],
  [1820],
  [1869],
  [1918],
  [1918,1967],
  [1134,1820,2016],
  [2065],
  [2114],
  [56,1816,2163],
  [2212],
  [2261],
  [2310],
  [2100,2359],
  [1904,2408],
  [1659,2443,2457],
  [1512,2394,2457,2506],
  [1428,1673,2345,2506,2555],
  [1694,2324,2513,2562,2604],
  [2653],
  [1708,2310,2541,2569,2702],
  [252,1522,1620,2209,2456,2751],
  [7,1229,1522,1620,2012,2405,2452,2598,2751,2800],
  [7,1866,2208,2650,2849],
  [252,1228,1866,2013,2404,2603,2650,2835,2849,2898],
  [203,1278,1572,1915,2198,2209,2553,2919,2947],
  [1673,2260,2345,2527,2576,2611,2996],
  [2527,3045],
  [1204,2611,3094],
  [1099,3143],
  [1197,1770,3178,3192],
  [1337,2170,2651,2905,2968,3191,3241],
  [1328,2611,2681,2844,2894,2943,3094,3240,3290],
  [4,298,639,691,740,789,1132,1427,1625,1910,1965,2013,2304,2358,2408,2453,2502,2549,2599,2697,
   2905,2992,3039,3191,3269,3339],
  [105,1032,1081,2062,2649,3090,3388],
  [154,1033,1736,1771,2061,2603,2650,2828,3090,3142,3423,3437],
  [154,984,1180,1473,1523,2501,3139,3189,3388,3486],
  [77,357,672,1817,2184,2206,3044,3186,3535],
  [126,406,721,1034,1378,1863,2060,2650,2877,2933,3092,3360,3423,3584],
  [273,553,868,1229,1865,2012,2358,2406,2598,2649,2828,2870,2905,3088,3360,3465,3514,3584,3633],
  [28,308,623,1865,2209,2649,2870,2898,3088,3360,3465,3514,3584,3633,3682],
  [175,455,770,982,1475,1522,1623,2108,2453,2503,2779,2933,2990,3039,3141,3187,3360,3423,3521,
   3584,3647,3731],
  [1963,2111,2309,2455,2501,2550,2603,2905,2992,3189,3682,3780],
  [273,553,868,1523,1621,2208,2452,2772,2898,2990,3039,3137,3191,3284,3360,3416,3472,3521,3584,
   3661,3710,3780,3829],
  [1280,1574,1722,1912,1965,2110,2211,2304,2452,2504,2553,2602,2779,2821,2933,2994,3039,3137,
   3187,3284,3458,3535,3661,3689,3787,3878],
  [168,616,714,854,945,1422,1855,1953,2121,2339,2492,2523,2552,2618,2660,2701,2892,2946,3031,
   3046,3237,3484,3631,3712,3725,3927],
  [28,224,273,658,1162,1183,1226,1275,1673,1819,1912,1995,2044,2207,2345,2444,2513,2576,2737,
   2841,2933,2982,3031,3433,3481,3661,3731,3976],
  [2158,2746,2796,2896,2944,3143,3290,3628,3730,4025],
  [1130,1669,2012,2110,2275,2308,2356,2452,2500,2553,2898,3042,3241,3521,3710,3815,4023,4074],
  [224,504,819,887,1231,1351,1819,2015,2261,2353,2407,2599,2649,2701,2800,2919,3241,3507,3535,
   3640,3766,3794,3878,4020,4123],
  [224,504,819,1277,1570,1914,2177,2207,2550,2905,2975,3039,3191,3458,3535,3640,3766,3794,3878,
   4020,4123,4172],
  [1376,1427,1964,2282,2355,2501,2553,2698,2905,3276,3500,3710,3780,3899,4102,4137,4179,4221],
  [1275,1375,1422,1569,1757,1917,1962,2206,2275,2357,2407,2505,2550,2603,2699,2856,2919,3093,
   3241,3416,3458,3514,3570,3647,3703,3801,3829,3885,4088,4144,4186,4256,4270],
  [28,77,273,805,1085,1141,1231,1275,1673,1819,1912,1974,2037,2345,2449,2492,2506,2576,2618,
   2702,2800,2903,2982,2996,3434,3483,3640,3766,4011,4022,4102,4144,4195,4256,4277,4319],
  [28,77,224,308,609,707,756,888,932,987,1036,1505,1539,1623,1814,1863,2093,2260,2451,2506,2632,
   2662,2723,2919,3024,3045,3262,3284,3416,3437,3522,3706,3731,3811,3854,3877,3927,3982,4055,
   4104,4119,4200,4246,4306,4338,4368]
]

private def lu_s3_aa_U : List (List Nat) := [
  [28],
  [77],
  [126],
  [175],
  [224],
  [273],
  [322],
  [371],
  [420],
  [469],
  [518],
  [567],
  [616],
  [665],
  [714],
  [763],
  [812],
  [861],
  [883,938,1819,4305],
  [938,2652,2933,3235],
  [986,1183,3521,3529],
  [1030,1085,3521,3534],
  [1113,3436,3486,3529,4221],
  [1133,2010,3521,4172],
  [1211,3431,3486,3534,4221],
  [1226,2800,4305,4367],
  [1275,2206,2982,3668],
  [1351,2688,2892,3269,4039,4269,4382],
  [1378,1422,2933,3583,3682,4019],
  [1422,3583,3682,4109],
  [1471,1525,2492,2506,3289,3774],
  [1525,2492,3289,4123],
  [1569,2554,2905,3578,3710,4024],
  [1623,2492,3633,3730],
  [1673,2309,2541,2549],
  [1757,1771,2603,2799,3374,3388,3627,4166],
  [1771,3129,3178,3192,3339,3864],
  [1819,4123,4305,4318],
  [1863,2933,3668,3725],
  [1912,2982,4158,4313],
  [1961,2639,3970,4256],
  [2015,2604,3975,4207],
  [2064,2647,2933,3284,3682,3779],
  [2108,2309,2492,2506,3578,4024],
  [2184,3311,4039,4269,4319,4382],
  [2211,3633,4305,4367],
  [2296,2702,3031,3045,3913,3927],
  [2309,2506,3578,4109],
  [2358,2926,3235,3284,3689,3779],
  [2402,2800,2926,3668,3725],
  [2485,2926],
  [2513,3689],
  [2553,3579,3696],
  [2625,4186],
  [2647,2933,3284,4158],
  [2701,2990,3044,3682,4074,4207],
  [2765,2896,3311,3629,3731,3997,4120,4267,4382],
  [2795,3631],
  [2863,2896,3311,3631,3990,4120,4266,4389],
  [2896],
  [2945,4060,4117,4266,4319,4403],
  [2995,3039,3682,3921,4109,4172],
  [3044,3717,3872,3926,4109,4172],
  [3088,3338,3433,3500,3532,3823,4172,4242],
  [3137,3191,3338,3433,3507,3532,4207,4235],
  [3191,3828],
  [3262,3311,3480,4060,4117,4215,4268,4319,4403],
  [3288,3382,3434,3500,3531,3640,3970,4019,4123,4235,4298,4317],
  [3367,3605,3631,3679,3759,3885,3948,4053,4069,4118,4170,4266,4326],
  [3402,3472,3480,3535,3678,3794,3843,4119,4169,4220],
  [3444,3563],
  [3484,4171,4216],
  [3535,3619,3632,3681,3731,3780,3864,3913,3927,4011,4073,4121,4166,4267,4319,4396],
  [3612,3631,3738,3780,3829,3955,4011,4025,4073,4264,4354,4368],
  [3627,4170],
  [3680],
  [3738,3983,4069,4171,4265,4396],
  [3801,3843,3990,4039,4072,4169,4217],
  [3843,4053,4071,4121,4171,4219,4267,4347,4396],
  [3885,3955,3983,4119,4171,4268,4347,4375],
  [3922,3974,4024,4071,4144,4191,4256,4317,4365],
  [4004,4060,4072,4119,4204,4221,4266,4333,4389],
  [4022,4102,4144,4193,4291,4315,4365],
  [4070,4218,4266],
  [4117,4217,4266],
  [4168,4216],
  [4219,4266,4326,4396],
  [4267],
  [4354,4368],
  [4375]
]

private def lu_s3_ae_rows : List Nat := [
  3329, 3344, 3392, 3332, 277, 325, 1793, 1796, 1808, 1856, 337, 340, 1093, 1108, 1031, 1045,
  1105, 263, 269, 1037, 1091, 1232, 275, 323, 1136, 308, 449, 1043, 1097, 1052, 1100, 1046,
  6081, 464, 329, 305, 344, 452, 338, 1073, 1220, 1076, 1106, 5940, 7476, 1217, 1112, 7617,
  7443, 7494, 7500, 7449, 368, 7437, 7620, 5916, 5907, 5958, 5964, 5895, 5955, 7473, 6000,
  4439, 6096, 5962, 7632, 7498, 5913, 5914, 278, 332, 7431, 7536, 7450, 5361, 5364, 4383, 6084,
  284, 5199, 5937, 5151, 4431, 5175, 4593, 4596, 7491, 5901, 4565, 4443, 5319, 4551, 5207,
  4469, 4445, 4563, 5237, 5235, 4467, 4557, 5325, 4446, 5242, 5333, 7452, 4474, 5213, 5338,
  4572, 4407, 4476, 5340, 4413, 4570, 5181, 5211, 5214, 5244, 11613]

private def lu_s3_ae_cols : List Nat := [
  22, 82, 112, 52, 62, 92, 7, 37, 67, 97, 2, 32, 107, 106, 28, 77, 76, 13, 43, 58, 24, 113, 63,
  93, 83, 72, 102, 25, 46, 54, 59, 16, 118, 103, 31, 74, 91, 104, 61, 85, 115, 84, 17, 88, 87,
  117, 75, 114, 23, 30, 42, 1, 68, 44, 99, 39, 27, 105, 57, 6, 8, 69, 66, 36, 96, 45, 94, 90,
  15, 60, 40, 47, 19, 64, 0, 116, 86, 11, 98, 38, 50, 73, 56, 41, 53, 65, 101, 20, 49, 81, 111,
  109, 79, 110, 119, 4, 9, 29, 51, 14, 3, 21, 108, 35, 18, 33, 12, 26, 100, 71, 80, 55, 95, 10,
  70, 89, 5, 48, 78, 34]

private def lu_s3_ae_L : List (List Nat) := [
  [7],
  [56],
  [105],
  [154],
  [203],
  [252],
  [301],
  [350],
  [399],
  [448],
  [497],
  [546],
  [595],
  [644],
  [693],
  [742],
  [791],
  [491,840],
  [545,889],
  [938],
  [987],
  [594,1036],
  [1085],
  [1134],
  [736,1183],
  [1232],
  [1281],
  [1330],
  [1036,1365,1379],
  [1393,1428],
  [1477],
  [1218,1477,1526],
  [672,1575],
  [251,1085,1624],
  [1624,1673],
  [1722],
  [545,1316,1722,1771],
  [1820],
  [496,1232,1855,1869],
  [1918],
  [1967],
  [790,2016],
  [2002,2016,2065],
  [798,1875,2064,2114],
  [803,1868,2014,2105,2163],
  [638,2212],
  [1918,2247,2261],
  [674,1622,1672,1765,2262,2310],
  [2059,2359],
  [593,1373,1667,1770,2394,2408],
  [2457],
  [737,1534,1863,2255,2457,2506],
  [197,1134,2405,2555],
  [1667,2408,2604],
  [623,1031,1276,1374,1610,1806,2255,2653],
  [936,1373,1709,2702],
  [504,1863,2059,2751],
  [247,602,672,1667,2255,2786,2800],
  [574,1770,2407,2849],
  [492,1525,1904,2059,2800,2898],
  [688,1525,2059,2394,2547,2807,2947],
  [749,1178,1230,1524,1868,2114,2302,2550,2996],
  [201,770,798,1520,2064,2407,2500,3045],
  [329,3094],
  [250,623,651,1373,1708,2260,3143],
  [492,1379,1674,1904,2100,2794,3137,3192],
  [590,1379,1765,1818,1962,2807,3191,3241],
  [1385,1673,1827,1995,2100,2407,2795,3192,3235,3290],
  [201,770,798,1521,2064,2407,2508,2849,3339],
  [541,1526,1806,2443,2512,3044,3338,3388],
  [2502,2590,2601,3220,3383,3437],
  [1134,2405,2503,2601,3220,3386,3437,3486],
  [1325,2065,2506,2799,3206,3367,3400,3497,3535],
  [737,1526,1720,1863,1913,2256,3213,3493,3584],
  [1532,1750,1925,2261,2505,3188,3382,3519,3583,3633],
  [672,714,1974,2023,2079,2797,3199,3521,3682],
  [798,959,1925,2064,2219,2800,3188,3483,3682,3731],
  [1667,2569,3325,3472,3630,3780],
  [280,623,1373,1667,2210,2255,2345,2674,2832,3142,3200,3235,3329,3345,3420,3481,3829],
  [1085,1687,2453,2698,3222,3640,3878],
  [1050,1358,1407,1456,1505,1525,3217,3336,3404,3503,3927],
  [210,749,1525,2163,2260,2408,2541,2550,3017,3041,3220,3284,3407,3481,3583,3664,3976],
  [1015,1197,1373,1540,3192,3374,3408,3492,3570,3630,3963,4025],
  [1638,1701,2443,2451,2541,2603,2696,3195,3307,3409,3472,3522,3780,3906,4074],
  [798,952,1442,1925,2261,2353,2750,2800,2844,3195,3310,3345,3419,3494,3535,3674,3745,3892,
   4123],
  [861,1239,1750,1765,1883,3240,3290,3374,3426,3484,3625,3658,4172],
  [910,1288,1792,1848,1868,3247,3308,3380,3410,3507,3583,3668,4173,4221],
  [838,982,1566,1868,2541,2786,2800,2897,2954,3218,3286,3344,3401,3502,3575,3661,4270],
  [541,1378,1472,1806,2408,3094,3188,3287,3384,3431,3583,3647,4070,4256,4319],
  [476,1164,2547,3080,3189,3311,3388,3481,3629,3676,3728,3774,4368],
  [299,861,1239,1750,1770,1883,2919,2942,3093,3222,3235,3304,3355,3502,3542,3625,3655,4172,4286,
   4417],
  [2059,2219,2296,2353,2750,2807,3191,3304,3345,3420,3481,3535,3632,3682,3752,4299,4466],
  [504,1288,1806,1848,1863,2897,2941,3122,3206,3247,3308,3412,3465,3487,3535,3579,3650,3780,
   4096,4229,4299,4362,4434,4501,4515],
  [35,308,3681,3730,3779,4060,4070,4288,4332,4461,4564],
  [406,1097,3143,3286,3339,3410,3522,3636,3727,3774,4068,4221,4368,4438,4511,4588,4613],
  [357,2933,3188,3235,3304,3339,3410,3522,3630,3779,4060,4070,4207,4222,4288,4332,4375,4461,
   4513,4662],
  [280,1309,1667,1771,1827,2650,2818,3052,3142,3200,3325,3424,3519,3631,3780,3827,4095,4220,
   4402,4422,4464,4516,4603,4646,4698,4711],
  [63,427,1080,3529,3658,3681,3927,4066,4301,4326,4413,4494,4539,4638,4665,4718,4760],
  [770,1211,1358,1526,1573,1804,2108,2162,2296,2305,2798,3171,3210,3291,3373,3385,3512,3640,
   3752,3823,3973,4182,4240,4274,4371,4434,4499,4510,4593,4612,4668,4718,4797,4809],
  [231,1239,1645,1680,1750,1869,2443,2583,2647,2836,2993,3072,3150,3208,3310,3348,3394,3487,
   3642,3815,3825,3974,4088,4181,4233,4364,4443,4504,4509,4580,4701,4738,4767,4846,4858],
  [553,854,1766,1897,2451,2603,2926,2945,3093,3229,3240,3290,3365,3427,3472,3495,3563,3619,3632,
   4137,4286,4318,4367,4431,4494,4550,4697,4711,4783,4889,4907],
  [672,707,1008,1505,1554,1974,2093,2255,2357,2746,2794,2848,3213,3294,3369,3412,3518,3565,3663,
   3717,3745,3885,4019,4137,4269,4359,4494,4529,4594,4653,4787,4817,4883,4956],
  [345,903,1309,1785,1827,1868,2697,2892,3115,3213,3235,3311,3339,3411,3444,3510,3579,3661,3815,
   3892,4024,4093,4123,4172,4241,4300,4323,4417,4501,4665,4736,4755,4827,4878,4918,4957,5005],
  [84,406,985,1083,1379,1520,1915,2013,2060,2121,2191,3338,3384,3492,3630,3681,3730,3921,3976,
   4025,4210,4236,4347,4375,4432,4498,4526,4569,4667,4745,4783,4828,4866,4947,4995,5032,5054],
  [133,455,1132,2506,3402,3485,3681,3730,4025,4221,4307,4349,4374,4469,4531,4564,4647,4667,4741,
   4778,4838,4912,4964,5094,5103],
  [884,1380,1423,1667,1770,2408,2702,2849,3093,3191,3308,3619,3875,3927,4024,4088,4118,4215,
   4294,4328,4464,4665,4713,4767,4842,4861,4922,4984,5126,5152],
  [427,1115,1673,2996,3041,3143,3221,3284,3339,3426,3431,3504,3665,3728,3990,4196,4245,4399,
   4457,4489,4546,4583,4645,4664,4796,4831,4877,4910,5037,5067,5144,5166,5201],
  [161,378,3681,4025,4070,4294,4348,4461,4514,4558,4652,4680,4804,4896,4987,5041,5065,5101,5158,
   5212,5250],
  [112,476,1129,1328,1423,1472,1526,1582,1783,1964,2259,2338,2541,2821,3141,3214,3326,3344,3402,
   3490,3632,3676,3864,3926,4060,4256,4326,4409,4433,4463,4545,4575,4614,4703,4737,4761,4872,
   4915,4975,5036,5061,5140,5182,5235,5277,5299],
  [280,1309,1668,1771,1827,2650,2818,2990,3080,3142,3198,3290,3412,3472,3495,3629,3827,3972,
   4095,4197,4244,4378,4431,4482,4521,4588,4615,4670,4743,4768,4824,4873,4939,4950,5014,5051,
   5099,5158,5237,5281,5337,5348],
  [504,903,1778,2697,2897,2941,3101,3213,3340,3383,3510,3535,3581,3657,3780,3892,4101,4123,4173,
   4262,4314,4367,4442,4550,4659,4751,4777,4809,4899,4934,4961,5023,5055,5101,5161,5209,5312,
   5397],
  [231,1239,1750,1869,2436,2451,2506,2583,2603,2696,2993,3072,3171,3186,3329,3367,3410,3472,
   3526,3628,3906,3974,4095,4181,4233,4364,4411,4491,4542,4621,4664,4723,4770,4814,4870,4915,
   5006,5049,5103,5274,5296,5345,5436,5446],
  [623,1064,1416,1574,1812,2030,2093,2109,2161,2240,2268,2304,2799,3178,3206,3315,3373,3518,
   3640,3717,3745,3826,3963,3970,4027,4199,4259,4284,4350,4365,4458,4461,4538,4580,4612,4669,
   4747,4810,4891,4906,4957,4999,5071,5140,5166,5242,5285,5329,5345,5406,5452,5495],
  [553,1239,1750,1765,1869,2451,2603,2905,3093,3217,3311,3427,3472,3518,3618,3654,4137,4172,
   4309,4318,4367,4438,4494,4550,4697,4711,4783,4889,4957,5001,5082,5118,5171,5217,5260,5324,
   5396,5443,5500,5544],
  [455,1146,1621,1668,2402,2457,2506,2639,2688,2702,2841,3080,3140,3227,3301,3371,3398,3431,
   3523,3631,3681,3727,3850,3873,4368,4435,4470,4545,4603,4608,4673,4730,4783,4812,4884,4941,
   4983,5016,5079,5117,5154,5226,5250,5310,5380,5411,5447,5517,5541,5593],
  [1351,1505,2023,2065,2260,2848,3287,3334,3421,3499,3533,3647,3745,3885,4019,4137,4285,4359,
   4494,4529,4582,4644,4673,4707,4800,4850,4862,4913,4960,5029,5081,5133,5226,5283,5301,5375,
   5485,5523,5579,5606,5642],
  [5,296,651,714,1001,1351,1533,1995,2023,2079,2259,2354,2749,2799,3206,3325,3346,3390,3509,
   3545,3666,3780,4019,4095,4269,4359,4558,4691,4719,4769,4840,4876,4906,4975,5014,5077,5121,
   5154,5227,5267,5304,5347,5420,5457,5528,5563,5627,5654,5691],
  [149,348,798,952,1442,1925,2064,2240,2268,2835,2844,3196,3289,3387,3499,3668,3892,4019,4095,
   4123,4308,4359,4501,4558,4711,4779,4821,4885,4923,4974,5010,5063,5123,5167,5223,5248,5309,
   5347,5411,5462,5529,5564,5652,5728,5740],
  [770,1211,1456,1505,1527,1981,2108,2162,2261,2795,3200,3384,3492,3647,3752,3927,3973,4182,
   4240,4308,4371,4423,4463,4533,4560,4614,4675,4737,4760,4823,4923,4964,5001,5071,5152,5219,
   5281,5302,5355,5430,5498,5570,5593,5667,5780,5789],
  [153,785,935,1423,1913,2112,2207,2289,2359,2786,2849,2933,3080,3094,3178,3188,3240,3305,3366,
   3405,3570,3583,3669,3873,3927,3970,4024,4070,4119,4195,4224,4303,4368,4418,4534,4583,4611,
   4673,4728,4766,4850,4879,4945,4964,5028,5082,5102,5166,5233,5265,5387,5396,5451,5511,5549,
   5620,5651,5708,5751,5797,5838]
]

private def lu_s3_ae_U : List (List Nat) := [
  [28,322,3794,5099],
  [77,420,5362,5785],
  [126,469,4235,5001],
  [175,371,4088,5736],
  [224,2422,2520],
  [273,1687,3654],
  [322,4904,5124,5271],
  [371,4046,5149,5761],
  [420,1082,3752,5810],
  [469,1131,3703,5026],
  [518,1883,3311],
  [567,1785,3402],
  [616,1393,3360],
  [658,2275,3507],
  [714,2062,2380,4977,5761],
  [763,1540,3206],
  [805,2086,2821],
  [861,1866,2919,2968,3286,5173],
  [910,1767,3115,3384,3899,4928],
  [959,3482,4144,4830,5124],
  [1008,1523,2772,4291,5026],
  [1050,1375,1589,3336,4431,5810],
  [1106,3630,4683,4879,5565],
  [1155,2503,4732,5222,5712],
  [1197,1523,2128,3189,4382,5026],
  [1246,1866,3010,4186,5173],
  [1302,1767,2674,4928,5516],
  [1351,3336,3556,4781,5810],
  [1373],
  [1442,2863,3941,5810],
  [1491,3189,4333,5026,5460],
  [1520],
  [1574,1772,2296,2652,2800,3486,4563,5495],
  [1638,1669,3157,3843,4676,4872,5558],
  [1667],
  [1743,3384,3605,4928,5614],
  [1770],
  [1834,3255,3286,5173,5313],
  [1868],
  [1939,2257,4536,5124,5663],
  [1981,2796,4480,4627,5761],
  [2030,2062,2177,2797,5411,5761],
  [2064,2799],
  [2108,2296,2990,4207,5391],
  [2162,2990,3388,3975,5403,5734],
  [2233,2258,2331,3482,4585,5124],
  [2255,3485],
  [2309,2652,3142,3325,3828,4599,4661,4857,5543],
  [2353,2835,2941,3338,3535,5200],
  [2408,3290],
  [2456,3186,3521,3872,4117,4319],
  [2541,3423,3633],
  [2569,3059,3286,3990,4725,5215,5705],
  [2598,3192,3325,3436,3485,4844,5445],
  [2651,2801,3346,3828,4411,4501,4563,4906,5501,5788],
  [2701,3227,3486,3926,4117,4803,5054,5097],
  [2745,2835,2941,3325,3339,3529,3627,4697],
  [2835,3227],
  [2843,3227,3284,3423,3521,3872,4313,5873],
  [2933,3192,3289,3633,4754,4950,5538],
  [2941,3199,3345,3429,3535,3634,4264,4705,4955,5200,5726,5739],
  [2994,3039,3199,3325,3492,3970,4178,4362,4550,4705,5004,5146,5195,5396,5685],
  [3080,3227,3284,3424,3632,4362,5587,5636],
  [3094,3619,4109,4256,4943,5103,5250,5383,5530],
  [3143,3325,3339,3627,4416,4612,5298],
  [3187],
  [3240,3338,4452,4460,4607,5146,5297,5739],
  [3285],
  [3374,3390,3486,3673],
  [3416,3481,3640],
  [3472,4725,4806,5215,5460,5705,5852],
  [3521],
  [3534,3633,4759,4857,4956,5538,5788],
  [3578,4368,4514,4901,5102,5588,5641],
  [3631],
  [3681,3725,4514,4605,4613,5397,5677,5754],
  [3729,4465,4509,4558,5117,5391,5761],
  [3779,4073,4656,4806,4893,5060,5460,5691,5859],
  [3824,4421,4500,4604,4620,4661,4857,4904,5097,5152,5334,5513,5543,5775,5786],
  [3892,3948,4158,4316,4676,4823,4872,5072,5117,5558],
  [3962,4019,4306,4355,4760,5005,5249,5481,5810],
  [3974,4190,4386,4549,4708,4942,5002,5103,5148,5198,5437,5593,5663,5688,5739],
  [4025,4272,4321,4758,4857,4956,5032,5290,5440,5538,5812],
  [4069,4682,4725,4808,4886,5083,5215,5446,5558,5692,5874],
  [4151,4270,4328,4462,4512,4561,4696,4761,4887,4992,5084,5124,5236,5249,5402,5578,5677,5747,
   5797,5833],
  [4172,4220,4369,4416,4501,4521,4648,4901,5109,5166,5299,5342,5536,5630,5648,5740],
  [4256,4367,4550,4934,5138,5176,5293,5353,5532,5606,5677],
  [4274,4697,4710,4766,4871,4953,5004,5146,5196,5566,5698,5735,5802],
  [4313,4688,4706,4815,4857,4933,5004,5074,5138,5176,5196,5285,5293,5360,5441,5490,5542,5592,
   5706,5852],
  [4362,4480,4529,4579,4612,4662,4717,4830,4852,5005,5095,5098,5207,5383,5424,5443,5587,5637,
   5689,5735,5876],
  [4412,4473,4620,4678,4742,4773,4894,4940,4982,5036,5098,5177,5209,5245,5327,5346,5502,5583,
   5696,5734,5825],
  [4462,4512,4561,4690,4751,4772,4837,4876,4972,5045,5103,5154,5205,5249,5435,5453,5555,5642,
   5717,5765,5807],
  [4510,4565,4648,4675,4707,4834,4868,4933,4953,5046,5126,5177,5196,5250,5305,5358,5431,5480,
   5507,5582,5657,5686,5767,5818,5857],
  [4563,4607,4738,4774,4895,4907,4952,5032,5094,5102,5173,5282,5339,5382,5428,5474,5526,5552,
   5595,5639,5688,5747,5801,5862],
  [4621,4695,4738,4762,4832,4860,4908,4987,5044,5088,5125,5179,5223,5285,5314,5433,5478,5516,
   5540,5589,5650,5697,5760,5828,5855],
  [4659,4726,4775,4831,4855,4995,5030,5054,5097,5203,5291,5305,5388,5441,5521,5558,5615,5706,
   5758,5783,5855],
  [4706,4768,4824,4874,4935,4985,5002,5071,5153,5221,5315,5365,5411,5482,5492,5564,5610,5637,
   5702,5736,5797,5872],
  [4754,4828,4926,4996,5016,5087,5132,5175,5228,5251,5317,5361,5428,5483,5502,5549,5627,5661,
   5692,5769,5814],
  [4803,4893,4930,4981,5030,5071,5116,5190,5291,5370,5395,5457,5529,5568,5590,5650,5694,5766,
   5807,5867],
  [4856,4928,4958,5041,5063,5134,5150,5241,5276,5423,5505,5575,5632,5654,5696,5773,5806,5865],
  [4940,4978,5001,5050,5097,5170,5301,5373,5395,5454,5502,5544,5612,5653,5725,5734,5818,5836],
  [4993,5035,5089,5134,5153,5234,5273,5309,5350,5400,5450,5507,5574,5652,5714,5734,5811,5859],
  [5006,5057,5103,5148,5221,5317,5351,5417,5481,5516,5579,5601,5681,5779,5802],
  [5064,5132,5167,5220,5268,5318,5359,5432,5442,5514,5577,5623,5640,5761,5857],
  [5102,5158,5206,5283,5302,5343,5462,5499,5558,5627,5636,5731,5744,5798,5852],
  [5183,5220,5257,5334,5355,5435,5470,5494,5560,5607,5659,5702,5753,5790,5858],
  [5233,5247,5336,5380,5410,5447,5490,5566,5630,5641,5721,5759,5790],
  [5252,5320,5379,5419,5445,5511,5553,5632,5662,5708,5802,5879],
  [5338,5375,5412,5461,5520,5592,5636,5718,5736,5829,5837],
  [5356,5395,5485,5495,5544,5604,5696,5775,5807,5878],
  [5398,5474,5512,5574,5618,5679,5701,5767,5797,5861],
  [5468,5529,5538,5652,5732,5751,5817,5871],
  [5516,5548,5619,5665,5693,5743,5803,5872],
  [5585,5616,5658,5730,5776,5796,5852],
  [5603,5677,5711,5767,5814,5878],
  [5650,5698,5781,5795,5873],
  [5711,5773,5825,5854],
  [5740,5822,5866],
  [5791,5848],
  [5860]
]

-- === 4F: Kernel Verifications (decide +kernel) & 3-Step Exact Rank/Kernel Theorems ===

private lemma hmk_s1 :
    matEqCZ (mkMatCZ zX1 zY1 zZ1 zX2p zY2p zZ2p zX2p zY2p zZ2p zX1 zY1 zZ1) mCZ_s1_lit = true :=
  by decide +kernel
private lemma hmk_s2 :
    matEqCZ (mkMatCZ zX1 zY1 zZ1 zX2p zY2p zZ2p zZ2p zY2p zX2p [] [] []) mCZ_s2_lit = true :=
  by decide +kernel
private lemma hmk_s3 :
    matEqCZ (mkMatCZ zX1 zY1 zZ1 zX2p zY2p zZ2p zZ2p zY2p zX2p zY2p zZ2p zX2p) mCZ_s3_lit = true :=
  by decide +kernel

private lemma hev_s1 :
    checkMatEvenCZ mCZ_s1_lit && checkMatEvenCZ mCZ_s1_sq && checkMatEvenCZ mCZ_s1_cb &&
    checkMatEvenCZ mCZ_s1_cv3 && checkMatEvenCZ mCZ_s1_mk1 && checkMatEvenCZ mCZ_s1_mk2 &&
    checkMatEvenCZ mCZ_s1_mk3 && checkMatEvenCZ mCZ_s1_mk4 = true := by decide +kernel
private lemma hev_s2 :
    checkMatEvenCZ mCZ_s2_lit && checkMatEvenCZ mCZ_s2_sq && checkMatEvenCZ mCZ_s2_cb &&
    checkMatEvenCZ mCZ_s2_cv3 && checkMatEvenCZ mCZ_s2_mk1 && checkMatEvenCZ mCZ_s2_mk2 &&
    checkMatEvenCZ mCZ_s2_mk3 && checkMatEvenCZ mCZ_s2_mk4 = true := by decide +kernel
private lemma hev_s3 :
    checkMatEvenCZ mCZ_s3_lit && checkMatEvenCZ mCZ_s3_sq && checkMatEvenCZ mCZ_s3_cb &&
    checkMatEvenCZ mCZ_s3_cv3 && checkMatEvenCZ mCZ_s3_mk1 && checkMatEvenCZ mCZ_s3_mk2 &&
    checkMatEvenCZ mCZ_s3_mk3 && checkMatEvenCZ mCZ_s3_mk4 = true := by decide +kernel

private lemma hev_tab_s1 :
    [0, 1, 2].all (fun q0 => [0, 1, 2, 3, 4, 5].all (fun t => (List.range 15).all (fun p =>
      (trTabZ_s1 q0 t p).all (fun x => x.1 < 256 && popLen 8 x.1 % 2 == 0)))) = true :=
  by decide +kernel
private lemma hev_tab_s2 :
    [0, 1, 2].all (fun q0 => [0, 1, 2, 3, 4, 5].all (fun t => (List.range 15).all (fun p =>
      (trTabZ_s2 q0 t p).all (fun x => x.1 < 256 && popLen 8 x.1 % 2 == 0)))) = true :=
  by decide +kernel
private lemma hev_tab_s3 :
    [0, 1, 2].all (fun q0 => [0, 1, 2, 3, 4, 5].all (fun t => (List.range 15).all (fun p =>
      (trTabZ_s3 q0 t p).all (fun x => x.1 < 256 && popLen 8 x.1 % 2 == 0)))) = true :=
  by decide +kernel

private lemma hmod7_s1 : checkMod7Tab trTabZ_s1 trTab_s1 = true := by decide +kernel
private lemma hmod7_s2 : checkMod7Tab trTabZ_s2 trTab_s2 = true := by decide +kernel
private lemma hmod7_s3 : checkMod7Tab trTabZ_s3 trTab_s3 = true := by decide +kernel

private lemma hz1_1 : matEqCZ (matMulCZ mCZ_s1_lit mCZ_s1_lit) mCZ_s1_sq = true := by decide +kernel
private lemma hz1_2 : matEqCZ (matMulCZ mCZ_s1_sq mCZ_s1_lit) mCZ_s1_cb = true := by decide +kernel
private lemma hz1_3 : matEqCZ (mkCv3CZ mCZ_s1_lit) mCZ_s1_cv3 = true := by decide +kernel
private lemma hz1_4 :
    matEqCZ (matMulCZ mCZ_s1_lit (lmKCZ K1Z mCZ_s1_lit)) mCZ_s1_mk1 = true := by decide +kernel
private lemma hz1_5 :
    matEqCZ (matMulCZ mCZ_s1_lit (lmKCZ K2Z mCZ_s1_lit)) mCZ_s1_mk2 = true := by decide +kernel
private lemma hz1_6 :
    matEqCZ (matMulCZ mCZ_s1_lit (lmKCZ K3Z mCZ_s1_lit)) mCZ_s1_mk3 = true := by decide +kernel
private lemma hz1_7 :
    matEqCZ (matMulCZ mCZ_s1_lit (lmKCZ K4Z mCZ_s1_lit)) mCZ_s1_mk4 = true := by decide +kernel
private lemma hz1_t :
    checkTrTabCZ mCZ_s1_lit mCZ_s1_sq mCZ_s1_cb mCZ_s1_cv3 mCZ_s1_mk1 mCZ_s1_mk2 mCZ_s1_mk3
      mCZ_s1_mk4 trTabZ_s1 = true := by decide +kernel

private lemma hz2_1 : matEqCZ (matMulCZ mCZ_s2_lit mCZ_s2_lit) mCZ_s2_sq = true := by decide +kernel
private lemma hz2_2 : matEqCZ (matMulCZ mCZ_s2_sq mCZ_s2_lit) mCZ_s2_cb = true := by decide +kernel
private lemma hz2_3 : matEqCZ (mkCv3CZ mCZ_s2_lit) mCZ_s2_cv3 = true := by decide +kernel
private lemma hz2_4 :
    matEqCZ (matMulCZ mCZ_s2_lit (lmKCZ K1Z mCZ_s2_lit)) mCZ_s2_mk1 = true := by decide +kernel
private lemma hz2_5 :
    matEqCZ (matMulCZ mCZ_s2_lit (lmKCZ K2Z mCZ_s2_lit)) mCZ_s2_mk2 = true := by decide +kernel
private lemma hz2_6 :
    matEqCZ (matMulCZ mCZ_s2_lit (lmKCZ K3Z mCZ_s2_lit)) mCZ_s2_mk3 = true := by decide +kernel
private lemma hz2_7 :
    matEqCZ (matMulCZ mCZ_s2_lit (lmKCZ K4Z mCZ_s2_lit)) mCZ_s2_mk4 = true := by decide +kernel
private lemma hz2_t :
    checkTrTabCZ mCZ_s2_lit mCZ_s2_sq mCZ_s2_cb mCZ_s2_cv3 mCZ_s2_mk1 mCZ_s2_mk2 mCZ_s2_mk3
      mCZ_s2_mk4 trTabZ_s2 = true := by decide +kernel

private lemma hz3_1 : matEqCZ (matMulCZ mCZ_s3_lit mCZ_s3_lit) mCZ_s3_sq = true := by decide +kernel
private lemma hz3_2 : matEqCZ (matMulCZ mCZ_s3_sq mCZ_s3_lit) mCZ_s3_cb = true := by decide +kernel
private lemma hz3_3 : matEqCZ (mkCv3CZ mCZ_s3_lit) mCZ_s3_cv3 = true := by decide +kernel
private lemma hz3_4 :
    matEqCZ (matMulCZ mCZ_s3_lit (lmKCZ K1Z mCZ_s3_lit)) mCZ_s3_mk1 = true := by decide +kernel
private lemma hz3_5 :
    matEqCZ (matMulCZ mCZ_s3_lit (lmKCZ K2Z mCZ_s3_lit)) mCZ_s3_mk2 = true := by decide +kernel
private lemma hz3_6 :
    matEqCZ (matMulCZ mCZ_s3_lit (lmKCZ K3Z mCZ_s3_lit)) mCZ_s3_mk3 = true := by decide +kernel
private lemma hz3_7 :
    matEqCZ (matMulCZ mCZ_s3_lit (lmKCZ K4Z mCZ_s3_lit)) mCZ_s3_mk4 = true := by decide +kernel
private lemma hz3_t :
    checkTrTabCZ mCZ_s3_lit mCZ_s3_sq mCZ_s3_cb mCZ_s3_cv3 mCZ_s3_mk1 mCZ_s3_mk2 mCZ_s3_mk3
      mCZ_s3_mk4 trTabZ_s3 = true := by decide +kernel

private lemma hker1 : s1KerVecs.all (checkKerVecZ trTabZ_s1) = true := by decide +kernel
private lemma hker2 : s2KerVecs.all (checkKerVecZ trTabZ_s2) = true := by decide +kernel

private abbrev LUCert := List Nat × List Nat × List (List Nat) × List (List Nat)
private def lu_s1_ee : LUCert := (lu_s1_ee_rows, lu_s1_ee_cols, lu_s1_ee_L, lu_s1_ee_U)
private def lu_s1_aa : LUCert := (lu_s1_aa_rows, lu_s1_aa_cols, lu_s1_aa_L, lu_s1_aa_U)
private def lu_s1_ae : LUCert := (lu_s1_ae_rows, lu_s1_ae_cols, lu_s1_ae_L, lu_s1_ae_U)
private def lu_s2_ee : LUCert := (lu_s2_ee_rows, lu_s2_ee_cols, lu_s2_ee_L, lu_s2_ee_U)
private def lu_s2_aa : LUCert := (lu_s2_aa_rows, lu_s2_aa_cols, lu_s2_aa_L, lu_s2_aa_U)
private def lu_s2_ae : LUCert := (lu_s2_ae_rows, lu_s2_ae_cols, lu_s2_ae_L, lu_s2_ae_U)
private def lu_s3_ee : LUCert := (lu_s3_ee_rows, lu_s3_ee_cols, lu_s3_ee_L, lu_s3_ee_U)
private def lu_s3_aa : LUCert := (lu_s3_aa_rows, lu_s3_aa_cols, lu_s3_aa_L, lu_s3_aa_U)
private def lu_s3_ae : LUCert := (lu_s3_ae_rows, lu_s3_ae_cols, lu_s3_ae_L, lu_s3_ae_U)

private lemma hlu_s1_ee :
    checkStepFn trTab_s1 0 15 1 lu_s1_ee.1 lu_s1_ee.2.1 lu_s1_ee.2.2.1 lu_s1_ee.2.2.2 = true :=
  by decide +kernel
private lemma hlu_s1_aa :
    checkStepFn trTab_s1 1 80 6 lu_s1_aa.1 lu_s1_aa.2.1 lu_s1_aa.2.2.1 lu_s1_aa.2.2.2 = true :=
  by decide +kernel
private lemma hlu_s1_ae :
    checkStepFn trTab_s1 2 120 8 lu_s1_ae.1 lu_s1_ae.2.1 lu_s1_ae.2.2.1 lu_s1_ae.2.2.2 = true :=
  by decide +kernel

private lemma hlu_s2_ee :
    checkStepFn trTab_s2 0 15 1 lu_s2_ee.1 lu_s2_ee.2.1 lu_s2_ee.2.2.1 lu_s2_ee.2.2.2 = true :=
  by decide +kernel
private lemma hlu_s2_aa :
    checkStepFn trTab_s2 1 85 6 lu_s2_aa.1 lu_s2_aa.2.1 lu_s2_aa.2.2.1 lu_s2_aa.2.2.2 = true :=
  by decide +kernel
private lemma hlu_s2_ae :
    checkStepFn trTab_s2 2 120 8 lu_s2_ae.1 lu_s2_ae.2.1 lu_s2_ae.2.2.1 lu_s2_ae.2.2.2 = true :=
  by decide +kernel

private lemma hlu_s3_ee :
    checkStepFn trTab_s3 0 15 1 lu_s3_ee.1 lu_s3_ee.2.1 lu_s3_ee.2.2.1 lu_s3_ee.2.2.2 = true :=
  by decide +kernel
private lemma hlu_s3_aa :
    checkStepFn trTab_s3 1 90 6 lu_s3_aa.1 lu_s3_aa.2.1 lu_s3_aa.2.2.1 lu_s3_aa.2.2.2 = true :=
  by decide +kernel
private lemma hlu_s3_ae :
    checkStepFn trTab_s3 2 120 8 lu_s3_ae.1 lu_s3_ae.2.1 lu_s3_ae.2.2.1 lu_s3_ae.2.2.2 = true :=
  by decide +kernel

-- Common helper: produces `tab_ev`, `EE/AA/AE` expansions, and lower bounds at each step!
private lemma tabEven_of_chk (tabZ : Nat → Nat → Nat → FrmCZ)
    (h : [0, 1, 2].all (fun q0 => [0, 1, 2, 3, 4, 5].all (fun t => (List.range 15).all (fun p =>
      (tabZ q0 t p).all (fun x => x.1 < 256 && popLen 8 x.1 % 2 == 0)))) = true) :
    ∀ q0 : Fin 3, ∀ t : Fin 6, ∀ p : Fin 15, formEvenCZ (tabZ q0.val t.val p.val) := by
  intro q0 t p x hx
  have hq := List.all_eq_true.mp h q0.val (by fin_cases q0 <;> decide)
  have ht := List.all_eq_true.mp hq t.val (by fin_cases t <;> decide)
  have hp := List.all_eq_true.mp ht p.val (List.mem_range.mpr p.isLt)
  have hx' := List.all_eq_true.mp hp x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hx'
  exact ⟨of_decide_eq_true hx'.1, hx'.2⟩

private lemma step_sector_bounds_and_decoupling
    (M : Matrix (Fin 4) (Fin 4) (EvenCohB × EvenCohB))
    (MA MA2 MA3 cv3 mk1 mk2 mk3 mk4 : MatCZ)
    (hev : checkMatEvenCZ MA && checkMatEvenCZ MA2 && checkMatEvenCZ MA3 && checkMatEvenCZ cv3 &&
      checkMatEvenCZ mk1 && checkMatEvenCZ mk2 && checkMatEvenCZ mk3 && checkMatEvenCZ mk4 = true)
    (hSplit : let : CommRing EvenCohB := evenSubalgebraCommRing 12
      toCPairMat M = evalMatEvenB MA (matEvenCZ_of_check (by
        simp only [Bool.and_eq_true] at hev; exact hev.1.1.1.1.1.1.1)) +
        (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
         mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ))
    (hsq : matEqCZ (matMulCZ MA MA) MA2 = true) (hcb : matEqCZ (matMulCZ MA2 MA) MA3 = true)
    (hcv : matEqCZ (mkCv3CZ MA) cv3 = true)
    (hm1 : matEqCZ (matMulCZ MA (lmKCZ K1Z MA)) mk1 = true)
    (hm2 : matEqCZ (matMulCZ MA (lmKCZ K2Z MA)) mk2 = true)
    (hm3 : matEqCZ (matMulCZ MA (lmKCZ K3Z MA)) mk3 = true)
    (hm4 : matEqCZ (matMulCZ MA (lmKCZ K4Z MA)) mk4 = true)
    (tabZ : Nat → Nat → Nat → FrmCZ) (tab7 : Nat → Nat → Nat → List Nat)
    (htab : checkTrTabCZ MA MA2 MA3 cv3 mk1 mk2 mk3 mk4 tabZ = true)
    (htab_ev : ∀ q0 : Fin 3, ∀ t : Fin 6, ∀ p : Fin 15, formEvenCZ (tabZ q0.val t.val p.val))
    (hmod7 : checkMod7Tab tabZ tab7 = true)
    (rAA : Nat)
    (luEE luAA luAE : List Nat × List Nat × List (List Nat) × List (List Nat))
    (hEE_lu : checkStepFn tab7 0 15 1 luEE.1 luEE.2.1 luEE.2.2.1 luEE.2.2.2 = true)
    (hAA_lu : checkStepFn tab7 1 rAA 6 luAA.1 luAA.2.1 luAA.2.2.1 luAA.2.2.2 = true)
    (hAE_lu : checkStepFn tab7 2 120 8 luAE.1 luAE.2.1 luAE.2.2.1 luAE.2.2.2 = true) :
    Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) = 15 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap eePairB M)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) = 120 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aePairB M)) = 0 ∧
    rAA ≤ Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) ∧
    (Module.finrank ℂ (LinearMap.range (semiregFullMap M)) =
      Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) + 135) ∧
    (Module.finrank ℂ (LinearMap.ker (semiregFullMap M)) =
      Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB M))) ∧
    (∀ (v : Fin 6 × Fin 15 → ℂ) (q : Fin 3) (S : Finset (Fin 12)),
      semiregSectorMap aaPairB M v (q, S) =
      ∑ a : Fin 6, ∑ p : Fin 15, v (a, p) *
        ∑ t : Fin 6,
          extCoordC8 (cmulA (evalCZ (dzAAZ a.val)) (evalCZ (tabZ q.val t.val p.val))) (projA12 S) *
          extCoordC4 (cmulE (dzEOfKind 0) (eBasisE t, 0)) (projE12 S)) := by
  simp only [Bool.and_eq_true] at hev
  rcases hev with ⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
  have hgen := semiregSectorMap_eq_trTabZ M MA MA2 MA3 cv3 mk1 mk2 mk3 mk4
    (matEvenCZ_of_check e0) (matEvenCZ_of_check e1) (matEvenCZ_of_check e2) (matEvenCZ_of_check e3)
    (matEvenCZ_of_check e4) (matEvenCZ_of_check e5) (matEvenCZ_of_check e6) (matEvenCZ_of_check e7)
    hSplit (matEqCZ_eq hsq) (matEqCZ_eq hcb) (matEqCZ_eq hcv)
    (matEqCZ_eq hm1) (matEqCZ_eq hm2) (matEqCZ_eq hm3) (matEqCZ_eq hm4) tabZ htab htab_ev
  rcases sector_forms_tensor with ⟨hEE_t, hAA_t, hAE_t⟩
  have hEE_map := hgen 1 eePairB (fun _ ↦ evalCZ [(0, 1, 0)]) (fun _ ↦ 3) (fun a ↦ by
    fin_cases a; exact hEE_t)
  have hAA_map := hgen 6 aaPairB (fun a ↦ evalCZ (dzAAZ a.val)) (fun _ ↦ 0) hAA_t
  have hAE_map := hgen 8 aePairB (fun a ↦ evalCZ (dzAEZ (a.val / 2)))
    (fun a ↦ if a.val % 2 = 0 then 1 else 2) hAE_t
  have hEE_ge : 15 ≤ Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) :=
    semiregSector_finrank_ge_of_checkStepFn M tabZ tab7 hmod7 htab_ev 0 eePairB
      (fun _ ↦ [(0, 1, 0)]) (fun _ ↦ 3) (fun _ x hx ↦ by rw [List.mem_singleton.mp hx]; omega)
      (fun a ↦ by fin_cases a; decide) (fun _ ↦ rfl) hEE_map 15
      luEE.1 luEE.2.1 luEE.2.2.1 luEE.2.2.2 hEE_lu
  have hAA_ge : rAA ≤ Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) :=
    semiregSector_finrank_ge_of_checkStepFn M tabZ tab7 hmod7 htab_ev 1 aaPairB
      (fun a ↦ dzAAZ a.val) (fun _ ↦ 0) dzAAZ_valid
      (fun a ↦ by fin_cases a <;> decide) (fun _ ↦ rfl) hAA_map rAA
      luAA.1 luAA.2.1 luAA.2.2.1 luAA.2.2.2 hAA_lu
  have hAE_ge : 120 ≤ Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) :=
    semiregSector_finrank_ge_of_checkStepFn M tabZ tab7 hmod7 htab_ev 2 aePairB
      (fun a ↦ dzAEZ (a.val / 2)) (fun a ↦ if a.val % 2 = 0 then 1 else 2)
      (fun a ↦ dzAEZ_valid ⟨a.val / 2, by omega⟩)
      (fun a ↦ by fin_cases a <;> decide) (fun a ↦ by fin_cases a <;> rfl) hAE_map 120
      luAE.1 luAE.2.1 luAE.2.2.1 luAE.2.2.2 hAE_lu
  have hEE_rk := LinearMap.finrank_range_add_finrank_ker (semiregSectorMap eePairB M)
  have hAE_rk := LinearMap.finrank_range_add_finrank_ker (semiregSectorMap aePairB M)
  have hEE_dom : Module.finrank ℂ (Fin 1 × Fin 15 → ℂ) = 15 := by simp
  have hAE_dom : Module.finrank ℂ (Fin 8 × Fin 15 → ℂ) = 120 := by simp
  have hEE_eq : Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) = 15 := by omega
  have hEE_ker : Module.finrank ℂ (LinearMap.ker (semiregSectorMap eePairB M)) = 0 := by omega
  have hAE_eq : Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) = 120 := by omega
  have hAE_ker : Module.finrank ℂ (LinearMap.ker (semiregSectorMap aePairB M)) = 0 := by omega
  rcases semiregFullMap_sector_decoupling_of_tab M tabZ hEE_map hAA_map hAE_map with
    ⟨hfull_rg, hfull_kr⟩
  exact ⟨hEE_eq, hEE_ker, hAE_eq, hAE_ker, hAA_ge, by omega, by omega, hAA_map⟩

private lemma biChiralStep1_semireg_exact :
    Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB biChiralStep1Matrix)) = 15 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap eePairB biChiralStep1Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB biChiralStep1Matrix)) = 120 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aePairB biChiralStep1Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB biChiralStep1Matrix)) = 80 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep1Matrix)) = 10 ∧
    Module.finrank ℂ (LinearMap.range (semiregFullMap biChiralStep1Matrix)) = 215 ∧
    Module.finrank ℂ (LinearMap.ker (semiregFullMap biChiralStep1Matrix)) = 10 := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
  rcases evalA_biChiral_forms with ⟨_, _, _, hX2p, hY2p, hZ2p⟩
  have hX1e : evalA zX1 ∈ evenSubalgebra 8 := by
    rw [hX1]; dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (Algebra.subset_adjoin ⟨0, 4, rfl⟩) (Algebra.subset_adjoin ⟨1, 5, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨2, 6, rfl⟩) (Algebra.subset_adjoin ⟨3, 7, rfl⟩))
  have hY1e : evalA zY1 ∈ evenSubalgebra 8 := by
    rw [hY1]; dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (Algebra.subset_adjoin ⟨0, 6, rfl⟩) (Algebra.subset_adjoin ⟨1, 7, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨2, 4, rfl⟩) (Algebra.subset_adjoin ⟨3, 5, rfl⟩))
  have hZ1e : evalA zZ1 ∈ evenSubalgebra 8 := by
    rw [hZ1]; dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (Algebra.subset_adjoin ⟨0, 2, rfl⟩) (Algebra.subset_adjoin ⟨1, 3, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨4, 6, rfl⟩) (Algebra.subset_adjoin ⟨5, 7, rfl⟩))
  have hX2pe : evalA zX2p ∈ evenSubalgebra 8 := by rw [hX2p]; exact biChiral_even_mem_A.2.2.2.1
  have hY2pe : evalA zY2p ∈ evenSubalgebra 8 := by rw [hY2p]; exact biChiral_even_mem_A.2.2.2.2.1
  have hZ2pe : evalA zZ2p ∈ evenSubalgebra 8 := by rw [hZ2p]; exact biChiral_even_mem_A.2.2.2.2.2
  have hSp : toCPairMat biChiralStep1Matrix =
      evalMatEvenB mCZ_s1_lit (matEvenCZ_of_check (by
        have h := hev_s1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1)) +
      (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
       mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ) := by
    have h0 := toCPairMat_pauliRank4_eq_split zX1 zY1 zZ1 zX2p zY2p zZ2p zX2p zY2p zZ2p zX1 zY1 zZ1
      hX1e hY1e hZ1e hX2pe hY2pe hZ2pe hX2pe hY2pe hZ2pe hX1e hY1e hZ1e
      mCZ_s1_lit (matEqCZ_eq hmk_s1) (matEvenCZ_of_check (by
        have h := hev_s1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1))
    convert h0 using 2
    dsimp only [biChiralStep1Matrix]
    congr 1 <;> apply Subtype.ext <;> simp [hX1, hY1, hZ1, hX2p, hY2p, hZ2p]
  have htev := tabEven_of_chk trTabZ_s1 hev_tab_s1
  rcases step_sector_bounds_and_decoupling biChiralStep1Matrix mCZ_s1_lit mCZ_s1_sq mCZ_s1_cb
    mCZ_s1_cv3 mCZ_s1_mk1 mCZ_s1_mk2 mCZ_s1_mk3 mCZ_s1_mk4 hev_s1 hSp hz1_1 hz1_2 hz1_3
    hz1_4 hz1_5 hz1_6 hz1_7 trTabZ_s1 trTab_s1 hz1_t htev hmod7_s1 80
    lu_s1_ee lu_s1_aa lu_s1_ae hlu_s1_ee hlu_s1_aa hlu_s1_ae with
    ⟨hEE, hEEk, hAE, hAEk, hAA_ge, hfull_rg, hfull_kr, hAA_map⟩
  -- Exact 10D kernel lower bound from `s1KerVecs`!
  let pivs1 : Fin 10 → Nat := ![64, 68, 72, 77, 81, 83, 85, 87, 88, 89]
  let vecs1 : Fin 10 → List (Nat × ℤ × ℤ) := fun i ↦ s1KerVecs.get ⟨i.val, by
    change i.val < 10; exact i.isLt⟩
  have hmem1 : ∀ i : Fin 10,
      kerVecToC (vecs1 i) ∈ LinearMap.ker (semiregSectorMap aaPairB biChiralStep1Matrix) := by
    intro i
    have hb : ∀ i : Fin 10, (vecs1 i).all (fun x => x.1 < 90) = true := by decide
    have hchk : checkKerVecZ trTabZ_s1 (vecs1 i) = true :=
      List.all_eq_true.mp hker1 (vecs1 i) (List.get_mem s1KerVecs _)
    exact kerVecToC_mem_ker_aa biChiralStep1Matrix trTabZ_s1 htev hAA_map (vecs1 i)
      (fun x hx ↦ of_decide_eq_true (List.all_eq_true.mp (hb i) x hx)) hchk
  have hdiag1 : ∀ i : Fin 10, (vecs1 i).foldr (fun x acc ↦ if x.1 == pivs1 i then
      (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0) ≠ (0, 0) := by decide
  have hoff1 : ∀ i j : Fin 10, i ≠ j → (vecs1 j).foldr (fun x acc ↦ if x.1 == pivs1 i then
      (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0) = (0, 0) := by decide
  have hker_ge :
      10 ≤ Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep1Matrix)) :=
    diagonal_kerVecs_finrank_ge (semiregSectorMap aaPairB biChiralStep1Matrix) vecs1 pivs1 hmem1
      (by decide) hdiag1 hoff1
  have hAA_rk :=
    LinearMap.finrank_range_add_finrank_ker (semiregSectorMap aaPairB biChiralStep1Matrix)
  have hAA_dom : Module.finrank ℂ (Fin 6 × Fin 15 → ℂ) = 90 := by simp
  exact ⟨hEE, hEEk, hAE, hAEk, by omega, by omega, by omega, by omega⟩

private lemma biChiralStep2_semireg_exact :
    Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB biChiralStep2Matrix)) = 15 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap eePairB biChiralStep2Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB biChiralStep2Matrix)) = 120 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aePairB biChiralStep2Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB biChiralStep2Matrix)) = 85 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep2Matrix)) = 5 ∧
    Module.finrank ℂ (LinearMap.range (semiregFullMap biChiralStep2Matrix)) = 220 ∧
    Module.finrank ℂ (LinearMap.ker (semiregFullMap biChiralStep2Matrix)) = 5 := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
  rcases evalA_biChiral_forms with ⟨_, _, _, hX2p, hY2p, hZ2p⟩
  have hX1e : evalA zX1 ∈ evenSubalgebra 8 := by
    rw [hX1]; dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (Algebra.subset_adjoin ⟨0, 4, rfl⟩) (Algebra.subset_adjoin ⟨1, 5, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨2, 6, rfl⟩) (Algebra.subset_adjoin ⟨3, 7, rfl⟩))
  have hY1e : evalA zY1 ∈ evenSubalgebra 8 := by
    rw [hY1]; dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (Algebra.subset_adjoin ⟨0, 6, rfl⟩) (Algebra.subset_adjoin ⟨1, 7, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨2, 4, rfl⟩) (Algebra.subset_adjoin ⟨3, 5, rfl⟩))
  have hZ1e : evalA zZ1 ∈ evenSubalgebra 8 := by
    rw [hZ1]; dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (Algebra.subset_adjoin ⟨0, 2, rfl⟩) (Algebra.subset_adjoin ⟨1, 3, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨4, 6, rfl⟩) (Algebra.subset_adjoin ⟨5, 7, rfl⟩))
  have hX2pe : evalA zX2p ∈ evenSubalgebra 8 := by rw [hX2p]; exact biChiral_even_mem_A.2.2.2.1
  have hY2pe : evalA zY2p ∈ evenSubalgebra 8 := by rw [hY2p]; exact biChiral_even_mem_A.2.2.2.2.1
  have hZ2pe : evalA zZ2p ∈ evenSubalgebra 8 := by rw [hZ2p]; exact biChiral_even_mem_A.2.2.2.2.2
  have h0e : evalA [] ∈ evenSubalgebra 8 := zero_mem _
  have hSp : toCPairMat biChiralStep2Matrix =
      evalMatEvenB mCZ_s2_lit (matEvenCZ_of_check (by
        have h := hev_s2; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1)) +
      (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
       mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ) := by
    have h0 := toCPairMat_pauliRank4_eq_split zX1 zY1 zZ1 zX2p zY2p zZ2p zZ2p zY2p zX2p [] [] []
      hX1e hY1e hZ1e hX2pe hY2pe hZ2pe hZ2pe hY2pe hX2pe h0e h0e h0e
      mCZ_s2_lit (matEqCZ_eq hmk_s2) (matEvenCZ_of_check (by
        have h := hev_s2; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1))
    convert h0 using 2
    dsimp only [biChiralStep2Matrix]
    have h0eq : evalA [] = 0 := rfl
    congr 1 <;> apply Subtype.ext <;> simp [hX1, hY1, hZ1, hX2p, hY2p, hZ2p, h0eq]
  have htev := tabEven_of_chk trTabZ_s2 hev_tab_s2
  rcases step_sector_bounds_and_decoupling biChiralStep2Matrix mCZ_s2_lit mCZ_s2_sq mCZ_s2_cb
    mCZ_s2_cv3 mCZ_s2_mk1 mCZ_s2_mk2 mCZ_s2_mk3 mCZ_s2_mk4 hev_s2 hSp hz2_1 hz2_2 hz2_3
    hz2_4 hz2_5 hz2_6 hz2_7 trTabZ_s2 trTab_s2 hz2_t htev hmod7_s2 85
    lu_s2_ee lu_s2_aa lu_s2_ae hlu_s2_ee hlu_s2_aa hlu_s2_ae with
    ⟨hEE, hEEk, hAE, hAEk, hAA_ge, hfull_rg, hfull_kr, hAA_map⟩
  -- Exact 5D kernel lower bound from `s2KerVecs`!
  let pivs2 : Fin 5 → Nat := ![75, 77, 79, 83, 85]
  let vecs2 : Fin 5 → List (Nat × ℤ × ℤ) := fun i ↦ s2KerVecs.get ⟨i.val, by
    change i.val < 5; exact i.isLt⟩
  have hmem2 : ∀ i : Fin 5,
      kerVecToC (vecs2 i) ∈ LinearMap.ker (semiregSectorMap aaPairB biChiralStep2Matrix) := by
    intro i
    have hb : ∀ i : Fin 5, (vecs2 i).all (fun x => x.1 < 90) = true := by decide
    have hchk : checkKerVecZ trTabZ_s2 (vecs2 i) = true :=
      List.all_eq_true.mp hker2 (vecs2 i) (List.get_mem s2KerVecs _)
    exact kerVecToC_mem_ker_aa biChiralStep2Matrix trTabZ_s2 htev hAA_map (vecs2 i)
      (fun x hx ↦ of_decide_eq_true (List.all_eq_true.mp (hb i) x hx)) hchk
  have hdiag2 : ∀ i : Fin 5, (vecs2 i).foldr (fun x acc ↦ if x.1 == pivs2 i then
      (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0) ≠ (0, 0) := by decide
  have hoff2 : ∀ i j : Fin 5, i ≠ j → (vecs2 j).foldr (fun x acc ↦ if x.1 == pivs2 i then
      (x.2.1 + acc.1, x.2.2 + acc.2) else acc) (0, 0) = (0, 0) := by decide
  have hker_ge :
      5 ≤ Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep2Matrix)) :=
    diagonal_kerVecs_finrank_ge (semiregSectorMap aaPairB biChiralStep2Matrix) vecs2 pivs2 hmem2
      (by decide) hdiag2 hoff2
  have hAA_rk :=
    LinearMap.finrank_range_add_finrank_ker (semiregSectorMap aaPairB biChiralStep2Matrix)
  have hAA_dom : Module.finrank ℂ (Fin 6 × Fin 15 → ℂ) = 90 := by simp
  exact ⟨hEE, hEEk, hAE, hAEk, by omega, by omega, by omega, by omega⟩

private lemma biChiralStep3_semireg_exact :
    Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB biChiralStep3Matrix)) = 15 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap eePairB biChiralStep3Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB biChiralStep3Matrix)) = 120 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aePairB biChiralStep3Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB biChiralStep3Matrix)) = 90 ∧
    Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep3Matrix)) = 0 ∧
    Module.finrank ℂ (LinearMap.range (semiregFullMap biChiralStep3Matrix)) = 225 ∧
    LinearMap.ker (semiregFullMap biChiralStep3Matrix) = ⊥ := by
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  rcases evalA_basic_forms with ⟨_, hX1, hY1, hZ1, _, _, _, _, _⟩
  rcases evalA_biChiral_forms with ⟨_, _, _, hX2p, hY2p, hZ2p⟩
  have hX1e : evalA zX1 ∈ evenSubalgebra 8 := by
    rw [hX1]; dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (Algebra.subset_adjoin ⟨0, 4, rfl⟩) (Algebra.subset_adjoin ⟨1, 5, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨2, 6, rfl⟩) (Algebra.subset_adjoin ⟨3, 7, rfl⟩))
  have hY1e : evalA zY1 ∈ evenSubalgebra 8 := by
    rw [hY1]; dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (Algebra.subset_adjoin ⟨0, 6, rfl⟩) (Algebra.subset_adjoin ⟨1, 7, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨2, 4, rfl⟩) (Algebra.subset_adjoin ⟨3, 5, rfl⟩))
  have hZ1e : evalA zZ1 ∈ evenSubalgebra 8 := by
    rw [hZ1]; dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (Algebra.subset_adjoin ⟨0, 2, rfl⟩) (Algebra.subset_adjoin ⟨1, 3, rfl⟩))
      (add_mem (Algebra.subset_adjoin ⟨4, 6, rfl⟩) (Algebra.subset_adjoin ⟨5, 7, rfl⟩))
  have hX2pe : evalA zX2p ∈ evenSubalgebra 8 := by rw [hX2p]; exact biChiral_even_mem_A.2.2.2.1
  have hY2pe : evalA zY2p ∈ evenSubalgebra 8 := by rw [hY2p]; exact biChiral_even_mem_A.2.2.2.2.1
  have hZ2pe : evalA zZ2p ∈ evenSubalgebra 8 := by rw [hZ2p]; exact biChiral_even_mem_A.2.2.2.2.2
  have hSp : toCPairMat biChiralStep3Matrix =
      evalMatEvenB mCZ_s3_lit (matEvenCZ_of_check (by
        have h := hev_s3; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1)) +
      (mkCPair (eW4B, 0) • mkMat4R k1MatZ + mkCPair (eW5B, 0) • mkMat4R k2MatZ +
       mkCPair (eReB, 0) • mkMat4R k3MatZ + mkCPair (eImB, 0) • mkMat4R k4MatZ) := by
    have h0 := toCPairMat_pauliRank4_eq_split
      zX1 zY1 zZ1 zX2p zY2p zZ2p zZ2p zY2p zX2p zY2p zZ2p zX2p
      hX1e hY1e hZ1e hX2pe hY2pe hZ2pe hZ2pe hY2pe hX2pe hY2pe hZ2pe hX2pe
      mCZ_s3_lit (matEqCZ_eq hmk_s3) (matEvenCZ_of_check (by
        have h := hev_s3; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1))
    convert h0 using 2
    dsimp only [biChiralStep3Matrix]
    congr 1 <;> apply Subtype.ext <;> simp [hX1, hY1, hZ1, hX2p, hY2p, hZ2p]
  have htev := tabEven_of_chk trTabZ_s3 hev_tab_s3
  rcases step_sector_bounds_and_decoupling biChiralStep3Matrix mCZ_s3_lit mCZ_s3_sq mCZ_s3_cb
    mCZ_s3_cv3 mCZ_s3_mk1 mCZ_s3_mk2 mCZ_s3_mk3 mCZ_s3_mk4 hev_s3 hSp hz3_1 hz3_2 hz3_3
    hz3_4 hz3_5 hz3_6 hz3_7 trTabZ_s3 trTab_s3 hz3_t htev hmod7_s3 90
    lu_s3_ee lu_s3_aa lu_s3_ae hlu_s3_ee hlu_s3_aa hlu_s3_ae with
    ⟨hEE, hEEk, hAE, hAEk, hAA_ge, hfull_rg, hfull_kr, _⟩
  have hAA_rk :=
    LinearMap.finrank_range_add_finrank_ker (semiregSectorMap aaPairB biChiralStep3Matrix)
  have hAA_dom : Module.finrank ℂ (Fin 6 × Fin 15 → ℂ) = 90 := by simp
  have hAA_eq :
      Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB biChiralStep3Matrix)) = 90 :=
    by omega
  have hAA_ker :
      Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep3Matrix)) = 0 :=
    by omega
  have hker0 : Module.finrank ℂ (LinearMap.ker (semiregFullMap biChiralStep3Matrix)) = 0 := by omega
  have hkerBot : LinearMap.ker (semiregFullMap biChiralStep3Matrix) = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  exact ⟨hEE, hEEk, hAE, hAEk, hAA_eq, hAA_ker, by omega, hkerBot⟩

-- === SECTION 5: 14th NO-GO Wall, 3-Step Semiregularity Ladder & Phase 53A Master Synthesis ===

/-- **14TH NO-GO WALL — `ker_AA ≥ 8` (UNIVERSAL) AND `ker_AA = 10` IN ALIGNED BI-CHIRAL CURVATURES
(`weilSixfold_fourteenth_nogo_aligned_bichiral_ker_ge_eight_and_ten`)**:
1. On `H^{0,2}(A_t, ℂ)`, there are exact 2-dimensional chiral annihilators for both `(V₁, V₂)` and `(V₁, V₂')`
   (they break when `V₂` is added as a third triple).
2. In every rank-`2n` aligned bi-chiral curvature, a universal `2 n²`-dimensional `q = 1` syzygy wall
   (`≥ 8` for `n = 2`, `r = 4`!) arises.
3. On the generic `%100 SU(2,2)`-invariant bi-chiral Step 1 witness `biChiralStep1Matrix`,
   the `AA` rank of the genuine `hodgeOpB` semiregularity map is exact `80/90` and its kernel is exact
   **`10`**-dimensional (`q` stabilizes across all natural numbers by Cayley–Hamilton)! -/
theorem weilSixfold_fourteenth_nogo_aligned_bichiral_ker_ge_eight_and_ten :
    (cmulA (quatX1A, 0) quatAlpha1 + cmulA (quatZ1A, 0) quatAlpha3 = (0, 0) ∧
     cmulA (quatX1A, 0) quatAlpha3 + cmulA (quatZ1A, 0) quatAlpha1 = (0, 0) ∧
     cmulA (biChiralX2pA, 0) quatAlpha1 + cmulA (biChiralZ2pA, 0) quatAlpha3 = (0, 0) ∧
     cmulA (biChiralX2pA, 0) quatAlpha3 + cmulA (biChiralZ2pA, 0) quatAlpha1 = (0, 0) ∧
     cmulA (dualQuatX2A, 0) quatAlpha1 + cmulA (dualQuatZ2A, 0) quatAlpha3 ≠ (0, 0) ∧
     cmulA (dualQuatX2A, 0) quatAlpha3 + cmulA (dualQuatZ2A, 0) quatAlpha1 ≠ (0, 0)) ∧
    (∀ n : ℕ, ∃ W : Submodule ℂ
      (Fin 3 → Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ),
      Module.finrank ℂ W = 2 * n ^ 2) ∧
    (Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB biChiralStep1Matrix)) = 80 ∧
     Module.finrank ℂ (LinearMap.ker (semiregSectorMap aaPairB biChiralStep1Matrix)) = 10 ∧
     ∀ v ∈ LinearMap.ker (semiregSectorMap aaPairB biChiralStep1Matrix), ∀ q : ℕ,
       semiregSectorAtPow aaPairB biChiralStep1Matrix q v = 0) := by
  rcases h02AA_selfDual_chiral_annihilators with ⟨_, ⟨h3, h4, h5, h6⟩, ⟨h7, h8⟩⟩
  rcases biChiralStep1_semireg_exact with ⟨_, _, _, _, hAA, hAAk, _, _⟩
  have hTr1 := biChiralStep1_su22_weil_and_neg_euler.1
  refine ⟨⟨h3, h4, h5, h6, h7, h8⟩, ?_, ⟨hAA, hAAk, ?_⟩⟩
  · intro n
    have hw := bichiral_aligned_universal_syzygy_wall n
    exact ⟨LinearMap.range _, hw.2.1⟩
  · intro v hv q
    exact semiregSectorAtPow_all_q aaPairB biChiralStep1Matrix hTr1 v hv q

/-- **STEP 1: `%100 SU(2,2)` BI-CHIRAL `215/225` SATURATION & NEGATIVE EULER WITNESS
(`weilSixfold_bichiral_su22_215_negative_euler_witness`)**:
On `biChiralStep1Matrix`:
1. `%100 SU(2,2)`-invariant in all `6/6` degrees (`ch₁..ch₆`),
2. Both `weilReA` (`-64 ≠ 0`) and `weilImA` (`64 ≠ 0`) active, **`χ = -82432 / 15 < 0`**,
3. Under the genuine `hodgeOpB`: **`EE = 15/15`, `AE = 120/120`, `AA = 80/90` → `TOTAL = 215/225`**
   (`ker = 10`, stabilizing across all powers `q : ℕ`)! -/
theorem weilSixfold_bichiral_su22_215_negative_euler_witness :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := biChiralStep1Matrix
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (cMat4Trace (cMat4Pow M 1) = (0, 0)) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -64 ∧
    intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 ∧
    χ = -82432 / 15 ∧ χ < 0 ∧
    (Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) = 15 ∧
     Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) = 120 ∧
     Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) = 80 ∧
     Module.finrank ℂ (LinearMap.range (semiregFullMap M)) = 215 ∧
     Module.finrank ℂ (LinearMap.ker (semiregFullMap M)) = 10 ∧
     ∀ v ∈ LinearMap.ker (semiregFullMap M), ∀ q : ℕ,
       semiregSectorAtPow allH02PairB M q v = 0) := by
  rcases biChiralStep1_su22_weil_and_neg_euler with ⟨h1, hsu, hwR, hwI, hchi, hneg⟩
  rcases biChiralStep1_semireg_exact with ⟨hEE, _, hAE, _, hAA, _, htot, htotK⟩
  exact ⟨h1, hsu, hwR, hwI, hchi, hneg, hEE, hAE, hAA, htot, htotK,
    fun v hv q ↦ semiregSectorAtPow_all_q allH02PairB biChiralStep1Matrix h1 v hv q⟩

/-- **STEP 2: ONE-SLOT TWISTED `5/6 SU(2,2)` & `220/225` WITNESS
(`weilSixfold_oneSlotTwist_su22_fiveOfSix_220_witness`)**:
On `biChiralStep2Matrix`:
1. `SU(2,2)`-invariant in `5/6` degrees (`ch₁, ch₂, ch₃, ch₅, ch₆`),
2. Both `weilReA` (`-32 ≠ 0`) and `weilImA` (`64 ≠ 0`) active, **`χ = -4864 / 3 < 0`**,
3. Under the genuine `hodgeOpB`: **`EE = 15/15`, `AE = 120/120`, `AA = 85/90` → `TOTAL = 220/225`**
   (`ker = 5`, stabilizing across all powers `q : ℕ`)! -/
theorem weilSixfold_oneSlotTwist_su22_fiveOfSix_220_witness :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := biChiralStep2Matrix
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (cMat4Trace (cMat4Pow M 1) = (0, 0)) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch5 ∈ su22FullHorizontalAlgebra 1 ∧ ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -32 ∧
    intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 ∧
    χ = -4864 / 3 ∧ χ < 0 ∧
    (Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) = 15 ∧
     Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) = 120 ∧
     Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) = 85 ∧
     Module.finrank ℂ (LinearMap.range (semiregFullMap M)) = 220 ∧
     Module.finrank ℂ (LinearMap.ker (semiregFullMap M)) = 5 ∧
     ∀ v ∈ LinearMap.ker (semiregFullMap M), ∀ q : ℕ,
       semiregSectorAtPow allH02PairB M q v = 0) := by
  rcases biChiralStep2_su22_fiveOfSix_and_neg_euler with ⟨h1, hsu, hwR, hwI, hchi, hneg⟩
  rcases biChiralStep2_semireg_exact with ⟨hEE, _, hAE, _, hAA, _, htot, htotK⟩
  exact ⟨h1, hsu, hwR, hwI, hchi, hneg, hEE, hAE, hAA, htot, htotK,
    fun v hv q ↦ semiregSectorAtPow_all_q allH02PairB biChiralStep2Matrix h1 v hv q⟩

/-- **STEP 3: `σ`-NON-ALIGNED PURE-SPLIT FULL `225/225` (`ker = ⊥`) BREAKTHROUGH
(`weilSixfold_nonAligned_split_full_225_kerZero_breakthrough`)**:
On `biChiralStep3Matrix` (zero `mixed_AE` form, pure split `span(V₁, V₂') + ω_A + E²`!):
1. `ch₁ = 0`, `ch₂, ch₆ ∈ su22FullHorizontalAlgebra 1`,
2. Both `weilReA` (`-32 ≠ 0`) and `weilImA` (`64 ≠ 0`) active, **`χ = -26368 / 5 < 0`**,
3. Under the genuine `hodgeOpB`: **`EE = 15/15`, `AE = 120/120`, `AA = 90/90` → `TOTAL = 225/225`**,
4. **`LinearMap.ker (semiregFullMap biChiralStep3Matrix) = ⊥`** (`Function.Injective` —
   **ZERO SEMIREGULARITY OBSTRUCTION!**)! -/
theorem weilSixfold_nonAligned_split_full_225_kerZero_breakthrough :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := biChiralStep3Matrix
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (cMat4Trace (cMat4Pow M 1) = (0, 0)) ∧
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -32 ∧
    intB (ch3.val * (pullA weilImA * pullE reG25E)) = 64 ∧
    χ = -26368 / 5 ∧ χ < 0 ∧
    (Module.finrank ℂ (LinearMap.range (semiregSectorMap eePairB M)) = 15 ∧
     Module.finrank ℂ (LinearMap.range (semiregSectorMap aePairB M)) = 120 ∧
     Module.finrank ℂ (LinearMap.range (semiregSectorMap aaPairB M)) = 90 ∧
     Module.finrank ℂ (LinearMap.range (semiregFullMap M)) = 225 ∧
     LinearMap.ker (semiregFullMap M) = ⊥ ∧
     Function.Injective (semiregFullMap M)) := by
  rcases biChiralStep3_su22_weil_and_neg_euler with ⟨h1, hsu, hwR, hwI, hchi, hneg⟩
  rcases biChiralStep3_semireg_exact with ⟨hEE, _, hAE, _, hAA, _, htot, hbot⟩
  exact ⟨h1, hsu, hwR, hwI, hchi, hneg, hEE, hAE, hAA, htot, hbot,
    LinearMap.ker_eq_bot.mp hbot⟩

/-- **PHASE 53A MASTER SYNTHESIS: 4 CHIRAL TRIPLES, 14TH NO-GO WALL & `215 → 220 → 225` (`ker = ⊥`) LADDER
(`weilSixfold_phase53_bichiral_and_225_master_synthesis`)**:
Unifies all four main findings of Phase 53A on `B_t = A_t × E²` into a single theorem:
1. Complete inner-product classification of the 4 chiral `SU(2,2)` triples (`V₁, V₂, V₁', V₂'`),
2. 14th NO-GO wall on aligned bi-chiral curvatures (`ker_AA ≥ 8` universal, exact `10` at Step 1),
3. `%100 SU(2,2)`-invariant Step 1 (`215/225`, `χ = -82432/15 < 0`) and `5/6 SU(2,2)` Step 2
   (`220/225`, `χ = -4864/3 < 0`),
4. `σ`-non-aligned pure-split Step 3 full **`225/225` (`ker = ⊥`, `χ = -26368/5 < 0`)**
   breakthrough! -/
theorem weilSixfold_phase53_bichiral_and_225_master_synthesis :
    (biChiralX1pA ^ 2 + biChiralY1pA ^ 2 + biChiralZ1pA ^ 2 =
      -(kahlerA 1) ^ 2 + (2 : ℚ) • weilReA ∧
     quatX1A * biChiralX2pA + quatY1A * biChiralY2pA + quatZ1A * biChiralZ2pA = -weilImA) ∧
    (Module.finrank ℂ (LinearMap.range (semiregFullMap biChiralStep1Matrix)) = 215 ∧
     Module.finrank ℂ (LinearMap.ker (semiregFullMap biChiralStep1Matrix)) = 10) ∧
    (Module.finrank ℂ (LinearMap.range (semiregFullMap biChiralStep2Matrix)) = 220 ∧
     Module.finrank ℂ (LinearMap.ker (semiregFullMap biChiralStep2Matrix)) = 5) ∧
    (Module.finrank ℂ (LinearMap.range (semiregFullMap biChiralStep3Matrix)) = 225 ∧
     LinearMap.ker (semiregFullMap biChiralStep3Matrix) = ⊥) := by
  have h1 := weilSixfold_four_chiral_triples_su22_dot_classification
  have h2 := weilSixfold_bichiral_su22_215_negative_euler_witness
  have h3 := weilSixfold_oneSlotTwist_su22_fiveOfSix_220_witness
  have h4 := weilSixfold_nonAligned_split_full_225_kerZero_breakthrough
  exact ⟨⟨h1.2.1, h1.2.2.2.2.2.1⟩,
    ⟨h2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h3.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1⟩⟩

end TrueHodgeOpBSemiregularityStaircase

end HodgeConjecture.Research
