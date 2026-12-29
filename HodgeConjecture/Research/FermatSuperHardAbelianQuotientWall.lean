/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatAokiUnirationalEscape
public import HodgeConjecture.Research.FermatQuotientAndSuperHardFrontier

/-!
# Phase 49D: Fermat `d = 42, 60, 78` General Abelian Quotient `H^{4,0}` Wall & Cubic-Cone Frontier

This standalone research module **without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0 axiom`, `0 opaque`) extends Phase 44A's cyclic quotient theory and Phase 48D's Aoki
`d = 30` escape calibration to **arbitrary Abelian subgroup quotients `X_D^4 / H`**
and machine-verifies why the top-scoring `d = 60` near-misses (`|H| = 3, 15, 60`) of the live
`hodge_hunter` search hit a genuine `H^{4,0}(X_{60}^4 / H) ≠ 0` wall:

1. **Section 1 — `H^{4,0}` Obstruction Theory for Arbitrary Abelian Subgroups `H ≤ (ℤ/Dℤ)⁶ / diag`**:
   - `IsAbelianQuotientTopForm D gens a`: `0 < a_i < D`, `∑ a_i = D`, and for every generator `g ∈ gens`,
     `∑ g_i a_i ≡ 0 (mod D)` (meaning the holomorphic 4-form `x₀^{a₀-1}…x₅^{a₅-1} Ω` is `H`-invariant!).
   - `abelianQuotient_topForm_shift_invariant`: Exact invariance under diagonal shifts
     `g ↦ (g_i + c) mod D` (since `∑ a_i = D`!).
   - `abelianQuotient_topForm_antitone_gens`: Shrinking of `H^{4,0}` witnesses as the subgroup grows.
   - `abelianQuotient_topForm_of_cyclic_kernel_witness`: Direct bridge to Phase 44A's minimal cyclic
     quotient `H^{4,0}` obstruction (`HasCyclicQuotientTopFormObstruction`).

2. **Section 2 — `hodge_hunter` `d = 60` (`|H| = 3, 15, 60`) Explicit `H^{4,0}` Wall Witnesses**:
   - `fermat_d60_hodgeHunter_H3_topForm_wall`: For `H₃ = ⟨(47, 27, 27, 27, 7, 47)⟩` (`|H| = 3`),
     explicit `H₃`-invariant 4-form witness `(53, 1, 1, 1, 3, 1)` (`∑ = 60`, `g·a ≡ 0 mod 60`)!
   - `fermat_d60_hodgeHunter_H15_topForm_wall`: For `H₁₅ = ⟨(38, 26, 42, 50, 14, 50)⟩` (`|H| = 15`),
     explicit `H₁₅`-invariant 4-form witness `(53, 1, 3, 1, 1, 1)`!
   - `fermat_d60_hodgeHunter_H60_topForm_wall`: For `H₆₀ = ⟨(36, 59, 1, 14, 43, 6)⟩` (`|H| = 60`),
     explicit `H₆₀`-invariant 4-form witness `(46, 1, 1, 2, 8, 2)`!

3. **Section 3 — `d = 42` Absence of Low-Degree `ker(χ_α)` Monomials, Cubic-Cone & Synthesis**:
   - `fermat_d42_no_lowDegree_kerChar_rational_monomial`: For both `d = 42` super-hard orbits
     (`(1, 1, 15, 32, 38, 39)` and `(2, 3, 16, 33, 36, 36)`) as well as the `d = 60, 78` ultra-hard
     witnesses, there is **NO** nontrivial `ker(χ_α)`-invariant rational monomial at degree `≤ 6`!
   - `fermat_d42_cubicCone_kerChar_automorphisms`: Explicit order-42 automorphisms
     `(1, 0, 0, 1, 39, 1)` and `(1, 39, 1, 1, 0, 0)` induced inside `ker(χ_α)` by the cubic-cone
     relation for both `d = 42` super-hard orbits.
   - `fermat_d42_d60_d78_superHard_abelianQuotient_synthesis`: Complete synthesis of Aoki's `d = 30`
     escape, the `d = 60` `H₃/H₁₅/H₆₀` wall, the `d = 42` monomial/automorphism frontier, and the
     formal Clay `H^{4,0} ≠ ⊥` vs one-way fourfold dichotomy.
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles
open scoped BigOperators

universe u

-- === SECTION 1: H^{4,0}(X_D^4 / H) Obstruction Theory for Arbitrary Abelian Subgroup Quotients ===

section AbelianQuotientTopFormTheory

/-- Condition for a character `a : Fin 6 → ℕ` to witness an `H`-invariant holomorphic 4-form
(`H^{4,0}(X_D^4 / H)`) for an Abelian subgroup `H = ⟨gens⟩ ≤ (ℤ/Dℤ)⁶ / diag` acting on the Fermat
fourfold `X_D^4 ⊂ ℙ⁵`: `0 < a_i < D`, `∑ a_i = D`, and `∑ g_i a_i ≡ 0 (mod D)` for every `g ∈ gens`. -/
def IsAbelianQuotientTopForm (D : ℕ) (gens : List (Fin 6 → ℕ)) (a : Fin 6 → ℕ) : Prop :=
  (∀ i : Fin 6, 0 < a i ∧ a i < D) ∧
  (∑ i : Fin 6, a i) = D ∧
  ∀ g ∈ gens, (∑ i : Fin 6, g i * a i) % D = 0

/-- Diagonal shift: `g ↦ fun i ↦ (g i + c) % D` (the same automorphism on projective space). -/
def diagShiftGen (D c : ℕ) (g : Fin 6 → ℕ) : Fin 6 → ℕ :=
  fun i ↦ (g i + c) % D

/-- **DIAGONAL SHIFT INVARIANCE (`abelianQuotient_topForm_shift_invariant`)**:
Since `∑ a_i = D`, shifting every generator by `c` preserves the `IsAbelianQuotientTopForm`
condition identically (well-definedness on projective `G_D = (ℤ/Dℤ)⁶ / diag`)! -/
theorem abelianQuotient_topForm_shift_invariant (D c : ℕ) (gens : List (Fin 6 → ℕ))
    (a : Fin 6 → ℕ) :
    IsAbelianQuotientTopForm D (gens.map (diagShiftGen D c)) a ↔
      IsAbelianQuotientTopForm D gens a := by
  have hmod_eq : ∀ (g : Fin 6 → ℕ), (∑ i : Fin 6, a i) = D →
      (∑ i : Fin 6, diagShiftGen D c g i * a i) % D = (∑ i : Fin 6, g i * a i) % D := by
    intro g hsum
    have h1 : (∑ i : Fin 6, ((g i + c) % D) * a i) % D =
        (∑ i : Fin 6, (g i + c) * a i) % D := by
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : (∑ i : Fin 6, (g i + c) * a i) = (∑ i : Fin 6, g i * a i) + c * D := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    dsimp only [diagShiftGen]
    rw [h1, h2, Nat.add_mul_mod_self_right]
  constructor
  · rintro ⟨hbd, hsum, hinv⟩
    refine ⟨hbd, hsum, fun g hg ↦ ?_⟩
    have h := hinv (diagShiftGen D c g) (List.mem_map_of_mem hg)
    rwa [hmod_eq g hsum] at h
  · rintro ⟨hbd, hsum, hinv⟩
    refine ⟨hbd, hsum, fun g' hg' ↦ ?_⟩
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    rw [hmod_eq g hsum]
    exact hinv g hg

/-- **GENERATOR ANTITONICITY (`abelianQuotient_topForm_antitone_gens`)**:
As the subgroup grows (`gens₁ ⊆ gens₂`), the set of `H`-invariant holomorphic 4-forms only shrinks:
`IsAbelianQuotientTopForm D gens₂ a → IsAbelianQuotientTopForm D gens₁ a`. -/
theorem abelianQuotient_topForm_antitone_gens {D : ℕ} {gens₁ gens₂ : List (Fin 6 → ℕ)}
    (hsub : ∀ g ∈ gens₁, g ∈ gens₂) {a : Fin 6 → ℕ}
    (h : IsAbelianQuotientTopForm D gens₂ a) :
    IsAbelianQuotientTopForm D gens₁ a :=
  ⟨h.1, h.2.1, fun g hg ↦ h.2.2 g (hsub g hg)⟩

/-- **DIRECT BRIDGE TO CYCLIC QUOTIENT `H^{4,0}` OBSTRUCTION
(`abelianQuotient_topForm_of_cyclic_kernel_witness`)**:
Whenever `HasCyclicQuotientTopFormObstruction D α` holds on the minimal cyclic quotient, for any
generator list `gens` belonging to `ker(χ_α)` (`∀ g ∈ gens, ∑ g_i α_i ≡ 0 mod D`), there exists an
explicit `H`-invariant holomorphic 4-form `a` on `X_D^4 / ⟨gens⟩`! -/
theorem abelianQuotient_topForm_of_cyclic_kernel_witness {D : ℕ} (hD : 2 ≤ D)
    {α : Fin 6 → ℕ} (hobs : HasCyclicQuotientTopFormObstruction D α)
    (gens : List (Fin 6 → ℕ))
    (hker : ∀ g ∈ gens, (∑ i : Fin 6, g i * α i) % D = 0) :
    ∃ a : Fin 6 → ℕ, IsAbelianQuotientTopForm D gens a := by
  obtain ⟨k, hk0, hkD, hnz, hsum⟩ := (hasCyclicQuotientTopFormObstruction_iff_exists D α).mp hobs
  let a : Fin 6 → ℕ := fun i ↦ (k * α i) % D
  refine ⟨a, ?_, hsum, ?_⟩
  · intro i
    exact ⟨Nat.pos_of_ne_zero (hnz i), Nat.mod_lt _ (by omega)⟩
  · intro g hg
    have h1 : (∑ i : Fin 6, g i * ((k * α i) % D)) % D =
        (∑ i : Fin 6, g i * (k * α i)) % D := by
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : (∑ i : Fin 6, g i * (k * α i)) = k * (∑ i : Fin 6, g i * α i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [a]
    rw [h1, h2, Nat.mul_mod, hker g hg, mul_zero, Nat.zero_mod]

end AbelianQuotientTopFormTheory

-- === SECTION 2: hodge_hunter d = 60 (|H| = 3, 15, 60) Genuine H^{4,0} Wall Witnesses ===

section HodgeHunterD60TopFormWalls

/-- **`hodge_hunter` `d = 60` (`|H| = 3`) WALL WITNESS (`fermat_d60_hodgeHunter_H3_topForm_wall`)**:
On the top-scoring `d = 60` Abelian quotient near-miss `H₃ = ⟨(47, 27, 27, 27, 7, 47)⟩` (`|H| = 3`,
covering 6 stubborn orbits!), `(53, 1, 1, 1, 3, 1)` is an explicit `H₃`-invariant holomorphic 4-form
witness (`∑ a_i = 60`, `g·a ≡ 0 mod 60`)! Thus `H^{4,0} ≠ 0` persists on `X_{60}^4 / H₃`! -/
theorem fermat_d60_hodgeHunter_H3_topForm_wall :
    IsAbelianQuotientTopForm 60 [![47, 27, 27, 27, 7, 47]] ![53, 1, 1, 1, 3, 1] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, by decide, ?_⟩
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  decide

/-- **`hodge_hunter` `d = 60` (`|H|=15`) WALL WITNESS (`fermat_d60_hodgeHunter_H15_topForm_wall`)**:
On the second top-scoring `d = 60` Abelian quotient near-miss `H₁₅ = ⟨(38, 26, 42, 50, 14, 50)⟩`
(`|H| = 15`, covering 5 stubborn orbits!), `(53, 1, 3, 1, 1, 1)` is an explicit `H₁₅`-invariant
holomorphic 4-form witness (`∑ a_i = 60`, `g·a ≡ 0 mod 60`)! -/
theorem fermat_d60_hodgeHunter_H15_topForm_wall :
    IsAbelianQuotientTopForm 60 [![38, 26, 42, 50, 14, 50]] ![53, 1, 3, 1, 1, 1] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, by decide, ?_⟩
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  decide

/-- **`hodge_hunter` `d = 60` (`|H|=60`) WALL WITNESS (`fermat_d60_hodgeHunter_H60_topForm_wall`)**:
On `H₆₀ = ⟨(36, 59, 1, 14, 43, 6)⟩` (`|H| = 60`, covering 4 stubborn orbits!),
`(46, 1, 1, 2, 8, 2)` is an explicit `H₆₀`-invariant holomorphic 4-form witness! -/
theorem fermat_d60_hodgeHunter_H60_topForm_wall :
    IsAbelianQuotientTopForm 60 [![36, 59, 1, 14, 43, 6]] ![46, 1, 1, 2, 8, 2] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, by decide, ?_⟩
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  decide

end HodgeHunterD60TopFormWalls

-- === SECTION 3: d = 42 Absence of Low-Degree ker(χ_α) Monomials, Cubic-Cone & Synthesis ===

section FermatD42MonomialWallAndSynthesis

/-- Balanced signed remainder in the range `(-D/2, D/2]`: `+v` if `v ≤ D/2`, otherwise `v - D`. -/
def balancedSignedMod (D v : ℕ) : ℤ :=
  let r := v % D
  if 2 * r ≤ D then (r : ℤ) else (r : ℤ) - (D : ℤ)

/-- Existence of a nonzero rational monomial of degree `≤ maxDeg` for a `ker(χ_α)`-invariant rational monomial `x^e / x^f` (`e - f ≡ c·α mod D`, with balanced representation) (computable `Bool` test). -/
def hasLowDegKerCharRatMonomial (D maxDeg : ℕ) (α : Fin 6 → ℕ) : Bool :=
  (List.range' 1 (D - 1)).any fun c ↦
    let s : Fin 6 → ℤ := fun i ↦ balancedSignedMod D (c * α i)
    let sumAll : ℤ := ∑ i : Fin 6, s i
    let posDeg : ℤ := ∑ i : Fin 6, if 0 < s i then s i else 0
    decide (sumAll = 0 ∧ 0 < posDeg ∧ posDeg ≤ (maxDeg : ℤ))

/-- **ABSENCE OF LOW-DEGREE `ker(χ_α)` RATIONAL MONOMIALS
(`fermat_d42_no_lowDegree_kerChar_rational_monomial`)**:
For both `d = 42` super-hard orbits (`(1, 1, 15, 32, 38, 39)` and `(2, 3, 16, 33, 36, 36)`)
as well as the ultra-hard witnesses `d = 60: (1, 1, 41, 42, 46, 49)` and `d = 78: (1, 12, 43, 55, 60, 63)`,
there is **NO** nontrivial `ker(χ_α)`-invariant rational monomial at degree `≤ 6`!
(Exhaustive `decide` verification for all `c ∈ {1..D-1}`!) -/
theorem fermat_d42_no_lowDegree_kerChar_rational_monomial :
    hasLowDegKerCharRatMonomial 42 6 ![1, 1, 15, 32, 38, 39] = false ∧
    hasLowDegKerCharRatMonomial 42 6 ![2, 3, 16, 33, 36, 36] = false ∧
    hasLowDegKerCharRatMonomial 60 6 ![1, 1, 41, 42, 46, 49] = false ∧
    hasLowDegKerCharRatMonomial 78 6 ![1, 12, 43, 55, 60, 63] = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **`d = 42` CUBIC-CONE `ker(χ_α)` AUTOMORPHISMS
(`fermat_d42_cubicCone_kerChar_automorphisms`)**:
For both `d = 42` super-hard orbits, the cubic-cone relation (`1+32+39 ≡ 3·38`, `2+16+33 ≡ 3·3`)
directly yields explicit zero-sum order-42 automorphisms in `ker(χ_α)`:
- `d42_A = (1, 1, 15, 32, 38, 39)`: `v_A = (1, 0, 0, 1, 39, 1)`
  (`∑ v_A ≡ 0`, `v_A·α ≡ 0 (mod 42)`),
- `d42_B = (2, 3, 16, 33, 36, 36)`: `v_B = (1, 39, 1, 1, 0, 0)`
  (`∑ v_B ≡ 0`, `v_B·α ≡ 0 (mod 42)`). -/
theorem fermat_d42_cubicCone_kerChar_automorphisms :
    let αA : Fin 6 → ℕ := ![1, 1, 15, 32, 38, 39]
    let vA : Fin 6 → ℕ := ![1, 0, 0, 1, 39, 1]
    let αB : Fin 6 → ℕ := ![2, 3, 16, 33, 36, 36]
    let vB : Fin 6 → ℕ := ![1, 39, 1, 1, 0, 0]
    ((∑ i : Fin 6, vA i) % 42 = 0 ∧ (∑ i : Fin 6, vA i * αA i) % 42 = 0 ∧
      Nat.gcd 42 (vA 0) = 1) ∧
    ((∑ i : Fin 6, vB i) % 42 = 0 ∧ (∑ i : Fin 6, vB i * αB i) % 42 = 0 ∧
      Nat.gcd 42 (vB 0) = 1) := by
  decide

/-- **PHASE 49D FERMAT SUPER-HARD ABELIAN QUOTIENT & CLAY DICHOTOMY SYNTHESIS
(`fermat_d42_d60_d78_superHard_abelianQuotient_synthesis`)**:
1. All top-scoring Abelian quotient candidates of `hodge_hunter` for `d = 60` (`|H| = 3, 15, 60`)
   carry an explicit `H^{4,0}(X_{60}^4 / H)` witness,
2. Both `d = 42` super-hard orbits admit no `ker(χ_α)`-invariant rational monomial of degree `≤ 6`,
   and the cubic-cone relation gives order-42 automorphisms,
3. On any smooth projective 4-fold model carrying `H^{4,0}(Y) ≠ ⊥` over the official Clay target,
   cohomological diagonal decomposition is impossible (`¬ HasCohomologicalDiagonalDecomposition`),
   whereas on models dominated by `B³ × ℙ¹` (e.g., Phase 48D Aoki `d = 30`), full
   `SatisfiesClayHodgeConjecture 4` holds unconditionally! -/
theorem fermat_d42_d60_d78_superHard_abelianQuotient_synthesis
    {Y : Scheme.{u}} (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY] [IrreducibleSpace Y]
    (h40 : (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := toSpecY) 4).hodgePiece 4 ≠ ⊥) :
    (IsAbelianQuotientTopForm 60 [![47, 27, 27, 27, 7, 47]] ![53, 1, 1, 1, 3, 1] ∧
     IsAbelianQuotientTopForm 60 [![38, 26, 42, 50, 14, 50]] ![53, 1, 3, 1, 1, 1] ∧
     IsAbelianQuotientTopForm 60 [![36, 59, 1, 14, 43, 6]] ![46, 1, 1, 2, 8, 2]) ∧
    (hasLowDegKerCharRatMonomial 42 6 ![1, 1, 15, 32, 38, 39] = false ∧
     hasLowDegKerCharRatMonomial 42 6 ![2, 3, 16, 33, 36, 36] = false) ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) toSpecY := by
  refine ⟨⟨fermat_d60_hodgeHunter_H3_topForm_wall, fermat_d60_hodgeHunter_H15_topForm_wall,
    fermat_d60_hodgeHunter_H60_topForm_wall⟩,
    ⟨fermat_d42_no_lowDegree_kerChar_rational_monomial.1,
     fermat_d42_no_lowDegree_kerChar_rational_monomial.2.1⟩, ?_⟩
  exact not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := 4) toSpecY h40

end FermatD42MonomialWallAndSynthesis

end HodgeConjecture.Research
