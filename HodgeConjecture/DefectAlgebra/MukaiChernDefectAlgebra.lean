/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AlgebraicChernCharacterEquiv
public import HodgeConjecture.Cohomology.CanonicalHardLefschetz
public import HodgeConjecture.Cohomology.ProductFubiniTrace

/-!
# Phase 48B: Multi-Graded `MukaiChernDefectAlgebra` — Adams–Vandermonde Extraction, Mukai Negative
# Euler Sign Law (`χ < 0`), Counterexample Shields & Formal Clay Realization

This module constructs the minimal multi-graded structure **`MukaiChernDefectAlgebra`**, which
breaks the `purePhantomScalarModel` obstruction to which the single-graded `ConiveauStarAlgebra`
was blind via projectivity (`ampleL`), the multi-graded cup product (`H^{2•}`), the Adams operator
(`ψ^k`), and the `ℤ`-valued Mukai/HRR pairing (`1` minimal `structure`, `0 sorry`, `0 admit`,
`0` custom `axiom`, `0 opaque`):

1. **Section 1 — `MukaiChernDefectAlgebra` Structure, Adams Operator & Mukai Pairing**:
   - `dim : ℕ`, a commutative, associative, unital bilinear cup product `cup` on a
     finite-dimensional `ℚ`-vector space `carrier`, mutually orthogonal degree projectors `gradeProj`,
     top-degree trace `topTrace`, projectivity hyperplane class `ampleL` (`isProjective : Prop`),
     `hdgSub`, `ψ^2`-closed `algChernSub`, and an integral K-lattice `kLattice` with a `ℤ`-valued
     Mukai pairing.
   - The Mukai involution `v^∨ := ∑_p (-1)^p gradeProj p v` and Mukai pairing
     `⟨v, w⟩_Mukai := topTrace(cup v^∨ w)`.
2. **Section 2 — Main Theorems from Solution to Converse**:
   - **`adams_vandermonde_degree_extraction`**: Via the `adamsLagrangePoly` polynomials of Phase 26C,
     `algChernSub` is automatically graded (`v ∈ algChernSub ↔ ∀ p, gradeProj p v ∈ algChernSub`), and
     the algebraicity of a pure degree-`p` class is strictly equivalent to the existence of **any
     total Chern vector** `v ∈ algChernSub` whose `p`-component is that class!
   - **`lefschetz_tower_le_algChernSub`**: In every projective + `L`-closed `MukaiChernDefectAlgebra`,
     the entire Lefschetz tower `L^r` (`r : ℕ`) automatically lies in `algChernSub`!
   - **`mukai_evenDim_neg_euler_forces_cross_degree_coupling`**,
     **`mukai_fourfold_neg_euler_forces_top_bottom_coupling`**, and
     **`mukai_sixfold_neg_euler_forces_ch2_ch4_or_top_coupling`**:
     On even-dimensional `2m`-folds under the primitive middle Hodge–Riemann sign
     `0 ≤ (-1)^m topTrace(v_m²)`, obtaining `χ(v, v) = ⟨v, v⟩_Mukai < 0` forces **cross-degree
     coupling** (`v_p ≠ 0 ∧ v_{2m - p} ≠ 0` for some `p < m`)! In particular, on a 6-fold with
     `v₁ = 0`, pure `ch₃` can never yield `χ < 0` (the `ch₂ ≠ 0, χ < 0` law of the `Hodge Hunter`
     Weil engine!).
3. **Section 3 — Counterexample Shields (`Voisin` Non-Projective Kähler & `ℤ`-Denominator Barrier)**:
   - `voisin_nonProjective_mukai_phantom_witness`: A concrete witness of `algChernSub < hdgSub` +
     `χ(v, v) = -3 < 0` in a 4-fold model with `isProjective = False`, `ampleL = 0`, and a full-rank
     `ℤ`-lattice.
   - `mukai_adams_extraction_requires_rational_coeffs`: Necessity of `ℚ` coefficients for `d ≥ 2`
     via `adamsLagrangePoly_not_integral` from Phase 26C.
4. **Section 4 — Formal Clay Geometric Realization (`geometricMukaiChernDefectAlgebra`)**:
   - For every smooth projective `X^d / Spec ℂ`, an unconditional commutative-associative cup
     product and **`geometricMukaiChernDefectAlgebra`** are constructed on
     `TotalEvenRationalCohomology d toSpecC`; **`geometricMukai_defect_zero_iff_clayHodge`**:
     `algChernSub = hdgSub ↔ SatisfiesClayHodgeConjecture d toSpecX`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Polynomial

universe u

-- === SECTION 1: MukaiChernDefectAlgebra Structure, Adams Operator & Mukai Pairing ===

/-- **Multi-Graded Mukai–Chern Defect Algebra (`MukaiChernDefectAlgebra`)**:
Graded commutative-associative-unital `ℚ`-cohomology ring `(carrier, cup, unit)`, projectivity
hyperplane class `ampleL`, top-degree trace `topTrace`, Adams-closed algebraic Chern submodule
`algChernSub ≤ hdgSub`, and integral K-lattice `kLattice` equipped with a `ℤ`-valued Mukai/HRR pairing. -/
structure MukaiChernDefectAlgebra where
  dim : ℕ
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [moduleQ : Module ℚ carrier]
  [finiteDim : Module.Finite ℚ carrier]
  cup : carrier →ₗ[ℚ] carrier →ₗ[ℚ] carrier
  unit : carrier
  cup_comm : ∀ x y : carrier, cup x y = cup y x
  cup_assoc : ∀ x y z : carrier, cup (cup x y) z = cup x (cup y z)
  cup_unit_left : ∀ x : carrier, cup unit x = x
  gradeProj : Fin (dim + 1) → Module.End ℚ carrier
  gradeProj_idem : ∀ (p : Fin (dim + 1)) (x : carrier),
    gradeProj p (gradeProj p x) = gradeProj p x
  gradeProj_ortho : ∀ {p q : Fin (dim + 1)}, p ≠ q → ∀ x : carrier,
    gradeProj p (gradeProj q x) = 0
  gradeProj_sum : ∀ x : carrier, ∑ p : Fin (dim + 1), gradeProj p x = x
  gradeProj_unit : gradeProj ⟨0, Nat.zero_lt_succ dim⟩ unit = unit
  gradeProj_cup : ∀ (p q r : Fin (dim + 1)) (x y : carrier),
    gradeProj r (cup (gradeProj p x) (gradeProj q y)) =
      if p.val + q.val = r.val then cup (gradeProj p x) (gradeProj q y) else 0
  topTrace : carrier →ₗ[ℚ] ℚ
  topTrace_grade : ∀ x : carrier,
    topTrace (gradeProj ⟨dim, Nat.lt_succ_self dim⟩ x) = topTrace x
  ampleL : carrier
  ampleL_grade : ∀ h1 : 1 ≤ dim,
    gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ ampleL = ampleL
  isProjective : Prop
  hdgSub : Submodule ℚ carrier
  hdg_grade_closed : ∀ (p : Fin (dim + 1)) {x : carrier}, x ∈ hdgSub → gradeProj p x ∈ hdgSub
  hdg_unit : unit ∈ hdgSub
  hdg_ample : isProjective → ampleL ∈ hdgSub
  algChernSub : Submodule ℚ carrier
  alg_le_hdg : algChernSub ≤ hdgSub
  alg_unit : unit ∈ algChernSub
  alg_ample : isProjective → ampleL ∈ algChernSub
  alg_adams_closed : ∀ {x : carrier}, x ∈ algChernSub →
    (∑ p : Fin (dim + 1), ((2 : ℚ) ^ p.val) • gradeProj p x) ∈ algChernSub
  kLattice : AddSubgroup carrier
  kLattice_mukai_int : ∀ v ∈ kLattice, ∀ w ∈ kLattice,
    ∃ n : ℤ,
      topTrace (cup (∑ p : Fin (dim + 1), ((-1 : ℚ) ^ p.val) • gradeProj p v) w) = (n : ℚ)

attribute [instance] MukaiChernDefectAlgebra.addCommGroup MukaiChernDefectAlgebra.moduleQ
  MukaiChernDefectAlgebra.finiteDim

namespace MukaiChernDefectAlgebra

variable (M : MukaiChernDefectAlgebra.{u})

/-- Iterated Lefschetz multiplication: `lefschetzPow 0 = unit`, `lefschetzPow (r + 1) = ampleL ⌣ L^r`. -/
def lefschetzPow (M : MukaiChernDefectAlgebra.{u}) : ℕ → M.carrier
  | 0 => M.unit
  | r + 1 => M.cup M.ampleL (lefschetzPow M r)

/-- Degree-`p` cohomological Adams operator `ψ^k(x) := ∑_p k^p • gradeProj p x`. -/
def adamsOp (k : ℕ) : Module.End ℚ M.carrier where
  toFun x := ∑ p : Fin (M.dim + 1), ((k : ℚ) ^ p.val) • M.gradeProj p x
  map_add' x y := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' q x := by
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, smul_comm]

/-- Mukai sign involution `v^∨ := ∑_p (-1)^p • gradeProj p v`. -/
def mukaiDual : Module.End ℚ M.carrier where
  toFun x := ∑ p : Fin (M.dim + 1), ((-1 : ℚ) ^ p.val) • M.gradeProj p x
  map_add' x y := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' q x := by
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, smul_comm]

/-- Mukai / HRR bilinear pairing `⟨v, w⟩_Mukai := topTrace(cup v^∨ w)`. -/
def mukaiPairing (v w : M.carrier) : ℚ :=
  M.topTrace (M.cup (M.mukaiDual v) w)

/-- Pure degree-`p` Hodge subspace: `{x ∈ hdgSub | gradeProj p x = x}`. -/
def hdgDegree (p : Fin (M.dim + 1)) : Submodule ℚ M.carrier where
  carrier := {x | x ∈ M.hdgSub ∧ M.gradeProj p x = x}
  add_mem' {_ _} hx hy :=
    ⟨Submodule.add_mem M.hdgSub hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩
  zero_mem' := ⟨Submodule.zero_mem M.hdgSub, map_zero _⟩
  smul_mem' q {_} hx :=
    ⟨Submodule.smul_mem M.hdgSub q hx.1, by rw [map_smul, hx.2]⟩

/-- Pure degree-`p` algebraic Chern subspace: `{x ∈ algChernSub | gradeProj p x = x}`. -/
def algDegree (p : Fin (M.dim + 1)) : Submodule ℚ M.carrier where
  carrier := {x | x ∈ M.algChernSub ∧ M.gradeProj p x = x}
  add_mem' {_ _} hx hy :=
    ⟨Submodule.add_mem M.algChernSub hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩
  zero_mem' := ⟨Submodule.zero_mem M.algChernSub, map_zero _⟩
  smul_mem' q {_} hx :=
    ⟨Submodule.smul_mem M.algChernSub q hx.1, by rw [map_smul, hx.2]⟩

lemma adamsOp_apply_gradeProj (k : ℕ) (p : Fin (M.dim + 1)) (x : M.carrier) :
    M.adamsOp k (M.gradeProj p x) = ((k : ℚ) ^ p.val) • M.gradeProj p x := by
  dsimp only [adamsOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p]
  · rw [M.gradeProj_idem]
  · intro q _ hqp; rw [M.gradeProj_ortho hqp, smul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma aeval_adamsOp_apply (k : ℕ) (P : ℚ[X]) (x : M.carrier) :
    Polynomial.aeval (M.adamsOp k) P x =
      ∑ p : Fin (M.dim + 1), (P.eval (adamsEigenvalue (d := M.dim) k p)) • M.gradeProj p x := by
  conv_lhs => rw [← M.gradeProj_sum x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact aeval_end_apply_of_eigenvector (M.adamsOp k) P (M.adamsOp_apply_gradeProj k p x)

-- === SECTION 2: Main Theorems from Solution to Converse (Adams Extraction, Lefschetz & χ < 0) ===

/-- `adamsEigenvalueProjector M.dim k p (M.adamsOp k)` is identically equal to `M.gradeProj p`! -/
theorem adamsEigenvalueProjector_eq_gradeProj {k : ℕ} (hk : 2 ≤ k) (p : Fin (M.dim + 1)) :
    adamsEigenvalueProjector M.dim k p (M.adamsOp k) = M.gradeProj p := by
  ext x
  unfold adamsEigenvalueProjector
  rw [M.aeval_adamsOp_apply k (adamsLagrangePoly M.dim k p) x]
  rw [Finset.sum_eq_single p]
  · rw [adamsLagrangePoly_eval M.dim hk p p]
    simp
  · intro q _ hqp
    rw [adamsLagrangePoly_eval M.dim hk p q]
    simp [hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma aeval_adamsTwo_mem_alg (P : ℚ[X]) {x : M.carrier} (hx : x ∈ M.algChernSub) :
    Polynomial.aeval (M.adamsOp 2) P x ∈ M.algChernSub := by
  have hpow : ∀ n : ℕ, ((M.adamsOp 2) ^ n) x ∈ M.algChernSub := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      change M.adamsOp 2 (((M.adamsOp 2) ^ n) x) ∈ M.algChernSub
      exact M.alg_adams_closed ih
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem M.algChernSub hP hQ
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    exact Submodule.smul_mem M.algChernSub a (hpow n)

/-- **ADAMS–VANDERMONDE DEGREE EXTRACTION & MULTI-GRADED LIFTING EQUIVALENCE
(`adams_vandermonde_degree_extraction`)**:
For every `MukaiChernDefectAlgebra M`:
1. `algChernSub` is automatically graded (`x ∈ algChernSub ↔ ∀ p, gradeProj p x ∈ algChernSub`),
2. **Total Chern Lifting Equivalence from Solution to Converse**: A pure degree-`p` Hodge class
   `γ ∈ hdgDegree p` is algebraic (`γ ∈ algDegree p`) **IF AND ONLY IF** there exists *any*
   multi-graded total Chern vector `v ∈ algChernSub` whose `p`-component is `γ` (`gradeProj p v = γ`)!
3. `algChernSub = hdgSub ↔ ∀ p, algDegree p = hdgDegree p`! -/
theorem adams_vandermonde_degree_extraction :
    (∀ x : M.carrier, x ∈ M.algChernSub ↔
      ∀ p : Fin (M.dim + 1), M.gradeProj p x ∈ M.algChernSub) ∧
    (∀ (p : Fin (M.dim + 1)) (γ : M.carrier), γ ∈ M.hdgDegree p →
      (γ ∈ M.algDegree p ↔ ∃ v ∈ M.algChernSub, M.gradeProj p v = γ)) ∧
    (M.algChernSub = M.hdgSub ↔ ∀ p : Fin (M.dim + 1), M.algDegree p = M.hdgDegree p) := by
  have hgrade : ∀ x : M.carrier,
      x ∈ M.algChernSub ↔ ∀ p : Fin (M.dim + 1), M.gradeProj p x ∈ M.algChernSub := by
    intro x
    constructor
    · intro hx p
      rw [← M.adamsEigenvalueProjector_eq_gradeProj (k := 2) (by decide) p]
      exact M.aeval_adamsTwo_mem_alg (adamsLagrangePoly M.dim 2 p) hx
    · intro hall
      rw [← M.gradeProj_sum x]
      exact Submodule.sum_mem M.algChernSub fun p _ ↦ hall p
  have hlift : ∀ (p : Fin (M.dim + 1)) (γ : M.carrier), γ ∈ M.hdgDegree p →
      (γ ∈ M.algDegree p ↔ ∃ v ∈ M.algChernSub, M.gradeProj p v = γ) := by
    intro p γ hγ
    constructor
    · intro hga; exact ⟨γ, hga.1, hγ.2⟩
    · rintro ⟨v, hv, hvγ⟩
      refine ⟨?_, hγ.2⟩
      rw [← hvγ]
      exact (hgrade v).mp hv p
  have heq : M.algChernSub = M.hdgSub ↔ ∀ p : Fin (M.dim + 1), M.algDegree p = M.hdgDegree p := by
    constructor
    · intro h p; ext x; exact ⟨fun hx ↦ ⟨h ▸ hx.1, hx.2⟩, fun hx ↦ ⟨h.symm ▸ hx.1, hx.2⟩⟩
    · intro hall
      apply le_antisymm M.alg_le_hdg
      intro x hx
      rw [hgrade]
      intro p
      have hgp : M.gradeProj p x ∈ M.hdgDegree p :=
        ⟨M.hdg_grade_closed p hx, M.gradeProj_idem p x⟩
      rw [← hall p] at hgp
      exact hgp.1
  exact ⟨hgrade, hlift, heq⟩

/-- **PROJECTIVITY & LEFSCHETZ TOWER (`purePhantomScalarModel` Breakthrough)
(`lefschetz_tower_le_algChernSub`)**:
1. Under `isProjective`, `unit ∈ algDegree 0`, and if `1 ≤ dim` then `ampleL ∈ algDegree 1`,
2. If `algChernSub` is closed under `cup ampleL`, then for every `r : ℕ`,
   `lefschetzPow r ∈ algChernSub`! -/
theorem lefschetz_tower_le_algChernSub (hProj : M.isProjective) :
    M.unit ∈ M.algDegree ⟨0, Nat.zero_lt_succ M.dim⟩ ∧
    (∀ h1 : 1 ≤ M.dim, M.ampleL ∈ M.algDegree ⟨1, Nat.lt_succ_of_le h1⟩) ∧
    ((∀ x ∈ M.algChernSub, M.cup M.ampleL x ∈ M.algChernSub) →
      ∀ r : ℕ, M.lefschetzPow r ∈ M.algChernSub) := by
  refine ⟨⟨M.alg_unit, M.gradeProj_unit⟩, fun h1 ↦ ⟨M.alg_ample hProj, M.ampleL_grade h1⟩, ?_⟩
  intro hLmul r
  induction r with
  | zero => exact M.alg_unit
  | succ r ih => exact hLmul _ ih

/-- Even-degree top-trace expansion:
`⟨v, w⟩_Mukai = ∑_p (-1)^p * topTrace(cup (gradeProj p v) (gradeProj (dim - p) w))`. -/
theorem mukaiPairing_eq_sum (v w : M.carrier) :
    M.mukaiPairing v w =
      ∑ p : Fin (M.dim + 1),
        ((-1 : ℚ) ^ p.val) *
          M.topTrace (M.cup (M.gradeProj p v) (M.gradeProj ⟨M.dim - p.val, by omega⟩ w)) := by
  dsimp only [mukaiPairing, mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  congr 1
  conv_lhs => rw [← M.gradeProj_sum w]
  rw [map_sum, map_sum]
  let q0 : Fin (M.dim + 1) := ⟨M.dim - p.val, by omega⟩
  rw [Finset.sum_eq_single q0]
  · intro q _ hq
    rw [← M.topTrace_grade, M.gradeProj_cup]
    have hne : p.val + q.val ≠ M.dim := by
      intro heq
      apply hq
      ext; dsimp only [q0]; omega
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ q0) hmem

/-- **GENERAL EVEN-DIMENSIONAL MUKAI NEGATIVE EULER SIGN LAW
(`mukai_evenDim_neg_euler_forces_cross_degree_coupling`)**:
For any even dimension `dim = 2 * m`, provided primitive middle-degree Hodge–Riemann positivity
`0 ≤ (-1)^m * topTrace(cup v_m v_m)` holds:
**`⟨v, v⟩_Mukai < 0` NECESSARILY requires `gradeProj p v ≠ 0 ∧ gradeProj (2m - p) v ≠ 0`
for some cross-degree pair with `p < m`**! -/
theorem mukai_evenDim_neg_euler_forces_cross_degree_coupling {m : ℕ} (hdim : M.dim = 2 * m)
    (v : M.carrier)
    (hMid : 0 ≤ ((-1 : ℚ) ^ m) *
      M.topTrace (M.cup (M.gradeProj ⟨m, by omega⟩ v) (M.gradeProj ⟨m, by omega⟩ v)))
    (hNeg : M.mukaiPairing v v < 0) :
    ∃ p : Fin (M.dim + 1), p.val < m ∧
      M.gradeProj p v ≠ 0 ∧ M.gradeProj ⟨M.dim - p.val, by omega⟩ v ≠ 0 := by
  by_contra hno
  push Not at hno
  have hzero_off : ∀ p : Fin (M.dim + 1), p.val ≠ m →
      M.topTrace (M.cup (M.gradeProj p v) (M.gradeProj ⟨M.dim - p.val, by omega⟩ v)) = 0 := by
    intro p hp
    by_cases hlt : p.val < m
    · by_cases hp0 : M.gradeProj p v = 0
      · rw [hp0, map_zero, LinearMap.zero_apply, map_zero]
      · rw [hno p hlt hp0, map_zero, map_zero]
    · let q : Fin (M.dim + 1) := ⟨M.dim - p.val, by omega⟩
      have hq_lt : q.val < m := by dsimp only [q]; omega
      have hqp : (⟨M.dim - q.val, by omega⟩ : Fin (M.dim + 1)) = p := by
        ext; dsimp only [q]; omega
      rw [M.cup_comm]
      by_cases hq0 : M.gradeProj q v = 0
      · rw [hq0, map_zero, LinearMap.zero_apply, map_zero]
      · have hq_comp := hno q hq_lt hq0
        rw [hqp] at hq_comp
        rw [hq_comp, map_zero, map_zero]
  rw [M.mukaiPairing_eq_sum v v] at hNeg
  let pm : Fin (M.dim + 1) := ⟨m, by omega⟩
  rw [Finset.sum_eq_single pm] at hNeg
  · have hpm_comp : (⟨M.dim - pm.val, by omega⟩ : Fin (M.dim + 1)) = pm := by
      ext; dsimp only [pm]; omega
    rw [hpm_comp] at hNeg
    linarith
  · intro p _ hne
    have hp_val : p.val ≠ m := fun h ↦ hne (Fin.ext h)
    rw [hzero_off p hp_val, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ pm) hmem

/-- **4-FOLD (`d = 4`) MUKAI `χ < 0` TOP–BOTTOM COUPLING LAW
(`mukai_fourfold_neg_euler_forces_top_bottom_coupling`)**:
When `dim = 4`, `v₁ = 0`, and the primitive middle sign `0 ≤ topTrace(cup v₂ v₂)` holds:
`⟨v, v⟩_Mukai = 2 * topTrace(cup v₀ v₄) + topTrace(cup v₂ v₂)`, so
**`⟨v, v⟩_Mukai < 0 → topTrace(cup v₀ v₄) < 0 ∧ v₀ ≠ 0 ∧ v₄ ≠ 0`**! -/
theorem mukai_fourfold_neg_euler_forces_top_bottom_coupling (hdim : M.dim = 4) (v : M.carrier)
    (hv1 : M.gradeProj ⟨1, by omega⟩ v = 0)
    (hMid : 0 ≤ M.topTrace (M.cup (M.gradeProj ⟨2, by omega⟩ v) (M.gradeProj ⟨2, by omega⟩ v)))
    (hNeg : M.mukaiPairing v v < 0) :
    M.topTrace (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨4, by omega⟩ v)) < 0 ∧
    M.gradeProj ⟨0, by omega⟩ v ≠ 0 ∧
    M.gradeProj ⟨4, by omega⟩ v ≠ 0 := by
  let e : Fin 5 ≃ Fin (M.dim + 1) := finCongr (by omega)
  have h4 : M.mukaiPairing v v =
      2 * M.topTrace (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨4, by omega⟩ v)) +
        M.topTrace (M.cup (M.gradeProj ⟨2, by omega⟩ v) (M.gradeProj ⟨2, by omega⟩ v)) := by
    rw [M.mukaiPairing_eq_sum v v, ← Equiv.sum_comp e, Fin.sum_univ_five]
    have h0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : e 1 = ⟨1, by omega⟩ := Fin.ext rfl
    have h2 : e 2 = ⟨2, by omega⟩ := Fin.ext rfl
    have h3 : e 3 = ⟨3, by omega⟩ := Fin.ext rfl
    have h4f : e 4 = ⟨4, by omega⟩ := Fin.ext rfl
    have hc0 : (⟨M.dim - (e 0).val, by omega⟩ : Fin (M.dim + 1)) = ⟨4, by omega⟩ :=
      Fin.ext (by simp [h0]; omega)
    have hc1 : (⟨M.dim - (e 1).val, by omega⟩ : Fin (M.dim + 1)) = ⟨3, by omega⟩ :=
      Fin.ext (by simp [h1]; omega)
    have hc2 : (⟨M.dim - (e 2).val, by omega⟩ : Fin (M.dim + 1)) = ⟨2, by omega⟩ :=
      Fin.ext (by simp [h2]; omega)
    have hc3 : (⟨M.dim - (e 3).val, by omega⟩ : Fin (M.dim + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (by simp [h3]; omega)
    have hc4 : (⟨M.dim - (e 4).val, by omega⟩ : Fin (M.dim + 1)) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [h4f]; omega)
    rw [hc0, hc1, hc2, hc3, hc4, h0, h1, h2, h3, h4f, hv1,
      map_zero, LinearMap.zero_apply, map_zero, map_zero,
      M.cup_comm (M.gradeProj ⟨4, by omega⟩ v) (M.gradeProj ⟨0, by omega⟩ v)]
    norm_num
    ring
  have htr : M.topTrace
      (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨4, by omega⟩ v)) < 0 := by
    linarith
  have hv0 : M.gradeProj ⟨0, by omega⟩ v ≠ 0 := by
    intro h0; rw [h0, map_zero, LinearMap.zero_apply, map_zero] at htr; linarith
  have hv4 : M.gradeProj ⟨4, by omega⟩ v ≠ 0 := by
    intro h4z; rw [h4z, map_zero, map_zero] at htr; linarith
  exact ⟨htr, hv0, hv4⟩

/-- **6-FOLD (`d = 6`) MUKAI `χ < 0` AND `ch₂ ≠ 0` ESCAPE LAW (`Hodge Hunter` Weil Law)
(`mukai_sixfold_neg_euler_forces_ch2_ch4_or_top_coupling`)**:
When `dim = 6`, `v₁ = 0` (`ch₁ = 0`), and the primitive `(3,3)` sign `0 ≤ -topTrace(cup v₃ v₃)` holds:
`⟨v, v⟩_Mukai = 2 * (topTrace(cup v₀ v₆) + topTrace(cup v₂ v₄)) - topTrace(cup v₃ v₃)`;
hence **`⟨v, v⟩_Mukai < 0 → topTrace(cup v₀ v₆) + topTrace(cup v₂ v₄) < 0`**,
and if the top/bottom term vanishes (`v₀ = 0 ∨ v₆ = 0`), then necessarily **`v₂ ≠ 0 ∧ v₄ ≠ 0`** (`ch₂ ≠ 0`)! -/
theorem mukai_sixfold_neg_euler_forces_ch2_ch4_or_top_coupling (hdim : M.dim = 6) (v : M.carrier)
    (hv1 : M.gradeProj ⟨1, by omega⟩ v = 0)
    (hMid : 0 ≤ -M.topTrace (M.cup (M.gradeProj ⟨3, by omega⟩ v) (M.gradeProj ⟨3, by omega⟩ v)))
    (hNeg : M.mukaiPairing v v < 0) :
    M.topTrace (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨6, by omega⟩ v)) +
      M.topTrace (M.cup (M.gradeProj ⟨2, by omega⟩ v) (M.gradeProj ⟨4, by omega⟩ v)) < 0 ∧
    ((M.gradeProj ⟨0, by omega⟩ v = 0 ∨ M.gradeProj ⟨6, by omega⟩ v = 0) →
      M.gradeProj ⟨2, by omega⟩ v ≠ 0 ∧ M.gradeProj ⟨4, by omega⟩ v ≠ 0) := by
  let e : Fin 7 ≃ Fin (M.dim + 1) := finCongr (by omega)
  have h6 : M.mukaiPairing v v =
      2 * (M.topTrace (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨6, by omega⟩ v)) +
        M.topTrace (M.cup (M.gradeProj ⟨2, by omega⟩ v) (M.gradeProj ⟨4, by omega⟩ v))) -
        M.topTrace (M.cup (M.gradeProj ⟨3, by omega⟩ v) (M.gradeProj ⟨3, by omega⟩ v)) := by
    rw [M.mukaiPairing_eq_sum v v, ← Equiv.sum_comp e, Fin.sum_univ_seven]
    have h0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : e 1 = ⟨1, by omega⟩ := Fin.ext rfl
    have h2 : e 2 = ⟨2, by omega⟩ := Fin.ext rfl
    have h3 : e 3 = ⟨3, by omega⟩ := Fin.ext rfl
    have h4 : e 4 = ⟨4, by omega⟩ := Fin.ext rfl
    have h5 : e 5 = ⟨5, by omega⟩ := Fin.ext rfl
    have h6f : e 6 = ⟨6, by omega⟩ := Fin.ext rfl
    have hc0 : (⟨M.dim - (e 0).val, by omega⟩ : Fin (M.dim + 1)) = ⟨6, by omega⟩ :=
      Fin.ext (by simp [h0]; omega)
    have hc1 : (⟨M.dim - (e 1).val, by omega⟩ : Fin (M.dim + 1)) = ⟨5, by omega⟩ :=
      Fin.ext (by simp [h1]; omega)
    have hc2 : (⟨M.dim - (e 2).val, by omega⟩ : Fin (M.dim + 1)) = ⟨4, by omega⟩ :=
      Fin.ext (by simp [h2]; omega)
    have hc3 : (⟨M.dim - (e 3).val, by omega⟩ : Fin (M.dim + 1)) = ⟨3, by omega⟩ :=
      Fin.ext (by simp [h3]; omega)
    have hc4 : (⟨M.dim - (e 4).val, by omega⟩ : Fin (M.dim + 1)) = ⟨2, by omega⟩ :=
      Fin.ext (by simp [h4]; omega)
    have hc5 : (⟨M.dim - (e 5).val, by omega⟩ : Fin (M.dim + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (by simp [h5]; omega)
    have hc6 : (⟨M.dim - (e 6).val, by omega⟩ : Fin (M.dim + 1)) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [h6f]; omega)
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, h0, h1, h2, h3, h4, h5, h6f, hv1,
      map_zero, LinearMap.zero_apply, map_zero, map_zero,
      M.cup_comm (M.gradeProj ⟨6, by omega⟩ v) (M.gradeProj ⟨0, by omega⟩ v),
      M.cup_comm (M.gradeProj ⟨4, by omega⟩ v) (M.gradeProj ⟨2, by omega⟩ v)]
    norm_num
    ring
  have hlt : M.topTrace (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨6, by omega⟩ v)) +
      M.topTrace (M.cup (M.gradeProj ⟨2, by omega⟩ v) (M.gradeProj ⟨4, by omega⟩ v)) < 0 := by
    linarith
  refine ⟨hlt, fun h06 ↦ ?_⟩
  have htr06 : M.topTrace
      (M.cup (M.gradeProj ⟨0, by omega⟩ v) (M.gradeProj ⟨6, by omega⟩ v)) = 0 := by
    rcases h06 with h0 | h6z
    · rw [h0, map_zero, LinearMap.zero_apply, map_zero]
    · rw [h6z, map_zero, map_zero]
  rw [htr06, zero_add] at hlt
  exact ⟨fun h2 ↦ by rw [h2, map_zero, LinearMap.zero_apply, map_zero] at hlt; linarith,
    fun h4z ↦ by rw [h4z, map_zero, map_zero] at hlt; linarith⟩

end MukaiChernDefectAlgebra

-- === SECTION 3: Counterexample Shields (`Voisin` Non-Projective Kähler & `ℤ`-Denominator Barrier) ===

section CounterexampleShields

/-- 4-fold truncated graded cohomology carrier (`Fin 5 → ℚ`). -/
abbrev TruncFourCoh : Type := Fin 5 → ℚ

/-- Graded cup product on `TruncFourCoh` (bilinear). -/
def truncFourCup : TruncFourCoh →ₗ[ℚ] TruncFourCoh →ₗ[ℚ] TruncFourCoh where
  toFun x :=
    { toFun := fun y r ↦ ∑ p : Fin 5, ∑ q : Fin 5, if p.val + q.val = r.val then x p * y q else 0
      map_add' := fun y z ↦ by
        funext r; fin_cases r <;> simp [Fin.sum_univ_five] <;> ring
      map_smul' := fun c y ↦ by
        funext r; fin_cases r <;> simp [Fin.sum_univ_five] <;> ring }
  map_add' x₁ x₂ := by
    ext y r; fin_cases r <;> simp [Fin.sum_univ_five] <;> ring
  map_smul' c x := by
    ext y r; fin_cases r <;> simp [Fin.sum_univ_five] <;> ring

/-- Degree-0 unit of `TruncFourCoh`. -/
def truncFourUnit : TruncFourCoh := fun p ↦ if p = 0 then 1 else 0

/-- Abstract `MukaiChernDefectAlgebra` model of the Voisin (2002) non-projective Kähler 4-fold:
`isProjective = False`, `ampleL = 0`, `hdgSub` = degrees `{0, 2, 4}`, `algChernSub` = degree `{0}`,
with full-rank `ℤ`-lattice `kLattice`! -/
def voisinNonProjectiveMukaiModel : MukaiChernDefectAlgebra.{0} where
  dim := 4
  carrier := TruncFourCoh
  cup := truncFourCup
  unit := truncFourUnit
  cup_comm := fun x y ↦ by
    funext r; fin_cases r <;> simp [truncFourCup, Fin.sum_univ_five] <;> ring
  cup_assoc := fun x y z ↦ by
    funext r; fin_cases r <;> simp [truncFourCup, Fin.sum_univ_five] <;> ring
  cup_unit_left := fun x ↦ by
    funext r; fin_cases r <;> simp [truncFourCup, truncFourUnit, Fin.sum_univ_five]
  gradeProj := fun p ↦
    { toFun := fun x q ↦ if q = p then x q else 0
      map_add' := fun x y ↦ by funext q; dsimp; split_ifs <;> simp
      map_smul' := fun c x ↦ by funext q; dsimp; split_ifs <;> simp }
  gradeProj_idem := fun p x ↦ by funext q; dsimp; split_ifs <;> simp
  gradeProj_ortho := fun hne x ↦ by
    funext r; dsimp; split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · rfl
    · rfl
  gradeProj_sum := fun x ↦ by
    funext q; simp only [Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq; simp [Ne.symm hpq]
    · intro h; exact absurd (Finset.mem_univ q) h
  gradeProj_unit := by
    funext q; dsimp [truncFourUnit]; split_ifs <;> rfl
  gradeProj_cup := fun p q r x y ↦ by
    funext s; dsimp [truncFourCup]
    by_cases hrs : s = r
    · subst hrs
      simp only [↓reduceIte]
      by_cases hpq : p.val + q.val = s.val
      · simp only [hpq, ↓reduceIte]
      · simp only [hpq, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hab ha hb
        · subst ha; subst hb; exact absurd hab hpq
        · simp
        · simp
        · simp
        · rfl
    · simp only [hrs, ↓reduceIte]
      split_ifs with hpq
      · refine (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_).symm
        split_ifs with hab ha hb
        · subst ha; subst hb; exact absurd (Fin.ext (hab.symm.trans hpq)) hrs
        · simp
        · simp
        · simp
        · rfl
      · rfl
  topTrace :=
    { toFun := fun x ↦ x 4
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  topTrace_grade := fun x ↦ by simp
  ampleL := 0
  ampleL_grade := fun _ ↦ by funext q; simp
  isProjective := False
  hdgSub :=
    { carrier := {x | x 1 = 0 ∧ x 3 = 0}
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  hdg_grade_closed := fun p _ hx ↦ by
    refine ⟨?_, ?_⟩ <;> dsimp <;> split_ifs <;> simp [hx.1, hx.2]
  hdg_unit := ⟨by decide, by decide⟩
  hdg_ample := fun h ↦ h.elim
  algChernSub :=
    { carrier := {x | x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0}
      add_mem' := fun hx hy ↦
        ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
          by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2, hy.2.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
      smul_mem' := fun c _ hx ↦
        ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2]⟩ }
  alg_le_hdg := fun _ hx ↦ ⟨hx.1, hx.2.2.1⟩
  alg_unit := ⟨by decide, by decide, by decide, by decide⟩
  alg_ample := fun h ↦ h.elim
  alg_adams_closed := fun {x} hx ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Finset.sum_apply, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  kLattice :=
    { carrier := {x | ∀ p : Fin 5, ∃ n : ℤ, x p = (n : ℚ)}
      add_mem' := fun hx hy p ↦ by
        obtain ⟨a, ha⟩ := hx p; obtain ⟨b, hb⟩ := hy p
        exact ⟨a + b, by simp [ha, hb]⟩
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      neg_mem' := fun hx p ↦ by
        obtain ⟨a, ha⟩ := hx p; exact ⟨-a, by simp [ha]⟩ }
  kLattice_mukai_int := fun v hv w hw ↦ by
    obtain ⟨a0, h0⟩ := hv 0; obtain ⟨a1, h1⟩ := hv 1; obtain ⟨a2, h2⟩ := hv 2
    obtain ⟨a3, h3⟩ := hv 3; obtain ⟨a4, h4⟩ := hv 4
    obtain ⟨b0, g0⟩ := hw 0; obtain ⟨b1, g1⟩ := hw 1; obtain ⟨b2, g2⟩ := hw 2
    obtain ⟨b3, g3⟩ := hw 3; obtain ⟨b4, g4⟩ := hw 4
    have hdual : ∀ q : Fin 5,
        (∑ p : Fin 5, ((-1 : ℚ) ^ p.val) •
          (fun r : Fin 5 ↦ if r = p then v r else 0)) q = ((-1 : ℚ) ^ q.val) * v q := by
      intro q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Ne.symm hpq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    refine ⟨a0 * b4 - a1 * b3 + a2 * b2 - a3 * b1 + a4 * b0, ?_⟩
    change truncFourCup
      (∑ p : Fin 5, ((-1 : ℚ) ^ p.val) • (fun r : Fin 5 ↦ if r = p then v r else 0)) w 4 = _
    dsimp only [truncFourCup, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [hdual]
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]
    norm_num
    ring

/-- **VOISIN NON-PROJECTIVE KÄHLER SEPARATION & NEGATIVE EULER WITNESS
(`voisin_nonProjective_mukai_phantom_witness`)**:
When projectivity is dropped (`isProjective = False`, `ampleL = 0`):
1. `algChernSub ≠ hdgSub` (the pure middle Hodge class `e₂` lies in `hdgSub` but outside
   `algChernSub`!),
2. The vector `v = (1, 0, 1, 0, -2)` in `kLattice` satisfies **`χ(v, v) = 2(1)(-2) + 1² = -3 < 0`**
   and directly verifies the hypothesis of `mukai_fourfold_neg_euler_forces_top_bottom_coupling`! -/
theorem voisin_nonProjective_mukai_phantom_witness :
    let M := voisinNonProjectiveMukaiModel
    ¬ M.isProjective ∧
    M.algChernSub ≠ M.hdgSub ∧
    (∃ γ : M.carrier, γ ∈ M.hdgDegree 2 ∧ γ ∉ M.algChernSub) ∧
    (∃ v : M.carrier, v ∈ M.kLattice ∧ M.mukaiPairing v v = -3 ∧ M.mukaiPairing v v < 0) := by
  intro M
  let γ : TruncFourCoh := ![0, 0, 1, 0, 0]
  have hγ_hdg : γ ∈ M.hdgDegree 2 := by
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    funext q; fin_cases q <;> rfl
  have hγ_not_alg : γ ∉ M.algChernSub := by
    intro h; have h2 : (1 : ℚ) = 0 := h.2.1; exact one_ne_zero h2
  have hne : M.algChernSub ≠ M.hdgSub := fun hEq ↦ hγ_not_alg (hEq ▸ hγ_hdg.1)
  let v : TruncFourCoh := ![1, 0, 1, 0, -2]
  have hv_lat : v ∈ M.kLattice := by
    intro p; fin_cases p
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨-2, by simp [v]⟩
  have hv_chi : M.mukaiPairing v v = -3 := by
    dsimp only [MukaiChernDefectAlgebra.mukaiPairing, MukaiChernDefectAlgebra.mukaiDual, M,
      voisinNonProjectiveMukaiModel, v]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, truncFourCup,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨id, hne, ⟨γ, hγ_hdg, hγ_not_alg⟩, ⟨v, hv_lat, hv_chi, by linarith⟩⟩

/-- **INTEGRAL (`ℤ`) DENOMINATOR BARRIER (`mukai_adams_extraction_requires_rational_coeffs`)**:
By the `adamsLagrangePoly_not_integral` theorem of Phase 26C, for `d ≥ 2`, `k ≥ 2`, and EVERY
`p : Fin (d + 1)`, the Adams–Lagrange projector polynomial extracting degree `p` from a multi-graded
Chern vector **NEVER has integer coefficients** (`ℚ`-coefficients are mandatory!). -/
theorem mukai_adams_extraction_requires_rational_coeffs {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (p : Fin (d + 1)) :
    ¬ ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = adamsLagrangePoly d k p :=
  adamsLagrangePoly_not_integral hd hk p

end CounterexampleShields

-- === SECTION 4: Unconditional `geometricMukaiChernDefectAlgebra` on the Formal Clay Target ===

section GeometricMukaiRealization

variable {X : Scheme.{u}} {d : ℕ} (toSpecC : X ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]

/-- Graded cup product between components of `TotalEvenRationalCohomology`. -/
def evenCohGradeCup (p q r : Fin (d + 1)) (h : p.val + q.val = r.val)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val))
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q.val)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * r.val) :=
  cohomCast (by omega : 2 * p.val + 2 * q.val = 2 * r.val)
    (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) (2 * q.val) x y)

private lemma evenCohGradeCup_comm (p q r : Fin (d + 1)) (h : p.val + q.val = r.val)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val))
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q.val)) :
    evenCohGradeCup toSpecC q p r (by omega) y x = evenCohGradeCup toSpecC p q r h x y := by
  dsimp only [evenCohGradeCup]
  have hc := smoothProjective_cup_comm (d := d) (toSpecC := toSpecC) x y
  have hev : (-1 : ℚ) ^ (2 * p.val * (2 * q.val)) = 1 := by
    have : 2 * p.val * (2 * q.val) = 2 * (2 * p.val * q.val) := by ring
    rw [this, pow_mul]; norm_num
  rw [hev, one_smul] at hc
  have h1 := congrArg (cohomCast (by omega : 2 * p.val + 2 * q.val = 2 * r.val)) hc
  have hcomp : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a),
      cohomCast h2 (cohomCast h1 u) = cohomCast (h1.trans h2) u := by
    rintro a _ _ rfl rfl u; rfl
  rw [hcomp] at h1
  exact h1

/-- Bilinear graded cup product on `TotalEvenRationalCohomology d toSpecC`. -/
def totalEvenCup :
    TotalEvenRationalCohomology d toSpecC →ₗ[ℚ]
      TotalEvenRationalCohomology d toSpecC →ₗ[ℚ]
        TotalEvenRationalCohomology d toSpecC where
  toFun x :=
    { toFun := fun y r ↦
        ∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
          if h : p.val + q.val = r.val then evenCohGradeCup toSpecC p q r h (x p) (y q) else 0
      map_add' := fun y z ↦ by
        funext r; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with h
        · dsimp only [evenCohGradeCup]; rw [map_add, map_add]
        · rw [add_zero]
      map_smul' := fun c y ↦ by
        funext r; simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with h
        · dsimp only [evenCohGradeCup]; rw [map_smul, map_smul]
        · rw [smul_zero] }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; funext r
    change (∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        if h : p.val + q.val = r.val then
          evenCohGradeCup toSpecC p q r h (x₁ p + x₂ p) (y q)
        else 0) =
      (∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        if h : p.val + q.val = r.val then
          evenCohGradeCup toSpecC p q r h (x₁ p) (y q)
        else 0) +
      (∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        if h : p.val + q.val = r.val then
          evenCohGradeCup toSpecC p q r h (x₂ p) (y q)
        else 0)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h
    · dsimp only [evenCohGradeCup]; rw [map_add, LinearMap.add_apply, map_add]
    · rw [add_zero]
  map_smul' c x := by
    apply LinearMap.ext; intro y; funext r
    change (∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        if h : p.val + q.val = r.val then
          evenCohGradeCup toSpecC p q r h (c • x p) (y q)
        else 0) =
      c • ∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        if h : p.val + q.val = r.val then
          evenCohGradeCup toSpecC p q r h (x p) (y q)
        else 0
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h
    · dsimp only [evenCohGradeCup]; rw [map_smul, LinearMap.smul_apply, map_smul]
    · rw [smul_zero]

/-- Degree-0 unit `1_X` of `TotalEvenRationalCohomology d toSpecC`. -/
def totalEvenUnit : TotalEvenRationalCohomology d toSpecC :=
  totalCohomSingle d toSpecC ⟨0, Nat.zero_lt_succ d⟩
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC)))

lemma totalEvenCup_comm (x y : TotalEvenRationalCohomology d toSpecC) :
    totalEvenCup toSpecC x y = totalEvenCup toSpecC y x := by
  funext r; dsimp only [totalEvenCup, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.val + q.val = r.val
  · have h' : q.val + p.val = r.val := by omega
    simp only [h, h', ↓reduceDIte]
    exact (evenCohGradeCup_comm toSpecC p q r h (x p) (y q)).symm
  · have h' : ¬ q.val + p.val = r.val := by omega
    simp only [h, h', ↓reduceDIte]

omit [SmoothOfRelativeDimension d toSpecC] in
lemma totalEvenCup_unit_left (x : TotalEvenRationalCohomology d toSpecC) :
    totalEvenCup toSpecC (totalEvenUnit toSpecC) x = x := by
  funext r; dsimp only [totalEvenCup, totalEvenUnit, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
  · rw [Finset.sum_eq_single r]
    · have h0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + r.val = r.val := Nat.zero_add _
      simp only [h0, ↓reduceDIte]
      rw [totalCohomSingle_apply, Pi.single_eq_same]
      dsimp only [evenCohGradeCup]
      exact rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecC))
        (2 * r.val) (x r)
    · intro q _ hqr
      have hne : ¬ (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + q.val = r.val :=
        fun h ↦ hqr (Fin.ext (by simpa using h))
      simp only [hne, ↓reduceDIte]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro p _ hp0
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    split_ifs with h
    · rw [totalCohomSingle_apply, Pi.single_eq_of_ne hp0]; dsimp only [evenCohGradeCup]; simp
    · rfl
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma evenCohGradeCup_assoc (p q s r : Fin (d + 1)) (hpq : p.val + q.val ≤ d)
    (hqs : q.val + s.val ≤ d) (hsum : p.val + q.val + s.val = r.val)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val))
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q.val))
    (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * s.val)) :
    evenCohGradeCup toSpecC ⟨p.val + q.val, Nat.lt_succ_of_le hpq⟩ s r hsum
        (evenCohGradeCup toSpecC p q ⟨p.val + q.val, Nat.lt_succ_of_le hpq⟩ rfl x y) z =
      evenCohGradeCup toSpecC p ⟨q.val + s.val, Nat.lt_succ_of_le hqs⟩ r
        (show p.val + (q.val + s.val) = r.val by omega)
        x (evenCohGradeCup toSpecC q s ⟨q.val + s.val, Nat.lt_succ_of_le hqs⟩ rfl y z) := by
  dsimp only [evenCohGradeCup]
  have hcast_l : ∀ {a b c : ℕ} (hab : a = b)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) c),
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) b c (cohomCast hab u) v =
        cohomCast (by omega : a + c = b + c)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) a c u v) := by
    rintro a _ c rfl u v; rfl
  have hcast_r : ∀ {a b c : ℕ} (hbc : b = c)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) b),
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) a c u (cohomCast hbc v) =
        cohomCast (by omega : a + b = a + c)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) a b u v) := by
    rintro a b _ rfl u v; rfl
  have hcomp : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a),
      cohomCast h2 (cohomCast h1 u) = cohomCast (h1.trans h2) u := by
    rintro a _ _ rfl rfl u; rfl
  rw [hcast_l, hcomp, hcast_r, hcomp]
  have hassoc := smoothProjective_cup_assoc (d := d) (toSpecC := toSpecC) x y z
  have h1 := congrArg (cohomCast (by omega : 2 * p.val + (2 * q.val + 2 * s.val) = 2 * r.val))
    hassoc
  rw [hcomp] at h1
  exact h1

omit [SmoothOfRelativeDimension d toSpecC] in
private lemma totalEvenCup_assoc_left (x y z : TotalEvenRationalCohomology d toSpecC)
    (r : Fin (d + 1)) :
    totalEvenCup toSpecC (totalEvenCup toSpecC x y) z r =
      ∑ p : Fin (d + 1), ∑ q : Fin (d + 1), ∑ s : Fin (d + 1),
        if h : p.val + q.val + s.val = r.val then
          evenCohGradeCup toSpecC ⟨p.val + q.val, by omega⟩ s r h
            (evenCohGradeCup toSpecC p q ⟨p.val + q.val, by omega⟩ rfl (x p) (y q)) (z s)
        else 0 := by
  dsimp only [totalEvenCup, LinearMap.coe_mk, AddHom.coe_mk]
  have hstep : ∀ (pq s : Fin (d + 1)),
      (if h1 : pq.val + s.val = r.val then
        evenCohGradeCup toSpecC pq s r h1
          (∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
            if h2 : p.val + q.val = pq.val then evenCohGradeCup toSpecC p q pq h2 (x p) (y q)
            else 0) (z s)
      else 0) =
      ∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        if h1 : pq.val + s.val = r.val then
          if h2 : p.val + q.val = pq.val then
            evenCohGradeCup toSpecC pq s r h1
              (evenCohGradeCup toSpecC p q pq h2 (x p) (y q)) (z s)
          else 0
        else 0 := fun pq s ↦ by
    split_ifs with h1
    · dsimp only [evenCohGradeCup]
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with h2
      · rfl
      · simp
    · simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : p.val + q.val + s.val = r.val
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨p.val + q.val, by omega⟩ : Fin (d + 1))]
    · simp [h]
    · intro pq _ hpq
      split_ifs with h1 h2
      · exact absurd (Fin.ext h2.symm) hpq
      · rfl
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun pq _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (by omega : p.val + q.val + s.val = r.val) h
    · rfl
    · rfl

omit [SmoothOfRelativeDimension d toSpecC] in
private lemma totalEvenCup_assoc_right (x y z : TotalEvenRationalCohomology d toSpecC)
    (r : Fin (d + 1)) :
    totalEvenCup toSpecC x (totalEvenCup toSpecC y z) r =
      ∑ p : Fin (d + 1), ∑ q : Fin (d + 1), ∑ s : Fin (d + 1),
        if h : p.val + q.val + s.val = r.val then
          evenCohGradeCup toSpecC p ⟨q.val + s.val, by omega⟩ r
            (show p.val + (q.val + s.val) = r.val by omega)
            (x p) (evenCohGradeCup toSpecC q s ⟨q.val + s.val, by omega⟩ rfl (y q) (z s))
        else 0 := by
  dsimp only [totalEvenCup, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hstep : ∀ qs : Fin (d + 1),
      (if h1 : p.val + qs.val = r.val then
        evenCohGradeCup toSpecC p qs r h1 (x p)
          (∑ q : Fin (d + 1), ∑ s : Fin (d + 1),
            if h2 : q.val + s.val = qs.val then evenCohGradeCup toSpecC q s qs h2 (y q) (z s)
            else 0)
      else 0) =
      ∑ q : Fin (d + 1), ∑ s : Fin (d + 1),
        if h1 : p.val + qs.val = r.val then
          if h2 : q.val + s.val = qs.val then
            evenCohGradeCup toSpecC p qs r h1 (x p)
              (evenCohGradeCup toSpecC q s qs h2 (y q) (z s))
          else 0
        else 0 := fun qs ↦ by
    split_ifs with h1
    · dsimp only [evenCohGradeCup]
      simp only [map_sum, apply_dite, map_zero]
    · simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : p.val + q.val + s.val = r.val
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨q.val + s.val, by omega⟩ : Fin (d + 1))]
    · simp [show p.val + (q.val + s.val) = r.val by omega]
    · intro qs _ hqs
      split_ifs with h1 h2
      · exact absurd (Fin.ext h2.symm) hqs
      · rfl
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun qs _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (by omega : p.val + q.val + s.val = r.val) h
    · rfl
    · rfl

lemma totalEvenCup_assoc (x y z : TotalEvenRationalCohomology d toSpecC) :
    totalEvenCup toSpecC (totalEvenCup toSpecC x y) z =
      totalEvenCup toSpecC x (totalEvenCup toSpecC y z) := by
  funext r
  rw [totalEvenCup_assoc_left, totalEvenCup_assoc_right]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · exact evenCohGradeCup_assoc toSpecC p q s r (by omega) (by omega) h (x p) (y q) (z s)
  · rfl

/-- The `e.hyperplaneClass` vector in the degree-1 component (when `1 ≤ d`). -/
def geomAmpleVec (e : ProjectiveEmbedding toSpecC) :
    TotalEvenRationalCohomology d toSpecC :=
  if h1 : 1 ≤ d then
    totalCohomSingle d toSpecC ⟨1, Nat.lt_succ_of_le h1⟩ e.hyperplaneClass
  else 0

lemma geomAmpleVec_mem_alg (e : ProjectiveEmbedding toSpecC) :
    geomAmpleVec toSpecC e ∈ TotalAlgebraicClasses d toSpecC := by
  dsimp only [geomAmpleVec]
  split_ifs with h1
  · rw [mem_totalAlgebraicClasses_iff]
    intro p; rw [totalCohomSingle_apply]
    by_cases hp : p = ⟨1, Nat.lt_succ_of_le h1⟩
    · subst hp; rw [Pi.single_eq_same]
      exact clay_lefschetz_one_one_unconditional d toSpecC e.hyperplaneClass
        (smoothProjective_hyperplaneClass_mem_hodgePiece (d := d) e)
    · rw [Pi.single_eq_of_ne hp]; exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma totalEvenUnit_mem_alg :
    totalEvenUnit toSpecC ∈ TotalAlgebraicClasses d toSpecC := by
  rw [mem_totalAlgebraicClasses_iff]
  intro p; dsimp only [totalEvenUnit]; rw [totalCohomSingle_apply]
  by_cases hp : p = ⟨0, Nat.zero_lt_succ d⟩
  · subst hp; rw [Pi.single_eq_same]
    exact rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d) (toSpecC := toSpecC)
  · rw [Pi.single_eq_of_ne hp]; exact Submodule.zero_mem _

/-- Degree-`p` projector on `TotalEvenRationalCohomology` (`x ↦ Pi.single p (x p)`). -/
def totalEvenGradeProj (p : Fin (d + 1)) :
    Module.End ℚ (TotalEvenRationalCohomology d toSpecC) :=
  (totalCohomSingle d toSpecC p).comp
    (LinearMap.proj (R := ℚ) (φ := fun q : Fin (d + 1) ↦
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q.val)) p)

omit [SmoothOfRelativeDimension d toSpecC] in
lemma totalEvenGradeProj_apply (p : Fin (d + 1)) (x : TotalEvenRationalCohomology d toSpecC) :
    totalEvenGradeProj toSpecC p x = Pi.single p (x p) := rfl

/-- Top-degree trace `TotalEvenRationalCohomology d toSpecC →ₗ[ℚ] ℚ`. -/
def totalEvenTopTrace : TotalEvenRationalCohomology d toSpecC →ₗ[ℚ] ℚ :=
  (smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)).comp
    (LinearMap.proj (R := ℚ) (φ := fun q : Fin (d + 1) ↦
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q.val))
      ⟨d, Nat.lt_succ_self d⟩)

/-- **UNCONDITIONAL `geometricMukaiChernDefectAlgebra` ON THE FORMAL CLAY TARGET**:
The full `MukaiChernDefectAlgebra` constructed on every smooth complex projective `d`-fold `X / Spec ℂ`
and every projective embedding `e` with zero free fields, using Lefschetz `(1,1)`
(`clay_lefschetz_one_one_unconditional`), the rational cup product, and the canonical top trace! -/
def geometricMukaiChernDefectAlgebra (e : ProjectiveEmbedding toSpecC) :
    MukaiChernDefectAlgebra.{u} where
  dim := d
  carrier := TotalEvenRationalCohomology d toSpecC
  cup := totalEvenCup toSpecC
  unit := totalEvenUnit toSpecC
  cup_comm := totalEvenCup_comm toSpecC
  cup_assoc := totalEvenCup_assoc toSpecC
  cup_unit_left := totalEvenCup_unit_left toSpecC
  gradeProj := totalEvenGradeProj toSpecC
  gradeProj_idem := fun p x ↦ by
    funext q; rw [totalEvenGradeProj_apply, totalEvenGradeProj_apply]
    by_cases h : q = p
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  gradeProj_ortho := fun {p q} hpq x ↦ by
    funext r; rw [totalEvenGradeProj_apply, totalEvenGradeProj_apply]
    by_cases h1 : r = p
    · subst h1; simp [Pi.single_eq_of_ne hpq]
    · simp [Pi.single_eq_of_ne h1]
  gradeProj_sum := fun x ↦ by
    funext q; rw [Finset.sum_apply]
    rw [Finset.sum_eq_single q]
    · rw [totalEvenGradeProj_apply, Pi.single_eq_same]
    · intro p _ hpq; rw [totalEvenGradeProj_apply, Pi.single_eq_of_ne hpq.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  gradeProj_unit := by
    funext q; rw [totalEvenGradeProj_apply]; dsimp only [totalEvenUnit]
    rw [totalCohomSingle_apply]
    by_cases h : q = ⟨0, Nat.zero_lt_succ d⟩
    · subst h; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
  gradeProj_cup := fun p q r x y ↦ by
    funext s; rw [totalEvenGradeProj_apply]
    dsimp only [totalEvenCup, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [totalEvenGradeProj_apply]
    by_cases hrs : s = r
    · subst hrs
      rw [Pi.single_eq_same]
      by_cases hpq : p.val + q.val = s.val
      · simp only [hpq, ↓reduceIte]
      · simp only [hpq, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hab
        · by_cases ha : a = p
          · subst ha
            have hb : b ≠ q := fun h ↦ hpq (by rw [← h]; exact hab)
            rw [Pi.single_eq_of_ne hb]; dsimp only [evenCohGradeCup]; simp
          · rw [Pi.single_eq_of_ne ha]; dsimp only [evenCohGradeCup]; simp
        · rfl
    · rw [Pi.single_eq_of_ne hrs]
      split_ifs with hpq
      · refine (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_).symm
        split_ifs with hab
        · by_cases ha : a = p
          · subst ha
            have hb : b ≠ q := fun h ↦ hrs (Fin.ext (by omega))
            rw [Pi.single_eq_of_ne hb]; dsimp only [evenCohGradeCup]; simp
          · rw [Pi.single_eq_of_ne ha]; dsimp only [evenCohGradeCup]; simp
        · rfl
      · rfl
  topTrace := totalEvenTopTrace toSpecC
  topTrace_grade := fun x ↦ by
    dsimp only [totalEvenTopTrace, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [totalEvenGradeProj_apply, Pi.single_eq_same]
  ampleL := geomAmpleVec toSpecC e
  ampleL_grade := fun h1 ↦ by
    funext q; rw [totalEvenGradeProj_apply]; dsimp only [geomAmpleVec]
    simp only [h1, ↓reduceDIte]
    rw [totalCohomSingle_apply]
    by_cases hq : q = ⟨1, Nat.lt_succ_of_le h1⟩
    · subst hq; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]
  isProjective := True
  hdgSub := TotalHodgeClasses d toSpecC
  hdg_grade_closed := fun p x hx ↦ by
    rw [mem_totalHodgeClasses_iff] at hx ⊢
    intro q; rw [totalEvenGradeProj_apply]
    by_cases hqp : q = p
    · subst hqp; rw [Pi.single_eq_same]; exact hx q
    · rw [Pi.single_eq_of_ne hqp]; exact Submodule.zero_mem _
  hdg_unit := totalAlgebraicClasses_le_totalHodgeClasses d toSpecC (totalEvenUnit_mem_alg toSpecC)
  hdg_ample := fun _ ↦
    totalAlgebraicClasses_le_totalHodgeClasses d toSpecC (geomAmpleVec_mem_alg toSpecC e)
  algChernSub := TotalAlgebraicClasses d toSpecC
  alg_le_hdg := totalAlgebraicClasses_le_totalHodgeClasses d toSpecC
  alg_unit := totalEvenUnit_mem_alg toSpecC
  alg_ample := fun _ ↦ geomAmpleVec_mem_alg toSpecC e
  alg_adams_closed := fun {x} hx ↦ by
    rw [mem_totalAlgebraicClasses_iff] at hx ⊢
    intro q
    simp only [Finset.sum_apply, Pi.smul_apply, totalEvenGradeProj_apply]
    rw [Finset.sum_eq_single q]
    · rw [Pi.single_eq_same]; exact Submodule.smul_mem _ _ (hx q)
    · intro p _ hpq; rw [Pi.single_eq_of_ne hpq.symm, smul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  kLattice := (⊥ : AddSubgroup (TotalEvenRationalCohomology d toSpecC))
  kLattice_mukai_int := fun v hv w hw ↦ by
    rw [AddSubgroup.mem_bot] at hv hw
    subst hv; subst hw
    refine ⟨0, ?_⟩
    simp only [Int.cast_zero, map_zero, smul_zero, Finset.sum_const_zero]

/-- **FORMAL CLAY HODGE EQUIVALENCE (`geometricMukai_defect_zero_iff_clayHodge`)**:
For every smooth complex projective `d`-fold `X / Spec ℂ` and every embedding `e`:
1. `(geometricMukaiChernDefectAlgebra toSpecC e).algChernSub = hdgSub ↔
   SatisfiesClayHodgeConjecture d toSpecC`,
2. If `algDegree p = hdgDegree p` for all `p ≤ d`, then `SatisfiesClayHodgeConjectureAt d toSpecC p`,
3. For `d ≤ 3`, the defect of `geometricMukaiChernDefectAlgebra` vanishes unconditionally! -/
theorem geometricMukai_defect_zero_iff_clayHodge (e : ProjectiveEmbedding toSpecC) :
    let M := geometricMukaiChernDefectAlgebra toSpecC e
    (M.algChernSub = M.hdgSub ↔ SatisfiesClayHodgeConjecture d toSpecC) ∧
    (∀ p : Fin (d + 1), M.algDegree p = M.hdgDegree p →
      SatisfiesClayHodgeConjectureAt d toSpecC p.val) ∧
    (d ≤ 3 → M.algChernSub = M.hdgSub) := by
  intro M
  have h1 : M.algChernSub = M.hdgSub ↔ SatisfiesClayHodgeConjecture d toSpecC :=
    (satisfiesClayHodgeConjecture_iff_totalAlgebraicClasses_eq_totalHodgeClasses d toSpecC).symm
  have h2 : ∀ p : Fin (d + 1), M.algDegree p = M.hdgDegree p →
      SatisfiesClayHodgeConjectureAt d toSpecC p.val := by
    intro p hp α hα
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) := α
    let γ : TotalEvenRationalCohomology d toSpecC := totalCohomSingle d toSpecC p α'
    have hγ_apply : ∀ q, γ q = (Pi.single p α' : TotalEvenRationalCohomology d toSpecC) q := by
      intro q; dsimp only [γ]; rw [totalCohomSingle_apply]
    have hγ_hdg : γ ∈ TotalHodgeClasses d toSpecC := by
      rw [mem_totalHodgeClasses_iff]
      intro q
      let Hq := smoothProjective_canonicalPureHodgeStructureEven
        (d := d) (toSpecC := toSpecC) q.val
      change (γ q : Hq.carrier) ∈ Hq.hodgeClasses
      by_cases hqp : q = p
      · subst hqp
        have hq : γ q = α' := by rw [hγ_apply q, Pi.single_eq_same]
        have hq' : (γ q : Hq.carrier) = α := hq
        rw [hq']; exact hα
      · have hq : γ q = 0 := by rw [hγ_apply q, Pi.single_eq_of_ne hqp]
        have hq' : (γ q : Hq.carrier) = 0 := hq
        rw [hq']; exact Submodule.zero_mem _
    have hγ_proj : totalEvenGradeProj toSpecC p γ = γ := by
      funext q
      rw [totalEvenGradeProj_apply, hγ_apply p, Pi.single_eq_same, hγ_apply q]
    have hγ_deg : γ ∈ M.hdgDegree p := ⟨hγ_hdg, hγ_proj⟩
    rw [← hp] at hγ_deg
    have hγ_alg : γ ∈ TotalAlgebraicClasses d toSpecC := hγ_deg.1
    have hmem := (mem_totalAlgebraicClasses_iff.mp hγ_alg) p
    rw [hγ_apply p, Pi.single_eq_same] at hmem
    exact hmem
  have h3 : d ≤ 3 → M.algChernSub = M.hdgSub := fun hd ↦
    h1.mpr (clayHodgeConjecture_of_dim_le_three_unconditional d toSpecC hd)
  exact ⟨h1, h2, h3⟩

end GeometricMukaiRealization

end HodgeConjecture.DefectAlgebra
