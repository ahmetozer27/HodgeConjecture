/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge
public import HodgeConjecture.Research.ConiveauVanishingDuality
public import HodgeConjecture.Research.DeformationObstructions
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Phase 26C-2: Grothendieck `K₀^alg` & Rational Chern Character Lifting Equivalence

This module directly targets the official zero-free-field Clay Millennium Hodge Conjecture
(`ClayMillenniumHodgeConjecture` / `SatisfiesClayHodgeConjecture`), establishing the **Global
`K₀^alg` / Rational Chern Character Lifting Equivalence**, **Vandermonde–Adams Eigenvalue
Projection**, **Topological-to-Algebraic `K`-Theory Lifting Obstruction**, and **Wall 1
(`ℤ`-Denominator / Factorial Clearing) Integrality Obstruction**:

1. **Graded Even Rational Cohomology & Total Hodge / Algebraic Subspaces**
   (`TotalEvenRationalCohomology`, `TotalHodgeClasses`, `TotalAlgebraicClasses`,
   `satisfiesClayHodgeConjecture_iff_totalAlgebraicClasses_eq_totalHodgeClasses`):
   Packages `⨁_{p : Fin (d + 1)} H^{2p}_sing(X(ℂ), ℚ)` as a finite-dimensional `ℚ`-space
   and proves exact equivalence with `SatisfiesClayHodgeConjecture d toSpecC` (using unconditional
   vanishing for `p > d` from `satisfiesClayHodgeConjectureAt_of_gt_dim`).

2. **Vandermonde Nonvanishing & Adams Eigenvalue Projection Theorem**
   (`adamsVandermonde_det_ne_zero`, `adamsLagrangePoly`, `adams_eigenvalue_projection`):
   For every `k ≥ 2`, proves distinctness of `{k^0, k^1, ..., k^d}` and nonvanishing of the
   `(d + 1) × (d + 1)` Adams Vandermonde determinant, constructing the canonical `ℚ`-linear
   Lagrange polynomial projectors `P_{d, k, p}(ψ)` onto each `k^p`-eigenspace for ANY (possibly
   infinite-dimensional) `ℚ`-vector space `V` with `∏_{j=0}^d (ψ - k^j · id) = 0`.

3. **Grothendieck `K₀^alg(X)_ℚ` & Rational Chern Character Equivalence**
   (`GrothendieckChernCharacterBridge`, `exists_pure_k0_lift_of_cycle_by_downward_induction`,
   `exists_adamsEigenspace_lift_of_cycle`,
   `satisfiesClayHodgeConjecture_iff_chernCharacter_covers_hodge`,
   `satisfiesClayHodgeConjectureAt_iff_adamsEigenspace_surjective`):
   From the Grothendieck–Riemann–Roch structure-sheaf leading-term property
   `ch([𝒪_Z]) = c_p • cl_p([Z]) + (codim > p)`, proves `im(ch) = TotalAlgebraicClasses` BOTH by
   downward induction on codimension `p = d, ..., 0` AND via direct Adams eigenvalue projection
   into `K₀^alg(X)_ℚ^{(p)} = ker(ψ^k - k^p · id)`. Deduces the exact Chern-character and
   Adams-eigenspace surjectivity equivalences for `SatisfiesClayHodgeConjecture`.

4. **Topological `K₀^top(X)_ℚ → K₀^alg(X)_ℚ` Lifting Equivalence & Obstruction Detection**
   (`TopologicalKTheoryBridge`, `TopologicalHodgeKClasses`,
   `satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic`,
   `HolomorphicBundleDeformationObstruction`, `counterexample_via_kTheory_lifting_obstruction`):
   Characterizes `SatisfiesClayHodgeConjecture d toSpecC` as exact lifting of topological Hodge
   `K`-classes to `im(forget : K₀^alg → K₀^top)`, converts any holomorphic bundle
   deformation obstruction into a `ClayAlgebraicObstructionInvariant`, and proves that a single
   obstructed topological Hodge `K`-class refutes the Hodge Conjecture at an explicit codimension.

5. **Wall 1 (`ℤ`-Denominator / Factorial Clearing) & Global Clay Equivalence**
   (`chernCharacter_factorial_denominator_phenomenon`,
   `clayMillennium_iff_global_kTheory_hodgeLifting`,
   `clayMillennium_iff_forall_kTheory_bridge_hodgeLifting`):
   Proves machine-checked non-integrality of BOTH the Adams Lagrange projector (`d ≥ 2`,
   denominator `∏_{j ≠ p} (k^p - k^j)`) AND the Grothendieck–Riemann–Roch factorial factor
   `(-1)^{p-1}/(p-1)!` (`p ≥ 3`), demonstrating why this equivalence strictly requires
   `ℚ`-coefficients (respecting Atiyah–Hirzebruch integral counterexamples), and lifts the
   equivalence globally to `ClayMillenniumHodgeConjecture.{u}`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators Polynomial

universe u

-- === SECTION 1: Graded Even Rational Cohomology, Total Hodge and Algebraic Subspaces ===

section GradedEvenCohomology

/-- Total even rational singular cohomology space
`⨁_{p : Fin (d + 1)} H^{2p}_sing(X(ℂ), ℚ)` of a projective `d`-fold `X / Spec ℂ`.
Since `H^{2p}_sing(X(ℂ), ℚ) = 0` for `p > d`, this captures all even rational cohomology. -/
abbrev TotalEvenRationalCohomology {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecC] : Type u :=
  ∀ p : Fin (d + 1), RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)

/-- Every smooth complex projective `d`-fold has finite-dimensional total even rational singular
cohomology over `ℚ`. -/
instance instModuleFiniteTotalEvenRationalCohomology {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    Module.Finite ℚ (TotalEvenRationalCohomology d toSpecC) := by
  have : ∀ p : Fin (d + 1),
      Module.Finite ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)) :=
    fun p ↦ smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC)
      (2 * p.val)
  exact Module.Finite.pi

/-- The total canonical rational Hodge subspace `⨁_{p=0}^d Hdg^p(X)` inside
`TotalEvenRationalCohomology d toSpecC`. -/
def TotalHodgeClasses {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    Submodule ℚ (TotalEvenRationalCohomology d toSpecC) :=
  Submodule.pi Set.univ fun p : Fin (d + 1) ↦
    (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p.val).hodgeClasses

@[simp]
lemma mem_totalHodgeClasses_iff {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {α : TotalEvenRationalCohomology d toSpecC} :
    α ∈ TotalHodgeClasses d toSpecC ↔
      ∀ p : Fin (d + 1),
        α p ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p.val).hodgeClasses :=
  ⟨fun h p ↦ h p trivial, fun h p _ ↦ h p⟩

/-- The total canonical rational algebraic cycle-class subspace `⨁_{p=0}^d Alg^p(X)` inside
`TotalEvenRationalCohomology d toSpecC`. -/
def TotalAlgebraicClasses {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    Submodule ℚ (TotalEvenRationalCohomology d toSpecC) :=
  Submodule.pi Set.univ fun p : Fin (d + 1) ↦ canonicalAlgebraicClasses d toSpecC p.val

@[simp]
lemma mem_totalAlgebraicClasses_iff {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {α : TotalEvenRationalCohomology d toSpecC} :
    α ∈ TotalAlgebraicClasses d toSpecC ↔
      ∀ p : Fin (d + 1), α p ∈ canonicalAlgebraicClasses d toSpecC p.val := by
  simp [TotalAlgebraicClasses, Submodule.mem_pi]

/-- Every total algebraic class is a total Hodge class:
`TotalAlgebraicClasses d toSpecC ≤ TotalHodgeClasses d toSpecC`. -/
theorem totalAlgebraicClasses_le_totalHodgeClasses {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    TotalAlgebraicClasses d toSpecC ≤ TotalHodgeClasses d toSpecC := by
  intro α hα
  rw [mem_totalHodgeClasses_iff]
  rw [mem_totalAlgebraicClasses_iff] at hα
  intro p
  exact canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p.val (hα p)

/-- Canonical `p`-th single-degree inclusion into `TotalEvenRationalCohomology d toSpecC`. -/
def totalCohomSingle {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecC] (p : Fin (d + 1)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) →ₗ[ℚ]
      TotalEvenRationalCohomology d toSpecC :=
  LinearMap.single ℚ
    (fun q : Fin (d + 1) ↦
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q.val)) p

@[simp]
lemma totalCohomSingle_apply {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (p : Fin (d + 1))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)) :
    totalCohomSingle d toSpecC p α = Pi.single p α :=
  rfl

/-- Inclusion of a single codimension-`p` Hodge class into `TotalHodgeClasses d toSpecC`. -/
lemma totalCohomSingle_mem_totalHodgeClasses {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : Fin (d + 1))
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p.val).hodgeClasses) :
    totalCohomSingle d toSpecC p α ∈ TotalHodgeClasses d toSpecC := by
  rw [mem_totalHodgeClasses_iff]
  intro q
  rw [totalCohomSingle_apply]
  by_cases hqp : q = p
  · subst hqp
    simpa using hα
  · rw [Pi.single_eq_of_ne hqp]
    exact Submodule.zero_mem _

/-- **Total Graded Equivalence for `SatisfiesClayHodgeConjecture`**:
a smooth complex projective `d`-fold `X / Spec ℂ` satisfies the official zero-free-field Clay
Hodge Conjecture IF AND ONLY IF `TotalAlgebraicClasses d toSpecC = TotalHodgeClasses d toSpecC`. -/
theorem satisfiesClayHodgeConjecture_iff_totalAlgebraicClasses_eq_totalHodgeClasses
    {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      TotalAlgebraicClasses d toSpecC = TotalHodgeClasses d toSpecC := by
  constructor
  · intro hHC
    refine le_antisymm (totalAlgebraicClasses_le_totalHodgeClasses d toSpecC) ?_
    intro α hα
    rw [mem_totalAlgebraicClasses_iff]
    rw [mem_totalHodgeClasses_iff] at hα
    intro p
    exact hHC p.val (α p) (hα p)
  · intro heq p
    by_cases hp : p ≤ d
    · intro α hα
      let pFin : Fin (d + 1) := ⟨p, Nat.lt_succ_of_le hp⟩
      let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * pFin.val) := α
      have htot : totalCohomSingle d toSpecC pFin α' ∈ TotalHodgeClasses d toSpecC :=
        totalCohomSingle_mem_totalHodgeClasses pFin hα
      rw [← heq, mem_totalAlgebraicClasses_iff] at htot
      have hp_mem := htot pFin
      rw [totalCohomSingle_apply, Pi.single_eq_same] at hp_mem
      exact hp_mem
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC (Nat.lt_of_not_ge hp)

/-- Inclusion form of the total graded equivalence:
`SatisfiesClayHodgeConjecture d toSpecC ↔ TotalHodgeClasses ≤ TotalAlgebraicClasses`. -/
theorem satisfiesClayHodgeConjecture_iff_totalHodgeClasses_le_totalAlgebraicClasses
    {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      TotalHodgeClasses d toSpecC ≤ TotalAlgebraicClasses d toSpecC := by
  rw [satisfiesClayHodgeConjecture_iff_totalAlgebraicClasses_eq_totalHodgeClasses]
  exact ⟨fun h ↦ h.ge,
    fun h ↦ le_antisymm (totalAlgebraicClasses_le_totalHodgeClasses d toSpecC) h⟩

/-- The canonical cohomological Adams operation `ψ^k` on `TotalEvenRationalCohomology d toSpecC`,
acting as multiplication by `(k : ℚ) ^ p` on each piece `H^{2p}_sing(X(ℂ), ℚ)`. -/
def cohomAdamsOp {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    Module.End ℚ (TotalEvenRationalCohomology d toSpecC) where
  toFun x p := (k : ℚ) ^ p.val • x p
  map_add' x y := funext fun p ↦ smul_add ((k : ℚ) ^ p.val) (x p) (y p)
  map_smul' q x := funext fun p ↦ by
    change (k : ℚ) ^ p.val • (q • x p) = q • ((k : ℚ) ^ p.val • x p)
    rw [smul_comm]

@[simp]
lemma cohomAdamsOp_apply {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (k : ℕ)
    (x : TotalEvenRationalCohomology d toSpecC) (p : Fin (d + 1)) :
    cohomAdamsOp d toSpecC k x p = (k : ℚ) ^ p.val • x p :=
  rfl

end GradedEvenCohomology

-- === SECTION 2: Vandermonde Nonvanishing and Adams Eigenvalue Projection Theorem ===

section AdamsEigenvalueProjection

/-- The `p`-th Adams eigenvalue `k^p ∈ ℚ` for codimension `p : Fin (d + 1)`. -/
def adamsEigenvalue {d : ℕ} (k : ℕ) (p : Fin (d + 1)) : ℚ :=
  (k : ℚ) ^ p.val

/-- For `k ≥ 2`, the Adams eigenvalues `p ↦ k^p` are strictly increasing on `Fin (d + 1)`. -/
lemma adamsEigenvalue_strictMono {d k : ℕ} (hk : 2 ≤ k) :
    StrictMono (adamsEigenvalue (d := d) k) := by
  intro i j hij
  have hk1 : (1 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 1 < k)
  exact pow_lt_pow_right₀ hk1 hij

/-- For any `k ≥ 2`, the Adams eigenvalues `k^0, k^1, ..., k^d` are pairwise distinct. -/
lemma adamsEigenvalue_injective {d k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (adamsEigenvalue (d := d) k) :=
  (adamsEigenvalue_strictMono hk).injective

/-- **Adams Vandermonde Nonvanishing Theorem**:
For every `d : ℕ` and every integer `k ≥ 2`, the `(d + 1) × (d + 1)` Vandermonde matrix on the
Adams eigenvalues `(k^0, k^1, ..., k^d)` has nonzero determinant over `ℚ`. -/
theorem adamsVandermonde_det_ne_zero (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (Matrix.vandermonde (adamsEigenvalue (d := d) k)).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (adamsEigenvalue_injective hk)

/-- The integer denominator `∏_{j ≠ p} (k^p - k^j) ∈ ℤ` appearing in the `p`-th Lagrange
interpolation polynomial for the Adams eigenvalues `{k^0, ..., k^d}`. -/
def adamsLagrangeDenominator (d k : ℕ) (p : Fin (d + 1)) : ℤ :=
  ∏ j ∈ Finset.univ.erase p, ((k : ℤ) ^ p.val - (k : ℤ) ^ j.val)

/-- For `k ≥ 2`, the Adams–Lagrange denominator `∏_{j ≠ p} (k^p - k^j)` is nonzero. -/
lemma adamsLagrangeDenominator_ne_zero (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1)) :
    adamsLagrangeDenominator d k p ≠ 0 := by
  rw [adamsLagrangeDenominator, Finset.prod_ne_zero_iff]
  intro j hj
  have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
  intro hsub
  have heqZ : (k : ℤ) ^ p.val = (k : ℤ) ^ j.val := sub_eq_zero.mp hsub
  have heqQ : adamsEigenvalue (d := d) k p = adamsEigenvalue (d := d) k j := by
    have hcast := congrArg (Int.cast : ℤ → ℚ) heqZ
    simpa [adamsEigenvalue] using hcast
  exact hjp (adamsEigenvalue_injective hk heqQ).symm

/-- The monic integer numerator polynomial `∏_{j ≠ p} (X - k^j) ∈ ℤ[X]` of the `p`-th Adams
Lagrange projector. -/
def adamsLagrangeNumPoly (d k : ℕ) (p : Fin (d + 1)) : ℤ[X] :=
  ∏ j ∈ Finset.univ.erase p, (Polynomial.X - Polynomial.C ((k : ℤ) ^ j.val))

/-- The `p`-th rational Lagrange interpolation polynomial `L_{d, k, p} ∈ ℚ[X]` for the Adams
eigenvalues `{k^0, k^1, ..., k^d}`:
`L_{d, k, p}(X) = ∏_{j ≠ p} (X - k^j) / (k^p - k^j)`. -/
def adamsLagrangePoly (d k : ℕ) (p : Fin (d + 1)) : ℚ[X] :=
  Lagrange.basis (Finset.univ : Finset (Fin (d + 1))) (adamsEigenvalue (d := d) k) p

/-- Exact denominator-clearing identity:
`L_{d, k, p}(X) = (adamsLagrangeDenominator d k p)⁻¹ • (adamsLagrangeNumPoly d k p).map`. -/
theorem adamsLagrangePoly_eq_inv_denominator_smul_num (d k : ℕ) (p : Fin (d + 1)) :
    adamsLagrangePoly d k p =
      ((adamsLagrangeDenominator d k p : ℚ)⁻¹) •
        (adamsLagrangeNumPoly d k p).map (Int.castRingHom ℚ) := by
  unfold adamsLagrangePoly Lagrange.basis Lagrange.basisDivisor adamsLagrangeNumPoly
    adamsLagrangeDenominator
  rw [Finset.prod_mul_distrib, Polynomial.map_prod, ← Polynomial.C_mul']
  congr 1
  · rw [← map_prod, Finset.prod_inv_distrib]
    congr 1
    rw [Int.cast_prod]
    refine congrArg Inv.inv (Finset.prod_congr rfl fun j _ ↦ ?_)
    simp [adamsEigenvalue]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [adamsEigenvalue]

/-- Clearing the integer denominator `adamsLagrangeDenominator d k p` yields the monic integer
numerator polynomial `adamsLagrangeNumPoly d k p`. -/
theorem adamsLagrangeDenominator_smul_poly (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1)) :
    (adamsLagrangeDenominator d k p : ℚ) • adamsLagrangePoly d k p =
      (adamsLagrangeNumPoly d k p).map (Int.castRingHom ℚ) := by
  rw [adamsLagrangePoly_eq_inv_denominator_smul_num, smul_smul,
    mul_inv_cancel₀ (Int.cast_ne_zero.mpr (adamsLagrangeDenominator_ne_zero d hk p)), one_smul]

/-- Kronecker-delta evaluation of `adamsLagrangePoly d k p` on the Adams eigenvalues `k^i`. -/
theorem adamsLagrangePoly_eval (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (p i : Fin (d + 1)) :
    (adamsLagrangePoly d k p).eval (adamsEigenvalue (d := d) k i) = if i = p then 1 else 0 := by
  by_cases hip : i = p
  · subst hip
    simp only [↓reduceIte, adamsLagrangePoly]
    exact Lagrange.eval_basis_self (adamsEigenvalue_injective hk).injOn (Finset.mem_univ i)
  · simp only [hip, ↓reduceIte, adamsLagrangePoly]
    exact Lagrange.eval_basis_of_ne (Ne.symm hip) (Finset.mem_univ i)

/-- **Lagrange Partition of Unity**:
the Adams Lagrange polynomials sum identically to `1` in `ℚ[X]` (proved via Vandermonde
invertibility inside `Lagrange.sum_basis`). -/
theorem adamsLagrangePoly_sum_eq_one (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∑ p : Fin (d + 1), adamsLagrangePoly d k p = 1 :=
  Lagrange.sum_basis (adamsEigenvalue_injective hk).injOn Finset.univ_nonempty

/-- The monic Adams annihilating polynomial `∏_{j=0}^d (X - k^j) ∈ ℚ[X]`. -/
def adamsAnnihilatorPoly (d k : ℕ) : ℚ[X] :=
  ∏ j : Fin (d + 1), (Polynomial.X - Polynomial.C (adamsEigenvalue (d := d) k j))

/-- Exact polynomial factorization:
`(X - k^p) * L_{d, k, p}(X) = (adamsLagrangeDenominator d k p)⁻¹ • adamsAnnihilatorPoly d k`.
This directly forces `adamsEigenvalueProjector` to land inside the `k^p`-eigenspace whenever
`adamsAnnihilatorPoly d k` annihilates `ψ`. -/
theorem X_sub_C_mul_adamsLagrangePoly (d k : ℕ) (p : Fin (d + 1)) :
    (Polynomial.X - Polynomial.C (adamsEigenvalue (d := d) k p)) * adamsLagrangePoly d k p =
      ((adamsLagrangeDenominator d k p : ℚ)⁻¹) • adamsAnnihilatorPoly d k := by
  rw [adamsLagrangePoly_eq_inv_denominator_smul_num, mul_smul_comm]
  congr 1
  unfold adamsLagrangeNumPoly adamsAnnihilatorPoly
  rw [Polynomial.map_prod]
  have hprod :
      (∏ j ∈ Finset.univ.erase p,
          (Polynomial.X - Polynomial.C ((k : ℤ) ^ j.val)).map (Int.castRingHom ℚ)) =
        ∏ j ∈ Finset.univ.erase p,
          (Polynomial.X - Polynomial.C (adamsEigenvalue (d := d) k j)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [adamsEigenvalue]
  rw [hprod]
  exact Finset.mul_prod_erase Finset.univ
    (fun j : Fin (d + 1) ↦ Polynomial.X - Polynomial.C (adamsEigenvalue (d := d) k j))
    (Finset.mem_univ p)

/-- Helper: powers of an endomorphism act as scalar powers on any eigenvector. -/
private lemma end_pow_apply_of_eigenvector {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : Module.End ℚ V) {v : V} {c : ℚ} (hv : ψ v = c • v) (n : ℕ) :
    (ψ ^ n) v = (c ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]

/-- Evaluating any polynomial `P ∈ ℚ[X]` at an endomorphism `ψ` acts on a `c`-eigenvector `v`
as multiplication by `P.eval c`. -/
theorem aeval_end_apply_of_eigenvector {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : Module.End ℚ V) (P : ℚ[X]) {v : V} {c : ℚ} (hv : ψ v = c • v) :
    Polynomial.aeval ψ P v = (P.eval c) • v := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, hP, hQ, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, end_pow_apply_of_eigenvector ψ hv n,
      smul_smul]

/-- Any `ℚ`-linear map `φ : V →ₗ[ℚ] W` intertwining `ψV` and `ψW` intertwines
`Polynomial.aeval` for every polynomial `P ∈ ℚ[X]`. -/
theorem map_aeval_end_of_commute {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (φ : V →ₗ[ℚ] W)
    (ψV : Module.End ℚ V) (ψW : Module.End ℚ W)
    (hcomm : ∀ v : V, φ (ψV v) = ψW (φ v)) (P : ℚ[X]) (v : V) :
    φ (Polynomial.aeval ψV P v) = Polynomial.aeval ψW P (φ v) := by
  have hpow : ∀ (n : ℕ) (x : V), φ ((ψV ^ n) x) = (ψW ^ n) (φ x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm, ih]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hP, hQ]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul, hpow]

/-- Any endomorphism commuting with `ψ` commutes with every polynomial `Polynomial.aeval ψ P`. -/
theorem commute_aeval_end_of_commute {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ψ' ψ : Module.End ℚ V} (hcomm : Commute ψ' ψ) (P : ℚ[X]) :
    Commute ψ' (Polynomial.aeval ψ P) := by
  ext v
  change ψ' (Polynomial.aeval ψ P v) = Polynomial.aeval ψ P (ψ' v)
  exact map_aeval_end_of_commute ψ' ψ ψ (fun x ↦ LinearMap.congr_fun hcomm x) P v

/-- The canonical **Adams Eigenvalue Projector** `P_{d, k, p}(ψ) ∈ End_ℚ(V)` obtained by
evaluating the `p`-th Adams Lagrange polynomial `adamsLagrangePoly d k p` at `ψ`. -/
def adamsEigenvalueProjector (d k : ℕ) (p : Fin (d + 1)) {V : Type*} [AddCommGroup V]
    [Module ℚ V] (ψ : Module.End ℚ V) : Module.End ℚ V :=
  Polynomial.aeval ψ (adamsLagrangePoly d k p)

/-- **ADAMS EIGENVALUE PROJECTION THEOREM (`adams_eigenvalue_projection`)**:
On ANY (possibly infinite-dimensional) `ℚ`-vector space `V` equipped with an Adams operator
`ψ : Module.End ℚ V` (`k ≥ 2`) annihilated by `∏_{j=0}^d (ψ - k^j · id) = 0`, the canonical
Lagrange polynomial projectors `π_p := adamsEigenvalueProjector d k p ψ` satisfy:
1. **Eigenspace Landing**: `ψ (π_p v) = k^p • π_p v` for all `v : V`,
2. **Exact Eigenvalue Selection**: if `ψ v = k^i • v`, then `π_p v = if i = p then v else 0`,
3. **Idempotence**: `π_p (π_p v) = π_p v`,
4. **Mutual Orthogonality**: `p ≠ q → π_p (π_q v) = 0`,
5. **Partition of Unity**: `∑_{p : Fin (d + 1)} π_p v = v`,
6. **Commutativity**: every commuting operator `ψ'` (`Commute ψ' ψ`) commutes with `π_p`! -/
theorem adams_eigenvalue_projection {V : Type*} [AddCommGroup V] [Module ℚ V]
    (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (ψ : Module.End ℚ V)
    (hann : Polynomial.aeval ψ (adamsAnnihilatorPoly d k) = 0) :
    (∀ (p : Fin (d + 1)) (v : V),
      ψ (adamsEigenvalueProjector d k p ψ v) =
        (k : ℚ) ^ p.val • adamsEigenvalueProjector d k p ψ v) ∧
    (∀ (p i : Fin (d + 1)) (v : V),
      ψ v = (k : ℚ) ^ i.val • v →
        adamsEigenvalueProjector d k p ψ v = if i = p then v else 0) ∧
    (∀ (p : Fin (d + 1)) (v : V),
      adamsEigenvalueProjector d k p ψ (adamsEigenvalueProjector d k p ψ v) =
        adamsEigenvalueProjector d k p ψ v) ∧
    (∀ (p q : Fin (d + 1)) (v : V), p ≠ q →
      adamsEigenvalueProjector d k p ψ (adamsEigenvalueProjector d k q ψ v) = 0) ∧
    (∀ v : V, ∑ p : Fin (d + 1), adamsEigenvalueProjector d k p ψ v = v) ∧
    (∀ (ψ' : Module.End ℚ V) (p : Fin (d + 1)),
      Commute ψ' ψ → Commute ψ' (adamsEigenvalueProjector d k p ψ)) := by
  have heig : ∀ (p : Fin (d + 1)) (v : V),
      ψ (adamsEigenvalueProjector d k p ψ v) =
        (k : ℚ) ^ p.val • adamsEigenvalueProjector d k p ψ v := by
    intro p v
    have hfac := congrArg (fun P ↦ Polynomial.aeval ψ P v) (X_sub_C_mul_adamsLagrangePoly d k p)
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_smul, hann, smul_zero,
      mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.zero_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at hfac
    exact sub_eq_zero.mp hfac
  have hsel : ∀ (p i : Fin (d + 1)) (v : V),
      ψ v = (k : ℚ) ^ i.val • v →
        adamsEigenvalueProjector d k p ψ v = if i = p then v else 0 := by
    intro p i v hv
    unfold adamsEigenvalueProjector
    rw [aeval_end_apply_of_eigenvector ψ (adamsLagrangePoly d k p) hv]
    change (adamsLagrangePoly d k p).eval (adamsEigenvalue (d := d) k i) • v = _
    rw [adamsLagrangePoly_eval d hk p i]
    split_ifs <;> simp
  refine ⟨heig, hsel, ?_, ?_, ?_, ?_⟩
  · intro p v
    simpa using hsel p p (adamsEigenvalueProjector d k p ψ v) (heig p v)
  · intro p q v hpq
    simpa [Ne.symm hpq] using hsel p q (adamsEigenvalueProjector d k q ψ v) (heig q v)
  · intro v
    have hsum := congrArg (fun P ↦ Polynomial.aeval ψ P v) (adamsLagrangePoly_sum_eq_one d hk)
    rw [map_sum, map_one, LinearMap.sum_apply, one_apply_eq_self] at hsum
    exact hsum
  · intro ψ' p hcomm
    exact commute_aeval_end_of_commute hcomm (adamsLagrangePoly d k p)

/-- Componentwise evaluation of `Polynomial.aeval (cohomAdamsOp d toSpecC k) P` on
`TotalEvenRationalCohomology d toSpecC`. -/
lemma aeval_cohomAdamsOp_apply {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (k : ℕ) (P : ℚ[X])
    (x : TotalEvenRationalCohomology d toSpecC) (p : Fin (d + 1)) :
    Polynomial.aeval (cohomAdamsOp d toSpecC k) P x p =
      (P.eval (adamsEigenvalue (d := d) k p)) • x p := by
  have hpow : ∀ (n : ℕ) (y : TotalEvenRationalCohomology d toSpecC),
      ((cohomAdamsOp d toSpecC k) ^ n) y p = (adamsEigenvalue (d := d) k p ^ n) • y p := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, cohomAdamsOp_apply, ih, smul_smul, pow_succ']
      rfl
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hP, hQ, Polynomial.eval_add, add_smul]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, Pi.smul_apply, hpow, smul_smul]

/-- The cohomological Adams operation `cohomAdamsOp d toSpecC k` is annihilated by
`adamsAnnihilatorPoly d k` on `TotalEvenRationalCohomology d toSpecC`. -/
theorem cohomAdamsOp_annihilator {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    Polynomial.aeval (cohomAdamsOp d toSpecC k) (adamsAnnihilatorPoly d k) = 0 := by
  apply LinearMap.ext; intro x; funext p
  rw [aeval_cohomAdamsOp_apply]
  have hev : (adamsAnnihilatorPoly d k).eval (adamsEigenvalue (d := d) k p) = 0 := by
    rw [adamsAnnihilatorPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [hev, zero_smul]
  rfl

/-- Applying the `p`-th Adams eigenvalue projector to `cohomAdamsOp d toSpecC k` recovers the
exact `p`-th graded coordinate projection `x ↦ Pi.single p (x p)`. -/
theorem adamsEigenvalueProjector_cohomAdamsOp {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [IsProjectiveOverSpecC toSpecC] {k : ℕ} (hk : 2 ≤ k)
    (p : Fin (d + 1)) (x : TotalEvenRationalCohomology d toSpecC) :
    adamsEigenvalueProjector d k p (cohomAdamsOp d toSpecC k) x = Pi.single p (x p) := by
  funext q
  unfold adamsEigenvalueProjector
  rw [aeval_cohomAdamsOp_apply, adamsLagrangePoly_eval d hk p q]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [hqp]

end AdamsEigenvalueProjection

-- === SECTION 3: Grothendieck K₀^alg and Rational Chern Character Equivalence ===

section GrothendieckChernCharacter

/-- The classical Grothendieck–Riemann–Roch leading factorial coefficient
`(-1)^{p - 1} / (p - 1)! ∈ ℚ` linking codimension-`p` Chern classes `c_p` and Chern character
components `ch_p` when lower Chern classes vanish (for `p = 0`, equals `1`). -/
def grrLeadingCoeff (p : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (p - 1)) / ((p - 1).factorial : ℚ)

/-- The Grothendieck–Riemann–Roch leading coefficient `(-1)^{p - 1} / (p - 1)!` is nonzero for
every codimension `p : ℕ`. -/
lemma grrLeadingCoeff_ne_zero (p : ℕ) : grrLeadingCoeff p ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The inverse GRR Chern-class coefficient `(-1)^{p - 1} · (p - 1)! ∈ ℚ`
appearing in `c_p([𝒪_Z]) = (-1)^{p - 1} (p - 1)! · [Z]`. -/
def grrChernClassCoeff (p : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (p - 1)) * ((p - 1).factorial : ℚ)

/-- The Grothendieck–Riemann–Roch Chern-class coefficient is nonzero for every `p : ℕ`. -/
lemma grrChernClassCoeff_ne_zero (p : ℕ) : grrChernClassCoeff p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Helper: any `ℚ`-submodule `S ≤ H^{2p}_sing(X(ℂ), ℚ)` containing all irreducible cycle
classes `irreducibleCycleClass η hη` automatically contains `canonicalAlgebraicClasses`. -/
theorem canonicalAlgebraicClasses_le_of_irreducible {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (S : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)))
    (hirr : ∀ (η : X) (hη : Order.coheight η = (p : ℕ∞)),
      irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη ∈ S) :
    canonicalAlgebraicClasses d toSpecC p ≤ S := by
  classical
  have _ : CompactSpace X := compactSpace_of_isProperToSpecC toSpecC
  rintro _ ⟨z, rfl⟩
  have hfin : (Function.support fun η : X ↦
      if hη : Order.coheight η = (p : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
      else 0).Finite := by
    refine (algebraicCycle_support_finite_of_compact z.val).subset fun η hηs ↦ ?_
    intro h0
    rw [Function.mem_support] at hηs
    apply hηs
    by_cases hη : Order.coheight η = (p : ℕ∞)
    · simp [hη, h0]
    · simp [hη]
  change (finsum fun η : X ↦
      if hη : Order.coheight η = (p : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
      else 0) ∈ S
  rw [finsum_eq_sum _ hfin]
  refine Submodule.sum_mem S fun η _ ↦ ?_
  split_ifs with hη
  · exact S.smul_mem (z.val η) (hirr η hη)
  · exact S.zero_mem

/-- **Grothendieck Rational Chern Character Bridge (`GrothendieckChernCharacterBridge`)**:
Models the rationalized algebraic Grothendieck ring `K₀^alg(X)_ℚ` of a smooth complex projective
`d`-fold `X / Spec ℂ`, equipped with:
- rational Chern character `ch : K₀^alg(X)_ℚ →ₗ[ℚ] TotalEvenRationalCohomology d toSpecC`,
- Adams operations `adams k : Module.End ℚ K₀^alg(X)_ℚ` intertwining `ch_p` with `k^p`
  and annihilated by `∏_{j=0}^d (ψ^k - k^j · id) = 0` (`k ≥ 2`, SGA 6 γ-filtration),
- algebraic Chern class image `ch_p(u) ∈ Alg^p(X)` for all `u ∈ K₀^alg(X)_ℚ`, and
- Grothendieck–Riemann–Roch structure-sheaf leading-term compatibility: every irreducible
  codimension-`p` subvariety `Z = closure {η}` has a class `[𝒪_Z] ∈ K₀^alg` whose Chern
  character vanishes in codimension `< p` and equals `c_p • cl_p([Z])` (`c_p ≠ 0`) at `p`
  (plus arbitrary higher codimension `> p` Todd/normal-bundle correction terms). -/
structure GrothendieckChernCharacterBridge {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] where
  /-- Rationalized algebraic Grothendieck group `K₀^alg(X)_ℚ`. -/
  K0Alg : Type u
  [k0AlgGroup : AddCommGroup K0Alg]
  [k0AlgModule : Module ℚ K0Alg]
  /-- Rational Chern character `ch : K₀^alg(X)_ℚ →ₗ[ℚ] TotalEvenRationalCohomology`. -/
  ch : K0Alg →ₗ[ℚ] TotalEvenRationalCohomology d toSpecC
  /-- Rational Adams operations `ψ^k : K₀^alg(X)_ℚ →ₗ[ℚ] K₀^alg(X)_ℚ`. -/
  adams : ℕ → Module.End ℚ K0Alg
  /-- Compatibility `ch_p (ψ^k u) = k^p • ch_p u` with Adams operations. -/
  ch_adams :
    ∀ (k : ℕ) (u : K0Alg) (p : Fin (d + 1)),
      ch (adams k u) p = (k : ℚ) ^ p.val • ch u p
  /-- SGA 6 γ-filtration identity: `∏_{j=0}^d (ψ^k - k^j · id) = 0` for `k ≥ 2`. -/
  adams_annihilator :
    ∀ k : ℕ, 2 ≤ k → Polynomial.aeval (adams k) (adamsAnnihilatorPoly d k) = 0
  /-- Splitting principle / algebraic Chern classes: every `ch_p(u)` lies in `Alg^p(X)`. -/
  ch_mem_algebraic :
    ∀ (u : K0Alg) (p : Fin (d + 1)),
      ch u p ∈ canonicalAlgebraicClasses d toSpecC p.val
  /-- Grothendieck–Riemann–Roch structure-sheaf leading-term theorem:
  for every irreducible codimension-`p` subvariety `Z = closure {η}`, there exists `[𝒪_Z]`
  and `c ≠ 0` such that `ch_q([𝒪_Z]) = 0` for `q < p` and `ch_p([𝒪_Z]) = c • cl_p([Z])`
  (with arbitrary higher codimension terms for `q > p`). -/
  structureSheaf_leading_term :
    ∀ (p : Fin (d + 1)) (η : X) (hη : Order.coheight η = (p.val : ℕ∞)),
      ∃ (u : K0Alg) (c : ℚ), c ≠ 0 ∧
        (∀ q : Fin (d + 1), q.val < p.val → ch u q = 0) ∧
        ch u p = c • irreducibleCycleClass (d := d) (p := p.val) (toSpecC := toSpecC) η hη

attribute [instance] GrothendieckChernCharacterBridge.k0AlgGroup
attribute [instance] GrothendieckChernCharacterBridge.k0AlgModule

/-- The `p`-th component `ch_p : K₀^alg →ₗ[ℚ] H^{2p}(X, ℚ)` of the Chern character. -/
def GrothendieckChernCharacterBridge.chComponent {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (B : GrothendieckChernCharacterBridge d toSpecC)
    (p : Fin (d + 1)) :
    B.K0Alg →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) :=
  (LinearMap.proj p).comp B.ch

@[simp]
lemma GrothendieckChernCharacterBridge.chComponent_apply {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (B : GrothendieckChernCharacterBridge d toSpecC)
    (p : Fin (d + 1)) (u : B.K0Alg) :
    B.chComponent p u = B.ch u p :=
  rfl

/-- The `p`-th Adams eigenspace `{u | ψ^k u = k^p • u}` inside `B.K0Alg`. -/
def GrothendieckChernCharacterBridge.adamsEigenspace {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (B : GrothendieckChernCharacterBridge d toSpecC)
    (k : ℕ) (p : Fin (d + 1)) : Submodule ℚ B.K0Alg :=
  LinearMap.ker (B.adams k - ((k : ℚ) ^ p.val) • LinearMap.id)

@[simp]
lemma GrothendieckChernCharacterBridge.mem_adamsEigenspace_iff {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (B : GrothendieckChernCharacterBridge d toSpecC)
    {k : ℕ} {p : Fin (d + 1)} {u : B.K0Alg} :
    u ∈ B.adamsEigenspace k p ↔ B.adams k u = (k : ℚ) ^ p.val • u := by
  simp [GrothendieckChernCharacterBridge.adamsEigenspace, sub_eq_zero]

/-- On the `p`-th Adams eigenspace (`k ≥ 2`), the Chern character vanishes identically in every
other codimension `q ≠ p`! -/
lemma GrothendieckChernCharacterBridge.ch_eq_zero_of_mem_adamsEigenspace_ne {X : Scheme.{u}}
    {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (B : GrothendieckChernCharacterBridge d toSpecC)
    {k : ℕ} (hk : 2 ≤ k) {p q : Fin (d + 1)} (hqp : q ≠ p) {u : B.K0Alg}
    (hu : u ∈ B.adamsEigenspace k p) :
    B.ch u q = 0 := by
  have heig : B.adams k u = (k : ℚ) ^ p.val • u :=
    (B.mem_adamsEigenspace_iff).mp hu
  have h1 : B.ch (B.adams k u) q = (k : ℚ) ^ q.val • B.ch u q := B.ch_adams k u q
  rw [heig, map_smul, Pi.smul_apply] at h1
  have hdiff : ((k : ℚ) ^ p.val - (k : ℚ) ^ q.val) • B.ch u q = 0 := by
    rw [sub_smul, h1, sub_self]
  have hne : (k : ℚ) ^ p.val - (k : ℚ) ^ q.val ≠ 0 := by
    intro h0
    exact hqp (adamsEigenvalue_injective hk (sub_eq_zero.mp h0)).symm
  exact (smul_eq_zero.mp hdiff).resolve_left hne

/-- The Chern character intertwines the algebraic Adams eigenvalue projector with the `p`-th
cohomological coordinate projection `Pi.single p`. -/
theorem GrothendieckChernCharacterBridge.ch_adamsEigenvalueProjector {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (B : GrothendieckChernCharacterBridge d toSpecC)
    {k : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1)) (u : B.K0Alg) :
    B.ch (adamsEigenvalueProjector d k p (B.adams k) u) = Pi.single p (B.ch u p) := by
  have hcomm : ∀ v : B.K0Alg, B.ch (B.adams k v) = cohomAdamsOp d toSpecC k (B.ch v) :=
    fun v ↦ funext fun q ↦ B.ch_adams k v q
  unfold adamsEigenvalueProjector
  rw [map_aeval_end_of_commute B.ch (B.adams k) (cohomAdamsOp d toSpecC k) hcomm]
  exact adamsEigenvalueProjector_cohomAdamsOp d toSpecC hk p (B.ch u)

/-- **Inductive Riemann–Roch Higher-Codimension Stripping (Method 1: Downward Induction)**:
From the Grothendieck–Riemann–Roch structure-sheaf leading-term property
`ch([𝒪_Z]) = c_p • cl_p([Z]) + (terms in codim > p)` and `ch_q(u) ∈ Alg^q(X)`, proves by
downward induction from codimension `p = d` down to `p = 0` (without invoking Adams operations!)
that EVERY rational codimension-`p` cycle `z ∈ Z^p(X)_ℚ` admits a pure lift `u ∈ B.K0Alg`
satisfying `B.ch u = Pi.single p (cl_p z)`! -/
theorem GrothendieckChernCharacterBridge.exists_pure_k0_lift_of_cycle_by_downward_induction
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) (p : Fin (d + 1))
    (z : RationalCodimCycle X p.val) :
    ∃ u : B.K0Alg,
      B.ch u =
        Pi.single p (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p.val z)
    := by
  classical
  have hind : ∀ m : ℕ, m ≤ d →
      canonicalAlgebraicClasses d toSpecC (d - m) ≤
        (LinearMap.range B.ch).comap
          (totalCohomSingle d toSpecC ⟨d - m, Nat.lt_succ_of_le (Nat.sub_le d m)⟩) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let p₀ : Fin (d + 1) := ⟨d - m, Nat.lt_succ_of_le (Nat.sub_le d m)⟩
      refine canonicalAlgebraicClasses_le_of_irreducible
        ((LinearMap.range B.ch).comap (totalCohomSingle d toSpecC p₀)) ?_
      intro η hη
      obtain ⟨u₀, c, hc, hlt, hp₀⟩ := B.structureSheaf_leading_term p₀ η hη
      let higher : Finset (Fin (d + 1)) :=
        Finset.univ.filter fun q : Fin (d + 1) ↦ p₀.val < q.val
      have hlift : ∀ q : Fin (d + 1), q ∈ higher →
          ∃ w : B.K0Alg, B.ch w = Pi.single q (B.ch u₀ q) := by
        intro q hq
        have hqgt : p₀.val < q.val := (Finset.mem_filter.mp hq).2
        have hmq_lt : d - q.val < m := by
          have hqle : q.val ≤ d := Nat.lt_succ_iff.mp q.isLt
          have hp₀val : p₀.val = d - m := rfl
          omega
        have hmq_le : d - q.val ≤ d := Nat.sub_le d q.val
        have hsub : d - (d - q.val) = q.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp q.isLt)
        have hstep := ih (d - q.val) hmq_lt hmq_le
        have hmem_alg : B.ch u₀ q ∈ canonicalAlgebraicClasses d toSpecC q.val :=
          B.ch_mem_algebraic u₀ q
        have hmem_sub :
            cohomCast (by omega : 2 * q.val = 2 * (d - (d - q.val))) (B.ch u₀ q) ∈
              canonicalAlgebraicClasses d toSpecC (d - (d - q.val)) := by
          have haux : ∀ {a b : ℕ} (hab : a = b)
              (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * a)),
              x ∈ canonicalAlgebraicClasses d toSpecC a →
              cohomCast (by omega : 2 * a = 2 * b) x ∈ canonicalAlgebraicClasses d toSpecC b := by
            rintro a _ rfl x hx; exact hx
          exact haux hsub.symm (B.ch u₀ q) hmem_alg
        rcases hstep hmem_sub with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have hfin_eq : (⟨d - (d - q.val), Nat.lt_succ_of_le (Nat.sub_le d (d - q.val))⟩ :
            Fin (d + 1)) = q := Fin.ext hsub
        have haux_single : ∀ (q₁ q₂ : Fin (d + 1)) (hqeq : q₁ = q₂)
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q₂.val)),
            totalCohomSingle d toSpecC q₁
                (cohomCast (by rw [hqeq] : 2 * q₂.val = 2 * q₁.val) x) =
              Pi.single q₂ x := by
          rintro q₁ _ rfl x; rfl
        rw [hw, haux_single _ q hfin_eq (B.ch u₀ q)]
      choose w_of hw_of using fun q : higher ↦ hlift q.val q.prop
      let u : B.K0Alg := c⁻¹ • (u₀ - ∑ q ∈ higher.attach, w_of q)
      refine ⟨u, ?_⟩
      funext r
      rw [totalCohomSingle_apply]
      have hsum_ch : B.ch (∑ q ∈ higher.attach, w_of q) r =
          ∑ q ∈ higher.attach, totalCohomSingle d toSpecC q.val (B.ch u₀ q.val) r := by
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun q _ ↦ congrFun (hw_of q) r
      simp only [u, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, hsum_ch]
      rcases lt_trichotomy r.val p₀.val with hrlt | hreq | hrgt
      · have hrne : r ≠ p₀ := fun h ↦ by omega
        have hsum0 :
            (∑ q ∈ higher.attach,
              totalCohomSingle d toSpecC q.val (B.ch u₀ q.val) r) = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hqr : r ≠ q.val := by
            have := (Finset.mem_filter.mp q.prop).2
            intro h; subst h; omega
          rw [totalCohomSingle_apply, Pi.single_eq_of_ne hqr]
        rw [hlt r hrlt, hsum0, sub_zero, smul_zero, Pi.single_eq_of_ne hrne]
      · have hrp : r = p₀ := Fin.ext hreq
        subst hrp
        have hsum0 :
            (∑ q ∈ higher.attach,
              totalCohomSingle d toSpecC q.val (B.ch u₀ q.val) p₀) = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hqr : p₀ ≠ q.val := by
            have hltq := (Finset.mem_filter.mp q.prop).2
            intro h
            have hval := congrArg Fin.val h
            omega
          rw [totalCohomSingle_apply, Pi.single_eq_of_ne hqr]
        rw [hp₀, hsum0, sub_zero, smul_smul, inv_mul_cancel₀ hc, one_smul, Pi.single_eq_same]
      · have hrne : r ≠ p₀ := fun h ↦ by omega
        have hr_mem : r ∈ higher := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrgt⟩
        have hsum_eq :
            (∑ q ∈ higher.attach, totalCohomSingle d toSpecC q.val (B.ch u₀ q.val) r) =
              B.ch u₀ r := by
          rw [Finset.sum_eq_single ⟨r, hr_mem⟩]
          · rw [totalCohomSingle_apply, Pi.single_eq_same]
          · intro q _ hqne
            have hqr : r ≠ q.val := fun h ↦ hqne (Subtype.ext h.symm)
            rw [totalCohomSingle_apply, Pi.single_eq_of_ne hqr]
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        rw [hsum_eq, sub_self, smul_zero, Pi.single_eq_of_ne hrne]
  have hp_le : p.val ≤ d := Nat.lt_succ_iff.mp p.isLt
  have hm_le : d - p.val ≤ d := Nat.sub_le d p.val
  have hsub : d - (d - p.val) = p.val := Nat.sub_sub_self hp_le
  have hmem := hind (d - p.val) hm_le
  have hmem_z :
      cohomCast (by omega : 2 * p.val = 2 * (d - (d - p.val)))
        (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p.val z) ∈
        canonicalAlgebraicClasses d toSpecC (d - (d - p.val)) := by
    have haux : ∀ {a b : ℕ} (hab : a = b)
        (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * a)),
        x ∈ canonicalAlgebraicClasses d toSpecC a →
        cohomCast (by omega : 2 * a = 2 * b) x ∈ canonicalAlgebraicClasses d toSpecC b := by
      rintro a _ rfl x hx; exact hx
    exact haux hsub.symm _ ⟨z, rfl⟩
  rcases hmem hmem_z with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have hfin_eq :
      (⟨d - (d - p.val), Nat.lt_succ_of_le (Nat.sub_le d (d - p.val))⟩ : Fin (d + 1)) = p :=
    Fin.ext hsub
  have haux_single : ∀ (q₁ q₂ : Fin (d + 1)) (hqeq : q₁ = q₂)
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * q₂.val)),
      totalCohomSingle d toSpecC q₁
          (cohomCast (by rw [hqeq] : 2 * q₂.val = 2 * q₁.val) x) =
        Pi.single q₂ x := by
    rintro q₁ _ rfl x; rfl
  exact hu.trans (haux_single _ p hfin_eq _)

/-- **Adams-Projector Lifting Theorem (Method 2: Vandermonde Eigenvalue Projection)**:
Applying the explicit `p`-th Adams Lagrange projector `adamsEigenvalueProjector d k p (B.adams k)`
(`k ≥ 2`) to `[𝒪_Z]` kills all higher codimension terms `q > p` in one stroke and lifts EVERY
rational codimension-`p` cycle `z ∈ Z^p(X)_ℚ` directly into the exact `p`-th Adams eigenspace
`B.adamsEigenspace k p` with `B.ch u = Pi.single p (cl_p z)`! -/
theorem GrothendieckChernCharacterBridge.exists_adamsEigenspace_lift_of_cycle
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin (d + 1)) (z : RationalCodimCycle X p.val) :
    ∃ u ∈ B.adamsEigenspace k p,
      B.ch u =
        Pi.single p (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p.val z)
    := by
  let S : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)) :=
    (LinearMap.range (B.ch.comp (B.adamsEigenspace k p).subtype)).comap
      (totalCohomSingle d toSpecC p)
  have hle : canonicalAlgebraicClasses d toSpecC p.val ≤ S := by
    refine canonicalAlgebraicClasses_le_of_irreducible S fun η hη ↦ ?_
    obtain ⟨u₀, c, hc, _, hp₀⟩ := B.structureSheaf_leading_term p η hη
    let v : B.K0Alg := c⁻¹ • adamsEigenvalueProjector d k p (B.adams k) u₀
    have hv_eig : v ∈ B.adamsEigenspace k p := by
      refine (B.adamsEigenspace k p).smul_mem c⁻¹ ?_
      rw [B.mem_adamsEigenspace_iff]
      exact (adams_eigenvalue_projection d hk (B.adams k) (B.adams_annihilator k hk)).1 p u₀
    refine ⟨⟨v, hv_eig⟩, ?_⟩
    change B.ch v = Pi.single p (irreducibleCycleClass (d := d) (p := p.val)
      (toSpecC := toSpecC) η hη)
    dsimp only [v]
    rw [map_smul, B.ch_adamsEigenvalueProjector hk p u₀, hp₀]
    funext q
    by_cases hqp : q = p
    · subst hqp
      simp [smul_smul, inv_mul_cancel₀ hc]
    · simp [Pi.single_eq_of_ne hqp]
  rcases hle ⟨z, rfl⟩ with ⟨⟨u, hu⟩, hchu⟩
  exact ⟨u, hu, hchu⟩

/-- **Exact Image of the Rational Chern Character**:
`LinearMap.range B.ch = TotalAlgebraicClasses d toSpecC`. -/
theorem GrothendieckChernCharacterBridge.range_ch_eq_totalAlgebraicClasses
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) :
    LinearMap.range B.ch = TotalAlgebraicClasses d toSpecC := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [mem_totalAlgebraicClasses_iff]
    exact B.ch_mem_algebraic u
  · intro α hα
    rw [mem_totalAlgebraicClasses_iff] at hα
    have hcomp : ∀ p : Fin (d + 1), ∃ u : B.K0Alg, B.ch u = Pi.single p (α p) := by
      intro p
      rcases hα p with ⟨z, hz⟩
      obtain ⟨u, hu⟩ := B.exists_pure_k0_lift_of_cycle_by_downward_induction p z
      exact ⟨u, by rw [hu, hz]⟩
    choose u_of hu_of using hcomp
    refine ⟨∑ p : Fin (d + 1), u_of p, ?_⟩
    rw [map_sum]
    funext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · rw [hu_of q, Pi.single_eq_same]
    · intro p _ hpq
      rw [hu_of p, Pi.single_eq_of_ne hpq.symm]
    · intro hnot; exact (hnot (Finset.mem_univ q)).elim

/-- Exact image of the `p`-th Chern character component:
`LinearMap.range (B.chComponent p) = canonicalAlgebraicClasses d toSpecC p.val`. -/
theorem GrothendieckChernCharacterBridge.range_chComponent_eq_canonicalAlgebraicClasses
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) (p : Fin (d + 1)) :
    LinearMap.range (B.chComponent p) = canonicalAlgebraicClasses d toSpecC p.val := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact B.ch_mem_algebraic u p
  · rintro _ ⟨z, rfl⟩
    obtain ⟨u, hu⟩ := B.exists_pure_k0_lift_of_cycle_by_downward_induction p z
    refine ⟨u, ?_⟩
    change B.ch u p = _
    rw [hu, Pi.single_eq_same]

/-- Exact image of `ch_p` restricted to the `p`-th Adams eigenspace (`k ≥ 2`):
`im(ch_p |_{K₀^{(p)}}) = Alg^p(X)`. -/
theorem GrothendieckChernCharacterBridge.range_chComponent_adamsEigenspace_eq_canonicalAlgebraic
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) {k : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1)) :
    LinearMap.range ((B.chComponent p).comp (B.adamsEigenspace k p).subtype) =
      canonicalAlgebraicClasses d toSpecC p.val := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨u, _⟩, rfl⟩
    exact B.ch_mem_algebraic u p
  · rintro _ ⟨z, rfl⟩
    obtain ⟨u, hu, hchu⟩ := B.exists_adamsEigenspace_lift_of_cycle hk p z
    refine ⟨⟨u, hu⟩, ?_⟩
    change B.ch u p = _
    rw [hchu, Pi.single_eq_same]

/-- **GROTHENDIECK CHERN CHARACTER HODGE EQUIVALENCE**:
A smooth complex projective `d`-fold `X / Spec ℂ` satisfies the official zero-free-field
`SatisfiesClayHodgeConjecture d toSpecC` **IF AND ONLY IF** every total rational Hodge class lies
in the image of the algebraic rational Chern character:
`TotalHodgeClasses d toSpecC ≤ LinearMap.range B.ch`! -/
theorem satisfiesClayHodgeConjecture_iff_chernCharacter_covers_hodge
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      TotalHodgeClasses d toSpecC ≤ LinearMap.range B.ch := by
  rw [B.range_ch_eq_totalAlgebraicClasses]
  exact satisfiesClayHodgeConjecture_iff_totalHodgeClasses_le_totalAlgebraicClasses d toSpecC

/-- **ADAMS EIGENSPACE SURJECTIVITY EQUIVALENCE (General `k ≥ 2`)**:
For any `p : Fin (d + 1)` and `k ≥ 2`, `SatisfiesClayHodgeConjectureAt d toSpecC p.val`
holds **IF AND ONLY IF** `Hdg^p(X)` is covered by the `p`-th Adams eigenspace
`K₀^alg(X)_ℚ^{(p)} := {u | ψ^k u = k^p • u}` under `ch_p`! -/
theorem satisfiesClayHodgeConjectureAt_iff_adamsEigenspace_surjective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) {k : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1)) :
    SatisfiesClayHodgeConjectureAt d toSpecC p.val ↔
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p.val).hodgeClasses ≤
        LinearMap.range ((B.chComponent p).comp (B.adamsEigenspace k p).subtype) := by
  rw [B.range_chComponent_adamsEigenspace_eq_canonicalAlgebraic hk p,
    satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  exact ⟨fun h ↦ h.ge,
    fun h ↦ le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p.val) h⟩

/-- Concrete specialization of `satisfiesClayHodgeConjectureAt_iff_adamsEigenspace_surjective` at
the canonical Adams operator `ψ^2`: `SatisfiesClayHodgeConjectureAt d toSpecC p` holds iff every
`α ∈ Hdg^p(X)` is `ch_p u` for some `u ∈ K₀^alg(X)_ℚ` satisfying `ψ^2 u = 2^p • u`. -/
theorem satisfiesClayHodgeConjectureAt_iff_adamsTwoEigenspace_surjective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (B : GrothendieckChernCharacterBridge d toSpecC) (p : Fin (d + 1)) :
    SatisfiesClayHodgeConjectureAt d toSpecC p.val ↔
      ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p.val).hodgeClasses,
        ∃ u : B.K0Alg, B.adams 2 u = (2 : ℚ) ^ p.val • u ∧ B.ch u p = α := by
  rw [satisfiesClayHodgeConjectureAt_iff_adamsEigenspace_surjective B (le_rfl : 2 ≤ 2) p]
  constructor
  · intro hle α hα
    rcases hle hα with ⟨⟨u, hu⟩, hchu⟩
    exact ⟨u, (B.mem_adamsEigenspace_iff).mp hu, hchu⟩
  · intro hex α hα
    rcases hex α hα with ⟨u, heig, hchu⟩
    exact ⟨⟨u, (B.mem_adamsEigenspace_iff).mpr heig⟩, hchu⟩

end GrothendieckChernCharacter

-- === SECTION 4: Topological K₀^top → Algebraic K₀^alg Lifting Equivalence and Obstructions ===

section TopologicalKTheoryLifting

/-- **Topological-to-Algebraic `K`-Theory Bridge (`TopologicalKTheoryBridge`)**:
Pairs a `GrothendieckChernCharacterBridge` for `K₀^alg(X)_ℚ` with rationalized topological
`K`-theory `K₀^top(X)_ℚ`, the Atiyah–Hirzebruch rational Chern character isomorphism
`chTop : K₀^top ≃ₗ[ℚ] TotalEvenRationalCohomology`, and the canonical forgetful map
`forget : K₀^alg(X)_ℚ →ₗ[ℚ] K₀^top(X)_ℚ` satisfying `chTop ∘ forget = ch`. -/
structure TopologicalKTheoryBridge {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] where
  /-- Algebraic Grothendieck ring and rational Chern character data. -/
  algBridge : GrothendieckChernCharacterBridge d toSpecC
  /-- Rationalized topological `K`-theory `K₀^top(X(ℂ))_ℚ`. -/
  K0Top : Type u
  [k0TopGroup : AddCommGroup K0Top]
  [k0TopModule : Module ℚ K0Top]
  /-- Atiyah–Hirzebruch rational Chern character isomorphism
  `chTop : K₀^top(X(ℂ))_ℚ ≃ₗ[ℚ] ⨁_{p=0}^d H^{2p}_sing(X(ℂ), ℚ)`. -/
  chTop : K0Top ≃ₗ[ℚ] TotalEvenRationalCohomology d toSpecC
  /-- Forgetful map `K₀^alg →ₗ[ℚ] K₀^top` from algebraic to topological bundles. -/
  forget : algBridge.K0Alg →ₗ[ℚ] K0Top
  /-- Compatibility of algebraic and topological Chern characters: `chTop ∘ forget = ch`. -/
  chTop_comp_forget : ∀ u : algBridge.K0Alg, chTop (forget u) = algBridge.ch u

attribute [instance] TopologicalKTheoryBridge.k0TopGroup
attribute [instance] TopologicalKTheoryBridge.k0TopModule

/-- Induced topological Adams operation `ψ^k_top` on `K₀^top(X)_ℚ` transported via the
Atiyah–Hirzebruch Chern isomorphism `chTop`. -/
def TopologicalKTheoryBridge.topAdams {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (T : TopologicalKTheoryBridge d toSpecC) (k : ℕ) : Module.End ℚ T.K0Top :=
  (T.chTop.symm.toLinearMap.comp (cohomAdamsOp d toSpecC k)).comp T.chTop.toLinearMap

/-- The forgetful map `K₀^alg(X)_ℚ → K₀^top(X)_ℚ` automatically intertwines algebraic and
topological Adams operations. -/
theorem TopologicalKTheoryBridge.forget_adams_comm {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC)
    (k : ℕ) (u : T.algBridge.K0Alg) :
    T.forget (T.algBridge.adams k u) = T.topAdams k (T.forget u) := by
  apply T.chTop.injective
  dsimp only [TopologicalKTheoryBridge.topAdams, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [T.chTop.apply_symm_apply, T.chTop_comp_forget, T.chTop_comp_forget]
  funext p
  exact T.algBridge.ch_adams k u p

/-- The **Topological Hodge `K`-Subspace** `K₀^top(X)_Hdg := chTop⁻¹(TotalHodgeClasses)`:
topological complex `K`-theory classes whose rational Chern character lies in
`⨁_{p=0}^d Hdg^p(X)`. -/
def TopologicalHodgeKClasses {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (T : TopologicalKTheoryBridge d toSpecC) : Submodule ℚ T.K0Top :=
  (TotalHodgeClasses d toSpecC).comap T.chTop.toLinearMap

@[simp]
lemma mem_topologicalHodgeKClasses_iff {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (T : TopologicalKTheoryBridge d toSpecC) {v : T.K0Top} :
    v ∈ TopologicalHodgeKClasses T ↔ T.chTop v ∈ TotalHodgeClasses d toSpecC :=
  Iff.rfl

/-- Equivalent image characterization:
`TopologicalHodgeKClasses T = (TotalHodgeClasses d toSpecC).map T.chTop.symm`. -/
theorem topologicalHodgeKClasses_eq_map_symm {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC) :
    TopologicalHodgeKClasses T = (TotalHodgeClasses d toSpecC).map T.chTop.symm.toLinearMap := by
  ext v
  simp only [mem_topologicalHodgeKClasses_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · intro hv
    exact ⟨T.chTop v, hv, T.chTop.symm_apply_apply v⟩
  · rintro ⟨α, hα, rfl⟩
    rwa [T.chTop.apply_symm_apply]

/-- Every algebraic `K`-theory class forgets into `TopologicalHodgeKClasses T`. -/
lemma TopologicalKTheoryBridge.forget_mem_topologicalHodgeKClasses {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC)
    (u : T.algBridge.K0Alg) :
    T.forget u ∈ TopologicalHodgeKClasses T := by
  rw [mem_topologicalHodgeKClasses_iff, T.chTop_comp_forget, mem_totalHodgeClasses_iff]
  intro p
  exact canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p.val
    (T.algBridge.ch_mem_algebraic u p)

/-- The forgetful image `im(forget)` always lies inside `TopologicalHodgeKClasses T`. -/
theorem TopologicalKTheoryBridge.range_forget_le_topologicalHodgeKClasses {X : Scheme.{u}}
    {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC) :
    LinearMap.range T.forget ≤ TopologicalHodgeKClasses T := by
  rintro _ ⟨u, rfl⟩
  exact T.forget_mem_topologicalHodgeKClasses u

/-- **TOPOLOGICAL-TO-ALGEBRAIC `K`-THEORY HODGE LIFTING EQUIVALENCE**:
A smooth complex projective `d`-fold `X / Spec ℂ` satisfies the official zero-free-field Clay
Hodge Conjecture `SatisfiesClayHodgeConjecture d toSpecC` **IF AND ONLY IF** every topological
Hodge `K`-class lifts to an algebraic `K₀^alg`-class:
`TopologicalHodgeKClasses T ≤ LinearMap.range T.forget`! -/
theorem satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (T : TopologicalKTheoryBridge d toSpecC) :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      TopologicalHodgeKClasses T ≤ LinearMap.range T.forget := by
  rw [satisfiesClayHodgeConjecture_iff_chernCharacter_covers_hodge T.algBridge]
  constructor
  · intro hle v hv
    rcases hle hv with ⟨u, hu⟩
    refine ⟨u, T.chTop.injective ?_⟩
    rw [T.chTop_comp_forget]
    exact hu
  · intro hle α hα
    have hv : T.chTop.symm α ∈ TopologicalHodgeKClasses T := by
      rw [mem_topologicalHodgeKClasses_iff, T.chTop.apply_symm_apply]
      exact hα
    rcases hle hv with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [← T.chTop_comp_forget, hu, T.chTop.apply_symm_apply]

/-- Equality form: `SatisfiesClayHodgeConjecture d toSpecC ↔ im(forget) = K₀^top(X)_Hdg`. -/
theorem satisfiesClayHodgeConjecture_iff_range_forget_eq_topologicalHodgeK
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (T : TopologicalKTheoryBridge d toSpecC) :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      LinearMap.range T.forget = TopologicalHodgeKClasses T := by
  rw [satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic T]
  exact ⟨fun h ↦ le_antisymm T.range_forget_le_topologicalHodgeKClasses h, fun h ↦ h.ge⟩

/-- **Holomorphic Bundle / Atiyah–Kodaira–Spencer Lifting Obstruction Package**:
Models any `ℚ`-linear obstruction map `obs : TopologicalHodgeKClasses T →ₗ[ℚ] ObsTarget`
(e.g., an Atiyah class, `L_∞`/Maurer–Cartan obstruction, or Kodaira–Spencer obstruction to
endowing a topological Hodge `K`-class with an algebraic / holomorphic structure) that vanishes
identically on algebraic `K₀^alg`-classes (`im(forget)`). -/
structure HolomorphicBundleDeformationObstruction {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC) where
  /-- Target `ℚ`-vector space for holomorphic-lifting obstruction values. -/
  ObsTarget : Type u
  [obsTargetGroup : AddCommGroup ObsTarget]
  [obsTargetModule : Module ℚ ObsTarget]
  /-- The linear lifting obstruction map `obs : K₀^top(X)_Hdg →ₗ[ℚ] ObsTarget`. -/
  obs : TopologicalHodgeKClasses T →ₗ[ℚ] ObsTarget
  /-- Every algebraic `K₀^alg`-class is unobstructed: `obs (forget u) = 0`. -/
  vanishes_on_algebraic :
    ∀ u : T.algBridge.K0Alg,
      obs ⟨T.forget u, T.forget_mem_topologicalHodgeKClasses u⟩ = 0

attribute [instance] HolomorphicBundleDeformationObstruction.obsTargetGroup
attribute [instance] HolomorphicBundleDeformationObstruction.obsTargetModule

/-- Inclusion of the `p`-th Hodge subspace `Hdg^p(X)` into `TopologicalHodgeKClasses T` via
`α ↦ chTop⁻¹(Pi.single p α)`. -/
def TopologicalKTheoryBridge.hodgePieceToTopologicalK {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC)
    (p : Fin (d + 1)) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
        p.val).hodgeClasses →ₗ[ℚ] TopologicalHodgeKClasses T where
  toFun α :=
    ⟨T.chTop.symm (totalCohomSingle d toSpecC p α.val), by
      rw [mem_topologicalHodgeKClasses_iff, T.chTop.apply_symm_apply]
      exact totalCohomSingle_mem_totalHodgeClasses p α.prop⟩
  map_add' α β := by
    apply Subtype.ext
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) := α.val
    let β' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) := β.val
    change T.chTop.symm (totalCohomSingle d toSpecC p (α' + β')) =
      T.chTop.symm (totalCohomSingle d toSpecC p α') +
        T.chTop.symm (totalCohomSingle d toSpecC p β')
    rw [map_add, map_add]
  map_smul' q α := by
    apply Subtype.ext
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) := α.val
    change T.chTop.symm (totalCohomSingle d toSpecC p (q • α')) =
      q • T.chTop.symm (totalCohomSingle d toSpecC p α')
    rw [map_smul, map_smul]

/-- **Bridge into `ClayAlgebraicObstructionInvariant`**:
Every `HolomorphicBundleDeformationObstruction` `O` on `K₀^top(X)_Hdg` induces, at EVERY
codimension `p : Fin (d + 1)`, a genuine `ClayAlgebraicObstructionInvariant d toSpecC p.val`
(from `DeformationObstructions.lean`) via `ℚ`-linear projection onto `Hdg^p(X)`! -/
def HolomorphicBundleDeformationObstruction.toClayObstructionInvariant {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {T : TopologicalKTheoryBridge d toSpecC}
    (O : HolomorphicBundleDeformationObstruction T) (p : Fin (d + 1)) :
    ClayAlgebraicObstructionInvariant d toSpecC p.val where
  Target := O.ObsTarget
  eval :=
    let H := (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p.val).hodgeClasses
    let hcompl := Submodule.exists_isCompl H
    (O.obs.comp (T.hodgePieceToTopologicalK p)).comp
      (Submodule.projectionOnto H hcompl.choose hcompl.choose_spec)
  vanishes_on_algebraic z := by
    let H := (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p.val).hodgeClasses
    let hcompl := Submodule.exists_isCompl H
    let α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) :=
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p.val z
    have hαH : α ∈ H :=
      smoothProjective_canonicalCycleClassMap_mem_hodgeClasses (d := d) (toSpecC := toSpecC) p.val z
    have hπ : Submodule.projectionOnto H hcompl.choose hcompl.choose_spec α = ⟨α, hαH⟩ :=
      Submodule.projectionOnto_apply_left hcompl.choose_spec ⟨α, hαH⟩
    change O.obs (T.hodgePieceToTopologicalK p
      (Submodule.projectionOnto H hcompl.choose hcompl.choose_spec α)) = 0
    rw [hπ]
    obtain ⟨u, hu⟩ := T.algBridge.exists_pure_k0_lift_of_cycle_by_downward_induction p z
    have heq : T.hodgePieceToTopologicalK p ⟨α, hαH⟩ =
        ⟨T.forget u, T.forget_mem_topologicalHodgeKClasses u⟩ := by
      apply Subtype.ext
      change T.chTop.symm (Pi.single p α) = T.forget u
      apply T.chTop.injective
      rw [T.chTop.apply_symm_apply, T.chTop_comp_forget, hu]
    rw [heq]
    exact O.vanishes_on_algebraic u

/-- Evaluation of `O.toClayObstructionInvariant p` on any canonical Hodge class `α ∈ Hdg^p(X)`
equals `O.obs (chTop⁻¹ (Pi.single p α))`. -/
lemma HolomorphicBundleDeformationObstruction.toClayObstructionInvariant_eval_of_mem_hodge
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {T : TopologicalKTheoryBridge d toSpecC}
    (O : HolomorphicBundleDeformationObstruction T) (p : Fin (d + 1))
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p.val).hodgeClasses) :
    (O.toClayObstructionInvariant p).eval α =
      O.obs (T.hodgePieceToTopologicalK p ⟨α, hα⟩) := by
  let H := (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
    p.val).hodgeClasses
  let hcompl := Submodule.exists_isCompl H
  change O.obs (T.hodgePieceToTopologicalK p
      (Submodule.projectionOnto H hcompl.choose hcompl.choose_spec (⟨α, hα⟩ : H).val)) =
    O.obs (T.hodgePieceToTopologicalK p ⟨α, hα⟩)
  rw [Submodule.projectionOnto_apply_left hcompl.choose_spec ⟨α, hα⟩]

/-- **`K`-THEORY LIFTING OBSTRUCTION COUNTEREXAMPLE THEOREM**:
If a `HolomorphicBundleDeformationObstruction` `O` evaluates to nonzero on a SINGLE topological
Hodge `K`-class `v ∈ TopologicalHodgeKClasses T` (`O.obs v ≠ 0`), then:
1. `¬ SatisfiesClayHodgeConjecture d toSpecC`, AND
2. There exists an explicit codimension `p : Fin (d + 1)` and canonical Hodge class
   `α ∈ Hdg^p(X)` on which the induced `ClayAlgebraicObstructionInvariant` is nonzero,
   directly refuting `SatisfiesClayHodgeConjectureAt d toSpecC p.val`! -/
theorem counterexample_via_kTheory_lifting_obstruction
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {T : TopologicalKTheoryBridge d toSpecC}
    (O : HolomorphicBundleDeformationObstruction T)
    (v : TopologicalHodgeKClasses T) (hne : O.obs v ≠ 0) :
    ¬ SatisfiesClayHodgeConjecture d toSpecC ∧
      ∃ (p : Fin (d + 1))
        (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val)),
        α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p.val).hodgeClasses ∧
        (O.toClayObstructionInvariant p).eval α ≠ 0 ∧
        ¬ SatisfiesClayHodgeConjectureAt d toSpecC p.val := by
  have hv_decomp : v =
      ∑ p : Fin (d + 1),
        T.hodgePieceToTopologicalK p
          ⟨T.chTop v.val p, (mem_totalHodgeClasses_iff.mp v.prop) p⟩ := by
    apply Subtype.ext
    change (TopologicalHodgeKClasses T).subtype v = (TopologicalHodgeKClasses T).subtype _
    rw [map_sum]
    apply T.chTop.injective
    rw [map_sum]
    funext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · change T.chTop v.val q =
        T.chTop (T.chTop.symm (Pi.single q (T.chTop v.val q))) q
      rw [T.chTop.apply_symm_apply, Pi.single_eq_same]
    · intro p _ hpq
      change T.chTop (T.chTop.symm (Pi.single p (T.chTop v.val p))) q = 0
      rw [T.chTop.apply_symm_apply, Pi.single_eq_of_ne hpq.symm]
    · intro hnot; exact (hnot (Finset.mem_univ q)).elim
  have hex_p : ∃ p : Fin (d + 1),
      O.obs (T.hodgePieceToTopologicalK p
        ⟨T.chTop v.val p, (mem_totalHodgeClasses_iff.mp v.prop) p⟩) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hv_decomp, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ hall p
  rcases hex_p with ⟨p, hp_ne⟩
  let α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p.val) :=
    T.chTop v.val p
  have hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p.val).hodgeClasses := (mem_totalHodgeClasses_iff.mp v.prop) p
  have heval_ne : (O.toClayObstructionInvariant p).eval α ≠ 0 := by
    rwa [O.toClayObstructionInvariant_eval_of_mem_hodge p hα]
  have hnot_at : ¬ SatisfiesClayHodgeConjectureAt d toSpecC p.val :=
    not_satisfiesClayHodgeConjectureAt_of_obstruction (O.toClayObstructionInvariant p) hα heval_ne
  exact ⟨fun hHC ↦ hnot_at (hHC p.val), p, α, hα, heval_ne, hnot_at⟩

/-- Universal quotient lifting obstruction on `TopologicalHodgeKClasses T`:
`K₀^top(X)_Hdg →ₗ[ℚ] K₀^top(X)_ℚ ⧸ im(forget)`. -/
def universalHolomorphicBundleObstruction {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (T : TopologicalKTheoryBridge d toSpecC) :
    HolomorphicBundleDeformationObstruction T where
  ObsTarget := T.K0Top ⧸ LinearMap.range T.forget
  obs := (LinearMap.range T.forget).mkQ.comp (TopologicalHodgeKClasses T).subtype
  vanishes_on_algebraic u := by
    change (LinearMap.range T.forget).mkQ (T.forget u) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨u, rfl⟩

/-- **Exact `K`-Theory Obstruction Duality**:
`SatisfiesClayHodgeConjecture d toSpecC` holds IF AND ONLY IF every
`HolomorphicBundleDeformationObstruction` vanishes on all topological Hodge `K`-classes. -/
theorem satisfiesClayHodgeConjecture_iff_all_kTheory_obstructions_vanish
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (T : TopologicalKTheoryBridge d toSpecC) :
    SatisfiesClayHodgeConjecture d toSpecC ↔
      ∀ (O : HolomorphicBundleDeformationObstruction T) (v : TopologicalHodgeKClasses T),
        O.obs v = 0 := by
  rw [satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic T]
  constructor
  · intro hle O v
    rcases hle v.prop with ⟨u, hu⟩
    have hv_eq : v = ⟨T.forget u, T.forget_mem_topologicalHodgeKClasses u⟩ :=
      Subtype.ext hu.symm
    rw [hv_eq]
    exact O.vanishes_on_algebraic u
  · intro hall v hv
    have hq := hall (universalHolomorphicBundleObstruction T) ⟨v, hv⟩
    change (LinearMap.range T.forget).mkQ v = 0 at hq
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq

end TopologicalKTheoryLifting

-- === SECTION 5: Wall 1 (ℤ-Denominator / Factorial Clearing) and Global Clay Equivalence ===

section WallOneDenominatorsAndGlobalEquiv

/-- Helper: for `d ≥ 2`, `k ≥ 2`, and any `p : Fin (d + 1)`, the integer Adams–Lagrange
denominator `∏_{j ≠ p} (k^p - k^j)` has `natAbs ≥ 2` (hence is NOT a unit in `ℤ`).
Note: for `d = 1, k = 2`, the denominator is `±1` (a unit in `ℤ`), matching the fact that
Lefschetz `(1, 1)` holds over `ℤ` on curves! -/
theorem adamsLagrangeDenominator_natAbs_ge_two {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (p : Fin (d + 1)) :
    2 ≤ (adamsLagrangeDenominator d k p).natAbs := by
  have hprod : (adamsLagrangeDenominator d k p).natAbs =
      ∏ j ∈ Finset.univ.erase p, ((k : ℤ) ^ p.val - (k : ℤ) ^ j.val).natAbs := by
    unfold adamsLagrangeDenominator
    exact Int.natAbs_prod (Finset.univ.erase p) fun j ↦ (k : ℤ) ^ p.val - (k : ℤ) ^ j.val
  rw [hprod]
  have hge1 : ∀ j ∈ Finset.univ.erase p,
      1 ≤ ((k : ℤ) ^ p.val - (k : ℤ) ^ j.val).natAbs := by
    intro j hj
    have hne : (k : ℤ) ^ p.val - (k : ℤ) ^ j.val ≠ 0 := by
      intro h0
      have heqQ : adamsEigenvalue (d := d) k p = adamsEigenvalue (d := d) k j := by
        have hcast := congrArg (Int.cast : ℤ → ℚ) (sub_eq_zero.mp h0)
        simpa [adamsEigenvalue] using hcast
      exact (Finset.mem_erase.mp hj).1 (adamsEigenvalue_injective hk heqQ).symm
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
  have hex_ge2 : ∃ j₀ ∈ Finset.univ.erase p,
      2 ≤ ((k : ℤ) ^ p.val - (k : ℤ) ^ j₀.val).natAbs := by
    by_cases hp0 : p.val = 0
    · let j₀ : Fin (d + 1) := ⟨2, by omega⟩
      have hj₀v : j₀.val = 2 := rfl
      have hne : j₀ ≠ p := fun h ↦ by have := congrArg Fin.val h; omega
      refine ⟨j₀, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩, ?_⟩
      rw [hp0, hj₀v, pow_zero]
      have hk4 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
      rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonpos (by omega)]
      omega
    · by_cases hp1 : p.val = 1
      · let j₀ : Fin (d + 1) := ⟨2, by omega⟩
        have hj₀v : j₀.val = 2 := rfl
        have hne : j₀ ≠ p := fun h ↦ by have := congrArg Fin.val h; omega
        refine ⟨j₀, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩, ?_⟩
        rw [hp1, hj₀v, pow_one]
        have hk2 : (2 : ℤ) ≤ (k : ℤ) ^ 2 - (k : ℤ) := by nlinarith
        rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonpos (by omega)]
        omega
      · let j₀ : Fin (d + 1) := ⟨0, by omega⟩
        have hj₀v : j₀.val = 0 := rfl
        have hne : j₀ ≠ p := fun h ↦ by have := congrArg Fin.val h; omega
        refine ⟨j₀, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩, ?_⟩
        rw [hj₀v, pow_zero]
        have hp2 : 2 ≤ p.val := by omega
        have hpow : (4 : ℤ) ≤ (k : ℤ) ^ p.val := by
          calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            _ ≤ (k : ℤ) ^ 2 := by nlinarith
            _ ≤ (k : ℤ) ^ p.val := pow_le_pow_right₀ (by omega) hp2
        rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonneg (by omega)]
        omega
  rcases hex_ge2 with ⟨j₀, hj₀, h2⟩
  rw [← Finset.mul_prod_erase _ _ hj₀]
  have hrest : 1 ≤ ∏ j ∈ (Finset.univ.erase p).erase j₀,
      ((k : ℤ) ^ p.val - (k : ℤ) ^ j.val).natAbs :=
    Finset.one_le_prod fun j hj ↦ hge1 j (Finset.mem_of_mem_erase hj)
  calc 2 = 2 * 1 := by ring
    _ ≤ ((k : ℤ) ^ p.val - (k : ℤ) ^ j₀.val).natAbs *
        ∏ j ∈ (Finset.univ.erase p).erase j₀,
          ((k : ℤ) ^ p.val - (k : ℤ) ^ j.val).natAbs :=
      Nat.mul_le_mul h2 hrest

/-- **Wall 1 Non-Integrality of the Adams Lagrange Projector**:
For every dimension `d ≥ 2`, every `k ≥ 2`, and every codimension `p : Fin (d + 1)`, the Adams
Lagrange projector polynomial `adamsLagrangePoly d k p ∈ ℚ[X]` does NOT descend to `ℤ[X]`
(its leading coefficient is `(adamsLagrangeDenominator d k p : ℚ)⁻¹`, whose denominator has
absolute value `≥ 2`). -/
theorem adamsLagrangePoly_not_integral {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (p : Fin (d + 1)) :
    ¬ ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = adamsLagrangePoly d k p := by
  rintro ⟨P, hP⟩
  have hdeg : (adamsLagrangePoly d k p).natDegree = d := by
    unfold adamsLagrangePoly
    rw [Lagrange.natDegree_basis (adamsEigenvalue_injective hk).injOn (Finset.mem_univ p)]
    simp
  have hlc : (adamsLagrangePoly d k p).coeff d = (adamsLagrangeDenominator d k p : ℚ)⁻¹ := by
    have h1 : (adamsLagrangePoly d k p).coeff d = (adamsLagrangePoly d k p).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    rw [h1]
    unfold adamsLagrangePoly adamsLagrangeDenominator
    rw [Lagrange.leadingCoeff_basis (adamsEigenvalue_injective hk).injOn (Finset.mem_univ p)]
    rw [Int.cast_prod]
    refine congrArg Inv.inv (Finset.prod_congr rfl fun j _ ↦ ?_)
    simp [adamsEigenvalue]
  have hcoeff := congrArg (fun Q : ℚ[X] ↦ Q.coeff d) hP
  rw [Polynomial.coeff_map, hlc] at hcoeff
  change ((P.coeff d : ℤ) : ℚ) = (adamsLagrangeDenominator d k p : ℚ)⁻¹ at hcoeff
  have hDne : (adamsLagrangeDenominator d k p : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (adamsLagrangeDenominator_ne_zero d hk p)
  have hmulQ : ((P.coeff d * adamsLagrangeDenominator d k p : ℤ) : ℚ) = (1 : ℚ) := by
    push_cast
    rw [hcoeff, inv_mul_cancel₀ hDne]
  have hmulZ : P.coeff d * adamsLagrangeDenominator d k p = 1 :=
    Int.cast_injective (α := ℚ) (by simpa using hmulQ)
  have habs : (P.coeff d).natAbs * (adamsLagrangeDenominator d k p).natAbs = 1 := by
    rw [← Int.natAbs_mul, hmulZ]; rfl
  have h1 : (adamsLagrangeDenominator d k p).natAbs = 1 := Nat.eq_one_of_mul_eq_one_left habs
  have h2 := adamsLagrangeDenominator_natAbs_ge_two hd hk p
  omega

/-- **Wall 1 Non-Integrality of the Grothendieck–Riemann–Roch Factorial Factor**:
For every codimension `p ≥ 3`, the GRR factor `(-1)^{p - 1} / (p - 1)!` is NOT an integer
(note `(p - 1)! = 1` for `p ∈ {0, 1, 2}` and `(p - 1)! ≥ 2` starting precisely at codimension
`p = 3`, matching the first Atiyah–Hirzebruch integral Hodge counterexample codimension!). -/
theorem grrLeadingCoeff_not_integral {p : ℕ} (hp : 3 ≤ p) :
    ¬ ∃ n : ℤ, (n : ℚ) = grrLeadingCoeff p := by
  rintro ⟨n, hn⟩
  have hfac_ne : ((p - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  have hmulQ :
      ((n * ((p - 1).factorial : ℤ) : ℤ) : ℚ) = (((-1 : ℤ) ^ (p - 1) : ℤ) : ℚ) := by
    push_cast
    rw [hn, grrLeadingCoeff, div_mul_cancel₀ _ hfac_ne]
  have hmulZ : n * ((p - 1).factorial : ℤ) = (-1 : ℤ) ^ (p - 1) :=
    Int.cast_injective (α := ℚ) hmulQ
  have habs : n.natAbs * (p - 1).factorial = 1 := by
    have h1 := congrArg Int.natAbs hmulZ
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h1
    simpa using h1
  have hfac1 : (p - 1).factorial = 1 := Nat.eq_one_of_mul_eq_one_left habs
  have hfac2 : 2 ≤ (p - 1).factorial := by
    calc 2 = Nat.factorial 2 := by decide
      _ ≤ (p - 1).factorial := Nat.factorial_le (by omega)
  omega

/-- **WALL 1 STRUCTURAL OBSTRUCTION THEOREM (`chernCharacter_factorial_denominator_phenomenon`)**:
Explicitly proves on our Vandermonde–Adams and Grothendieck–Riemann–Roch formulas why the
`K₀^alg / K₀^top` rational Chern character equivalence strictly requires `ℚ`-coefficients
(respecting Atiyah–Hirzebruch torsion counterexamples over `ℤ` and NEVER falsely implying the
integral Hodge conjecture):
1. The exact Adams denominator `D_p = ∏_{j ≠ p} (2^p - 2^j)` is nonzero and clears all fractions
   in `adamsLagrangePoly d 2 p`,
2. For `d ≥ 2`, `|D_p| ≥ 2` (`¬ IsUnit D_p` in `ℤ`), so `adamsLagrangePoly d 2 p` CANNOT be
   defined over `ℤ[X]`,
3. The exact GRR factorial denominator `(p - 1)!` is nonzero and clears `grrLeadingCoeff p`,
4. For every `p ≥ 3`, `(p - 1)! ≥ 2`, so `grrLeadingCoeff p = (-1)^{p - 1} / (p - 1)!` is NOT
   integral! -/
theorem chernCharacter_factorial_denominator_phenomenon (d : ℕ) (p : Fin (d + 1)) :
    adamsLagrangeDenominator d 2 p ≠ 0 ∧
    (adamsLagrangeDenominator d 2 p : ℚ) • adamsLagrangePoly d 2 p =
      (adamsLagrangeNumPoly d 2 p).map (Int.castRingHom ℚ) ∧
    (2 ≤ d →
      2 ≤ (adamsLagrangeDenominator d 2 p).natAbs ∧
      ¬ IsUnit (adamsLagrangeDenominator d 2 p) ∧
      ¬ ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = adamsLagrangePoly d 2 p) ∧
    ((p.val - 1).factorial ≠ 0 ∧
      ((p.val - 1).factorial : ℚ) * grrLeadingCoeff p.val = (-1 : ℚ) ^ (p.val - 1)) ∧
    (3 ≤ p.val →
      2 ≤ (p.val - 1).factorial ∧
      ¬ ∃ n : ℤ, (n : ℚ) = grrLeadingCoeff p.val) := by
  refine ⟨adamsLagrangeDenominator_ne_zero d (le_rfl : 2 ≤ 2) p,
    adamsLagrangeDenominator_smul_poly d (le_rfl : 2 ≤ 2) p, ?_, ?_, ?_⟩
  · intro hd
    have hge2 := adamsLagrangeDenominator_natAbs_ge_two hd (le_rfl : 2 ≤ 2) p
    refine ⟨hge2, ?_, adamsLagrangePoly_not_integral hd (le_rfl : 2 ≤ 2) p⟩
    intro hu
    have h1 : (adamsLagrangeDenominator d 2 p).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    omega
  · refine ⟨Nat.factorial_ne_zero _, ?_⟩
    unfold grrLeadingCoeff
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro hp3
    refine ⟨?_, grrLeadingCoeff_not_integral hp3⟩
    calc 2 = Nat.factorial 2 := by decide
      _ ≤ (p.val - 1).factorial := Nat.factorial_le (by omega)

/-- Induced Adams operation on `TotalAlgebraicClasses d toSpecC`. -/
def totalAlgebraicAdamsOp {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    Module.End ℚ (TotalAlgebraicClasses d toSpecC) where
  toFun u :=
    ⟨cohomAdamsOp d toSpecC k u.val, by
      rw [mem_totalAlgebraicClasses_iff]
      intro p
      exact (canonicalAlgebraicClasses d toSpecC p.val).smul_mem ((k : ℚ) ^ p.val)
        ((mem_totalAlgebraicClasses_iff.mp u.prop) p)⟩
  map_add' u v := Subtype.ext (map_add (cohomAdamsOp d toSpecC k) u.val v.val)
  map_smul' q u := Subtype.ext (map_smul (cohomAdamsOp d toSpecC k) q u.val)

/-- Canonical homological-equivalence quotient model `K₀^alg / ker(ch) ≅ TotalAlgebraicClasses`
witnessing unconditional consistency and nonemptiness of `GrothendieckChernCharacterBridge` on
every smooth complex projective variety `X / Spec ℂ`. -/
def canonicalHomologicalChernBridge {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    GrothendieckChernCharacterBridge d toSpecC where
  K0Alg := TotalAlgebraicClasses d toSpecC
  ch := (TotalAlgebraicClasses d toSpecC).subtype
  adams := totalAlgebraicAdamsOp d toSpecC
  ch_adams _ _ _ := rfl
  adams_annihilator k _ := by
    apply LinearMap.ext; intro u
    apply Subtype.ext
    have hcomm : ∀ v : TotalAlgebraicClasses d toSpecC,
        (TotalAlgebraicClasses d toSpecC).subtype (totalAlgebraicAdamsOp d toSpecC k v) =
          cohomAdamsOp d toSpecC k ((TotalAlgebraicClasses d toSpecC).subtype v) :=
      fun _ ↦ rfl
    change (TotalAlgebraicClasses d toSpecC).subtype
        (Polynomial.aeval (totalAlgebraicAdamsOp d toSpecC k) (adamsAnnihilatorPoly d k) u) = 0
    rw [map_aeval_end_of_commute (TotalAlgebraicClasses d toSpecC).subtype
      (totalAlgebraicAdamsOp d toSpecC k) (cohomAdamsOp d toSpecC k) hcomm,
      cohomAdamsOp_annihilator d toSpecC k]
    rfl
  ch_mem_algebraic u p := (mem_totalAlgebraicClasses_iff.mp u.prop) p
  structureSheaf_leading_term p η hη := by
    let α := irreducibleCycleClass (d := d) (p := p.val) (toSpecC := toSpecC) η hη
    refine ⟨⟨totalCohomSingle d toSpecC p α, ?_⟩, 1, one_ne_zero, ?_, ?_⟩
    · rw [mem_totalAlgebraicClasses_iff]
      intro q
      rw [totalCohomSingle_apply]
      by_cases hqp : q = p
      · subst hqp
        rw [Pi.single_eq_same]
        refine ⟨singleCodimCycle η hη 1, ?_⟩
        rw [smoothProjective_canonicalCycleClassMap_single, one_smul]
      · rw [Pi.single_eq_of_ne hqp]
        exact Submodule.zero_mem _
    · intro q hq
      have hqp : q ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hq
      change totalCohomSingle d toSpecC p α q = 0
      rw [totalCohomSingle_apply, Pi.single_eq_of_ne hqp]
    · change totalCohomSingle d toSpecC p α p = (1 : ℚ) • α
      rw [totalCohomSingle_apply, Pi.single_eq_same, one_smul]

/-- Canonical homological-equivalence `TopologicalKTheoryBridge` pairing
`canonicalHomologicalChernBridge` with `TotalEvenRationalCohomology d toSpecC` (via `chTop = id`).
Witnesses unconditional nonemptiness of `TopologicalKTheoryBridge d toSpecC` across all smooth
complex projective varieties. -/
def canonicalHomologicalKTheoryBridge {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    TopologicalKTheoryBridge d toSpecC where
  algBridge := canonicalHomologicalChernBridge d toSpecC
  K0Top := TotalEvenRationalCohomology d toSpecC
  chTop := LinearEquiv.refl ℚ (TotalEvenRationalCohomology d toSpecC)
  forget := (TotalAlgebraicClasses d toSpecC).subtype
  chTop_comp_forget _ := rfl

/-- **GLOBAL CLAY MILLENNIUM `K`-THEORY LIFTING EQUIVALENCE (For Any Supplied Bridge Family)**:
Given ANY global family `bridge` of `TopologicalKTheoryBridge`s across all smooth complex
projective varieties `X / Spec ℂ`, the official `ClayMillenniumHodgeConjecture.{u}`
holds **IF AND ONLY IF** every topological Hodge `K`-class lifts to an algebraic `K₀^alg`-class
on every smooth complex projective variety! -/
theorem clayMillennium_iff_global_kTheory_hodgeLifting
    (bridge : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      TopologicalKTheoryBridge d toSpecC) :
    ClayMillenniumHodgeConjecture.{u} ↔
      ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
        TopologicalHodgeKClasses (bridge X d toSpecC) ≤
          LinearMap.range (bridge X d toSpecC).forget := by
  constructor
  · intro hClay X d toSpecC _ _
    exact (satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic
      (bridge X d toSpecC)).mp (hClay X d toSpecC)
  · intro hLift X d toSpecC _ _
    exact (satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic
      (bridge X d toSpecC)).mpr (hLift X d toSpecC)

/-- **ZERO-HYPOTHESIS GLOBAL CLAY MILLENNIUM `K`-THEORY EQUIVALENCE**:
The official zero-free-field `ClayMillenniumHodgeConjecture.{u}` holds **IF AND ONLY IF** for
every smooth complex projective variety `X / Spec ℂ` and every `TopologicalKTheoryBridge` `T` on
`X`, every topological Hodge `K`-class lifts to `im(T.forget)`. -/
theorem clayMillennium_iff_forall_kTheory_bridge_hodgeLifting :
    ClayMillenniumHodgeConjecture.{u} ↔
      ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
        (T : TopologicalKTheoryBridge d toSpecC),
        TopologicalHodgeKClasses T ≤ LinearMap.range T.forget := by
  constructor
  · intro hClay X d toSpecC _ _ T
    exact (satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic T).mp
      (hClay X d toSpecC)
  · intro hAll X d toSpecC _ _
    exact (satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic
      (canonicalHomologicalKTheoryBridge d toSpecC)).mpr
      (hAll X d toSpecC (canonicalHomologicalKTheoryBridge d toSpecC))

/-- **ZERO-HYPOTHESIS GLOBAL CLAY MILLENNIUM CHERN CHARACTER EQUIVALENCE**:
`ClayMillenniumHodgeConjecture.{u}` holds **IF AND ONLY IF** for every smooth complex projective
variety `X / Spec ℂ` and every `GrothendieckChernCharacterBridge` `B` on `X`, the rational Chern
character covers `TotalHodgeClasses d toSpecC`. -/
theorem clayMillennium_iff_global_chernCharacter_covers_hodge :
    ClayMillenniumHodgeConjecture.{u} ↔
      ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
        (B : GrothendieckChernCharacterBridge d toSpecC),
        TotalHodgeClasses d toSpecC ≤ LinearMap.range B.ch := by
  constructor
  · intro hClay X d toSpecC _ _ B
    exact (satisfiesClayHodgeConjecture_iff_chernCharacter_covers_hodge B).mp (hClay X d toSpecC)
  · intro hAll X d toSpecC _ _
    exact (satisfiesClayHodgeConjecture_iff_chernCharacter_covers_hodge
      (canonicalHomologicalChernBridge d toSpecC)).mpr
      (hAll X d toSpecC (canonicalHomologicalChernBridge d toSpecC))

/-- **Unconditional Verification on All Complex Projective Spaces `ℙ^N_ℂ`**:
For every `N : ℕ` and every `TopologicalKTheoryBridge` `T` on `ℙ^N_ℂ`, EVERY topological Hodge
`K`-class lifts to an algebraic `K₀^alg`-class! -/
theorem projSpace_topologicalHodgeK_lifts_to_algebraic (N : ℕ)
    (T : TopologicalKTheoryBridge (d := N) (projSpaceToSpecC.{u} N)) :
    TopologicalHodgeKClasses T ≤ LinearMap.range T.forget :=
  (satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic T).mp
    (satisfiesClayHodgeConjecture_projSpace.{u} N)

/-- **Unconditional `K`-Theory Hodge Lifting for EVERY Smooth Projective Variety of `d ≤ 3`**:
Combining `satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic` with Phase 26B's
unconditional `clayHodgeConjecture_of_dim_le_three_unconditional`, EVERY smooth projective point,
curve, surface, and threefold (`d ≤ 3`) lifts EVERY topological Hodge `K`-class to `K₀^alg`! -/
theorem dimLeThree_topologicalHodgeK_lifts_to_algebraic {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hd : d ≤ 3) (T : TopologicalKTheoryBridge d toSpecC) :
    TopologicalHodgeKClasses T ≤ LinearMap.range T.forget :=
  (satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic T).mp
    (clayHodgeConjecture_of_dim_le_three_unconditional d toSpecC hd)

/-- **Unconditional `d ≥ 4` Lower Bound for Any `K`-Theory Lifting Obstruction**:
Any smooth projective variety `X` carrying a nonzero `HolomorphicBundleDeformationObstruction` on
some topological Hodge `K`-class MUST have complex dimension `d ≥ 4` and fail the Clay Hodge
Conjecture in an intermediate codimension `2 ≤ p ≤ d - 2`! -/
theorem kTheory_lifting_obstruction_forces_dim_ge_four {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {T : TopologicalKTheoryBridge d toSpecC}
    (O : HolomorphicBundleDeformationObstruction T)
    (v : TopologicalHodgeKClasses T) (hne : O.obs v ≠ 0) :
    4 ≤ d ∧ ∃ p : ℕ, 2 ≤ p ∧ p + 2 ≤ d ∧ ¬ SatisfiesClayHodgeConjectureAt d toSpecC p :=
  clay_counterexample_must_have_dim_ge_four_unconditional d toSpecC
    (counterexample_via_kTheory_lifting_obstruction O v hne).1

/-- **Lübke–Bogomolov Discriminant Vanishing for Primitive Fourfold Classes (Virtual-Bundle
Necessity)**:
On ANY smooth projective fourfold `X` (`d = 4`) with projective embedding `e`, if a bundle has
`c₁ = 0` and `c₂ = -γ` for a primitive middle class `γ ∈ P⁴(X, ℚ)`, then the Bogomolov–Gieseker
discriminant `(2r • c₂ - (r - 1) • (c₁ ⌣ c₁)) ⌣ H²` vanishes identically in `H⁸(X, ℚ)`!
(By Lübke–Bogomolov / Donaldson–Uhlenbeck–Yau, a single `c₁ = 0` slope-polystable bundle would
therefore be forced flat with `c₂ = 0`, explaining why genuine virtual differences
`[E] - [F] ∈ K₀^alg(X)_ℚ` are strictly required to realize nonzero primitive fourfold Hodge
classes.) -/
theorem fourfold_bogomolovDiscriminant_primitive_eq_zero {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (r : ℚ)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4)) :
    let c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 2 := 0
    let c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4 := -γ
    let H2 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4 :=
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 2 2
        e.hyperplaneClass e.hyperplaneClass
    let Δ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4 :=
      (2 * r) • c₂ - (r - 1) •
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 2 2 c₁ c₁
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 4 4 Δ H2 = 0 := by
  intro c₁ c₂ H2 Δ
  have hprim : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 4 2
      γ e.hyperplaneClass = 0 := by
    have h0 : e.canonicalLefschetzOpGeneral 4 γ = 0 := by
      change e.canonicalLefschetzPowGeneral 4 (4 - 4 + 1) γ = 0 at hγ
      simpa [ProjectiveEmbedding.canonicalLefschetzPowGeneral] using hγ
    exact h0
  have hγH2 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 4 4 γ H2 = 0 := by
    dsimp only [H2]
    rw [← smoothProjective_cup_assoc (d := 4) (toSpecC := toSpecC) γ e.hyperplaneClass
      e.hyperplaneClass, hprim, map_zero, LinearMap.zero_apply, map_zero]
  dsimp only [Δ, c₁, c₂]
  rw [map_zero, smul_zero, sub_zero, smul_neg, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, hγH2, smul_zero, neg_zero]

end WallOneDenominatorsAndGlobalEquiv

end HodgeConjecture.Research
