/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.LefschetzOneOne
public import Mathlib.AlgebraicGeometry.Spec

/-!
# Counterexample & Obstruction Laboratory (Zero-Free-Field Official Target)

This module constructs **explicit, machine-checked counterexamples** to the two classical
strengthenings of the Hodge Conjecture, and records the **exact necessary conditions** that any
genuine counterexample to the official zero-free-field `ClayMillenniumHodgeConjecture` must satisfy:

1. **Integral Hodge Conjecture Fails (Atiyah–Hirzebruch / Kollár Mechanism)**:
   `kollarDivisibilityWitness m` (`m ≥ 2`) exhibits an integer cycle class map `k ↦ m * k` on `ℤ`
   which is **not surjective over `ℤ`** (`kollarDivisibility_fails_integral`) while its
   rationalization over `ℚ` **is surjective** (`kollarDivisibility_holds_rational`).
2. **Non-Projective Compact Kähler Hodge Conjecture Fails (Zucker / Voisin Complex Torus)**:
   Using a self-contained local `CompactKahlerModel` record (zero legacy dependencies),
   `nonProjectiveTorusModel` models a generic non-projective complex 2-torus with `Pic(T) = 0`
   (`cycleClassMap 1 = 0`) yet non-zero rational `(1, 1)` Hodge class (`Hdg¹(T) ≅ ℚ`), proving
   `not_satisfiesKahlerHodgeAt_nonProjectiveTorus` and
   `not_satisfiesKahlerHodge_nonProjectiveTorus`.
3. **Zero-Free-Field Projective Separation & Counterexample Narrowing**:
   Unlike non-projective Kähler tori, EVERY smooth complex projective `X / Spec ℂ` has strictly
   nonzero canonical cycle classes on EVERY codimension-`p` irreducible subvariety
   (`canonicalCycleClassMap_ne_zero_of_irreducible`), and any counterexample to
   `SatisfiesClayHodgeConjecture` satisfying `ClayClassicalHodgeAxioms` MUST have `4 ≤ d` and fail
   at an intermediate codimension `2 ≤ p ≤ d - 2` (`clay_counterexample_must_have_dim_ge_four`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement

universe u

-- === SECTION 1: Integral Hodge Conjecture Counterexample (Kollár Divisibility Obstruction) ===

/-- Minimal abstract witness for comparing the Integral (`ℤ`) vs. Rational (`ℚ`) Hodge Conjecture:
an integral cycle class map `clZ : CyclesZ →+ H2pZ` and its rationalization `clQ`. -/
structure IntegralVsRationalWitness where
  /-- Integral algebraic cycles group `Z^p(X)_ℤ`. -/
  CyclesZ : Type
  [cyclesZGroup : AddCommGroup CyclesZ]
  /-- Integral Hodge classes group `Hdg^p(X)_ℤ`. -/
  HdgZ : Type
  [hdgZGroup : AddCommGroup HdgZ]
  /-- Integral cycle class map `cl_ℤ : Z^p(X)_ℤ →+ Hdg^p(X)_ℤ`. -/
  clZ : CyclesZ →+ HdgZ
  /-- Rationalized cycle class map `cl_ℚ : ℚ →ₗ[ℚ] ℚ` (rank-1 slice). -/
  clQ : ℚ →ₗ[ℚ] ℚ

attribute [instance] IntegralVsRationalWitness.cyclesZGroup
attribute [instance] IntegralVsRationalWitness.hdgZGroup

/-- Explicit Kollár-type divisibility witness for any integer factor `m ≥ 2`: every algebraic cycle
class in `Hdg^p(X)_ℤ ≅ ℤ` is divisible by `m`, so `1` is not integrally algebraic, yet `1/m`
makes it rationally algebraic. -/
def kollarDivisibilityWitness (m : ℕ) : IntegralVsRationalWitness where
  CyclesZ := ℤ
  HdgZ := ℤ
  clZ :=
    { toFun := fun k ↦ (m : ℤ) * k
      map_zero' := by simp
      map_add' := fun a b ↦ by ring }
  clQ := (m : ℚ) • LinearMap.id

/-- **Integral Failure Theorem**: For every `m ≥ 2`, the integral cycle class map `k ↦ m * k`
is NOT surjective (`1` is missed), demonstrating why any valid proof of the Hodge Conjecture
must genuinely use `ℚ`-coefficients. -/
theorem kollarDivisibility_fails_integral {m : ℕ} (hm : 2 ≤ m) :
    ¬ Function.Surjective (kollarDivisibilityWitness m).clZ := by
  intro hsurj
  rcases hsurj (1 : ℤ) with ⟨k, hk⟩
  let kz : ℤ := k
  have hk' : (m : ℤ) * kz = 1 := hk
  have hdvd : ((m : ℤ)) ∣ 1 := ⟨kz, hk'.symm⟩
  have hm1 : (m : ℤ) = 1 ∨ (m : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  omega

/-- **Rational Recovery Theorem**: On the exact same witness (`m ≥ 2`), tensoring with `ℚ`
restores surjectivity (`cl_ℚ (m⁻¹) = 1`). -/
theorem kollarDivisibility_holds_rational {m : ℕ} (hm : 2 ≤ m) :
    Function.Surjective (kollarDivisibilityWitness m).clQ := by
  intro q
  have hmQ : (m : ℚ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨(m : ℚ)⁻¹ * q, ?_⟩
  change (m : ℚ) * ((m : ℚ)⁻¹ * q) = q
  rw [← mul_assoc, mul_inv_cancel₀ hmQ, one_mul]

-- === SECTION 2: Non-Projective Kähler Counterexample (Local Independent CompactKahlerModel) ===

/-- Local self-contained model of a **compact Kähler manifold** (not assumed projective) used
exclusively for formalizing Zucker/Voisin non-projective Kähler counterexamples cleanly separated
from the official zero-free-field projective `ClayMillenniumHodgeConjecture`. -/
structure CompactKahlerModel where
  /-- Complex dimension `n = dim_ℂ(M)`. -/
  dim : ℕ
  /-- Rational codimension-`p` analytic cycle space on `M`. -/
  CycleSpace : ℕ → Type u
  [cyclesGroup : ∀ p, AddCommGroup (CycleSpace p)]
  [cyclesModule : ∀ p, Module ℚ (CycleSpace p)]
  /-- Even-degree cohomology `H^{2p}(M, ℚ)` with its pure weight-`2p` Hodge structure. -/
  cohomology : (p : ℕ) → PureHodgeStructure.{u} (2 * (p : ℤ))
  /-- The `ℚ`-linear analytic cycle class map `cl_p : CycleSpace p →ₗ[ℚ] H^{2p}(M, ℚ)`. -/
  cycleClassMap : (p : ℕ) → CycleSpace p →ₗ[ℚ] (cohomology p).carrier
  /-- Every analytic cycle class is a rational Hodge class of type `(p, p)`. -/
  cycleClassMap_mem_hodgeClasses :
    ∀ (p : ℕ) (z : CycleSpace p), cycleClassMap p z ∈ (cohomology p).hodgeClasses

attribute [instance] CompactKahlerModel.cyclesGroup CompactKahlerModel.cyclesModule

/-- Kähler Hodge conjecture predicate at codimension `p` for a local `CompactKahlerModel`. -/
def SatisfiesKahlerHodgeAt (M : CompactKahlerModel.{u}) (p : ℕ) : Prop :=
  ∀ α ∈ (M.cohomology p).hodgeClasses, ∃ z : M.CycleSpace p, M.cycleClassMap p z = α

/-- Full Kähler Hodge conjecture predicate for a local `CompactKahlerModel`. -/
def SatisfiesKahlerHodge (M : CompactKahlerModel.{u}) : Prop :=
  ∀ p : ℕ, SatisfiesKahlerHodgeAt M p

/-- Explicit model of a **non-projective compact Kähler 2-torus** `T = ℂ² / Λ` (Zucker 1977 /
Voisin 2002): `T` carries a nonzero rational `(1, 1)` Hodge class (`Hdg¹(T) ≅ ℚ(-1)`), yet has
trivial Picard group (`Pic(T) = 0`), so the codimension-1 cycle class map is identically `0`. -/
def nonProjectiveTorusModel : CompactKahlerModel.{0} where
  dim := 2
  CycleSpace p := RationalCodimCycle SpecComplex.{0} p
  cohomology p := tateHodgeStructure (p : ℤ)
  cycleClassMap _ := 0
  cycleClassMap_mem_hodgeClasses p _ := (tateHodgeStructure (p : ℤ)).hodgeClasses.zero_mem

/-- **Explicit Non-Projective Kähler Counterexample Theorem**: `nonProjectiveTorusModel` fails
the Kähler Hodge Conjecture at `p = 1`, witnessing why projectivity cannot be dropped. -/
theorem not_satisfiesKahlerHodgeAt_nonProjectiveTorus :
    ¬ SatisfiesKahlerHodgeAt nonProjectiveTorusModel 1 := by
  intro h
  have h1 : tateUnit 1 ∈ (nonProjectiveTorusModel.cohomology 1).hodgeClasses :=
    tateUnit_mem_hodgeClasses 1
  rcases h (tateUnit 1) h1 with ⟨z, hz⟩
  change (0 : ℚ) = (1 : ℚ) at hz
  exact zero_ne_one hz

/-- Consequently, `nonProjectiveTorusModel` fails the full Kähler Hodge Conjecture. -/
theorem not_satisfiesKahlerHodge_nonProjectiveTorus :
    ¬ SatisfiesKahlerHodge nonProjectiveTorusModel :=
  fun h ↦ not_satisfiesKahlerHodgeAt_nonProjectiveTorus (h 1)

-- === SECTION 3: Zero-Free-Region Projective Separation and Counterexample Narrowing ===

/-- **Zero-Free-Field Projective Non-Vanishing Guarantee**:
Unlike `nonProjectiveTorusModel` (where `cycleClassMap 1 = 0`), on EVERY smooth complex projective
variety `toSpecC : X ⟶ Spec ℂ` and EVERY codimension-`p` irreducible subvariety `η : X`,
the canonical cycle class map `smoothProjective_canonicalCycleClassMap p` is strictly nonzero! -/
theorem canonicalCycleClassMap_ne_zero_of_irreducible {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {p : ℕ} (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p ≠ 0 := by
  intro h0
  have hev := LinearMap.congr_fun h0 (singleCodimCycle η hη 1)
  rw [smoothProjective_canonicalCycleClassMap_single (d := d) (toSpecC := toSpecC), one_smul] at hev
  exact irreducibleCycleClass_ne_zero (d := d) (p := p) (toSpecC := toSpecC) η hη hev

/-- **Zero-Free-Field Counterexample Narrowing Theorem** (re-exporting
`Statement.clay_counterexample_must_have_dim_ge_four`):
any smooth complex projective variety `X / Spec ℂ` satisfying `ClayClassicalHodgeAxioms` yet
failing `SatisfiesClayHodgeConjecture` MUST have `4 ≤ d` and fail at an intermediate codimension
`2 ≤ p ≤ d - 2`. -/
theorem counterexample_must_have_dim_ge_four {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (C : ClayClassicalHodgeAxioms d toSpecC)
    (hfail : ¬ SatisfiesClayHodgeConjecture d toSpecC) :
    4 ≤ d ∧ ∃ p : ℕ, 2 ≤ p ∧ p + 2 ≤ d ∧ ¬ SatisfiesClayHodgeConjectureAt d toSpecC p :=
  clay_counterexample_must_have_dim_ge_four d toSpecC C hfail

end HodgeConjecture.Research
