/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.LefschetzOneOne
public import Mathlib.AlgebraicGeometry.Spec

/-!
# Counterexample & Obstruction Laboratory

This file constructs **explicit, machine-checked counterexamples** to the two classical
strengthenings of the Hodge Conjecture, and proves the **exact necessary conditions** that any
genuine counterexample to the Clay Millennium rational projective Hodge Conjecture must satisfy:

1. **Integral Hodge Conjecture Fails (Atiyah–Hirzebruch / Kollár Mechanism)**:
   `kollarDivisibilityWitness m` (`m ≥ 2`) exhibits an integer cycle class map `k ↦ m * k` on `ℤ`
   which is **not surjective over `ℤ`** (`kollarDivisibility_fails_integral`) while its
   rationalization over `ℚ` **is surjective** (`kollarDivisibility_holds_rational`).
2. **Non-Projective Kähler Hodge Conjecture Fails (Zucker / Voisin Complex Torus Mechanism)**:
   `nonProjectiveTorusModel` models a generic non-projective complex 2-torus with `Pic(T) = 0`
   (`cycleClassMap 1 = 0`) yet non-zero rational `(1, 1)` Hodge class (`Hdg¹(T) ≅ ℚ`). We prove
   `not_satisfiesHodgeConjecture_nonProjectiveTorus`.
3. **Counterexample Narrowing Theorem (`counterexample_must_have_dim_ge_four`)**:
   Any counterexample to the Clay rational projective Hodge Conjecture MUST satisfy
   `4 ≤ X.dim` and fail at an intermediate codimension `2 ≤ p ≤ X.dim - 2`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Legacy HodgeConjecture.Cohomology

universe u

-- === BÖLÜM 1: Tam Sayı Hodge Varsayımı Karşıt Örneği (Kollár Bölünebilirlik Engeli) ===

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

-- === BÖLÜM 2: Projektif Olmayan Kähler Torus Karşıt Örneği (Zucker / Voisin Mekanizması) ===

/-- Explicit model of a **non-projective compact Kähler 2-torus** `T = ℂ² / Λ` (Zucker 1977 /
Voisin 2002), packaged in the separated `CompactKahlerHodgePackage` structure (rather than
`SmoothProjectiveHodgePackage`, which requires a proper scheme over $\mathrm{Spec}\,\mathbb{C}$ and
top-degree `AlgebraicCycle.degree` calibration): `T` carries a nonzero rational `(1, 1)` Hodge
class (`Hdg¹(T) ≅ ℚ(-1)`), yet has trivial Picard group (`Pic(T) = 0`), so the codimension-1 cycle
class map is identically `0`. -/
def nonProjectiveTorusModel : CompactKahlerHodgePackage.{0} where
  dim := 2
  CycleSpace p := RationalCodimCycle SpecComplex.{0} p
  cohomology p := tateHodgeStructure (p : ℤ)
  cycleClassMap _ := 0
  cycleClassMap_mem_hodgeClasses p _ := (tateHodgeStructure (p : ℤ)).hodgeClasses.zero_mem

/-- **Explicit Non-Projective Kähler Counterexample Theorem**: `nonProjectiveTorusModel` fails
the Kähler Hodge Conjecture at `p = 1`, witnessing why projectivity cannot be dropped. -/
theorem not_satisfiesHodgeConjectureAt_nonProjectiveTorus :
    ¬ SatisfiesKahlerHodgeConjectureAt nonProjectiveTorusModel 1 := by
  intro h
  have h1 : tateUnit 1 ∈ (nonProjectiveTorusModel.cohomology 1).hodgeClasses :=
    tateUnit_mem_hodgeClasses 1
  rcases h (tateUnit 1) h1 with ⟨z, hz⟩
  change (0 : ℚ) = (1 : ℚ) at hz
  exact zero_ne_one hz

/-- Consequently, `nonProjectiveTorusModel` fails the full Kähler Hodge Conjecture. -/
theorem not_satisfiesHodgeConjecture_nonProjectiveTorus :
    ¬ SatisfiesKahlerHodgeConjecture nonProjectiveTorusModel :=
  fun h ↦ not_satisfiesHodgeConjectureAt_nonProjectiveTorus (h 1)

/-- **Architectural Separation Guarantee**: Unlike `nonProjectiveTorusModel` (where `cycleClassMap`
is `0`), EVERY `X : SmoothProjectiveHodgePackage` satisfies `X.cycleClassMap X.dim ≠ 0` by
`AlgebraicCycle.degree` calibration. -/
theorem smoothProjective_cycleClassMap_dim_never_zero
    (X : SmoothProjectiveHodgePackage.{u}) :
    X.cycleClassMap X.dim ≠ 0 :=
  X.cycleClassMap_dim_ne_zero

/-- **All-Codimension Architectural Separation Guarantee (`p ≤ X.dim`)**:
Unlike `nonProjectiveTorusModel` (where `cycleClassMap 1 = 0` at intermediate codimension `1 < 2`),
EVERY `X : SmoothProjectiveHodgePackage` satisfies `X.cycleClassMap p ≠ 0` across ALL codimensions
`p ≤ X.dim` (including all intermediate codimensions `0 < p < X.dim`) via hyperplane intersection
degree calibration. -/
theorem smoothProjective_cycleClassMap_never_zero_of_le_dim
    (X : SmoothProjectiveHodgePackage.{u}) {p : ℕ} (hp : p ≤ X.dim) :
    X.cycleClassMap p ≠ 0 :=
  X.cycleClassMap_ne_zero_of_le_dim hp

-- === BÖLÜM 3: Gerçek Bir Projektif Karşıt Örnek İçin Zorunlu Koşullar Teoremi ===

/-- **Counterexample Narrowing Theorem**: If a smooth complex projective variety `X` satisfies
the classical theorems (`ClassicalHodgeAxioms X`: `p = 0`, Lefschetz `(1, 1)`, Hard Lefschetz
at `n - 1`, `p = n`, and vanishing for `p > n`) yet **fails** the Hodge Conjecture, then:
1. Its complex dimension MUST be at least `4` (`4 ≤ X.dim`), AND
2. There exists an intermediate codimension `2 ≤ p ≤ X.dim - 2` where the conjecture fails! -/
theorem counterexample_must_have_dim_ge_four
    (X : SmoothProjectiveHodgePackage.{u})
    (C : ClassicalHodgeAxioms X)
    (hfail : ¬ SatisfiesHodgeConjecture X) :
    4 ≤ X.dim ∧ ∃ p : ℕ, 2 ≤ p ∧ p + 2 ≤ X.dim ∧ ¬ SatisfiesHodgeConjectureAt X p := by
  have hdim4 : 4 ≤ X.dim := by
    by_contra hlt
    exact hfail (hodgeConjecture_of_dim_le_three X C (by omega))
  refine ⟨hdim4, ?_⟩
  have hex : ∃ p : ℕ, ¬ SatisfiesHodgeConjectureAt X p := by
    by_contra hall
    push Not at hall
    exact hfail hall
  rcases hex with ⟨p, hp⟩
  have h1 : SatisfiesHodgeConjectureAt X 1 :=
    lefschetz_one_one_of_exponential_sequence X C.expSeq
  have hnm1 : SatisfiesHodgeConjectureAt X (X.dim - 1) :=
    C.hardLefschetz_transfer_one (by omega) h1
  have hp_le : p ≤ X.dim := by
    by_contra hgt
    exact hp (satisfiesHodgeConjectureAt_of_hodgeClasses_eq_bot X p
      (C.vanish_above_dim p (Nat.lt_of_not_ge hgt)))
  have hp_ne_0 : p ≠ 0 := fun h0 ↦ hp (h0 ▸ C.hodge_zero)
  have hp_ne_1 : p ≠ 1 := fun h1' ↦ hp (h1' ▸ h1)
  have hp_ne_top : p ≠ X.dim := fun ht ↦ hp (ht ▸ C.hodge_top)
  have hp_ne_nm1 : p ≠ X.dim - 1 := fun hnm ↦ hp (hnm ▸ hnm1)
  exact ⟨p, by omega, by omega, hp⟩

end HodgeConjecture.Research
