/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.KnownCases

/-!
# Zero-Free-Field Lefschetz `(1, 1)` Theorem and Dimension `≤ 3` Reduction

This module provides cohomology-layer entrypoints and companion equivalences for the official
zero-free-field Lefschetz `(1, 1)` theorem (`ClayExponentialSequencePackage`,
`clay_lefschetz_one_one_of_exponential_sequence`) and the Dimension `≤ 3` theorem
(`ClayClassicalHodgeAxioms`, `clayHodgeConjecture_of_dim_le_three`) proved in
`Statement/ClayHodgeConjecture.lean`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Statement
  HodgeConjecture.Research

universe u

-- === BÖLÜM 1: Sıfır-Serbest-Alanlı Lefschetz (1, 1) ve Boyut ≤ 3 Teoremleri ===

/-- Zero-free-field Lefschetz `(1, 1)` algebraic-classes equality from an exponential sequence
package: `im(cl_1) = Hdg¹(X)`. -/
theorem clay_lefschetz_one_one_algebraicClasses_eq {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (E : ClayExponentialSequencePackage d toSpecC) :
    canonicalAlgebraicClasses d toSpecC 1 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 1).hodgeClasses :=
  (satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq d toSpecC 1).mp
    (clay_lefschetz_one_one_of_exponential_sequence d toSpecC E)

/-- Zero-free-field Dimension `≤ 3` Hodge Conjecture in surjectivity form: every smooth complex
projective variety of dimension `d ≤ 3` equipped with `ClayClassicalHodgeAxioms` has surjective
canonical cycle class map `Z^p(X)_ℚ ↠ Hdg^p(X)` at every codimension `p`. -/
theorem clay_dim_le_three_cycleClass_surjective {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (C : ClayClassicalHodgeAxioms d toSpecC) (hdim : d ≤ 3) (p : ℕ) :
    Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  (satisfiesClayHodgeConjectureAt_iff_surjective d toSpecC p).mp
    (clayHodgeConjecture_of_dim_le_three d toSpecC C hdim p)

end HodgeConjecture.Cohomology
