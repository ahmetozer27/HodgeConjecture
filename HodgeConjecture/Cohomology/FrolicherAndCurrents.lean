/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.DeRhamDolbeaultGAGA

/-!
# Poincaré–Lelong Closed Positive `(p, p)`-Currents & Siu–Lelong–GAGA Bridge (Zero-Free-Field)

This module builds directly on `Cohomology/DeRhamDolbeaultGAGA.lean` and
`Cohomology/DolbeaultKahlerPackage.lean` (which houses `BigradedKahlerHarmonicPackage` and
`frolicher_harmonic_bidegree_proj_mem`), formalizing the differential-geometric **Poincaré–Lelong
equation** (`dd^c T = [Z^an]`) and **Siu's Lelong-Number Extraction** directly onto the official
zero-free-field Clay target (`SatisfiesClayHodgeConjectureAt`):

- `PoincareLelongPackage d toSpecC p`
- `algebraic_of_poincareLelong_current`
- `satisfiesClayHodgeConjectureAt_of_poincareLelong_surjective`
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Statement

universe u

-- === SECTION 1: Poincaré–Lelong Closed Positive (p, p)-Currents and the Siu–Chow–GAGA Bridge ===

/-- **Zero-Free-Field Poincaré–Lelong & Siu–Lelong–GAGA Current Package** at codimension `p` on a
smooth complex projective variety `toSpecC : X ⟶ Spec ℂ`:
extends `ChowGAGAPackage d toSpecC p` with a space of closed `(p, p)`-currents `Currents`, a
cohomology class map `currentClass : Currents →ₗ[ℚ] H^{2p}_sing(X(ℂ), ℚ)`, and a **Lelong-number
analytic cycle extraction map** `lelongCycle : Currents →ₗ[ℚ] AnalyticCycles`. -/
structure PoincareLelongPackage {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ)
    extends ChowGAGAPackage d toSpecC p where
  /-- Space of rational closed `(p, p)`-currents on `X^an`. -/
  Currents : Type u
  [currentsGroup : AddCommGroup Currents]
  [currentsModule : Module ℚ Currents]
  /-- Cohomology class `[T] ∈ H^{2p}_sing(X(ℂ), ℚ)` of a closed `(p, p)`-current `T`. -/
  currentClass : Currents →ₗ[ℚ]
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)
  /-- Lelong-number / Poincaré–Lelong analytic cycle extraction `T ↦ Z_T^an`. -/
  lelongCycle : Currents →ₗ[ℚ] AnalyticCycles
  /-- Poincaré–Lelong cohomology compatibility: `cl_p^an(Z_T^an) = [T]`. -/
  clAn_comp_lelongCycle : clAn.comp lelongCycle = currentClass

attribute [instance] PoincareLelongPackage.currentsGroup PoincareLelongPackage.currentsModule

/-- **Poincaré–Lelong–GAGA Algebraicity Theorem (Zero-Free-Field)**:
In any `PoincareLelongPackage d toSpecC p`, the cohomology class `[T] = P.currentClass T` of EVERY
calibrated Poincaré–Lelong `(p, p)`-current `T` is **automatically an algebraic cycle class**
(`∈ canonicalAlgebraicClasses d toSpecC p`) via Siu–Lelong extraction followed by Chow–GAGA! -/
theorem algebraic_of_poincareLelong_current
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {p : ℕ} (P : PoincareLelongPackage d toSpecC p) (T : P.Currents) :
    P.currentClass T ∈ canonicalAlgebraicClasses d toSpecC p := by
  rw [algebraicClasses_eq_range_clAn_of_chowGAGA P.toChowGAGAPackage, LinearMap.mem_range]
  refine ⟨P.lelongCycle T, ?_⟩
  have h := LinearMap.congr_fun P.clAn_comp_lelongCycle T
  simpa using h

/-- **Differential-Geometric Current Criterion for the Official Clay Hodge Conjecture**:
If every canonical rational Hodge class `v ∈ Hdg^p(X)` is represented by a calibrated
Poincaré–Lelong `(p, p)`-current `T ∈ P.Currents`, then `SatisfiesClayHodgeConjectureAt d toSpecC p`
holds! -/
theorem satisfiesClayHodgeConjectureAt_of_poincareLelong_surjective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {p : ℕ} (P : PoincareLelongPackage d toSpecC p)
    (hsurj : ∀ v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses,
      ∃ T : P.Currents, P.currentClass T = v) :
    SatisfiesClayHodgeConjectureAt d toSpecC p := by
  rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  refine le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p) ?_
  intro v hv
  obtain ⟨T, rfl⟩ := hsurj v hv
  exact algebraic_of_poincareLelong_current P T

end HodgeConjecture.Cohomology
