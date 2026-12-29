/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.DeRhamDolbeaultGAGA
public import HodgeConjecture.Research.WeilSixfoldSymplecticCayley
public import HodgeConjecture.Research.NovelCandidates

/-!
# Track 1 & Track 2: Weil Sixfold Dichotomy, Single-Witness GAGA & Obstructions (Zero-Free-Field)

This file builds the codimension-`3` resolution and obstruction engine for **Weil-type abelian
sixfolds (`g = 6`, `p = 3`, arbitrary discriminant `d > 0`)** directly on the official
zero-free-field Clay target (`SatisfiesClayHodgeConjectureAt` / `ClayHodgeDefect`):

1. `satisfiesClayHodgeConjectureAt_three_iff_weilSixfold_algebraic`
2. `satisfiesClayHodgeConjectureAt_three_of_single_weil_witness`
3. `satisfiesClayHodgeConjectureAt_three_of_single_analytic_weil_witness`
4. `sixfold_and_fourfold_algebraic_of_single_analytic_weil_witness`
5. `weilSixfold_defect_ge_two_of_single_griffiths_obstruction`
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement

universe u

-- === SECTION 1: Exact Equivalence Theorem for Lefschetz Ring vs. Weil Space on Abelian 6-Folds ===

/-- **Abelian Sixfold Moonen–Zarhin Dichotomy Theorem (`p = 3`, Zero-Free-Field)**:
Suppose canonical `Hdg³(X₆) = Lef³(X₆) ⊔ W_K(X₆)` with `Lef³(X₆) ≤ canonicalAlgebraicClasses`.
Then `SatisfiesClayHodgeConjectureAt d6 toSpec6 3` holds **if and only if**
`W_K(X₆) ≤ canonicalAlgebraicClasses d6 toSpec6 3`! -/
theorem satisfiesClayHodgeConjectureAt_three_iff_weilSixfold_algebraic
    {X6 : Scheme.{u}} (d6 : ℕ) (toSpec6 : X6 ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d6 toSpec6] [IsProjectiveOverSpecC toSpec6]
    (Lef3 WeilSpace : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hLef_alg : Lef3 ≤ canonicalAlgebraicClasses d6 toSpec6 3)
    (hdecomp : (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
      (toSpecC := toSpec6) 3).hodgeClasses = Lef3 ⊔ WeilSpace) :
    SatisfiesClayHodgeConjectureAt d6 toSpec6 3 ↔
      WeilSpace ≤ canonicalAlgebraicClasses d6 toSpec6 3 := by
  rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  constructor
  · intro heq
    rw [heq, hdecomp]
    exact le_sup_right
  · intro hWeil_alg
    refine le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d6 toSpec6 3) ?_
    rw [hdecomp]
    exact sup_le hLef_alg hWeil_alg

-- === SECTION 2: Single-Witness (Algebraic or Chow–GAGA Analytic) 6-Fold Collapse Theorem ===

/-- **Weil Sixfold Single Algebraic Witness Collapse Theorem (Zero-Free-Field)**:
If the exceptional Weil subspace `WeilSpace ≤ Hdg³(X₆)` is irreducible under a symmetry action `A`,
exhibiting **a single nonzero algebraic class `w₀ ∈ WeilSpace`** forces
`SatisfiesClayHodgeConjectureAt d6 toSpec6 3`! -/
theorem satisfiesClayHodgeConjectureAt_three_of_single_weil_witness
    {X6 : Scheme.{u}} {d6 : ℕ} {toSpec6 : X6 ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d6 toSpec6] [IsProjectiveOverSpecC toSpec6] {I : Type*}
    (A : HodgeSymmetryAction I d6 toSpec6 3)
    (Lef3 WeilSpace : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hLef_alg : Lef3 ≤ canonicalAlgebraicClasses d6 toSpec6 3)
    (hdecomp : (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
      (toSpecC := toSpec6) 3).hodgeClasses = Lef3 ⊔ WeilSpace)
    (hIrr : A.IsIrreducible WeilSpace)
    {w₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6}
    (hw₀_weil : w₀ ∈ WeilSpace) (hw₀_ne : w₀ ≠ 0)
    (hw₀_alg : w₀ ∈ canonicalAlgebraicClasses d6 toSpec6 3) :
    SatisfiesClayHodgeConjectureAt d6 toSpec6 3 := by
  rw [satisfiesClayHodgeConjectureAt_three_iff_weilSixfold_algebraic d6 toSpec6 Lef3 WeilSpace
    hLef_alg hdecomp]
  exact algebraic_of_single_nonzero_in_irreducible A hIrr ⟨w₀, hw₀_weil, hw₀_ne, hw₀_alg⟩

/-- **Weil Sixfold Chow–GAGA Single Analytic Witness Theorem (Zero-Free-Field)**:
On a projective Weil-type abelian sixfold `X₆ / Spec ℂ` equipped with a `ChowGAGAPackage` and an
irreducible `K`-symmetry action on `WeilSpace ≤ Hdg³(X₆)`, exhibiting **even a SINGLE nonzero
closed complex analytic cycle `z^an`** whose fundamental class lies in `WeilSpace \ {0}` proves
**`SatisfiesClayHodgeConjectureAt d6 toSpec6 3`**! -/
theorem satisfiesClayHodgeConjectureAt_three_of_single_analytic_weil_witness
    {X6 : Scheme.{u}} {d6 : ℕ} {toSpec6 : X6 ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d6 toSpec6] [IsProjectiveOverSpecC toSpec6] {I : Type*}
    (A : HodgeSymmetryAction I d6 toSpec6 3)
    (C : ChowGAGAPackage d6 toSpec6 3)
    (Lef3 WeilSpace : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hLef_alg : Lef3 ≤ canonicalAlgebraicClasses d6 toSpec6 3)
    (hdecomp : (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
      (toSpecC := toSpec6) 3).hodgeClasses = Lef3 ⊔ WeilSpace)
    (hIrr : A.IsIrreducible WeilSpace)
    (z : C.AnalyticCycles)
    (hz_weil : C.clAn z ∈ WeilSpace) (hz_ne : C.clAn z ≠ 0) :
    SatisfiesClayHodgeConjectureAt d6 toSpec6 3 := by
  have hz_alg : C.clAn z ∈ canonicalAlgebraicClasses d6 toSpec6 3 := by
    rw [algebraicClasses_eq_range_clAn_of_chowGAGA C]
    exact LinearMap.mem_range_self C.clAn z
  exact satisfiesClayHodgeConjectureAt_three_of_single_weil_witness A Lef3 WeilSpace hLef_alg
    hdecomp hIrr hz_weil hz_ne hz_alg

/-- **Combined Sixfold-to-Fourfold Single Analytic Witness Transfer Theorem (Zero-Free-Field)**:
A single nonzero analytic Weil cycle `z^an` on a Weil-type abelian sixfold `X₆` simultaneously
proves `SatisfiesClayHodgeConjectureAt d6 toSpec6 3` on `X₆` AND
`W4 ≤ canonicalAlgebraicClasses d4 toSpec4 2` on any abelian fourfold `X₄` covered via
Markman–Schoen descent! -/
theorem sixfold_and_fourfold_algebraic_of_single_analytic_weil_witness
    {X6 X4 : Scheme.{u}} {d6 d4 : ℕ}
    {toSpec6 : X6 ⟶ SpecComplex.{u}} {toSpec4 : X4 ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d6 toSpec6] [SmoothOfRelativeDimension d4 toSpec4]
    [IsProjectiveOverSpecC toSpec6] [IsProjectiveOverSpecC toSpec4] {I : Type*}
    (A : HodgeSymmetryAction I d6 toSpec6 3)
    (C : ChowGAGAPackage d6 toSpec6 3)
    (Lef3 Weil6 : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hLef_alg : Lef3 ≤ canonicalAlgebraicClasses d6 toSpec6 3)
    (hdecomp : (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
      (toSpecC := toSpec6) 3).hodgeClasses = Lef3 ⊔ Weil6)
    (hIrr : A.IsIrreducible Weil6)
    (z : C.AnalyticCycles)
    (hz_weil : C.clAn z ∈ Weil6) (hz_ne : C.clAn z ≠ 0)
    (W4 : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec4)) 4))
    (onCycles : RationalCodimCycle X6 3 →ₗ[ℚ] RationalCodimCycle X4 2)
    (onCohom : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpec4)) 4)
    (hcomm : ∀ c,
      smoothProjective_canonicalCycleClassMap (d := d4) (toSpecC := toSpec4) 2 (onCycles c) =
        onCohom (smoothProjective_canonicalCycleClassMap (d := d6) (toSpecC := toSpec6) 3 c))
    (hcover : ∀ β ∈ W4,
      ∃ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
        (toSpecC := toSpec6) 3).hodgeClasses, onCohom α = β) :
    SatisfiesClayHodgeConjectureAt d6 toSpec6 3 ∧
      W4 ≤ canonicalAlgebraicClasses d4 toSpec4 2 := by
  have hX6 : SatisfiesClayHodgeConjectureAt d6 toSpec6 3 :=
    satisfiesClayHodgeConjectureAt_three_of_single_analytic_weil_witness A C Lef3 Weil6 hLef_alg
      hdecomp hIrr z hz_weil hz_ne
  have hX4 : W4 ≤ canonicalAlgebraicClasses d4 toSpec4 2 :=
    WeilTypeAbelianSixfold.fourfold_weil_algebraic_of_sixfold_descent W4 onCycles onCohom hcomm
      hX6 hcover
  exact ⟨hX6, hX4⟩

-- === SECTION 3: Branch 2 — Griffiths Normal Function Obstruction Amplification in the 6-Fold Weil Space ===

/-- **Track 2 Weil Sixfold Griffiths Obstruction Amplification Theorem (Zero-Free-Field)**:
If the 2-dimensional rational Weil plane `Weil6 ≤ Hdg³(X₆)` (`dim_ℚ Weil6 = 2`) is irreducible
under `A` and a single Weil class `w₀ ∈ Weil6` has a nonzero obstruction invariant
`𝒪.eval w₀ ≠ 0`, then:
1. `¬ SatisfiesClayHodgeConjectureAt d6 toSpec6 3`,
2. `Disjoint Weil6 (canonicalAlgebraicClasses d6 toSpec6 3)`, AND
3. `2 ≤ Module.finrank ℚ (ClayHodgeDefect d6 toSpec6 3)`! -/
theorem weilSixfold_defect_ge_two_of_single_griffiths_obstruction
    {X6 : Scheme.{u}} {d6 : ℕ} {toSpec6 : X6 ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d6 toSpec6] [IsProjectiveOverSpecC toSpec6] {I : Type*}
    (A : HodgeSymmetryAction I d6 toSpec6 3)
    (𝒪 : ClayAlgebraicObstructionInvariant d6 toSpec6 3)
    (Weil6 : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hIrr : A.IsIrreducible Weil6)
    (hdim2 : Module.finrank ℚ Weil6 = 2)
    {w₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6}
    (hw₀ : w₀ ∈ Weil6) (hobs : 𝒪.eval w₀ ≠ 0) :
    ¬ SatisfiesClayHodgeConjectureAt d6 toSpec6 3 ∧
    Disjoint Weil6 (canonicalAlgebraicClasses d6 toSpec6 3) ∧
    2 ≤ Module.finrank ℚ (ClayHodgeDefect d6 toSpec6 3) := by
  have hamp := obstruction_amplifies_to_full_irreducible_defect A hIrr 𝒪 hw₀ hobs
  have hnotHodge : ¬ SatisfiesClayHodgeConjectureAt d6 toSpec6 3 :=
    not_satisfiesClayHodgeConjectureAt_of_obstruction 𝒪 (hIrr.1 hw₀) hobs
  rw [hdim2] at hamp
  exact ⟨hnotHodge, hamp.1, hamp.2⟩

end HodgeConjecture.Research
