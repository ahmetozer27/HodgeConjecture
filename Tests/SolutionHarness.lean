/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture

/-!
# Solution and Counterexample Verification Harness (`Tests.SolutionHarness`)

**ZERO-FREE-FIELD POLICY:** This verification harness depends **ONLY** on the zero-free-field
official Clay Millennium target (`HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`,
`SatisfiesClayHodgeConjecture`, `SatisfiesClayHodgeConjectureAt`). Legacy bundled
gates have been completely removed.

## How to Use
1. **Positive Solution Gates (§§1–4)**: `verifyClayPositiveAt`, `verifyClayPositive`,
   `verifyClayMillenniumSolution`, `fourfold_verified_clay_positive_of_coniveauOne`,
   `fivefold_verified_clay_positive_of_coniveauOne`,
   `allDim_codimTwo_verified_clay_positive_of_coniveauOne`,
   `verifyClayMillenniumSolution_of_lowerHalf_coniveauOne`,
   `verifyClayMillennium_iff_lowerHalf_coniveauOne_of_hironaka`, and the live unconditional 4-fold
   witness `fermatQuarticProdProjLineSq_verified_clay_positive`.
2. **Counterexample (Refutation) and Obstruction Gates (§1 & §5)**: `IsClayHodgeCounterexample`,
   `not_clayMillennium_of_counterexample`, `isClayHodgeCounterexample_iff_not_clayMillennium`,
   `isClayHodgeCounterexample_iff_evenDim_middleCodim`,
   `isClayHodgeCounterexample_of_clayObstruction`,
   `monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive`,
   `nonmonodromy_necessary_of_clayObstruction_on_irreducible_primitive`,
   `flat_specialization_clayObstruction_vanishes`,
   `flat_family_algebraic_specialization_clayObstruction_vanishes`,
   `fourfold_counterexample_forces_nontrivial_unpolarizedPhantom`, and
   `fourfold_counterexample_iff_exists_surface_ortho_primitive`.
-/

@[expose] public section

namespace HodgeConjecture.Tests.SolutionHarness

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture.Research

universe u

-- === 1. OFFICIAL CLAY MILLENNIUM VERIFICATION GATES (Zero Free Fields · Zero Legacy) ===

/-- Official Clay positive proof gate for a single smooth projective `X / Spec ℂ` and codimension `p`. -/
theorem verifyClayPositiveAt {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ)
    (proof : SatisfiesClayHodgeConjectureAt d toSpecC p) :
    canonicalAlgebraicClasses d toSpecC p =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses :=
  (satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq d toSpecC p).mp proof

/-- Official Clay full proof gate across all codimensions for a smooth projective `X / Spec ℂ`. -/
theorem verifyClayPositive {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (proof : SatisfiesClayHodgeConjecture d toSpecC) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge d toSpecC p) := fun p ↦
  (satisfiesClayHodgeConjectureAt_iff_surjective d toSpecC p).mp (proof p)

/-- Verification gate for a full solution to the Clay Millennium Hodge Conjecture. -/
theorem verifyClayMillenniumSolution (proof : ClayMillenniumHodgeConjecture.{u}) :
    ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ),
      Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  fun X d toSpecC _ _ p ↦
    (satisfiesClayHodgeConjectureAt_iff_surjective d toSpecC p).mp (proof X d toSpecC p)

/-- Counterexample definition for the official zero-free-field `ClayMillenniumHodgeConjecture` statement. -/
def IsClayHodgeCounterexample : Prop :=
  ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC) (p : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)),
    α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses ∧
      ∀ z : RationalCodimCycle X p,
        smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z ≠ α

/-- An official Clay counterexample directly refutes the `ClayMillenniumHodgeConjecture` statement. -/
theorem not_clayMillennium_of_counterexample (hce : IsClayHodgeCounterexample.{u}) :
    ¬ ClayMillenniumHodgeConjecture.{u} := by
  intro hconj
  rcases hce with ⟨X, d, toSpecC, hsm, hpr, p, α, hα, hno⟩
  rcases hconj X d toSpecC p α hα with ⟨z, hz⟩
  exact hno z hz

-- === 2. OFFICIAL CLAY GATE EXECUTION TESTS (∀ N ℙ^N_ℂ and Spec ℂ) ===

/-- Concrete official Clay positive verification gate test: `ℙ^N_ℂ` passes the `verifyClayPositive`
gate with zero free fields for all `N : ℕ`! -/
theorem projSpace_verified_clay_positive (N : ℕ) :
    ∀ p : ℕ, Function.Surjective
      (canonicalCycleClassToHodge (d := N) (projSpaceToSpecC.{0} N) p) :=
  verifyClayPositive (d := N) (projSpaceToSpecC.{0} N)
    (satisfiesClayHodgeConjecture_projSpace.{0} N)

/-- Concrete official Clay positive verification gate test: `Spec ℂ` (`d = 0`) passes the
`verifyClayPositive` gate with zero free fields! -/
theorem specComplex_verified_clay_positive :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge (d := 0) (𝟙 SpecComplex.{0}) p) :=
  verifyClayPositive (d := 0) (𝟙 SpecComplex.{0}) satisfiesClayHodgeConjecture_specComplex.{0}

-- === 3. PHASE 26A & 26B UNCONDITIONAL UNIVERSAL OFFICIAL CLAY GATE VERIFICATIONS ===

/-- Unconditional official Clay positive gate: for **EVERY** smooth projective `X / Spec ℂ` and **EVERY** dimension
`d : ℕ`, codimension `p = 0` (`verifyClayPositiveAt`) is verified with zero free fields! -/
theorem codimZero_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    canonicalAlgebraicClasses d toSpecC 0 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 0).hodgeClasses :=
  verifyClayPositiveAt d toSpecC 0 (satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC)

/-- Unconditional official Clay positive gate: for **EVERY** smooth projective `X / Spec ℂ` and **EVERY** dimension
`d : ℕ`, Lefschetz `(1, 1)` (`p = 1`) is verified with zero free fields! -/
theorem lefschetzOneOne_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    canonicalAlgebraicClasses d toSpecC 1 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 1).hodgeClasses :=
  verifyClayPositiveAt d toSpecC 1 (clay_lefschetz_one_one_unconditional d toSpecC)

/-- Unconditional official Clay positive gate: for **EVERY** positive-dimensional (`1 ≤ d`) smooth projective
`X / Spec ℂ`, the curve codimension `p = d - 1` is verified with zero free fields! -/
theorem predDim_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hd : 1 ≤ d) :
    canonicalAlgebraicClasses d toSpecC (d - 1) =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) (d - 1)).hodgeClasses :=
  verifyClayPositiveAt d toSpecC (d - 1)
    (satisfiesClayHodgeConjectureAt_pred_dim_unconditional d toSpecC hd)

/-- Unconditional official Clay positive gate: **EVERY** smooth projective `X / Spec ℂ` of dimension
`d ≤ 3` (point, curve, surface, 3-fold) is fully verified in all codimensions! -/
theorem dimLeThree_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hd : d ≤ 3) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  verifyClayPositive d toSpecC (clayHodgeConjecture_of_dim_le_three_unconditional d toSpecC hd)

-- === 4. PHASE 147: CONIVEAU-1, GLOBAL MILLENNIUM WITHOUT LEFSCHETZ-B & LIVE 4-FOLD GATES ===

/-- 4-fold official Clay positive gate (without `[IrreducibleSpace]` and Lefschetz `B`):
every smooth projective 4-fold satisfying `Hdg²(X⁴) ≤ N¹_sm H⁴(X⁴, ℚ)` passes the `verifyClayPositive`
gate in all codimensions! -/
theorem fourfold_verified_clay_positive_of_coniveauOne {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 4 2 toSpecX) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge 4 toSpecX p) :=
  verifyClayPositive 4 toSpecX
    (satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne toSpecX hCon)

/-- 5-fold official Clay positive gate (without Lefschetz `B`):
if `Hdg² ≤ N¹_sm` holds for all 4-folds and `Hdg²(X⁵) ≤ N¹_sm H⁴(X⁵)` holds on a 5-fold `X⁵`,
then `X⁵` passes the `verifyClayPositive` gate in all codimensions (`p = 0..5`)! -/
theorem fivefold_verified_clay_positive_of_coniveauOne
    (hFour : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecW) 2).hodgeClasses ≤ smoothConiveauSubspace 1 4 2 toSpecW)
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hFive2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 5)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 5 2 toSpecX) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge 5 toSpecX p) :=
  verifyClayPositive 5 toSpecX
    (fivefold_clayHodge_of_fourfold_and_codimTwo_coniveauOne hFour toSpecX hFive2)

/-- Codimension-2 (`p = 2`) official Clay positive gate across all dimensions (`d : ℕ`):
`Hdg²(X^d) ≤ N¹_sm H⁴(X^d, ℚ)` directly yields `verifyClayPositiveAt d toSpecX 2`! -/
theorem allDim_codimTwo_verified_clay_positive_of_coniveauOne {X : Scheme.{u}} (d : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 d 2 toSpecX) :
    canonicalAlgebraicClasses d toSpecX 2 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) 2).hodgeClasses :=
  verifyClayPositiveAt d toSpecX 2
    (satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne toSpecX hCon)

/-- **GLOBAL MILLENNIUM VERIFICATION GATE WITHOUT LEFSCHETZ-B**:
The lower-half smooth coniveau-1 principle `LowerHalfSmoothConiveauOne` directly closes the entire
official `verifyClayMillenniumSolution` gate without the Lefschetz Standard Conjecture `B`! -/
theorem verifyClayMillenniumSolution_of_lowerHalf_coniveauOne
    (hLow : LowerHalfSmoothConiveauOne.{u}) :
    ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ),
      Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  verifyClayMillenniumSolution (clayMillennium_of_lowerHalf_coniveauOne hLow)

/-- **GLOBAL `↔` GATE UNDER HIRONAKA**:
Under smooth resolution, the official `ClayMillenniumHodgeConjecture` is equivalent
precisely to `LowerHalfSmoothConiveauOne` (without Lefschetz `B`!). -/
theorem verifyClayMillennium_iff_lowerHalf_coniveauOne_of_hironaka
    (hRes : ∀ (X : Scheme.{u}) (d p : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      (_ : 2 ≤ p) (_ : p ≤ d) (η : X) (hη : Order.coheight η = (p : ℕ∞)),
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension (d - p) toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
        smoothProjective_gysinPushforward (d₁ := d - p) (d₂ := d) f hi
          (Nat.zero_le _) (by omega : 2 * p ≤ 2 * d) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
          irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecX) η hη) :
    ClayMillenniumHodgeConjecture.{u} ↔ LowerHalfSmoothConiveauOne.{u} :=
  clayMillennium_iff_lowerHalf_coniveauOne_of_hironaka hRes

/-- **LIVE UNCONDITIONAL 4-FOLD OFFICIAL CLAY GATE TEST**:
The non-rational concrete smooth projective 4-fold `(X_4^2 × ℙ¹) × ℙ¹` directly passes
the `verifyClayPositive` gate with zero extra assumptions! -/
theorem fermatQuarticProdProjLineSq_verified_clay_positive :
    ∀ p : ℕ, Function.Surjective
      (canonicalCycleClassToHodge 4
        (fiberProdToSpecC
          (fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1))
          (projSpaceToSpecC.{u} 1)) p) :=
  verifyClayPositive 4 _ fermatQuartic_prod_projLine_sq_clayHodge.{u}

-- === 5. PHASE 147: COUNTEREXAMPLE EQUIVALENCE, OBSTRUCTION GATES & 4-FOLD PHANTOM TRIGGERS ===

/-- **EXACT COUNTEREXAMPLE EQUIVALENCE**:
The existence of an official `IsClayHodgeCounterexample` is equivalent precisely to
`¬ ClayMillenniumHodgeConjecture`. -/
theorem isClayHodgeCounterexample_iff_not_clayMillennium :
    IsClayHodgeCounterexample.{u} ↔ ¬ ClayMillenniumHodgeConjecture.{u} := by
  constructor
  · exact not_clayMillennium_of_counterexample
  · intro hnot
    by_contra hno
    apply hnot
    intro X d toSpecC _ _ p α hα
    by_contra hnoCyc
    apply hno
    exact ⟨X, d, toSpecC, inferInstance, inferInstance, p, α, hα, fun z hz ↦ hnoCyc ⟨z, hz⟩⟩

/-- **EVEN-DIMENSION MIDDLE-CODIMENSION COUNTEREXAMPLE EQUIVALENCE**:
`IsClayHodgeCounterexample` is equivalent precisely to `¬ EvenDimMiddleHodgeConjecture`
(`d = 2m ≥ 4, p = m`)! -/
theorem isClayHodgeCounterexample_iff_evenDim_middleCodim :
    IsClayHodgeCounterexample.{u} ↔ ¬ EvenDimMiddleHodgeConjecture.{u} :=
  isClayHodgeCounterexample_iff_not_clayMillennium.trans
    (not_congr clayMillennium_iff_evenDim_middleCodim)

/-- **ALGEBRAICALLY-VANISHING OBSTRUCTION TRIGGER (`isClayHodgeCounterexample_of_clayObstruction`)**:
If a `ClayAlgebraicObstructionInvariant` `𝒪` vanishing on all algebraic cycles takes a nonzero
value on any Hodge class `α ∈ Hdg^p(X)`, an official `IsClayHodgeCounterexample` is directly
produced! -/
theorem isClayHodgeCounterexample_of_clayObstruction {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (hne : 𝒪.eval α ≠ 0) :
    IsClayHodgeCounterexample.{u} :=
  ⟨X, d, toSpecC, inferInstance, inferInstance, p, α, hα,
    fun z hz ↦ hne (hz ▸ 𝒪.vanishes_on_algebraic z)⟩

/-- **4-FOLD COUNTEREXAMPLE PHANTOM NECESSITY**:
If the official Clay Hodge Conjecture fails on an irreducible 4-fold, the unpolarized phantom
subspace `unpolarizedPhantomSubspace 2 toSpecX` is necessarily nonzero (`≠ ⊥`)! -/
theorem fourfold_counterexample_forces_nontrivial_unpolarizedPhantom {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hce : ¬ SatisfiesClayHodgeConjecture 4 toSpecX) :
    unpolarizedPhantomSubspace 2 toSpecX ≠ ⊥ :=
  fun hbot ↦ hce (fourfold_clayHodge_of_unpolarizedPhantom_eq_bot toSpecX hbot)

/-- **4-FOLD COUNTEREXAMPLE ↔ PRIMITIVE HODGE CLASS ORTHOGONAL TO ALL SURFACES EQUIVALENCE**:
On every irreducible smooth projective 4-fold, `¬ SatisfiesClayHodgeConjecture 4 toSpecX` is
equivalent precisely to the existence of a nonzero primitive `(2, 2)` Hodge class
Poincaré-orthogonal to all irreducible surfaces (`coheight = 2`)! -/
theorem fourfold_counterexample_iff_exists_surface_ortho_primitive {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ¬ SatisfiesClayHodgeConjecture 4 toSpecX ↔
      ∃ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4,
        γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4) ∧
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := toSpecX) 2).hodgeClasses ∧
        (∀ (η : X) (hη : Order.coheight η = ((2 : ℕ) : ℕ∞)),
          smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX) (by omega : 2 ≤ 4)
            (irreducibleCycleClass (d := 4) (p := 2) (toSpecC := toSpecX) η hη) γ = 0) ∧
        γ ≠ 0 := by
  rw [satisfiesClayHodgeConjecture_fourfold_iff_no_surface_ortho_primitive toSpecX e]
  push Not
  rfl

/-- **PHASE 148 MONODROMY-IRREDUCIBLE OBSTRUCTION NO-GO GATE
(`monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive`)**:
If a `ClayAlgebraicObstructionInvariant` `𝒪` is `ρ`-invariant on a finite-dimensional subspace
`W ≤ H^{2p}(X, ℚ)` (e.g., `H⁴_prim(X_d⁴, ℚ)`) of dimension at least 2 (`2 ≤ finrank ℚ W`)
carrying an irreducible monodromy action `ρ : G → (W →ₗ[ℚ] W)`, then `𝒪.eval` is identically
`0` on `W`; consequently it can NEVER trigger the `isClayHodgeCounterexample_of_clayObstruction`
gate on any Hodge class in `W`! -/
theorem monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive
    {X : Scheme.{u}} (d p : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)))
    [Module.Finite ℚ W] (hdim : 2 ≤ Module.finrank ℚ W)
    {G : Type*} (ρ : G → (W →ₗ[ℚ] W))
    (hirr : ∀ U : Submodule ℚ W, (∀ g : G, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    (hinv : ∀ (g : G) (w : W), 𝒪.eval (ρ g w).val = 𝒪.eval w.val) :
    (∀ w ∈ W, 𝒪.eval w = 0) ∧ ¬ ∃ α ∈ W, 𝒪.eval α ≠ 0 := by
  have hzero : 𝒪.eval.comp W.subtype = 0 :=
    monodromy_irreducible_invariant_map_eq_zero ρ hirr hdim (𝒪.eval.comp W.subtype) hinv
  have hvan : ∀ w ∈ W, 𝒪.eval w = 0 := fun w hw ↦
    LinearMap.congr_fun hzero ⟨w, hw⟩
  exact ⟨hvan, fun ⟨α, hα, hne⟩ ↦ hne (hvan α hα)⟩

/-- **PHASE 149 THEOREM B-3: NON-MONODROMY-INVARIANCE NECESSITY GATE
(`nonmonodromy_necessary_of_clayObstruction_on_irreducible_primitive`)**:
If a `ClayAlgebraicObstructionInvariant` `𝒪` takes a nonzero value (`𝒪.eval α ≠ 0`) on some
`α ∈ W` inside a finite-dimensional subspace `W ≤ H^{2p}(X, ℚ)` of dimension at least 2 carrying
an irreducible monodromy action `ρ : G → (W →ₗ[ℚ] W)`, then `𝒪` is necessarily
**not monodromy-invariant**: `∃ g w, 𝒪.eval (ρ g w).val ≠ 𝒪.eval w.val`. -/
theorem nonmonodromy_necessary_of_clayObstruction_on_irreducible_primitive
    {X : Scheme.{u}} (d p : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)))
    [Module.Finite ℚ W] (hdim : 2 ≤ Module.finrank ℚ W)
    {G : Type*} (ρ : G → (W →ₗ[ℚ] W))
    (hirr : ∀ U : Submodule ℚ W, (∀ g : G, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hαW : α ∈ W) (hne : 𝒪.eval α ≠ 0) :
    ∃ (g : G) (w : W), 𝒪.eval (ρ g w).val ≠ 𝒪.eval w.val := by
  by_contra h
  push Not at h
  exact (monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive
    d p toSpecC 𝒪 W hdim ρ hirr h).2 ⟨α, hαW, hne⟩

/-- **PHASE 149 THEOREM B-1: SINGLE-REFERENCE INJECTIVE FLAT-SECTION OBSTRUCTION VANISHING GATE
(`flat_specialization_clayObstruction_vanishes`)**:
On a family of `ClayAlgebraicObstructionInvariant`s that is flat via an injective parallel transport
map `φ b : (𝒪 b_ref).Target →ₗ[ℚ] (𝒪 b).Target` from a single reference point `b_ref : B` to every
fiber `b : B` (`(𝒪 b).eval = (φ b).comp (𝒪 b_ref).eval`), if a cohomology class `α` yields
`(𝒪 b₀).eval α = 0` at any specialization point `b₀ : B` (injectivity forces `(𝒪 b_ref).eval α = 0`!),
then `∀ b : B, (𝒪 b).eval α = 0`. -/
theorem flat_specialization_clayObstruction_vanishes
    {X : Scheme.{u}} (d p : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {B : Type*} (b_ref : B) (𝒪 : B → ClayAlgebraicObstructionInvariant d toSpecC p)
    (φ : ∀ b : B, (𝒪 b_ref).Target →ₗ[ℚ] (𝒪 b).Target)
    (hflat : ∀ b : B, Function.Injective (φ b) ∧
      (𝒪 b).eval = (φ b).comp (𝒪 b_ref).eval)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hspec : ∃ b₀ : B, (𝒪 b₀).eval α = 0) :
    ∀ b : B, (𝒪 b).eval α = 0 := by
  obtain ⟨b₀, hb₀⟩ := hspec
  have href : (𝒪 b_ref).eval α = 0 := by
    apply (hflat b₀).1
    have happ : (𝒪 b₀).eval α = φ b₀ ((𝒪 b_ref).eval α) := LinearMap.congr_fun (hflat b₀).2 α
    rw [← happ, hb₀, map_zero]
  intro b
  have happ : (𝒪 b).eval α = φ b ((𝒪 b_ref).eval α) := LinearMap.congr_fun (hflat b).2 α
  rw [happ, href, map_zero]

/-- **PHASE 149 THEOREM B-1B: MULTI-FIBER FAMILY ALGEBRAIC SPECIALIZATION OBSTRUCTION VANISHING GATE
(`flat_family_algebraic_specialization_clayObstruction_vanishes`)**:
On a family of smooth projective schemes `X : B → Scheme.{u}` varying over an arbitrary base `B` and
a family of `ClayAlgebraicObstructionInvariant`s `𝒪` injectively parallel-transported along a flat
cohomology section `α : ∀ b, H^{2p}(X_b, ℚ)`, if `α b₀` specializes in any fiber `b₀ : B` to
**an actual algebraic cycle** (`∃ z : RationalCodimCycle (X b₀) p, cl_p z = α b₀`)
(using both `(𝒪 b₀).vanishes_on_algebraic z` and `Function.Injective (φ b₀)`!), then
`∀ b : B, (𝒪 b).eval (α b) = 0` — i.e., the `isClayHodgeCounterexample_of_clayObstruction` gate
can never be triggered in any fiber of the family! -/
theorem flat_family_algebraic_specialization_clayObstruction_vanishes
    {B : Type*} (X : B → Scheme.{u}) (d p : ℕ)
    (toSpecC : ∀ b : B, X b ⟶ SpecComplex.{u})
    [∀ b : B, SmoothOfRelativeDimension d (toSpecC b)]
    [∀ b : B, IsProjectiveOverSpecC (toSpecC b)]
    (b_ref : B) (𝒪 : ∀ b : B, ClayAlgebraicObstructionInvariant d (toSpecC b) p)
    (α : ∀ b : B, RationalSingularCohomology (TopCat.of (ComplexPoints (toSpecC b))) (2 * p))
    (φ : ∀ b : B, (𝒪 b_ref).Target →ₗ[ℚ] (𝒪 b).Target)
    (hflat : ∀ b : B, Function.Injective (φ b) ∧
      (𝒪 b).eval (α b) = φ b ((𝒪 b_ref).eval (α b_ref)))
    (hspec : ∃ (b₀ : B) (z : RationalCodimCycle (X b₀) p),
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC b₀) p z = α b₀) :
    ∀ b : B, (𝒪 b).eval (α b) = 0 := by
  obtain ⟨b₀, z, hz⟩ := hspec
  have hb₀ : (𝒪 b₀).eval (α b₀) = 0 := hz ▸ (𝒪 b₀).vanishes_on_algebraic z
  have href : (𝒪 b_ref).eval (α b_ref) = 0 := by
    apply (hflat b₀).1
    rw [← (hflat b₀).2, hb₀, map_zero]
  intro b
  rw [(hflat b).2, href, map_zero]

end HodgeConjecture.Tests.SolutionHarness
