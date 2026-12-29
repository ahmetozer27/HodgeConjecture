/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.FrolicherAndCurrents
public import HodgeConjecture.Research.WeilSixfoldDescentAndGAGA
public import HodgeConjecture.Research.SimilitudeAndDefect

/-!
# Track 1 & Track 3: Weil Sixfold Dual Similitude-to-Isometry Lifts & Poincaré–Lelong Current Bridge

On a **Weil-type abelian sixfold (`g = 6`, signature `(3, 3)`, arbitrary discriminant `d > 0`)**,
the imaginary quadratic generator `J_K ∈ End_HS(H¹(A, ℚ))` (`J_K² = -d · id`) satisfies the Rosati
scaling relation `E(J_K u, J_K v) = d · E(u, v)`, making `J_K` a **Hodge similitude of multiplier
`d > 0`** rather than a symplectic isometry whenever `d ≠ 1`.

This module unifies our **two complementary formal pathways** that overcome the `d ≠ 1` similitude
barrier for arbitrary positive discriminants `d > 0`, and connects them to our Phase 12
**Poincaré–Lelong `(3, 3)`-current engine**:

1. **Pathway 1 — Four-Square Quaternion Similitude Lift to `A⁴`
   (`weilSixfold_JK_isHodgeSimilitude`, `weilSixfold_JK_embeds_in_fourfold_isometry`)**:
   For ANY `W : WeilTypeAbelianSixfold` of arbitrary positive discriminant `W.d > 0` whose `J_K`
   scales the Riemann polarization form by `W.d`, `hodgeEndToMorphism W.J_K` is a positive Hodge
   similitude of multiplier `W.d > 0` and **embeds canonically as a nonzero rational multiple of a
   block entry inside an exact symplectic Hodge isometry `Φ ∈ Sp_HS(H¹(A)^{⊕4})`** on `A⁴`!
2. **Pathway 2 — Single-Copy Norm-1 Cayley Symplectic Hodge Isometry on `A`
   (`WeilTypeAbelianSixfold.cayleyEnd`, `weilSixfold_cayleyEnd_isHodgeIsometry`)**:
   On a SINGLE copy of `W.abelian.H1`, the rational Cayley transform
   `U_K(d) = ((1 - d)/(1 + d)) • 1 - (2/(1 + d)) • J_K ∈ End_HS(H¹(A, ℚ))` is an **exact
   symplectic Hodge isometry (`IsHodgeIsometry`)** of `W.abelian.H1` for **every** `W.d > 0`!
3. **Division-Algebra Prime-Degree Collapse on Simple Weight-1 Abelian Sixfolds
   (`weilSixfold_H1_endSubalgebra_eq_top_of_dim_two`)**:
   If `H¹(A, ℚ)` is a simple weight-1 Hodge structure with `dim_ℚ End_HS(H¹(A)) = 2`
   (i.e. `End_HS(H¹(A)) = K = ℚ(√-d)`), then ANY `ℚ`-subalgebra `A ≤ End_HS(H¹(A))` of dimension
   `≥ 2` equals **100% of `End_HS(H¹(A))`** (`A = ⊤`)!
4. **Weil Sixfold & Fourfold Poincaré–Lelong Single `(3, 3)`-Current Witness Theorems
   (`satisfiesHodgeConjectureAt_three_of_single_poincareLelong_weil_witness`,
   `sixfold_and_fourfold_algebraic_of_single_poincareLelong_weil_witness`)**:
   Exhibiting **even a SINGLE calibrated Poincaré–Lelong `(3, 3)`-current `T`** on `X₆` whose
   cohomology class lies in `W_K(X₆) \ {0}` proves `SatisfiesHodgeConjectureAt X6 3` on `X₆` AND
   simultaneously transfers via Markman–Schoen descent to prove `W₄ ≤ Alg²(X₄)` on every covered
   Weil-type abelian fourfold `X₄`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement

universe u

namespace WeilTypeAbelianSixfold

-- === SECTION 1: Path 1 — Exact Isometry on A⁴ via Lagrange Four-Square Quaternion Lift ===

/-- Whenever `W.J_K` satisfies Rosati scaling `E(J_K u, J_K v) = W.d * E(u, v)` on `W.abelian.H1`,
`hodgeEndToMorphism W.J_K` is a **Hodge similitude** (`IsHodgeSimilitude`) of multiplier
`W.d ≠ 0`. -/
theorem weilSixfold_JK_isHodgeSimilitude (W : WeilTypeAbelianSixfold)
    (hscale : ∀ u v : W.abelian.H1.toPureHodgeStructure.carrier,
      W.abelian.H1.polarization.form (W.J_K.val u) (W.J_K.val v) =
        W.d * W.abelian.H1.polarization.form u v) :
    IsHodgeSimilitude (V := W.abelian.H1) (W := W.abelian.H1) (hodgeEndToMorphism W.J_K) :=
  ⟨W.d, ne_of_gt W.hd, hscale⟩

/-- **Weil Sixfold Four-Square Quaternion Similitude Lift to `A⁴`**:
For ANY `W : WeilTypeAbelianSixfold` of arbitrary positive discriminant `W.d > 0` satisfying Rosati
scaling `E(J_K u, J_K v) = W.d * E(u, v)`, `W.J_K` embeds explicitly as a nonzero rational scalar
multiple `c ≠ 0` of a block inside an **exact symplectic Hodge isometry**
`Φ : H¹(A)^{⊕4} → H¹(A)^{⊕4}` on `polarizedDirectSum4 W.abelian.H1`! -/
theorem weilSixfold_JK_embeds_in_fourfold_isometry (W : WeilTypeAbelianSixfold)
    (hscale : ∀ u v : W.abelian.H1.toPureHodgeStructure.carrier,
      W.abelian.H1.polarization.form (W.J_K.val u) (W.J_K.val v) =
        W.d * W.abelian.H1.polarization.form u v) :
    ∃ (Φ : HodgeMorphism (polarizedDirectSum4 W.abelian.H1).toPureHodgeStructure
        (polarizedDirectSum4 W.abelian.H1).toPureHodgeStructure)
      (proj : (polarizedDirectSum4 W.abelian.H1).toPureHodgeStructure.carrier →ₗ[ℚ]
        W.abelian.H1.toPureHodgeStructure.carrier)
      (c : ℚ),
      IsHodgeIsometry (V := polarizedDirectSum4 W.abelian.H1)
        (W := polarizedDirectSum4 W.abelian.H1) Φ ∧
      c ≠ 0 ∧
      ∀ v : W.abelian.H1.toPureHodgeStructure.carrier,
        proj (Φ.toLinearMap (directSum4Inl1 W.abelian.H1 v)) = c • W.J_K.val v :=
  positive_similitude_embeds_in_fourfold_isometry W.abelian.H1 (hodgeEndToMorphism W.J_K)
    W.d W.hd hscale

-- === SECTION 2: Path 2 — Norm-1 Symplectic Cayley Hodge Isometry on a Single Copy A ===

/-- The rational **Norm-1 Cayley Symplectic Hodge Endomorphism**
`U_K(d) := ((1 - d)/(1 + d)) • 1 - (2/(1 + d)) • J_K ∈ End_HS(H¹(A, ℚ))`
on a single copy of `W.abelian.H1`. -/
def cayleyEnd (W : WeilTypeAbelianSixfold) :
    HodgeEndSubalgebra W.abelian.H1.toPureHodgeStructure :=
  ((1 - W.d) / (1 + W.d)) • (1 : HodgeEndSubalgebra W.abelian.H1.toPureHodgeStructure) -
    (2 / (1 + W.d)) • W.J_K

/-- **Single-Copy Weil Sixfold Cayley Symplectic Hodge Isometry Theorem**:
For ANY `W : WeilTypeAbelianSixfold` (`W.d > 0`) whose `J_K` satisfies Rosati scaling
`E(J_K u, J_K v) = W.d * E(u, v)` and Rosati skew-symmetry `E(J_K u, v) + E(u, J_K v) = 0`, the
rational Cayley Hodge endomorphism `W.cayleyEnd` is an **exact symplectic Hodge isometry**
(`IsHodgeIsometry`) on a SINGLE copy of `W.abelian.H1`! -/
theorem weilSixfold_cayleyEnd_isHodgeIsometry (W : WeilTypeAbelianSixfold)
    (hscale : ∀ u v : W.abelian.H1.toPureHodgeStructure.carrier,
      W.abelian.H1.polarization.form (W.J_K.val u) (W.J_K.val v) =
        W.d * W.abelian.H1.polarization.form u v)
    (hskew : ∀ u v : W.abelian.H1.toPureHodgeStructure.carrier,
      W.abelian.H1.polarization.form (W.J_K.val u) v +
        W.abelian.H1.polarization.form u (W.J_K.val v) = 0) :
    IsHodgeIsometry (V := W.abelian.H1) (W := W.abelian.H1) (hodgeEndToMorphism W.cayleyEnd) := by
  intro u v
  let E := W.abelian.H1.polarization.form
  let c : ℚ := (1 - W.d) / (1 + W.d)
  let s : ℚ := 2 / (1 + W.d)
  have hd : 1 + W.d ≠ 0 := by
    have hpos := W.hd
    linarith
  have hnorm : c ^ 2 + W.d * s ^ 2 = 1 := q12Cayley_norm_eq_one hd
  have hskew' : E (W.J_K.val u) v = -E u (W.J_K.val v) :=
    eq_neg_of_add_eq_zero_left (hskew u v)
  change E (c • u - s • W.J_K.val u) (c • v - s • W.J_K.val v) = E u v
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hscale u v, hskew']
  calc
    c * (c * E u v - s * -E u (W.J_K.val v)) -
        s * (c * E u (W.J_K.val v) - s * (W.d * E u v))
      = (c ^ 2 + W.d * s ^ 2) * E u v := by ring
    _ = E u v := by rw [hnorm, one_mul]

/-- **Simple Weil Sixfold Endomorphism Algebra Prime-Degree Collapse**:
If `W.abelian.H1.toPureHodgeStructure` is simple with `dim_ℚ End_HS(H¹(A)) = 2` (so
`End_HS(H¹(A)) = K = ℚ(√-d)`), then ANY `ℚ`-subalgebra `A ≤ End_HS(H¹(A))` of dimension `≥ 2`
equals **all** of `End_HS(H¹(A))` (`A = ⊤`)! -/
theorem weilSixfold_H1_endSubalgebra_eq_top_of_dim_two (W : WeilTypeAbelianSixfold)
    [Module.Finite ℚ W.abelian.H1.toPureHodgeStructure.carrier]
    (hSimple : PureHodgeStructure.IsSimple W.abelian.H1.toPureHodgeStructure)
    (hdim2 : Module.finrank ℚ (HodgeEndSubalgebra W.abelian.H1.toPureHodgeStructure) = 2)
    (A : Subalgebra ℚ (HodgeEndSubalgebra W.abelian.H1.toPureHodgeStructure))
    (hge2 : 2 ≤ Module.finrank ℚ A) :
    A = ⊤ := by
  have hprime :
      Nat.Prime (Module.finrank ℚ (HodgeEndSubalgebra W.abelian.H1.toPureHodgeStructure)) := by
    rw [hdim2]
    exact Nat.prime_two
  exact endSubalgebra_eq_top_of_prime_dim hSimple hprime A hge2

end WeilTypeAbelianSixfold

-- === SECTION 3: Exact Solution and Descent on Weil 6-Folds via a Single Poincaré–Lelong (3, 3)-Current Witness ===

/-- **Weil Sixfold Single Poincaré–Lelong `(3, 3)`-Current Witness Theorem (Zero-Free-Field)**:
On a projective Weil-type abelian sixfold `X₆ / Spec ℂ` equipped with a `PoincareLelongPackage`
and an irreducible `K`-symmetry action on `WeilSpace ≤ Hdg³(X₆)`, exhibiting **even a SINGLE
calibrated Poincaré–Lelong `(3, 3)`-current `T ∈ P.Currents`** whose cohomology class lies in
`WeilSpace \ {0}` proves **`SatisfiesClayHodgeConjectureAt d6 toSpec6 3`**! -/
theorem satisfiesClayHodgeConjectureAt_three_of_single_poincareLelong_weil_witness
    {X6 : Scheme.{u}} {d6 : ℕ} {toSpec6 : X6 ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d6 toSpec6] [IsProjectiveOverSpecC toSpec6] {I : Type*}
    (A : HodgeSymmetryAction I d6 toSpec6 3)
    (P : PoincareLelongPackage d6 toSpec6 3)
    (Lef3 WeilSpace : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hLef_alg : Lef3 ≤ canonicalAlgebraicClasses d6 toSpec6 3)
    (hdecomp : (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
      (toSpecC := toSpec6) 3).hodgeClasses = Lef3 ⊔ WeilSpace)
    (hIrr : A.IsIrreducible WeilSpace)
    (T : P.Currents)
    (hT_weil : P.currentClass T ∈ WeilSpace)
    (hT_ne : P.currentClass T ≠ 0) :
    SatisfiesClayHodgeConjectureAt d6 toSpec6 3 := by
  have hcl : P.clAn (P.lelongCycle T) = P.currentClass T := by
    have h := LinearMap.congr_fun P.clAn_comp_lelongCycle T
    simpa using h
  refine satisfiesClayHodgeConjectureAt_three_of_single_analytic_weil_witness
    A P.toChowGAGAPackage Lef3 WeilSpace hLef_alg hdecomp hIrr (P.lelongCycle T) ?_ ?_
  · rwa [hcl]
  · rwa [hcl]

/-- **Combined Sixfold-to-Fourfold Single Poincaré–Lelong `(3, 3)`-Current Transfer Theorem
(Zero-Free-Field)**:
A single calibrated Poincaré–Lelong `(3, 3)`-current `T` on `X₆` with `[T] ∈ Weil6 \ {0}`
simultaneously proves:
1. `SatisfiesClayHodgeConjectureAt d6 toSpec6 3` on `X₆`, AND
2. `W4 ≤ canonicalAlgebraicClasses d4 toSpec4 2` on every covered Weil-type fourfold `X₄`! -/
theorem sixfold_and_fourfold_algebraic_of_single_poincareLelong_weil_witness
    {X6 X4 : Scheme.{u}} {d6 d4 : ℕ}
    {toSpec6 : X6 ⟶ SpecComplex.{u}} {toSpec4 : X4 ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d6 toSpec6] [SmoothOfRelativeDimension d4 toSpec4]
    [IsProjectiveOverSpecC toSpec6] [IsProjectiveOverSpecC toSpec4] {I : Type*}
    (A : HodgeSymmetryAction I d6 toSpec6 3)
    (P : PoincareLelongPackage d6 toSpec6 3)
    (Lef3 Weil6 : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec6)) 6))
    (hLef_alg : Lef3 ≤ canonicalAlgebraicClasses d6 toSpec6 3)
    (hdecomp : (smoothProjective_canonicalPureHodgeStructureEven (d := d6)
      (toSpecC := toSpec6) 3).hodgeClasses = Lef3 ⊔ Weil6)
    (hIrr : A.IsIrreducible Weil6)
    (T : P.Currents)
    (hT_weil : P.currentClass T ∈ Weil6)
    (hT_ne : P.currentClass T ≠ 0)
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
    satisfiesClayHodgeConjectureAt_three_of_single_poincareLelong_weil_witness
      A P Lef3 Weil6 hLef_alg hdecomp hIrr T hT_weil hT_ne
  have hX4 : W4 ≤ canonicalAlgebraicClasses d4 toSpec4 2 :=
    WeilTypeAbelianSixfold.fourfold_weil_algebraic_of_sixfold_descent W4 onCycles onCohom hcomm
      hX6 hcover
  exact ⟨hX6, hX4⟩

end HodgeConjecture.Research
