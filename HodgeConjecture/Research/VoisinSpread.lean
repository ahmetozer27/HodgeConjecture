/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.NormalFunctions
public import HodgeConjecture.Research.HodgeRingInvariants
public import HodgeConjecture.Research.NovelCandidates
public import HodgeConjecture.Research.Obstructions

/-!
# Track 2: Voisin Spread Obstructions & Concrete 2D Irreducible Defect Stress-Test (Zero-Free-Field)

This file deepens the Track 2 counterexample and geometric obstruction engine directly on the
official zero-free-field Clay target (`SatisfiesClayHodgeConjectureAt` / `ClayHodgeDefect`):

1. **Voisin Spread & Family Restriction Package** (`VoisinSpreadPackage`):
   Models a smooth projective family `𝒳 → B` with a fiber `X_b`, restriction map
   `r : H^{2p}(𝒳, ℚ) → H^{2p}(X_b, ℚ)`, and compatible cycle restriction `Z^p(𝒳)_ℚ → Z^p(X_b)_ℚ`.
2. **Bidirectional Spread Transfer Theorems**:
   - `fiber_class_algebraic_of_total_hodge`: positive spread.
   - `total_and_fiber_fail_of_spread_griffiths_obstruction`: counterexample lift — if a Hodge class
     `α̃ ∈ Hdg^p(𝒳)` restricts to a fiber class `r(α̃)` detected by ANY Griffiths obstruction on
     `X_b`, then **BOTH** `X_b` AND `𝒳` fail `SatisfiesClayHodgeConjectureAt` at `p`!
3. **Concrete 2D Irreducible Obstruction Stress-Test**:
   Constructs `twoDimObstructionModel : CompactKahlerModel.{0}` and
   `TwoDimObstructedFourfoldWitness` (zero-free-field smooth projective `X / Spec ℂ`), proving via
   the Track 2 × Track 3 Amplifier that **`2 ≤ dim_ℚ Δ²_Clay(X)`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement

universe u

-- === SECTION 1: Voisin Spread and Family Restriction Package ===

/-- A **Voisin spread package** modeling a smooth projective family total space `total` with a
fiber `fiber`, equipped with a `ℚ`-linear cohomology restriction `restrictCohom` and a compatible
cycle restriction `restrictCycles` directly on the zero-free-field Clay target. -/
structure VoisinSpreadPackage (p : ℕ) where
  /-- Total space scheme `𝒳` of the family. -/
  totalScheme : Scheme.{u}
  /-- Dimension of `𝒳`. -/
  totalDim : ℕ
  /-- Structural morphism `𝒳 ⟶ Spec ℂ`. -/
  totalToSpecC : totalScheme ⟶ SpecComplex.{u}
  [totalSmooth : SmoothOfRelativeDimension totalDim totalToSpecC]
  [totalProj : IsProjectiveOverSpecC totalToSpecC]
  /-- Fiber scheme `X_b`. -/
  fiberScheme : Scheme.{u}
  /-- Dimension of `X_b`. -/
  fiberDim : ℕ
  /-- Structural morphism `X_b ⟶ Spec ℂ`. -/
  fiberToSpecC : fiberScheme ⟶ SpecComplex.{u}
  [fiberSmooth : SmoothOfRelativeDimension fiberDim fiberToSpecC]
  [fiberProj : IsProjectiveOverSpecC fiberToSpecC]
  /-- Cycle restriction map `Z^p(𝒳)_ℚ →ₗ[ℚ] Z^p(X_b)_ℚ`. -/
  restrictCycles :
    RationalCodimCycle totalScheme p →ₗ[ℚ] RationalCodimCycle fiberScheme p
  /-- Cohomology restriction map `r : H^{2p}(𝒳, ℚ) →ₗ[ℚ] H^{2p}(X_b, ℚ)`. -/
  restrictCohom :
    RationalSingularCohomology (TopCat.of (ComplexPoints totalToSpecC)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints fiberToSpecC)) (2 * p)
  /-- Compatibility of canonical cycle class maps with restriction: `cl_p(r(z)) = r(cl_p(z))`. -/
  comm_cycleClass :
    ∀ z,
      smoothProjective_canonicalCycleClassMap (d := fiberDim) (toSpecC := fiberToSpecC) p
          (restrictCycles z) =
        restrictCohom (smoothProjective_canonicalCycleClassMap (d := totalDim)
          (toSpecC := totalToSpecC) p z)
  /-- Restriction preserves canonical rational Hodge classes. -/
  preserves_hodge :
    ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := totalDim)
        (toSpecC := totalToSpecC) p).hodgeClasses,
      restrictCohom α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := fiberDim)
        (toSpecC := fiberToSpecC) p).hodgeClasses

attribute [instance] VoisinSpreadPackage.totalSmooth VoisinSpreadPackage.totalProj
  VoisinSpreadPackage.fiberSmooth VoisinSpreadPackage.fiberProj

/-- **Positive Voisin Spread Transfer**: If a fiber class `α = r(αTilde)` lifts to a canonical
Hodge class `αTilde ∈ Hdg^p(𝒳)` on the total space and `𝒳` satisfies the Clay Hodge Conjecture
at `p`, then `α` is algebraic on the fiber `X_b`. -/
theorem fiber_class_algebraic_of_total_hodge {p : ℕ}
    (S : VoisinSpreadPackage.{u} p)
    (hTotal : SatisfiesClayHodgeConjectureAt S.totalDim S.totalToSpecC p)
    {αTilde : RationalSingularCohomology (TopCat.of (ComplexPoints S.totalToSpecC)) (2 * p)}
    (hαTilde : αTilde ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := S.totalDim)
      (toSpecC := S.totalToSpecC) p).hodgeClasses) :
    S.restrictCohom αTilde ∈ canonicalAlgebraicClasses S.fiberDim S.fiberToSpecC p := by
  rcases hTotal αTilde hαTilde with ⟨z, hz⟩
  refine ⟨S.restrictCycles z, ?_⟩
  rw [S.comm_cycleClass z, hz]

/-- **Pullback of Griffiths / Algebraic Obstructions Along a Voisin Spread**:
Every algebraic obstruction invariant `𝒪` on the fiber `X_b` pulls back canonically to an
algebraic obstruction invariant `r* 𝒪` on the total space `𝒳`! -/
def VoisinSpreadPackage.pullbackObstruction {p : ℕ}
    (S : VoisinSpreadPackage.{u} p)
    (𝒪 : ClayAlgebraicObstructionInvariant S.fiberDim S.fiberToSpecC p) :
    ClayAlgebraicObstructionInvariant S.totalDim S.totalToSpecC p where
  Target := 𝒪.Target
  eval := 𝒪.eval.comp S.restrictCohom
  vanishes_on_algebraic := fun z ↦ by
    change 𝒪.eval (S.restrictCohom (smoothProjective_canonicalCycleClassMap (d := S.totalDim)
      (toSpecC := S.totalToSpecC) p z)) = 0
    rw [← S.comm_cycleClass z]
    exact 𝒪.vanishes_on_algebraic (S.restrictCycles z)

/-- **Counterexample Spread Lifting Theorem**:
If a canonical Hodge class `αTilde ∈ Hdg^p(𝒳)` restricts to a fiber class `r(αTilde)` on which a
Griffiths normal function `G` has nonzero infinitesimal invariant `δν(r(αTilde)) ≠ 0`, then
**BOTH** the fiber `X_b` AND the total space `𝒳` fail `SatisfiesClayHodgeConjectureAt` at `p`! -/
theorem total_and_fiber_fail_of_spread_griffiths_obstruction {p : ℕ}
    (S : VoisinSpreadPackage.{u} p)
    (G : GriffithsNormalFunctionPackage S.fiberDim S.fiberToSpecC p)
    {αTilde : RationalSingularCohomology (TopCat.of (ComplexPoints S.totalToSpecC)) (2 * p)}
    (hαTilde : αTilde ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := S.totalDim)
      (toSpecC := S.totalToSpecC) p).hodgeClasses)
    (hne : G.deltaNu (S.restrictCohom αTilde) ≠ 0) :
    ¬ SatisfiesClayHodgeConjectureAt S.fiberDim S.fiberToSpecC p ∧
      ¬ SatisfiesClayHodgeConjectureAt S.totalDim S.totalToSpecC p := by
  refine ⟨?_, ?_⟩
  · exact counterexample_via_griffiths_invariant G (S.preserves_hodge αTilde hαTilde) hne
  · exact not_satisfiesClayHodgeConjectureAt_of_obstruction
      (S.pullbackObstruction G.toObstructionInvariant) hαTilde hne

-- === SECTION 2: Concrete 2-Dimensional Irreducible Obstruction Stress Test (dim Δ²_Clay ≥ 2) ===

/-- Trivial zero pure Hodge structure of arbitrary weight `k`. -/
def zeroPureHodgeStructure (k : ℤ) : PureHodgeStructure k where
  carrier := PUnit
  hodgePiece _ := ⊥
  isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun _ ↦ disjoint_bot_left, le_antisymm le_top fun x _ ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact Submodule.zero_mem _
  hodgeSymmetry := fun _ x hx ↦ by
    have : x = 0 := hx
    subst this
    simp

/-- Pure weight-4 Hodge structure on `ℚ × ℚ` concentrated purely in bidegree `(2, 2)`, modeling a
2-dimensional irreducible Hodge summand (such as a 2D Weil or quadratic-RM class space). -/
def twoDimPureWeight4 : PureHodgeStructure 4 where
  carrier := ℚ × ℚ
  hodgePiece p := if p = 2 then ⊤ else ⊥
  isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro p
      by_cases hp : p = 2
      · subst hp
        have hbot : (⨆ (q : ℤ) (_ : q ≠ 2),
            if q = 2 then (⊤ : Submodule ℂ (Complexification (ℚ × ℚ))) else ⊥) = ⊥ := by
          refine le_antisymm ?_ bot_le
          refine iSup₂_le fun q hq ↦ ?_
          simp [hq]
        rw [hbot]
        exact disjoint_bot_right
      · simp [hp]
    · refine le_antisymm le_top ?_
      intro x _
      exact Submodule.mem_iSup_of_mem (2 : ℤ) (by simp)
  hodgeSymmetry := by
    intro p x hx
    by_cases hp : p = 2
    · subst hp
      simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx
      subst hx
      simp

/-- Concrete 4-fold compact Kähler testbed model (`CompactKahlerModel.{0}`) with `H⁴ = ℚ × ℚ`
purely of type `(2, 2)` and zero cycle map at `p = 2` (modeling a 2D obstructed transcendental
Kähler Hodge summand). -/
def twoDimObstructionModel : CompactKahlerModel.{0} where
  dim := 4
  CycleSpace p := RationalCodimCycle SpecComplex.{0} p
  cohomology p :=
    match p with
    | 2 => twoDimPureWeight4
    | k => zeroPureHodgeStructure (2 * (k : ℤ))
  cycleClassMap _ := 0
  cycleClassMap_mem_hodgeClasses p _ := by
    simp only [LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- The concrete Kähler 4-fold testbed `twoDimObstructionModel` fails the Kähler Hodge Conjecture
at codimension `p = 2`. -/
theorem not_satisfiesKahlerHodgeAt_twoDimModel :
    ¬ SatisfiesKahlerHodgeAt twoDimObstructionModel 2 := by
  intro h
  have h10 : ((1 : ℚ), (0 : ℚ)) ∈ (twoDimObstructionModel.cohomology 2).hodgeClasses := by
    change complexificationMap (ℚ × ℚ) (1, 0) ∈ twoDimPureWeight4.hodgePiece 2
    simp only [twoDimPureWeight4, ↓reduceIte]
    exact Submodule.mem_top
  rcases h ((1 : ℚ), (0 : ℚ)) h10 with ⟨z, hz⟩
  have h0 : (0 : ℚ) = 1 := congrArg Prod.fst hz
  exact zero_ne_one h0

/-- Rotation operator `J(a, b) = (-b, a)` on `ℚ × ℚ` (`J² = -I`), which has NO 1-dimensional
invariant `ℚ`-subspaces (since `x² + y² = 0` has only `(0, 0)` over `ℚ`!). -/
def rotJ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun v := (-v.2, v.1)
  map_add' u v := by
    ext
    · change -(u.2 + v.2) = -u.2 + -v.2
      ring
    · rfl
  map_smul' q v := by ext <;> simp

/-- Zero-free-field witness packaging a smooth complex projective variety `X / Spec ℂ` containing
an irreducible codimension-2 subvariety `η₂` (ensuring `cl_2 ≠ 0` unconditionally!) and a
2-dimensional primitive `(2, 2)` Hodge summand (`inclPrim`, `projPrim`) orthogonal to
`canonicalAlgebraicClasses d toSpecC 2`. -/
structure TwoDimObstructedFourfoldWitness where
  /-- The underlying smooth projective scheme. -/
  X : Scheme.{0}
  /-- Complex dimension `d`. -/
  d : ℕ
  /-- Structural morphism `X ⟶ Spec ℂ`. -/
  toSpecC : X ⟶ SpecComplex.{0}
  [isSmooth : SmoothOfRelativeDimension d toSpecC]
  [isProj : IsProjectiveOverSpecC toSpecC]
  /-- A codimension-2 irreducible subvariety witnessing `cl_2 ≠ 0`. -/
  η₂ : X
  hη₂ : Order.coheight η₂ = ((2 : ℕ) : ℕ∞)
  /-- Inclusion of the 2-dimensional primitive `(2, 2)` Hodge plane `ℚ × ℚ ↪ H⁴_sing(X(ℂ), ℚ)`. -/
  inclPrim :
    (ℚ × ℚ) →ₗ[ℚ] RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4
  /-- Projection `H⁴_sing(X(ℂ), ℚ) ↠ ℚ × ℚ` onto the 2-dimensional primitive plane. -/
  projPrim :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4 →ₗ[ℚ] ℚ × ℚ
  /-- Retraction identity `projPrim ∘ inclPrim = id`. -/
  projPrim_comp_inclPrim : projPrim.comp inclPrim = LinearMap.id
  /-- Every vector in the 2D primitive plane is a canonical rational `(2, 2)` Hodge class. -/
  inclPrim_mem_hodgeClasses :
    ∀ v : ℚ × ℚ,
      inclPrim v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 2).hodgeClasses
  /-- All canonical algebraic cycle classes at `p = 2` lie in `ker projPrim`. -/
  projPrim_cycleClassMap_eq_zero :
    ∀ z : RationalCodimCycle X 2,
      projPrim (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) 2 z) = 0

attribute [instance] TwoDimObstructedFourfoldWitness.isSmooth
  TwoDimObstructedFourfoldWitness.isProj

/-- On every `W : TwoDimObstructedFourfoldWitness`, the canonical codimension-2 cycle class map
is provably non-zero (`cl_2 ≠ 0`)! -/
theorem twoDimModel_cycleClassMap_two_ne_zero (W : TwoDimObstructedFourfoldWitness) :
    smoothProjective_canonicalCycleClassMap (d := W.d) (toSpecC := W.toSpecC) 2 ≠ 0 :=
  canonicalCycleClassMap_ne_zero_of_irreducible W.d W.toSpecC W.η₂ W.hη₂

@[simp]
lemma TwoDimObstructedFourfoldWitness.projPrim_inclPrim
    (W : TwoDimObstructedFourfoldWitness) (v : ℚ × ℚ) :
    W.projPrim (W.inclPrim v) = v := by
  have h := LinearMap.congr_fun W.projPrim_comp_inclPrim v
  simpa using h

lemma TwoDimObstructedFourfoldWitness.inclPrim_injective
    (W : TwoDimObstructedFourfoldWitness) :
    Function.Injective W.inclPrim := by
  intro u v huv
  have h := congrArg W.projPrim huv
  rwa [W.projPrim_inclPrim, W.projPrim_inclPrim] at h

/-- The 2-dimensional primitive `(2, 2)` Hodge subspace `im(inclPrim) ⊆ H⁴_sing(X(ℂ), ℚ)`. -/
abbrev TwoDimObstructedFourfoldWitness.primSub (W : TwoDimObstructedFourfoldWitness) :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints W.toSpecC)) 4) :=
  LinearMap.range W.inclPrim

/-- `rotJ` acting on the primitive 2D summand `W.primSub` (and as the identity on `ker W.projPrim`,
which contains `canonicalAlgebraicClasses W.d W.toSpecC 2`) defines a zero-free-field
`HodgeSymmetryAction` at `p = 2`. -/
def twoDimSymmetryAction (W : TwoDimObstructedFourfoldWitness) :
    HodgeSymmetryAction Unit W.d W.toSpecC 2 where
  op _ := LinearMap.id + W.inclPrim.comp ((rotJ - LinearMap.id).comp W.projPrim)
  preserves_hodge _ α hα := by
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints W.toSpecC)) 4 := α
    change α' + W.inclPrim (rotJ (W.projPrim α') - W.projPrim α') ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := W.d)
        (toSpecC := W.toSpecC) 2).hodgeClasses
    exact (smoothProjective_canonicalPureHodgeStructureEven (d := W.d)
      (toSpecC := W.toSpecC) 2).hodgeClasses.add_mem hα (W.inclPrim_mem_hodgeClasses _)
  preserves_algebraic _ α hα := by
    rcases hα with ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change smoothProjective_canonicalCycleClassMap (d := W.d) (toSpecC := W.toSpecC) 2 z =
      smoothProjective_canonicalCycleClassMap (d := W.d) (toSpecC := W.toSpecC) 2 z +
        W.inclPrim (rotJ (W.projPrim (smoothProjective_canonicalCycleClassMap (d := W.d)
          (toSpecC := W.toSpecC) 2 z)) -
          W.projPrim (smoothProjective_canonicalCycleClassMap (d := W.d)
            (toSpecC := W.toSpecC) 2 z))
    rw [W.projPrim_cycleClassMap_eq_zero z, map_zero, sub_self, map_zero, add_zero]

@[simp]
lemma twoDimSymmetryAction_apply_inclPrim
    (W : TwoDimObstructedFourfoldWitness) (i : Unit) (v : ℚ × ℚ) :
    (twoDimSymmetryAction W).op i (W.inclPrim v) = W.inclPrim (rotJ v) := by
  change W.inclPrim v + W.inclPrim (rotJ (W.projPrim (W.inclPrim v)) -
      W.projPrim (W.inclPrim v)) =
    W.inclPrim (rotJ v)
  rw [W.projPrim_inclPrim, map_sub, add_sub_cancel]

/-- The 2D primitive Hodge summand `W.primSub` is **symmetry-irreducible** under
`twoDimSymmetryAction W`! -/
theorem twoDimSymmetry_top_irreducible (W : TwoDimObstructedFourfoldWitness) :
    (twoDimSymmetryAction W).IsIrreducible W.primSub := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact W.inclPrim_mem_hodgeClasses v
  · rintro i _ ⟨v, rfl⟩
    exact ⟨rotJ v, (twoDimSymmetryAction_apply_inclPrim W i v).symm⟩
  · intro hbot
    let e10 : RationalSingularCohomology (TopCat.of (ComplexPoints W.toSpecC)) 4 :=
      W.inclPrim ((1 : ℚ), (0 : ℚ))
    have hmem : e10 ∈ (⊥ : Submodule ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints W.toSpecC)) 4)) := by
      have h1 : e10 ∈ W.primSub := ⟨(1, 0), rfl⟩
      rwa [hbot] at h1
    have h0 : e10 = 0 := hmem
    have h := congrArg W.projPrim h0
    dsimp [e10] at h
    rw [W.projPrim_inclPrim, map_zero] at h
    exact one_ne_zero (congrArg Prod.fst h)
  · intro N hNle hInv
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      obtain ⟨v₀, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      rcases hNle hvN with ⟨v, rfl⟩
      have hJvN : (twoDimSymmetryAction W).op () (W.inclPrim v) ∈ N := hInv () _ hvN
      rw [twoDimSymmetryAction_apply_inclPrim] at hJvN
      have hv_ne : v ≠ 0 := fun h ↦ hv0 (by simp [h])
      have hdet : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
        intro hsum
        have ha : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hb : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        exact hv_ne (Prod.ext ha hb)
      refine le_antisymm hNle ?_
      rintro _ ⟨w, rfl⟩
      let c₁ : ℚ := (w.1 * v.1 + w.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2)
      let c₂ : ℚ := (-w.1 * v.2 + w.2 * v.1) / (v.1 ^ 2 + v.2 ^ 2)
      have hw : w = c₁ • v + c₂ • rotJ v := by
        apply Prod.ext
        · change w.1 = c₁ * v.1 + c₂ * (-v.2)
          dsimp [c₁, c₂]
          field_simp [hdet]
          ring
        · change w.2 = c₁ * v.2 + c₂ * v.1
          dsimp [c₁, c₂]
          field_simp [hdet]
          ring
      have hw₀ : W.inclPrim w = c₁ • W.inclPrim v + c₂ • W.inclPrim (rotJ v) := by
        rw [← map_smul, ← map_smul, ← map_add, ← hw]
      rw [hw₀]
      exact N.add_mem (N.smul_mem c₁ hvN) (N.smul_mem c₂ hJvN)

/-- Concrete Griffiths normal-function invariant `δν` detecting the first primitive coordinate in
`ℚ × ℚ` while vanishing identically on all canonical algebraic cycle classes. -/
def twoDimGriffithsPackage (W : TwoDimObstructedFourfoldWitness) :
    GriffithsNormalFunctionPackage W.d W.toSpecC 2 where
  InfObs := ℚ
  deltaNu := (LinearMap.fst ℚ ℚ ℚ).comp W.projPrim
  vanishes_on_cycles z := by
    change (LinearMap.fst ℚ ℚ ℚ)
      (W.projPrim (smoothProjective_canonicalCycleClassMap (d := W.d)
        (toSpecC := W.toSpecC) 2 z)) = 0
    rw [W.projPrim_cycleClassMap_eq_zero z, map_zero]

/-- **End-to-End Track 2 × Track 3 Stress-Test Theorem (Zero-Free-Field)**:
On any `W : TwoDimObstructedFourfoldWitness`, detecting a nonzero Griffiths invariant
`δν(e₁) = 1 ≠ 0` on JUST ONE vector in the 2D `rotJ`-irreducible primitive summand `W.primSub`
automatically amplifies to a **2-dimensional Clay Hodge defect lower bound**
`2 ≤ dim_ℚ Δ²_Clay(W)` and refutes `SatisfiesClayHodgeConjectureAt W.d W.toSpecC 2`! -/
theorem twoDimModel_amplified_defect_ge_two (W : TwoDimObstructedFourfoldWitness) :
    ¬ SatisfiesClayHodgeConjectureAt W.d W.toSpecC 2 ∧
      2 ≤ Module.finrank ℚ (ClayHodgeDefect W.d W.toSpecC 2) := by
  let α₀ : RationalSingularCohomology (TopCat.of (ComplexPoints W.toSpecC)) 4 :=
    W.inclPrim ((1 : ℚ), (0 : ℚ))
  have h10_prim : α₀ ∈ W.primSub := ⟨(1, 0), rfl⟩
  have h10_hodge : α₀ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := W.d)
      (toSpecC := W.toSpecC) 2).hodgeClasses :=
    W.inclPrim_mem_hodgeClasses (1, 0)
  have hne : (twoDimGriffithsPackage W).deltaNu α₀ ≠ 0 := by
    change (LinearMap.fst ℚ ℚ ℚ) (W.projPrim (W.inclPrim ((1 : ℚ), (0 : ℚ)))) ≠ 0
    rw [W.projPrim_inclPrim]
    exact one_ne_zero
  have hfail : ¬ SatisfiesClayHodgeConjectureAt W.d W.toSpecC 2 :=
    counterexample_via_griffiths_invariant (twoDimGriffithsPackage W) h10_hodge hne
  have hamp := obstruction_amplifies_to_full_irreducible_defect
    (twoDimSymmetryAction W)
    (twoDimSymmetry_top_irreducible W)
    (twoDimGriffithsPackage W).toObstructionInvariant
    (α := α₀)
    h10_prim
    hne
  have hdim2 : Module.finrank ℚ W.primSub = 2 := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective W.inclPrim W.inclPrim_injective).symm]
    simp [Module.finrank_prod, Module.finrank_self]
  exact ⟨hfail, by linarith [hamp.2, hdim2]⟩

end HodgeConjecture.Research
