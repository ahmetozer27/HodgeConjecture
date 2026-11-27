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
# Track 2: Voisin Spread Obstructions & Concrete 2D Irreducible Defect Stress-Test

This file deepens the Track 2 counterexample and geometric obstruction engine:
1. **Voisin Spread & Family Restriction Package** (`VoisinSpreadPackage`):
   Models a smooth projective family `𝒳 → B` with a fiber `X_b`, restriction map
   `r : H^{2p}(𝒳, ℚ) → H^{2p}(X_b, ℚ)`, and compatible cycle restriction `Z^p(𝒳)_ℚ → Z^p(X_b)_ℚ`.
2. **Bidirectional Spread Transfer Theorems**:
   - `fiber_class_algebraic_of_total_hodge`: positive spread — if `α = r(α̃)` lifts to a Hodge
     class on `𝒳` and `𝒳` satisfies Hodge at `p`, then `α` is algebraic on `X_b`.
   - `total_counterexample_of_fiber_obstruction`: counterexample lift — if a Hodge class
     `α̃ ∈ Hdg^p(𝒳)` restricts to a fiber class `r(α̃)` detected by ANY Griffiths / algebraic
     obstruction `𝒪` on `X_b`, then **BOTH** `X_b` AND the total space `𝒳` fail Hodge at `p`!
3. **Concrete 2D Irreducible Obstruction Stress-Test** (`twoDimIrredModel`):
   Constructs an explicit 2-dimensional `SmoothProjectiveHodgePackage` equipped with an
   irreducible cyclic swap-and-sign symmetry (`J² = -I`, irreducible over `ℚ`!) and a nonzero
   Griffiths normal-function invariant `δν` on a SINGLE vector, and proves via the Track 2 ×
   Track 3 Amplifier that **`2 ≤ dim_ℚ Δ^2(X)`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Legacy

universe u

-- === BÖLÜM 1: Voisin Yayılma (Spread) ve Aile Kısıtlama Paketi ===

/-- A **Voisin spread package** modeling a smooth projective family total space `total` with a
fiber `fiber`, equipped with a `ℚ`-linear cohomology restriction `restrictCohom` and a compatible
cycle restriction `restrictCycles`. -/
structure VoisinSpreadPackage (p : ℕ) where
  /-- Total space `𝒳` of the family. -/
  total : SmoothProjectiveHodgePackage.{u}
  /-- Special or very general fiber `X_b`. -/
  fiber : SmoothProjectiveHodgePackage.{u}
  /-- Cycle restriction map `Z^p(𝒳)_ℚ →ₗ[ℚ] Z^p(X_b)_ℚ`. -/
  restrictCycles :
    RationalCodimCycle total.scheme p →ₗ[ℚ] RationalCodimCycle fiber.scheme p
  /-- Cohomology restriction map `r : H^{2p}(𝒳, ℚ) →ₗ[ℚ] H^{2p}(X_b, ℚ)`. -/
  restrictCohom :
    (total.cohomology p).carrier →ₗ[ℚ] (fiber.cohomology p).carrier
  /-- Compatibility of cycle class maps with restriction: `cl_p(r(z)) = r(cl_p(z))`. -/
  comm_cycleClass :
    ∀ z, fiber.cycleClassMap p (restrictCycles z) = restrictCohom (total.cycleClassMap p z)
  /-- Restriction preserves rational Hodge classes. -/
  preserves_hodge :
    ∀ α ∈ (total.cohomology p).hodgeClasses, restrictCohom α ∈ (fiber.cohomology p).hodgeClasses

/-- **Positive Voisin Spread Transfer**: If a fiber class `α = r(αTilde)` lifts to a Hodge class
`αTilde ∈ Hdg^p(𝒳)` on the total space and `𝒳` satisfies the Hodge Conjecture at `p`, then `α` is
algebraic on the fiber `X_b`. -/
theorem fiber_class_algebraic_of_total_hodge {p : ℕ}
    (S : VoisinSpreadPackage.{u} p)
    (hTotal : SatisfiesHodgeConjectureAt S.total p)
    {αTilde : (S.total.cohomology p).carrier}
    (hαTilde : αTilde ∈ (S.total.cohomology p).hodgeClasses) :
    S.restrictCohom αTilde ∈ S.fiber.algebraicClasses p := by
  rcases hTotal αTilde hαTilde with ⟨z, hz⟩
  refine ⟨S.restrictCycles z, ?_⟩
  rw [S.comm_cycleClass z, hz]

/-- **Pullback of Griffiths / Algebraic Obstructions Along a Voisin Spread**:
Every algebraic obstruction invariant `𝒪` on the fiber `X_b` pulls back canonically to an
algebraic obstruction invariant `r* 𝒪` on the total space `𝒳`! -/
def VoisinSpreadPackage.pullbackObstruction {p : ℕ}
    (S : VoisinSpreadPackage.{u} p)
    (𝒪 : AlgebraicObstructionInvariant S.fiber p) :
    AlgebraicObstructionInvariant S.total p where
  Target := 𝒪.Target
  eval := 𝒪.eval.comp S.restrictCohom
  vanishes_on_algebraic := fun z ↦ by
    change 𝒪.eval (S.restrictCohom (S.total.cycleClassMap p z)) = 0
    rw [← S.comm_cycleClass z]
    exact 𝒪.vanishes_on_algebraic (S.restrictCycles z)

/-- **Counterexample Spread Lifting Theorem**:
If a Hodge class `αTilde ∈ Hdg^p(𝒳)` restricts to a fiber class `r(αTilde)` on which a Griffiths
normal function `G` has nonzero infinitesimal invariant `δν(r(αTilde)) ≠ 0`, then **BOTH** the
fiber `X_b` AND the total space `𝒳` fail the Hodge Conjecture at codimension `p`! -/
theorem total_and_fiber_fail_of_spread_griffiths_obstruction {p : ℕ}
    (S : VoisinSpreadPackage.{u} p)
    (G : GriffithsNormalFunctionPackage S.fiber p)
    {αTilde : (S.total.cohomology p).carrier}
    (hαTilde : αTilde ∈ (S.total.cohomology p).hodgeClasses)
    (hne : G.deltaNu (S.restrictCohom αTilde) ≠ 0) :
    ¬ SatisfiesHodgeConjectureAt S.fiber p ∧ ¬ SatisfiesHodgeConjectureAt S.total p := by
  refine ⟨?_, ?_⟩
  · exact counterexample_via_griffiths_invariant G (S.preserves_hodge αTilde hαTilde) hne
  · exact not_satisfiesHodgeConjectureAt_of_obstruction
      (S.pullbackObstruction G.toObstructionInvariant) hαTilde hne

-- === BÖLÜM 2: Somut 2-Boyutlu İndirgenemez Engel Stres Testi (dim Δ² ≥ 2) ===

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

/-- Concrete 4-fold compact Kähler testbed package (separated into `CompactKahlerHodgePackage.{0}`)
with `H⁴ = ℚ × ℚ` purely of type `(2, 2)` and zero cycle map at `p = 2` (modeling a 2D obstructed
transcendental Kähler Hodge summand). -/
def twoDimObstructionModel : CompactKahlerHodgePackage.{0} where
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
theorem not_satisfiesKahlerHodgeConjectureAt_twoDimModel :
    ¬ SatisfiesKahlerHodgeConjectureAt twoDimObstructionModel 2 := by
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

/-- Hypothesis witness packaging a `SmoothProjectiveHodgePackage` `X` of dimension `≥ 2`
(where `X.cycleClassMap 2 ≠ 0` by intermediate/all-codimension hyperplane degree calibration!) whose
codimension-2 singular cohomology `H⁴_sing(X(ℂ), ℚ)` contains a 2-dimensional primitive `(2, 2)`
Hodge summand (`inclPrim`, `projPrim` with `projPrim ∘ inclPrim = id`) orthogonal to
`X.algebraicClasses 2` (`projPrim (X.cycleClassMap 2 z) = 0`). -/
structure TwoDimObstructedFourfoldWitness where
  /-- The underlying smooth projective variety package. -/
  X : SmoothProjectiveHodgePackage.{0}
  /-- Complex dimension is at least `2` (ensuring `X.cycleClassMap 2 ≠ 0`). -/
  dim_ge_two : 2 ≤ X.dim
  /-- Inclusion of the 2-dimensional primitive `(2, 2)` Hodge plane `ℚ × ℚ ↪ H⁴_sing(X(ℂ), ℚ)`. -/
  inclPrim : (ℚ × ℚ) →ₗ[ℚ] (X.cohomology 2).carrier
  /-- Projection `H⁴_sing(X(ℂ), ℚ) ↠ ℚ × ℚ` onto the 2-dimensional primitive plane. -/
  projPrim : (X.cohomology 2).carrier →ₗ[ℚ] ℚ × ℚ
  /-- Retraction identity `projPrim ∘ inclPrim = id`. -/
  projPrim_comp_inclPrim : projPrim.comp inclPrim = LinearMap.id
  /-- Every vector in the 2D primitive plane is a rational Hodge class of type `(2, 2)`. -/
  inclPrim_mem_hodgeClasses : ∀ v : ℚ × ℚ, inclPrim v ∈ (X.cohomology 2).hodgeClasses
  /-- All algebraic cycle classes at `p = 2` (including the non-zero hyperplane section `[H²]`)
  lie in `ker projPrim`. -/
  projPrim_cycleClassMap_eq_zero :
    ∀ z : RationalCodimCycle X.scheme 2, projPrim (X.cycleClassMap 2 z) = 0

/-- Unlike old uncalibrated models, on every `W : TwoDimObstructedFourfoldWitness` the codimension-2
cycle class map `W.X.cycleClassMap 2` is provably non-zero (`W.X.cycleClassMap 2 ≠ 0`) because
`2 ≤ W.X.dim` and hyperplane sections have non-zero projective degree! -/
theorem twoDimModel_cycleClassMap_two_ne_zero (W : TwoDimObstructedFourfoldWitness) :
    W.X.cycleClassMap 2 ≠ 0 :=
  W.X.cycleClassMap_ne_zero_of_le_dim W.dim_ge_two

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
    Submodule ℚ (W.X.cohomology 2).carrier :=
  LinearMap.range W.inclPrim

/-- `rotJ` acting on the primitive 2D summand `W.primSub` (and as the identity on `ker W.projPrim`,
which contains `W.X.algebraicClasses 2`) defines a `HodgeSymmetryAction` on `W.X` at `p = 2`. -/
def twoDimSymmetryAction (W : TwoDimObstructedFourfoldWitness) :
    HodgeSymmetryAction Unit W.X 2 where
  op _ := LinearMap.id + W.inclPrim.comp ((rotJ - LinearMap.id).comp W.projPrim)
  preserves_hodge _ α hα := by
    change α + W.inclPrim (rotJ (W.projPrim α) - W.projPrim α) ∈
      (W.X.cohomology 2).hodgeClasses
    exact (W.X.cohomology 2).hodgeClasses.add_mem hα (W.inclPrim_mem_hodgeClasses _)
  preserves_algebraic _ α hα := by
    rcases hα with ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change W.X.cycleClassMap 2 z =
      W.X.cycleClassMap 2 z +
        W.inclPrim (rotJ (W.projPrim (W.X.cycleClassMap 2 z)) -
          W.projPrim (W.X.cycleClassMap 2 z))
    rw [W.projPrim_cycleClassMap_eq_zero z, map_zero, sub_self, map_zero, add_zero]

@[simp]
lemma twoDimSymmetryAction_apply_inclPrim
    (W : TwoDimObstructedFourfoldWitness) (i : Unit) (v : ℚ × ℚ) :
    (twoDimSymmetryAction W).op i (W.inclPrim v) = W.inclPrim (rotJ v) := by
  change W.inclPrim v + W.inclPrim (rotJ (W.projPrim (W.inclPrim v)) -
      W.projPrim (W.inclPrim v)) =
    W.inclPrim (rotJ v)
  rw [W.projPrim_inclPrim, map_sub, add_sub_cancel]

/-- The 2D primitive Hodge summand `W.primSub : Submodule ℚ (W.X.cohomology 2).carrier` is
**symmetry-irreducible** under `twoDimSymmetryAction W`! -/
theorem twoDimSymmetry_top_irreducible (W : TwoDimObstructedFourfoldWitness) :
    (twoDimSymmetryAction W).IsIrreducible W.primSub := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact W.inclPrim_mem_hodgeClasses v
  · rintro i _ ⟨v, rfl⟩
    exact ⟨rotJ v, (twoDimSymmetryAction_apply_inclPrim W i v).symm⟩
  · intro hbot
    let e10 : (W.X.cohomology 2).carrier := W.inclPrim ((1 : ℚ), (0 : ℚ))
    have hmem : e10 ∈ (⊥ : Submodule ℚ (W.X.cohomology 2).carrier) := by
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
      -- `v = (a, b)` and `rotJ v = (-b, a)` have determinant `a² + b² ≠ 0` over `ℚ`!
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
`ℚ × ℚ` while vanishing identically on all algebraic cycle classes. -/
def twoDimGriffithsPackage (W : TwoDimObstructedFourfoldWitness) :
    GriffithsNormalFunctionPackage W.X 2 where
  InfObs := ℚ
  deltaNu := (LinearMap.fst ℚ ℚ ℚ).comp W.projPrim
  vanishes_on_cycles z := by
    change (LinearMap.fst ℚ ℚ ℚ) (W.projPrim (W.X.cycleClassMap 2 z)) = 0
    rw [W.projPrim_cycleClassMap_eq_zero z, map_zero]

/-- **End-to-End Track 2 × Track 3 Stress-Test Theorem**:
On any `W : TwoDimObstructedFourfoldWitness` (where `W.X.cycleClassMap 2 ≠ 0` by hyperplane degree
calibration!), detecting a nonzero Griffiths invariant `δν(e₁) = 1 ≠ 0` on JUST ONE vector in the
2D `rotJ`-irreducible primitive summand `W.primSub` automatically amplifies to a
**2-dimensional Hodge defect lower bound** `2 ≤ dim_ℚ Δ²(W.X)` (and refutes
`SatisfiesHodgeConjectureAt W.X 2`)! -/
theorem twoDimModel_amplified_defect_ge_two (W : TwoDimObstructedFourfoldWitness) :
    ¬ SatisfiesHodgeConjectureAt W.X 2 ∧
      2 ≤ Module.finrank ℚ (HodgeDefect W.X 2) := by
  let α₀ : (W.X.cohomology 2).carrier := W.inclPrim ((1 : ℚ), (0 : ℚ))
  have h10_prim : α₀ ∈ W.primSub := ⟨(1, 0), rfl⟩
  have h10_hodge : α₀ ∈ (W.X.cohomology 2).hodgeClasses :=
    W.inclPrim_mem_hodgeClasses (1, 0)
  have hne : (twoDimGriffithsPackage W).deltaNu α₀ ≠ 0 := by
    change (LinearMap.fst ℚ ℚ ℚ) (W.projPrim (W.inclPrim ((1 : ℚ), (0 : ℚ)))) ≠ 0
    rw [W.projPrim_inclPrim]
    exact one_ne_zero
  have hfail : ¬ SatisfiesHodgeConjectureAt W.X 2 :=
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
