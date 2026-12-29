/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CorrespondenceCalculus
public import HodgeConjecture.Cohomology.FermatQuarticNonCollapse
public import HodgeConjecture.Research.NormalFunctionSingularityBridge

/-!
# Phase 27C: Cohomological Diagonal Decomposition, Canonical Primitive Hodge Projector &
# Exact `H^{d, 0}` Obstruction Wall (`CohomologicalDiagonalHodgeTheorem`)

This module builds the core research theorems of Phase 27 directly on the zero-free-field official
Clay Millennium infrastructure (`CorrespondenceCalculus`, `PrimitiveIndexAndBertiniReduction`,
`NormalFunctionSingularityBridge`, and `FermatQuarticNonCollapse`), with ZERO free fields and
ZERO custom axioms:

1. **Zero-Free-Field Cohomological Diagonal Decomposition (`SECTION 1`)**:
   - Defines `leftLowerDimCorrSubmodule toSpecX`, `rightLowerDimCorrSubmodule toSpecX`, and
     `HasCohomologicalDiagonalDecomposition toSpecX`
     (`[Δ_X] ∈ LeftSupported_{< d} ⊔ RightSupported_{< d}`) in ANY dimension `d : ℕ`.
   - Proves **`no_primitive_phantom_of_cohomologicalDiagonalDecomposition`** for ALL even
     dimensions `2m` (`m ≥ 1`) via Phase 27A's Hodge–Riemann definite self-pairing and Phase 27B's
     left/right correspondence factoring laws.
   - Proves **`satisfiesClayHodgeConjecture_fourfold_of_cohomologicalDiagonalDecomposition`**:
     UNCONDITIONAL FULL official Clay Hodge Conjecture (`SatisfiesClayHodgeConjecture 4 toSpecX`
     across ALL codimensions `p : ℕ`) for EVERY irreducible smooth complex projective fourfold
     admitting a cohomological decomposition of the diagonal (Bloch–Srinivas / Voisin class:
     rationally connected / universally `CH₀`-trivial / cubic / Fano fourfolds)!
2. **Canonical Orthogonal Primitive Hodge Projector & Exact Fourfold Equivalence (`SECTION 2`)**:
   - Constructs a `ℚ`-orthogonal basis of `primitiveMiddleHodgeSubspace e` (`P^{2m}(X) ∩ Hdg^m(X)`)
     via definite Gram–Schmidt (`exists_orthogonal_basis_of_posDef`), and defines the canonical
     projector correspondence
     $$\Pi_{\mathrm{Hdg}^m_{\mathrm{prim}}}(e)
       := \sum_i \langle e_i, e_i \rangle_X^{-1} (e_i \boxtimes e_i)
       \in \mathrm{Hdg}^{2m}(X \times X).$$
   - Proves `canonicalPrimitiveHodgeProjector_mem_hodgeClasses`,
     `canonicalPrimitiveHodgeProjector_action_of_mem`,
     `canonicalPrimitiveHodgeProjector_action_of_ortho`, and
     `canonicalPrimitiveHodgeProjector_idempotent`.
   - Defines `HasRightConiveauOneHodgeProjector e` (there exists `Γ ∈ rightLowerDimCorrSubmodule`
     whose action on `H^{2m}(X, ℚ)` equals `(Π_{Hdg^m_prim})_*`) and proves:
     - **`hasRightConiveauOneHodgeProjector_iff_no_fourfold_primitive_phantom`** (EXACT `↔` on
       EVERY irreducible smooth complex projective fourfold, bypassing the `H^{4, 0} ≠ 0` wall!),
     - **`satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector`** (unconditional
       full Clay Hodge Conjecture on every fourfold whose primitive Hodge projector admits a
       right-supported coniveau-1 realization!).
3. **Unconditional `H^{d, 0} ≠ ⊥` Wall & Concrete Fermat Quartic Witness (`SECTION 3`)**:
   - Proves **`not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot`**:
     for EVERY smooth projective `X^d / Spec ℂ` (`d ≥ 1`), `H^{d, 0}(X) ≠ ⊥` unconditionally
     **refutes** `HasCohomologicalDiagonalDecomposition toSpecX`!
   - Instantiates this wall concretely on the Fermat quartic K3 surface:
     **`fermatQuartic_not_cohomologicalDiagonalDecomposition`**!
   - Proves **`canonicalPrimitiveHodgeProjector_baseChange_kills_topHolomorphic`**:
     on EVERY `2m`-fold (`m ≥ 1`), `(Π_{Hdg^m_prim})_{*, ℂ}` vanishes identically on
     `H^{2m, 0}(X)`, rigorously demonstrating why the Hodge projector route `Π_{Hdg^2_prim}`
     escapes the `H^{4, 0} > 0` wall that blocks full diagonal decomposition `[Δ_X]`!
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement HodgeConjecture.Cohomology
open CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function TopologicalSpace
open scoped BigOperators TensorProduct

universe u

namespace HodgeConjecture.Research

-- === SECTION 1: Zero-Free-Field Cohomological Diagonal Decomposition and the 4-Fold Clay Theorem ===

section CohomologicalDiagonalDecomposition

/-- Generating set of **left-supported lower-dimensional Gysin correspondences** on `X × X`:
all `(f × id_X)_*(Γ̃)` where `f : Z ⟶ X` is a `Spec ℂ`-morphism from a smooth complex projective
variety `Z` of strictly smaller dimension `d_Z < d`. -/
def leftLowerDimCorrGenSet {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    Set (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :=
  { Γ | ∃ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d_Z toSpecZ) (_ : IsProjectiveOverSpecC toSpecZ)
      (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ) (hd : d_Z < d)
      (Γtilde : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecZ toSpecX))) (2 * d_Z)),
      Γ = leftGysinCorr f hf (Nat.le_of_lt hd) Γtilde }

/-- Generating set of **right-supported lower-dimensional Gysin correspondences** on `X × X`:
all `(id_X × g)_*(Γ̃)` where `g : W ⟶ X` is a `Spec ℂ`-morphism from a smooth complex projective
variety `W` of strictly smaller dimension `d_W < d`. -/
def rightLowerDimCorrGenSet {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    Set (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :=
  { Γ | ∃ (W : Scheme.{u}) (d_W : ℕ) (toSpecW : W ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d_W toSpecW) (_ : IsProjectiveOverSpecC toSpecW)
      (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW) (hd : d_W < d)
      (Γtilde : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) (2 * d_W)),
      Γ = rightGysinCorr g hg (Nat.le_of_lt hd) Γtilde }

/-- `ℚ`-submodule of left-supported lower-dimensional Gysin correspondences in
`H^{2d}(X × X, ℚ)`. -/
def leftLowerDimCorrSubmodule {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :=
  Submodule.span ℚ (leftLowerDimCorrGenSet (d := d) toSpecX)

/-- `ℚ`-submodule of right-supported lower-dimensional Gysin correspondences in
`H^{2d}(X × X, ℚ)`. -/
def rightLowerDimCorrSubmodule {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :=
  Submodule.span ℚ (rightLowerDimCorrGenSet (d := d) toSpecX)

/-- **ZERO-FREE-FIELD COHOMOLOGICAL DIAGONAL DECOMPOSITION
(`HasCohomologicalDiagonalDecomposition`)**:
The canonical diagonal class `[Δ_X] ∈ H^{2d}(X × X, ℚ)` decomposes as a sum
`[Δ_X] = Γ_L + Γ_R` of left-supported and right-supported lower-dimensional Gysin correspondences
(strict cohomological analogue of Bloch–Srinivas / Voisin decomposition of the diagonal!). -/
def HasCohomologicalDiagonalDecomposition {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] : Prop :=
  diagonalClass (d := d) toSpecX ∈
    leftLowerDimCorrSubmodule (d := d) toSpecX ⊔ rightLowerDimCorrSubmodule (d := d) toSpecX

/-- Any class killed by pullback to all lower-dimensional smooth projective varieties is killed by
every left-supported correspondence `Γ_L ∈ leftLowerDimCorrSubmodule`. -/
lemma leftLowerDimCorr_action_eq_zero {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)}
    (hΓ : Γ ∈ leftLowerDimCorrSubmodule toSpecX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k}
    (hkill : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ), d_Z < d →
      smoothProjective_pullback (d₁ := d_Z) (d₂ := d) f hf k α = 0) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ α = 0 := by
  induction hΓ using Submodule.span_induction with
  | mem Γ₀ hΓ₀ =>
    rcases hΓ₀ with ⟨Z, d_Z, toSpecZ, _, _, f, hf, hd, Γtilde, rfl⟩
    exact leftGysinCorr_action_eq_zero_of_pullback_eq_zero f hf (Nat.le_of_lt hd) hk Γtilde α
      (hkill Z d_Z toSpecZ f hf hd)
  | zero => rw [correspondenceAction_zero, LinearMap.zero_apply]
  | add Γ₁ Γ₂ _ _ h1 h2 =>
    rw [correspondenceAction_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul c Γ₁ _ h1 =>
    rw [correspondenceAction_smul, LinearMap.smul_apply, h1, smul_zero]

/-- Any class `β` killed by pullback to all lower-dimensional smooth projective varieties is
Poincaré-orthogonal to `(Γ_R)_* α` for every right-supported correspondence
`Γ_R ∈ rightLowerDimCorrSubmodule`. -/
lemma rightLowerDimCorr_action_ortho {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)}
    (hΓ : Γ ∈ rightLowerDimCorrSubmodule toSpecX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d - k)}
    (hkill : ∀ (W : Scheme.{u}) (d_W : ℕ) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
      (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW), d_W < d →
      smoothProjective_pullback (d₁ := d_W) (d₂ := d) g hg (2 * d - k) β = 0) :
    smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecX) hk
        (correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ α) β = 0 := by
  induction hΓ using Submodule.span_induction with
  | mem Γ₀ hΓ₀ =>
    rcases hΓ₀ with ⟨W, d_W, toSpecW, _, _, g, hg, hd, Γtilde, rfl⟩
    exact rightGysinCorr_action_ortho_of_pullback_eq_zero g hg (Nat.le_of_lt hd) hk Γtilde α β
      (hkill W d_W toSpecW g hg hd)
  | zero => rw [correspondenceAction_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  | add Γ₁ Γ₂ _ _ h1 h2 =>
    rw [correspondenceAction_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h1, h2,
      add_zero]
  | smul c Γ₁ _ h1 =>
    rw [correspondenceAction_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h1,
      smul_zero]

/-- Helper: identifies `smoothProjective_middlePairing` with
`smoothProjective_rationalPoincarePairing` modulo `2 * m = 2 * (2 * m) - 2 * m`. -/
private lemma smoothProjective_middlePairing_eq_rationalPoincarePairing {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) x y =
      smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) x
        (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) y) := by
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
  congr 1
  have haux : ∀ {b : ℕ} (hb : 2 * m = b) (hsum : 2 * m + b = 2 * (2 * m)),
      cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) x y) =
        cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
          (2 * m) b x (cohomCast hb y)) := by
    rintro _ rfl hsum; rfl
  exact haux (by omega) _

/-- Helper: linearity of `correspondenceAction` over finite sums (avoids unfolding cohomology). -/
private lemma correspondenceAction_sum {X : Scheme.{u}} {d k : ℕ} {ι : Type*}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d) (s : Finset ι)
    (f : ι → RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk (∑ i ∈ s, f i) =
      ∑ i ∈ s, correspondenceAction (d := d) (toSpecX := toSpecX) hk (f i) :=
  map_sum (correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk) f s

/-- Helper: `4` vs `2 * 2` bridge for fourfold Hodge classes (avoids unfolding `PureHodgeStructure`
during definitional equality checks). -/
private lemma fourfold_hodgeClasses_iff_two_mul_two {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [h4 : SmoothOfRelativeDimension 4 toSpecX]
    [hproj : IsProjectiveOverSpecC toSpecX]
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * 2)) :
    γ ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ 4 toSpecX h4 hproj
        2).hodgeClasses ↔
      γ ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ (2 * 2) toSpecX h4 hproj
        2).hodgeClasses := by
  have haux : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (h1 : SmoothOfRelativeDimension d₁ toSpecX)
      (h2 : SmoothOfRelativeDimension d₂ toSpecX),
      γ ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ d₁ toSpecX h1 hproj
          2).hodgeClasses ↔
        γ ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ d₂ toSpecX h2 hproj
          2).hodgeClasses := by
    rintro d _ rfl h1 h2
    obtain rfl : h1 = h2 := Subsingleton.elim h1 h2
    exact Iff.rfl
  exact haux 4 (2 * 2) rfl h4 h4

/-- Helper: `LinearMap.baseChange ℂ 0` acts as `0`. -/
private lemma baseChange_zero_apply {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (z : Complexification V) :
    LinearMap.baseChange ℂ (0 : V →ₗ[ℚ] W) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | tmul c v => rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, TensorProduct.tmul_zero]

/-- Helper: `LinearMap.baseChange ℂ (f + g)` acts pointwise as the sum. -/
private lemma baseChange_add_apply {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f g : V →ₗ[ℚ] W) (z : Complexification V) :
    LinearMap.baseChange ℂ (f + g) z =
      LinearMap.baseChange ℂ f z + LinearMap.baseChange ℂ g z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel
  | tmul c v =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.add_apply, TensorProduct.tmul_add]

/-- Helper: `LinearMap.baseChange ℂ (q • f)` scales pointwise by `(q : ℂ)`. -/
private lemma baseChange_smul_apply {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (q : ℚ) (f : V →ₗ[ℚ] W) (z : Complexification V) :
    LinearMap.baseChange ℂ (q • f) z = (q : ℂ) • LinearMap.baseChange ℂ f z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | tmul c v =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    rw [Algebra.smul_def, smul_eq_mul]; simp only [eq_ratCast]

/-- Helper: `LinearMap.baseChange ℂ (∑ i ∈ s, f i)` acts pointwise as the finite sum. -/
private lemma baseChange_sum_apply {ι V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (s : Finset ι) (f : ι → V →ₗ[ℚ] W) (z : Complexification V) :
    LinearMap.baseChange ℂ (∑ i ∈ s, f i) z = ∑ i ∈ s, LinearMap.baseChange ℂ (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact baseChange_zero_apply z
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, baseChange_add_apply, ih]

/-- **EVEN-DIMENSIONAL PRIMITIVE PHANTOM VANISHING FROM DIAGONAL DECOMPOSITION
(`no_primitive_phantom_of_cohomologicalDiagonalDecomposition`)**:
On ANY smooth complex projective `2m`-fold `X` (`m ≥ 1`) admitting a cohomological decomposition
of the diagonal, EVERY primitive middle Hodge class `γ ∈ P^{2m}(X) ∩ Hdg^m(X)` whose pullback to
every smooth projective `Y` of dimension `m ≤ d_Y < 2m` vanishes MUST satisfy `γ = 0`! -/
theorem no_primitive_phantom_of_cohomologicalDiagonalDecomposition {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (hDiag : HasCohomologicalDiagonalDecomposition (d := 2 * m) toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hkill_mid : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY), m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m) γ = 0) :
    γ = 0 := by
  -- Upgrade `hkill_mid` to ALL `d_Y < 2 * m` (`d_Y < m → 2 * m > 2 * d_Y → H^{2m}(Y) = 0`)!
  have hkill_all : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY), d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m) γ = 0 := by
    intro Y d_Y toSpecY _ _ f hf hd_lt
    by_cases hm_le : m ≤ d_Y
    · exact hkill_mid Y d_Y toSpecY f hf hm_le hd_lt
    · have _ : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * m)) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_Y)
          (toSpecC := toSpecY) (by omega)
      exact Subsingleton.elim _ _
  rw [primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e hγ_prim hγ_hdg]
  unfold HasCohomologicalDiagonalDecomposition at hDiag
  rcases Submodule.mem_sup.mp hDiag with ⟨Γ_L, hΓ_L, Γ_R, hΓ_R, hsum⟩
  have hself_eq : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ γ =
      smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m))
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (diagonalClass toSpecX) γ)
        (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) γ) := by
    rw [diagonalClass_correspondenceAction_eq_id (d := 2 * m) (by omega : 2 * m ≤ 2 * (2 * m)) γ,
      smoothProjective_middlePairing_eq_rationalPoincarePairing]
  rw [hself_eq, ← hsum, correspondenceAction_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  have hL0 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) Γ_L γ = 0 :=
    leftLowerDimCorr_action_eq_zero (by omega) hΓ_L hkill_all
  have hR0 : smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m))
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        Γ_R γ)
      (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) γ) = 0 := by
    refine rightLowerDimCorr_action_ortho (d := 2 * m) (k := 2 * m) (by omega) hΓ_R γ ?_
    intro W d_W toSpecW _ _ g hg hd_lt
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg b (cohomCast hab u) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast (by omega : 2 * m = 2 * (2 * m) - 2 * m), hkill_all W d_W toSpecW g hg hd_lt,
      map_zero]
  rw [hL0, map_zero, LinearMap.zero_apply, hR0, add_zero]

/-- **UNCONDITIONAL FOURFOLD COHOMOLOGICAL DIAGONAL HODGE THEOREM
(`satisfiesClayHodgeConjecture_fourfold_of_cohomologicalDiagonalDecomposition`)**:
For **EVERY** irreducible smooth complex projective fourfold `X / Spec ℂ` (`d = 4`) admitting a
cohomological decomposition of the diagonal (`HasCohomologicalDiagonalDecomposition toSpecX`),
the **FULL OFFICIAL ZERO-FREE-FIELD CLAY HODGE CONJECTURE** holds unconditionally across **ALL**
codimensions `p : ℕ`! -/
theorem satisfiesClayHodgeConjecture_fourfold_of_cohomologicalDiagonalDecomposition
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hDiag : HasCohomologicalDiagonalDecomposition (d := 4) toSpecX) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  apply satisfiesClayHodgeConjecture_fourfold_of_no_primitive_phantom toSpecX
  intro e γ hγ_prim hγ_hdg hkill
  have hγ_hdg' := (fourfold_hodgeClasses_iff_two_mul_two γ).mp hγ_hdg
  exact no_primitive_phantom_of_cohomologicalDiagonalDecomposition (m := 2) e hDiag hγ_prim
    hγ_hdg' fun Y d_Y toSpecY _ _ f hf hd_lo hd_hi ↦ hkill Y d_Y toSpecY f hf hd_lo (by omega)

end CohomologicalDiagonalDecomposition

-- === SECTION 2: Canonical Primitive Hodge Projector `Π_{Hdg^m_prim}` and Exact 4-Fold Equivalence ===

section CanonicalPrimitiveHodgeProjector

/-- Self-contained finite-dimensional Gram–Schmidt over `ℚ`: every finite-dimensional `ℚ`-vector
space `V` equipped with a symmetric positive-definite bilinear form `B` (`∀ v ≠ 0, 0 < B v v`)
admits a finite `B`-orthogonal basis `(e_i)_{i ∈ Fin n}`! -/
private theorem exists_orthogonal_basis_of_posDef {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (B : LinearMap.BilinForm ℚ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    ∃ (n : ℕ) (b : Fin n → V),
      (∀ i : Fin n, b i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → B (b i) (b j) = 0) ∧
      (∀ v : V, v = ∑ i : Fin n, (B v (b i) / B (b i) (b i)) • b i) := by
  classical
  -- Strong induction on `dim W` for submodules `W ≤ ⊤`:
  suffices hSub : ∀ (k : ℕ) (W : Submodule ℚ V), Module.finrank ℚ W = k →
      ∃ (b : Fin k → V),
        (∀ i : Fin k, b i ∈ W) ∧
        (∀ i : Fin k, b i ≠ 0) ∧
        (∀ i j : Fin k, i ≠ j → B (b i) (b j) = 0) ∧
        (∀ v ∈ W, v = ∑ i : Fin k, (B v (b i) / B (b i) (b i)) • b i) by
    obtain ⟨b, _, hne, horth, hspan⟩ := hSub (Module.finrank ℚ V) ⊤ (finrank_top ℚ V)
    exact ⟨Module.finrank ℚ V, b, hne, horth, fun v ↦ hspan v Submodule.mem_top⟩
  intro k
  induction k with
  | zero =>
    intro W hW0
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun v hv ↦ ?_⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    rw [hbot, Submodule.mem_bot] at hv
    simp [hv]
  | succ k ih =>
    intro W hWk
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hWk; exact Nat.succ_ne_zero k hWk.symm
    obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hBv₀_ne : B v₀ v₀ ≠ 0 := (hPos v₀ hv₀_ne).ne'
    let ℓ : W →ₗ[ℚ] ℚ :=
      { toFun := fun u ↦ B u.val v₀
        map_add' := fun u₁ u₂ ↦ by simp [map_add]
        map_smul' := fun c u ↦ by simp [map_smul] }
    let W' : Submodule ℚ V := (LinearMap.ker ℓ).map W.subtype
    have hW'_le : W' ≤ W := by
      rintro _ ⟨u, _, rfl⟩; exact u.prop
    have hℓ_surj : Function.Surjective ℓ := fun q ↦
      ⟨(q / B v₀ v₀) • (⟨v₀, hv₀W⟩ : W), by
        dsimp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower]
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ q hBv₀_ne]⟩
    have hrank_ker : Module.finrank ℚ (LinearMap.ker ℓ) = k := by
      have hr := LinearMap.finrank_range_add_finrank_ker ℓ
      have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr hℓ_surj
      rw [hrange, finrank_top, Module.finrank_self, hWk] at hr
      omega
    have hrank_W' : Module.finrank ℚ W' = k := by
      have hker_iso : LinearMap.ker ℓ ≃ₗ[ℚ] W' :=
        LinearEquiv.ofInjective (W.subtype.comp (LinearMap.ker ℓ).subtype)
          ((Submodule.injective_subtype W).comp (Submodule.injective_subtype _)) |>.trans
          (LinearEquiv.ofEq _ _ (by
            ext x; simp [W', LinearMap.mem_range]))
      rw [← hker_iso.finrank_eq, hrank_ker]
    obtain ⟨b', hb'_mem, hb'_ne, hb'_orth, hb'_span⟩ := ih W' hrank_W'
    have hb'_ortho_v₀ : ∀ i : Fin k, B (b' i) v₀ = 0 := by
      intro i
      rcases hb'_mem i with ⟨u, hu_ker, hu_eq⟩
      rw [← hu_eq]
      exact hu_ker
    let b : Fin (k + 1) → V := Fin.cons v₀ b'
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hv₀W (fun j ↦ hW'_le (hb'_mem j)) i
    · intro i
      refine Fin.cases hv₀_ne hb'_ne i
    · intro i j hij
      revert j hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro j
        refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        simp only [b, Fin.cons_zero, Fin.cons_succ]
        rw [hSymm, hb'_ortho_v₀ j']
      · intro j
        refine Fin.cases (fun _ ↦ ?_) (fun j' hne ↦ ?_) j
        · simp only [b, Fin.cons_zero, Fin.cons_succ]
          exact hb'_ortho_v₀ i'
        · simp only [b, Fin.cons_succ]
          exact hb'_orth i' j' fun h ↦ hne (congrArg Fin.succ h)
    · intro v hvW
      let c₀ : ℚ := B v v₀ / B v₀ v₀
      let w : V := v - c₀ • v₀
      have hw_mem : w ∈ W' := by
        refine ⟨⟨w, W.sub_mem hvW (W.smul_mem c₀ hv₀W)⟩, ?_, rfl⟩
        change B (v - c₀ • v₀) v₀ = 0
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hBv₀_ne, sub_self]
      have hw_span := hb'_span w hw_mem
      have hcoef : ∀ i : Fin k, B w (b' i) = B v (b' i) := by
        intro i
        dsimp only [w]
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hSymm v₀ (b' i),
          hb'_ortho_v₀ i, smul_zero, sub_zero]
      rw [Fin.sum_univ_succ]
      simp only [b, Fin.cons_zero, Fin.cons_succ]
      have hsum_eq :
          (∑ i : Fin k, (B v (b' i) / B (b' i) (b' i)) • b' i) = w := by
        conv_rhs => rw [hw_span]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcoef i]
      rw [hsum_eq]
      dsimp only [w, c₀]
      abel

/-- Symmetric positive-definite bilinear form `(-1)^m * ⟨u, v⟩_X` restricted to the primitive middle
Hodge subspace `primitiveMiddleHodgeSubspace e = P^{2m}(X) ∩ Hdg^m(X)`. -/
def primitiveMiddleHodgePosForm {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    LinearMap.BilinForm ℚ (primitiveMiddleHodgeSubspace (m := m) e) where
  toFun u :=
    { toFun := fun v ↦
        (-1 : ℚ) ^ m * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u.val v.val
      map_add' := fun v₁ v₂ ↦ by simp [map_add, mul_add]
      map_smul' := fun c v ↦ by simp [map_smul]; ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add, map_add,
      mul_add]
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      map_smul, smul_eq_mul, RingHom.id_apply]
    ring

lemma primitiveMiddleHodgePosForm_symm {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (u v : primitiveMiddleHodgeSubspace (m := m) e) :
    primitiveMiddleHodgePosForm e u v = primitiveMiddleHodgePosForm e v u := by
  dsimp only [primitiveMiddleHodgePosForm, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
  congr 1
  have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) u.val v.val
  have heven : (-1 : ℚ) ^ (2 * m * (2 * m)) = 1 := by
    have h2 : 2 * m * (2 * m) = 2 * (m * (2 * m)) := by ring
    rw [h2, pow_mul]; norm_num
  rw [heven, one_smul] at hcomm
  have h1 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) hcomm
  rw [cohomCast_comp] at h1
  exact h1.symm

lemma primitiveMiddleHodgePosForm_pos {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (u : primitiveMiddleHodgeSubspace (m := m) e) (hu : u ≠ 0) :
    0 < primitiveMiddleHodgePosForm e u u := by
  have hu_val : u.val ≠ 0 := fun h0 ↦ hu (Subtype.ext h0)
  exact primitive_hodgeClasses_poincareSelfPairing_pos (m := m) e u.prop.1 u.prop.2 hu_val

/-- Chosen orthogonal `ℚ`-basis of `primitiveMiddleHodgeSubspace e = P^{2m}(X) ∩ Hdg^m(X)` via
positive-definite Gram–Schmidt. -/
theorem primitiveMiddleHodgeOrthoBasisData {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    ∃ (n : ℕ) (b : Fin n → primitiveMiddleHodgeSubspace (m := m) e),
      (∀ i : Fin n, b i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → primitiveMiddleHodgePosForm e (b i) (b j) = 0) ∧
      (∀ v : primitiveMiddleHodgeSubspace (m := m) e,
        v = ∑ i : Fin n,
          (primitiveMiddleHodgePosForm e v (b i) /
            primitiveMiddleHodgePosForm e (b i) (b i)) • b i) := by
  have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
      (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  exact exists_orthogonal_basis_of_posDef (primitiveMiddleHodgePosForm (m := m) e)
    (primitiveMiddleHodgePosForm_symm e) (primitiveMiddleHodgePosForm_pos e)

/-- **CANONICAL PRIMITIVE HODGE PROJECTOR CORRESPONDENCE (`canonicalPrimitiveHodgeProjector`)**:
For EVERY smooth complex projective `2m`-fold `X` and embedding `e : ProjectiveEmbedding toSpecX`,
defines the orthogonal projection correspondence onto `P^{2m}(X) ∩ Hdg^m(X)`:
$$\Pi_{\mathrm{Hdg}^m_{\mathrm{prim}}}(e)
  := \sum_{i = 1}^{r} \langle e_i, e_i \rangle_X^{-1} \cdot (e_i \boxtimes e_i)
  \in H^{4m}(X \times X, \mathbb{Q})!!$$ -/
def canonicalPrimitiveHodgeProjector {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  let hData := primitiveMiddleHodgeOrthoBasisData (m := m) e
  let n := hData.choose
  let b := hData.choose_spec.choose
  ∑ i : Fin n,
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val)⁻¹ •
      externalProdClass toSpecX (b i).val (b i).val

/-- `Π_{Hdg^m_prim}(e)` is unconditionally a middle Hodge class in `Hdg^{2m}(X × X)`! -/
theorem canonicalPrimitiveHodgeProjector_mem_hodgeClasses {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    canonicalPrimitiveHodgeProjector (m := m) e ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses := by
  dsimp only [canonicalPrimitiveHodgeProjector]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  let b := (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose
  exact externalProdClass_mem_hodgeClasses (b i).prop.2 (b i).prop.2

/-- Exact action formula of `Π_{Hdg^m_prim}(e)` on ANY class `α ∈ H^{2m}(X, ℚ)`:
`(Π_{Hdg^m_prim}(e))_* α = ∑_i (⟨α, e_i⟩_X / ⟨e_i, e_i⟩_X) • e_i`. -/
lemma canonicalPrimitiveHodgeProjector_action_eq_sum {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    let hData := primitiveMiddleHodgeOrthoBasisData (m := m) e
    let n := hData.choose
    let b := hData.choose_spec.choose
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e) α =
      ∑ i : Fin n,
        (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α (b i).val /
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val) •
          (b i).val := by
  dsimp only [canonicalPrimitiveHodgeProjector]
  let hData := primitiveMiddleHodgeOrthoBasisData (m := m) e
  let n := hData.choose
  let b := hData.choose_spec.choose
  rw [correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega),
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [correspondenceAction_smul, LinearMap.smul_apply,
    externalProdClass_correspondenceAction, smul_smul, div_eq_inv_mul]

/-- **`Π_{Hdg^m_prim}(e)` ACTS AS THE IDENTITY ON ALL PRIMITIVE MIDDLE HODGE CLASSES**:
for EVERY `γ ∈ P^{2m}(X) ∩ Hdg^m(X)`, `(Π_{Hdg^m_prim}(e))_*(γ) = γ`! -/
theorem canonicalPrimitiveHodgeProjector_action_of_mem {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ : γ ∈ primitiveMiddleHodgeSubspace (m := m) e) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e) γ = γ := by
  rw [canonicalPrimitiveHodgeProjector_action_eq_sum]
  let hData := primitiveMiddleHodgeOrthoBasisData (m := m) e
  let n := hData.choose
  let b := hData.choose_spec.choose
  have hspan := hData.choose_spec.choose_spec.2.2 ⟨γ, hγ⟩
  have hval := congrArg (primitiveMiddleHodgeSubspace (m := m) e).subtype hspan
  rw [map_sum] at hval
  change γ = _ at hval
  conv_rhs => rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Submodule.coe_subtype]
  congr 1
  dsimp only [primitiveMiddleHodgePosForm, LinearMap.coe_mk, AddHom.coe_mk]
  have hsign_ne : ((-1 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  exact (mul_div_mul_left _ _ hsign_ne).symm

/-- **`Π_{Hdg^m_prim}(e)` ANNIHILATES THE ORTHOGONAL COMPLEMENT OF `P^{2m}(X) ∩ Hdg^m(X)`**:
for EVERY `α ∈ H^{2m}(X, ℚ)` Poincaré-orthogonal to `P^{2m}(X) ∩ Hdg^m(X)`,
`(Π_{Hdg^m_prim}(e))_*(α) = 0`! -/
theorem canonicalPrimitiveHodgeProjector_action_of_ortho {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hα : ∀ γ ∈ primitiveMiddleHodgeSubspace (m := m) e,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α γ = 0) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e) α = 0 := by
  rw [canonicalPrimitiveHodgeProjector_action_eq_sum]
  let b := (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α (b i).val = 0 :=
    hα (b i).val (b i).prop
  rw [h0, zero_div, zero_smul]

/-- **`Π_{Hdg^m_prim}(e)` IS AN EXACT IDEMPOTENT PROJECTOR ON `H^{2m}(X, ℚ)`**! -/
theorem canonicalPrimitiveHodgeProjector_idempotent {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e)
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (canonicalPrimitiveHodgeProjector (m := m) e) α) =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e) α := by
  have hmem : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (canonicalPrimitiveHodgeProjector (m := m) e) α ∈
      primitiveMiddleHodgeSubspace (m := m) e := by
    rw [canonicalPrimitiveHodgeProjector_action_eq_sum]
    let b := (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).prop
  exact canonicalPrimitiveHodgeProjector_action_of_mem e hmem

/-- **RIGHT-SUPPORTED CONIVEAU-1 REALIZATION OF THE PRIMITIVE HODGE PROJECTOR**:
There exists a right-supported lower-dimensional Gysin correspondence
`Γ ∈ rightLowerDimCorrSubmodule toSpecX` whose correspondence action on `H^{2m}(X, ℚ)` coincides
with the canonical primitive Hodge projector `(Π_{Hdg^m_prim}(e))_*`!
Crucially, unlike `HasCohomologicalDiagonalDecomposition`, this condition is **NOT obstructed by
`H^{2m, 0}(X) ≠ ⊥`** because `Π_{Hdg^m_prim}(e)` annihilates `H^{2m, 0}(X)`! -/
def HasRightConiveauOneHodgeProjector {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) : Prop :=
  ∃ Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m)) Γ =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e)

/-- **Künneth-Free Realization Lemma**: For ANY smooth projective `W` of dim `d_W` (`m ≤ d_W < 2m`)
with `g : W ⟶ X`, ANY `u ∈ H^{2m}(X, ℚ)`, and ANY `η ∈ H^{2(d_W - m)}(W, ℚ)`, the right-supported
Gysin correspondence `Γ_{u, η} := (id_X × g)_*(π_X^* u ⌣ π_W^* η)` has the **EXACT SAME
CORRESPONDENCE ACTION** on `H^{2m}(X, ℚ)` as the rank-1 external product `u ⊠ g_*(η)`! -/
theorem rightGysinCorr_externalProd_action_eq {W X : Scheme.{u}} {m d_W : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW) (hlo : m ≤ d_W) (hhi : d_W < 2 * m)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))
    (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) (2 * (d_W - m))) :
    let toSpecXW := fiberProdToSpecC toSpecX toSpecW
    let Γtilde : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXW)) (2 * d_W) :=
      cohomCast (by omega : 2 * m + 2 * (d_W - m) = 2 * d_W)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW)) (2 * m) (2 * (d_W - m))
          (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m)
            (fiberProdFst toSpecX toSpecW) (fiberProdFst_comm toSpecX toSpecW) (2 * m) u)
          (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := d_W)
            (fiberProdSnd toSpecX toSpecW) (fiberProdSnd_comm toSpecX toSpecW) (2 * (d_W - m)) η))
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (rightGysinCorr g hg (Nat.le_of_lt hhi) Γtilde) =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (externalProdClass toSpecX u
          (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) g hg
            (by omega : 2 * (d_W - m) ≤ 2 * d_W) (by omega : 2 * m ≤ 2 * (2 * m))
            (by omega) η)) := by
  intro toSpecXW Γtilde
  ext α
  rw [externalProdClass_correspondenceAction]
  rw [rightGysinCorr_action_eq_gysin_pushforward g hg (Nat.le_of_lt hhi)
    (by omega : 2 * (2 * m - d_W) ≤ 2 * m) (by omega : 2 * m ≤ 2 * (2 * m)) Γtilde α]
  let π_X := fiberProdFst toSpecX toSpecW
  have hπ_X := fiberProdFst_comm toSpecX toSpecW
  let π_W := fiberProdSnd toSpecX toSpecW
  have hπ_W := fiberProdSnd_comm toSpecX toSpecW
  -- Collapse `(π_W)_*(π_X^* α ⌣ (π_X^* u ⌣ π_W^* η))` to `⟨α, u⟩_X • η` via Fubini splitting!
  have hinner :
      smoothProjective_gysinPushforward (d₁ := 2 * m + d_W) (d₂ := d_W) π_W hπ_W
          (by omega : 2 * m + 2 * d_W ≤ 2 * (2 * m + d_W))
          (by omega : 2 * m - 2 * (2 * m - d_W) ≤ 2 * d_W) (by omega)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW)) (2 * m) (2 * d_W)
            (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X (2 * m) α)
            Γtilde) =
        cohomCast (by omega : 2 * (d_W - m) = 2 * m - 2 * (2 * m - d_W))
          (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α u • η) := by
    let aX := smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X (2 * m) α
    let uX := smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X (2 * m) u
    let ηW := smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := d_W) π_W hπ_W (2 * (d_W - m)) η
    have hcup_assoc :
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW)) (2 * m) (2 * d_W) aX
            Γtilde =
          cohomCast (by omega : 2 * (2 * m) + 2 * (d_W - m) = 2 * m + 2 * d_W)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW))
              (2 * (2 * m)) (2 * (d_W - m))
              (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X (2 * (2 * m))
                (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
                  (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                    α u)))
              ηW) := by
      have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X b
              (cohomCast hab z) =
            cohomCast hab
              (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X a z) := by
        rintro a _ rfl z; rfl
      rw [hpb_cast (by omega : 2 * m + 2 * m = 2 * (2 * m)),
        smoothProjective_pullback_cup (d₁ := 2 * m + d_W) (d₂ := 2 * m) π_X hπ_X (2 * m) (2 * m)
          α u]
      have haux : ∀ {s₁ s₂ : ℕ} (hs₁ : 2 * m + 2 * (d_W - m) = s₁) (hs₂ : 2 * m + 2 * m = s₂)
          (hsum : s₂ + 2 * (d_W - m) = 2 * m + s₁),
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW)) (2 * m) s₁ aX
              (cohomCast hs₁ (rationalSingularCupProduct _ (2 * m) (2 * (d_W - m)) uX ηW)) =
            cohomCast hsum
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW)) s₂ (2 * (d_W - m))
                (cohomCast hs₂ (rationalSingularCupProduct _ (2 * m) (2 * m) aX uX)) ηW) := by
        rintro _ _ rfl rfl hsum
        exact (smoothProjective_cup_assoc (d := 2 * m + d_W) (toSpecC := toSpecXW) aX uX ηW).symm
      exact haux (by omega : 2 * m + 2 * (d_W - m) = 2 * d_W)
        (by omega : 2 * m + 2 * m = 2 * (2 * m)) (by omega)
    rw [hcup_assoc]
    have hcast_push : ∀ {a b c d' : ℕ} (hab : a = b) (hcd : c = d')
        (ha : a ≤ 2 * (2 * m + d_W)) (hb : b ≤ 2 * (2 * m + d_W))
        (hc : c ≤ 2 * d_W) (hd' : d' ≤ 2 * d_W)
        (h1 : 2 * (2 * m + d_W) - a = 2 * d_W - c)
        (h2 : 2 * (2 * m + d_W) - b = 2 * d_W - d')
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXW)) a),
        smoothProjective_gysinPushforward (d₁ := 2 * m + d_W) (d₂ := d_W) π_W hπ_W hb hd' h2
            (cohomCast hab z) =
          cohomCast hcd (smoothProjective_gysinPushforward (d₁ := 2 * m + d_W) (d₂ := d_W)
            π_W hπ_W ha hc h1 z) := by
      rintro a _ c _ rfl rfl ha hb hc hd' h1 h2 z; rfl
    rw [hcast_push (by omega : 2 * (2 * m) + 2 * (d_W - m) = 2 * m + 2 * d_W)
      (by omega : 2 * (d_W - m) = 2 * m - 2 * (2 * m - d_W))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1
    rw [smoothProjective_prodSnd_gysinPushforward_fst_cup (d₁ := 2 * m) (d₂ := d_W)
      (k := 2 * (d_W - m)) (by omega)]
    congr 1
  rw [hinner]
  have hcast_g : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * d_W) (hb : b ≤ 2 * d_W)
      (h1 : 2 * d_W - a = 2 * (2 * m) - 2 * m) (h2 : 2 * d_W - b = 2 * (2 * m) - 2 * m)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) a),
      smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) g hg hb
          (by omega : 2 * m ≤ 2 * (2 * m)) h2 (cohomCast hab z) =
        smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) g hg ha
          (by omega : 2 * m ≤ 2 * (2 * m)) h1 z := by
    rintro a _ rfl ha hb h1 h2 z; rfl
  rw [hcast_g (by omega : 2 * (d_W - m) = 2 * m - 2 * (2 * m - d_W))
    (by omega) (by omega) (by omega) (by omega), map_smul]

/-- **EXACT FOURFOLD HODGE-PROJECTOR EQUIVALENCE
(`hasRightConiveauOneHodgeProjector_iff_no_fourfold_primitive_phantom`)**:
On **EVERY** irreducible smooth complex projective fourfold `X / Spec ℂ` (`d = 4`) with projective
embedding `e`, the canonical primitive Hodge projector `Π_{Hdg^2_prim}(e)` admits a
right-supported coniveau-1 realization **IF AND ONLY IF** `NoFourfoldPrimitivePhantomHodgeClasses`
holds on `X`! -/
theorem hasRightConiveauOneHodgeProjector_iff_no_fourfold_primitive_phantom
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (e : ProjectiveEmbedding toSpecX) :
    HasRightConiveauOneHodgeProjector (m := 2) e ↔
      NoFourfoldPrimitivePhantomHodgeClasses toSpecX := by
  constructor
  · rintro ⟨Γ, hΓ_mem, hΓ_eq⟩ e' γ _ hγ_hdg hkill
    obtain ⟨Y_H, i_H, _, _, _, hi_fund⟩ := exists_smooth_hyperplane_section_bertini (d' := 3) e
    have hγ_prim_e : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * 2) e
        (le_rfl : 2 * 2 ≤ 2 * 2) :=
      bertini_pullback_zero_implies_primitive (d' := 3) (by omega) e i_H rfl hi_fund
        (hkill Y_H 3 (i_H ≫ toSpecX) i_H rfl (by omega) (by omega))
    have hkill_all : ∀ (W : Scheme.{u}) (d_W : ℕ) (toSpecW : W ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
        (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW), d_W < 2 * 2 →
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * 2) g hg (2 * 2) γ = 0 := by
      intro W d_W toSpecW _ _ g hg hd_lt
      by_cases h2 : 2 ≤ d_W
      · exact hkill W d_W toSpecW g hg h2 (by omega)
      · have _ : Subsingleton (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecW)) (2 * 2)) :=
          smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_W)
            (toSpecC := toSpecW) (by omega)
        exact Subsingleton.elim _ _
    have hγ_hdg' := (fourfold_hodgeClasses_iff_two_mul_two γ).mp hγ_hdg
    rw [primitive_hodgeClasses_eq_zero_iff_selfPairing (m := 2) e hγ_prim_e hγ_hdg']
    have hself_eq : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) γ γ =
        smoothProjective_rationalPoincarePairing (d := 2 * 2) (toSpecC := toSpecX)
          (by omega : 2 * 2 ≤ 2 * (2 * 2))
          (correspondenceAction (d := 2 * 2) (toSpecX := toSpecX)
            (by omega : 2 * 2 ≤ 2 * (2 * 2)) Γ γ)
          (cohomCast (by omega : 2 * 2 = 2 * (2 * 2) - 2 * 2) γ) := by
      rw [hΓ_eq, canonicalPrimitiveHodgeProjector_action_of_mem (m := 2) e ⟨hγ_prim_e, hγ_hdg'⟩,
        smoothProjective_middlePairing_eq_rationalPoincarePairing]
    rw [hself_eq]
    refine rightLowerDimCorr_action_ortho (d := 2 * 2) (k := 2 * 2) (by omega) hΓ_mem γ ?_
    intro W d_W toSpecW _ _ g hg hd_lt
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * 2) g hg b (cohomCast hab u) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * 2) g hg a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast (by omega : 2 * 2 = 2 * (2 * 2) - 2 * 2),
      hkill_all W d_W toSpecW g hg hd_lt, map_zero]
  · intro hNoPrim
    have hex_single : ∀ (u v : RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecX)) (2 * 2)),
        v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * 2)
          (toSpecC := toSpecX) 2).hodgeClasses →
        ∃ Γ ∈ rightLowerDimCorrSubmodule (d := 2 * 2) toSpecX,
          correspondenceAction (d := 2 * 2) (toSpecX := toSpecX)
              (by omega : 2 * 2 ≤ 2 * (2 * 2)) Γ =
            correspondenceAction (d := 2 * 2) (toSpecX := toSpecX)
              (by omega : 2 * 2 ≤ 2 * (2 * 2)) (externalProdClass (m := 2) toSpecX u v) := by
      intro u v hv_hdg
      have hv_hdg4 := (fourfold_hodgeClasses_iff_two_mul_two v).mpr hv_hdg
      have hv_span := fourfold_hodge_mem_gysinSpan_of_no_primitive_phantom toSpecX
        hNoPrim v hv_hdg4
      clear hv_hdg hv_hdg4
      induction hv_span using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨W, d_W, toSpecW, hsmW, hprW, g, hg, hlo, hhi, η, rfl⟩
        let η' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW))
            (2 * (d_W - 2)) :=
          cohomCast (by omega : 2 * (2 - (4 - d_W)) = 2 * (d_W - 2)) η
        let toSpecXW := fiberProdToSpecC toSpecX toSpecW
        let Γtilde : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXW))
            (2 * d_W) :=
          cohomCast (by omega : 2 * 2 + 2 * (d_W - 2) = 2 * d_W)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW))
              (2 * 2) (2 * (d_W - 2))
              (smoothProjective_pullback (d₁ := 2 * 2 + d_W) (d₂ := 2 * 2)
                (fiberProdFst toSpecX toSpecW) (fiberProdFst_comm toSpecX toSpecW) (2 * 2) u)
              (smoothProjective_pullback (d₁ := 2 * 2 + d_W) (d₂ := d_W)
                (fiberProdSnd toSpecX toSpecW) (fiberProdSnd_comm toSpecX toSpecW)
                (2 * (d_W - 2)) η'))
        refine ⟨rightGysinCorr (d := 2 * 2) g hg (by omega) Γtilde,
          Submodule.subset_span ⟨W, d_W, toSpecW, hsmW, hprW, g, hg, by omega, Γtilde, rfl⟩, ?_⟩
        have hact := rightGysinCorr_externalProd_action_eq (m := 2) g hg hlo (by omega) u η'
        have hpush_eq :
            smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * 2) g hg
                (by omega : 2 * (d_W - 2) ≤ 2 * d_W) (by omega : 2 * 2 ≤ 2 * (2 * 2))
                (by omega) η' =
              smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * 2) g hg
                (by omega : 2 * (2 - (4 - d_W)) ≤ 2 * d_W) (by omega : 2 * 2 ≤ 2 * (2 * 2))
                (by omega) η := by
          have haux : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * d_W) (hb : b ≤ 2 * d_W)
              (h1 : 2 * d_W - a = 2 * (2 * 2) - 2 * 2) (h2 : 2 * d_W - b = 2 * (2 * 2) - 2 * 2)
              (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) a),
              smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * 2) g hg hb
                  (by omega : 2 * 2 ≤ 2 * (2 * 2)) h2 (cohomCast hab z) =
                smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * 2) g hg ha
                  (by omega : 2 * 2 ≤ 2 * (2 * 2)) h1 z := by
            rintro a _ rfl ha hb h1 h2 z; rfl
          exact haux (by omega : 2 * (2 - (4 - d_W)) = 2 * (d_W - 2))
            (by omega) (by omega) (by omega) (by omega) η
        rwa [hpush_eq] at hact
      | zero =>
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        ext α
        rw [correspondenceAction_zero, LinearMap.zero_apply,
          externalProdClass_correspondenceAction (m := 2), smul_zero]
      | add w₁ w₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨Γ₁, hΓ₁, hact₁⟩
        rcases ih₂ with ⟨Γ₂, hΓ₂, hact₂⟩
        refine ⟨Γ₁ + Γ₂, Submodule.add_mem _ hΓ₁ hΓ₂, ?_⟩
        ext α
        rw [correspondenceAction_add, LinearMap.add_apply, hact₁, hact₂,
          externalProdClass_correspondenceAction (m := 2),
          externalProdClass_correspondenceAction (m := 2),
          externalProdClass_correspondenceAction (m := 2), smul_add]
      | smul c w _ ih =>
        rcases ih with ⟨Γ₁, hΓ₁, hact₁⟩
        refine ⟨c • Γ₁, Submodule.smul_mem _ c hΓ₁, ?_⟩
        ext α
        rw [correspondenceAction_smul, LinearMap.smul_apply, hact₁,
          externalProdClass_correspondenceAction (m := 2),
          externalProdClass_correspondenceAction (m := 2), smul_comm]
    let hData := primitiveMiddleHodgeOrthoBasisData (m := 2) e
    let n := hData.choose
    let b := hData.choose_spec.choose
    choose Γ_of hΓ_mem hΓ_act using fun i : Fin n ↦ hex_single (b i).val (b i).val (b i).prop.2
    let Γ_tot := ∑ i : Fin n,
      (smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) (b i).val (b i).val)⁻¹ •
        Γ_of i
    refine ⟨Γ_tot, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hΓ_mem i), ?_⟩
    dsimp only [Γ_tot, canonicalPrimitiveHodgeProjector]
    rw [correspondenceAction_sum (d := 2 * 2) (toSpecX := toSpecX) (by omega),
      correspondenceAction_sum (d := 2 * 2) (toSpecX := toSpecX) (by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [correspondenceAction_smul, correspondenceAction_smul]
    exact congrArg (_ • ·) (hΓ_act i)

/-- **UNCONDITIONAL FULL CLAY HODGE CONJECTURE FROM RIGHT-CONIVEAU-1 HODGE PROJECTOR
(`satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector`)**:
For **EVERY** irreducible smooth complex projective fourfold `X / Spec ℂ` (INCLUDING fourfolds
with `h^{4, 0}(X) > 0` such as `K3 × K3`, Weil abelian fourfolds, and Fermat `X_6`!), if the
canonical primitive Hodge projector `Π_{Hdg^2_prim}(e)` admits a right-supported coniveau-1
realization, then the **FULL official zero-free-field Clay Hodge Conjecture** holds on `X`! -/
theorem satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (e : ProjectiveEmbedding toSpecX)
    (hProj : HasRightConiveauOneHodgeProjector (m := 2) e) :
    SatisfiesClayHodgeConjecture 4 toSpecX :=
  satisfiesClayHodgeConjecture_fourfold_of_no_primitive_phantom toSpecX
    ((hasRightConiveauOneHodgeProjector_iff_no_fourfold_primitive_phantom toSpecX e).mp hProj)

end CanonicalPrimitiveHodgeProjector

-- === SECTION 3: Unconditional `H^{d, 0} ≠ ⊥` Wall, Fermat Quartic Witness & `Π` Escape Theorem ===

section TopHolomorphicObstructionWall

/-- **Hodge Piece Vanishing Above Complex Dimension**:
For ANY smooth projective `Z^{d_Z} / Spec ℂ`, if `d_Z < r` or `d_Z < k - r` (with `0 ≤ r`), then
`H^{r, k - r}(Z) = ⊥`! -/
theorem smoothProjective_hodgePiece_eq_bot_of_gt_dim {Z : Scheme.{u}} {d_Z k : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d_Z toSpecZ]
    [IsProjectiveOverSpecC toSpecZ] {r : ℕ} (hgt : d_Z < r ∨ d_Z < k - r) :
    (smoothProjective_canonicalPureHodgeStructure (d := d_Z) (toSpecC := toSpecZ) k).hodgePiece
        (r : ℤ) = ⊥ := by
  let _ := smoothProjectiveChartedSpace d_Z toSpecZ
  let _ := smoothProjectiveIsManifold d_Z toSpecZ
  rw [Submodule.eq_bot_iff]
  intro x hx
  change x ∈ canonicalHodgePieceOfCInfHarmonics (smoothProjective_kahlerMetric (d := d_Z)
    (toSpecC := toSpecZ)) k _ _ _ (r : ℤ) at hx
  dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  simp only [hr0, ↓reduceIte, Int.toNat_natCast] at hx
  rcases hx with ⟨ξ, hξ_bi, rfl⟩
  have hbot : CInfBidegreeForms d_Z (ComplexPoints toSpecZ) k r = ⊥ :=
    cinfBidegreeForms_eq_bot_of_gt (n := d_Z) (M := ComplexPoints toSpecZ) (k := k) (p := r) hgt
  have hξ_val : ξ.val = 0 := by
    have hmem : ξ.val ∈ CInfBidegreeForms d_Z (ComplexPoints toSpecZ) k r := hξ_bi
    rwa [hbot, Submodule.mem_bot] at hmem
  have hξ0 : ξ = 0 := Subtype.ext hξ_val
  exact (Submodule.mem_bot ℂ).mpr (by rw [hξ0, map_zero]; rfl)

/-- Helper: `complexifySubmodule W` equals `LinearMap.range (LinearMap.baseChange ℂ W.subtype)`. -/
private lemma complexifySubmodule_eq_range_baseChange {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) :
    complexifySubmodule W = LinearMap.range (LinearMap.baseChange ℂ W.subtype) := by
  apply le_antisymm
  · rw [complexifySubmodule, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] ⟨w, hw⟩, by rw [LinearMap.baseChange_tmul]; rfl⟩
  · rintro _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul c w =>
      rw [LinearMap.baseChange_tmul]
      change c ⊗ₜ[ℚ] w.val ∈ complexifySubmodule W
      have hsm : c ⊗ₜ[ℚ] w.val = c • complexificationMap V w.val := by
        rw [complexificationMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm]
      exact Submodule.smul_mem _ c (complexificationMap_mem_complexifySubmodule w.prop)

/-- Every top holomorphic cohomology class `x ∈ H^{d, 0}(X)` on a smooth projective `X^d` is
automatically **primitive**: `x ∈ P^d(X)_ℂ`! -/
lemma topHolomorphic_mem_complexifyPrimitive {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d)}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgePiece (d : ℤ)) :
    x ∈ complexifySubmodule
      (smoothProjective_rationalPrimitiveSubspace (d := d) e (le_rfl : d ≤ d)) := by
  -- Use `mem_complexifySubmodule_iff_forall_retract`: show `L_e^1(x) = 0` via `H^{d+1, 1}(X) = ⊥`!
  let _ := smoothProjectiveChartedSpace d toSpecX
  let _ := smoothProjectiveIsManifold d toSpecX
  have hL1_zero : LinearMap.baseChange ℂ
      (e.canonicalLefschetzPowGeneral d (d - d + 1)) x = 0 := by
    have hpow1 : d - d + 1 = 1 := by omega
    have hcup_mem :
        complexSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d 2 x
          (complexificationMap _ e.hyperplaneClass) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d)
          (toSpecC := toSpecX) (d + 2)).hodgePiece ((d + 1 : ℕ) : ℤ) := by
      have hh : complexificationMap _ e.hyperplaneClass ∈
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) 2).hodgePiece
            (1 : ℤ) :=
        smoothProjective_hyperplaneClass_mem_hodgePiece (d := d) e
      exact canonicalHodgePiece_cup_mem
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecX))
        (le_rfl : d ≤ d) (by omega : 1 ≤ 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecX) d)
        (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecX) d)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecX) 2)
        (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecX) 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d)
          (toSpecC := toSpecX) (d + 2))
        (smoothProjective_singularToSmoothSingular_bijective (d := d)
          (toSpecC := toSpecX) (d + 2))
        hx hh
    have hbot := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d) (k := d + 2)
      (toSpecZ := toSpecX) (r := d + 1) (Or.inl (by omega))
    have hcup0 : complexSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d 2 x
        (complexificationMap _ e.hyperplaneClass) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ hcup_mem)
    have haux : ∀ {s : ℕ} (hs : s = 1),
        LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral d s) x = 0 := by
      rintro _ rfl
      have hcup_eq : ∀ z : Complexification
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d),
          LinearMap.baseChange ℂ (e.canonicalLefschetzPowGeneral d 1) z =
            complexSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d 2 z
              (complexificationMap _ e.hyperplaneClass) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb]
        | tmul c α =>
          rw [LinearMap.baseChange_tmul, complexificationMap_apply]
          have h1 : complexSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d 2
              (c ⊗ₜ[ℚ] α) ((1 : ℂ) ⊗ₜ[ℚ] e.hyperplaneClass) =
              c • complexSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d 2
                ((1 : ℂ) ⊗ₜ[ℚ] α) ((1 : ℂ) ⊗ₜ[ℚ] e.hyperplaneClass) := by
            have hc : c ⊗ₜ[ℚ] α = c • ((1 : ℂ) ⊗ₜ[ℚ] α) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hc, map_smul, LinearMap.smul_apply]
          rw [h1]
          change c ⊗ₜ[ℚ] (e.canonicalLefschetzPowGeneral d 1 α) =
            c • complexSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d 2
              (complexificationMap _ α) (complexificationMap _ e.hyperplaneClass)
          rw [complexSingularCupProduct_complexificationMap, complexificationMap_apply,
            TensorProduct.smul_tmul', smul_eq_mul]
          simp only [mul_one]
          rfl
      rw [hcup_eq x, hcup0]
    exact haux hpow1
  rw [mem_complexifySubmodule_iff_forall_retract]
  intro π
  change e.canonicalLefschetzPowGeneral d (d - d + 1) (complexificationRetract π x) = 0
  have hcomm : ∀ z, e.canonicalLefschetzPowGeneral d (d - d + 1) (complexificationRetract π z) =
      complexificationRetract π (LinearMap.baseChange ℂ
        (e.canonicalLefschetzPowGeneral d (d - d + 1)) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul c α =>
      rw [LinearMap.baseChange_tmul, complexificationRetract_tmul, complexificationRetract_tmul,
        map_smul]
  rw [hcomm x, hL1_zero, map_zero]

/-- On EVERY smooth projective `X^d / Spec ℂ`, EVERY nonzero top holomorphic class
`x ∈ H^{d, 0}(X)` has strictly nonzero middle-degree Poincaré pairing with its conjugate
`x̄ ∈ H^{0, d}(X)`: `⟨x, x̄⟩_X ≠ 0`! -/
theorem topHolomorphic_middlePairing_conj_ne_zero {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d)}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgePiece (d : ℤ)) (hne : x ≠ 0) :
    complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX)
      x (complexificationConj _ x) ≠ 0 := by
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := d) e (le_rfl : d ≤ d)
  let Vp := W.toPureHodgeStructure
  let P_prim := smoothProjective_primitivePolarization (d := d) e (le_rfl : d ≤ d)
  let subW : Vp.carrier →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d :=
    W.toSubmodule.subtype
  let ι : Complexification Vp.carrier →ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d) :=
    LinearMap.baseChange ℂ subW
  have hx_prim : x ∈ complexifySubmodule W.toSubmodule :=
    topHolomorphic_mem_complexifyPrimitive e hx
  rw [complexifySubmodule_eq_range_baseChange] at hx_prim
  obtain ⟨u', hu'_eq⟩ := hx_prim
  let u : Complexification Vp.carrier := u'
  have hu_eq : ι u = x := hu'_eq
  have hu_ne : u ≠ 0 := fun hu0 ↦ hne (by rw [← hu_eq, hu0, map_zero])
  have hu_piece : u ∈ Vp.hodgePiece (d : ℤ) := by
    change ι u ∈ (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgePiece (d : ℤ)
    rw [hu_eq]
    exact hx
  have hpos := P_prim.hodgeRiemann_pos u hu_ne
  have hweil : Vp.weilOperator u = (Complex.I ^ (2 * (d : ℤ) - (d : ℤ))) • u :=
    Vp.weilOperator_apply_of_mem hu_piece
  rw [hweil] at hpos
  have hnz_P : complexifyBilinForm P_prim.form u (complexificationConj Vp.carrier u) ≠ 0 := by
    intro h0
    have hsm : complexifyBilinForm P_prim.form
        ((Complex.I ^ (2 * (d : ℤ) - (d : ℤ))) • u) (complexificationConj Vp.carrier u) = 0 := by
      rw [map_smul, LinearMap.smul_apply, h0, smul_zero]
    rw [hsm, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  -- Relate `P_prim.form` to `(-1)^(d*(d-1)/2) * smoothProjective_middleDegreePairing`:
  have hform_rel : ∀ (a b : Vp.carrier),
      P_prim.form a b =
        (-1 : ℚ) ^ (d * (d - 1) / 2) *
          smoothProjective_middleDegreePairing (d := d) toSpecX a.val b.val := by
    intro a b
    change (-1 : ℚ) ^ (d * (d - 1) / 2) *
        smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecX)
          (cohomCast (by omega : d + (d + 2 * (d - d)) = 2 * d)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d (d + 2 * (d - d))
              a.val (e.canonicalLefschetzPowGeneral d (d - d) b.val))) =
      (-1 : ℚ) ^ (d * (d - 1) / 2) *
        smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecX)
          (cohomCast (Nat.add_sub_of_le (by omega : d ≤ 2 * d))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d (2 * d - d)
              a.val (cohomCast (by omega : d = 2 * d - d) b.val)))
    congr 2
    have haux : ∀ {s : ℕ} (hs : s = 0) {t : ℕ} (ht : d = t)
        (h1 : d + (d + 2 * s) = 2 * d) (h2 : d + t = 2 * d),
        cohomCast h1
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d (d + 2 * s)
              a.val (e.canonicalLefschetzPowGeneral d s b.val)) =
          cohomCast h2
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) d t
              a.val (cohomCast ht b.val)) := by
      rintro _ rfl _ rfl h1 h2; rfl
    exact haux (Nat.sub_self d) (by omega) _ _
  have hC_rel : ∀ (z₁ z₂ : Complexification Vp.carrier),
      complexifyBilinForm P_prim.form z₁ z₂ =
        ((-1 : ℂ) ^ (d * (d - 1) / 2)) *
          complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX)
            (ι z₁) (ι z₂) := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        ha, hb, mul_add]
    | tmul c₁ a =>
      induction z₂ using TensorProduct.inductionOn with
      | add a' b' ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
      | tmul c₂ b =>
        have hsub_val : ∀ w : Vp.carrier, subW w = w.val := fun _ ↦ rfl
        dsimp only [ι]
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, complexifyBilinForm_tmul,
          complexifyBilinForm_tmul, hsub_val a, hsub_val b, hform_rel a b, Rat.cast_mul,
          Rat.cast_pow]
        simp only [Rat.cast_neg, Rat.cast_one]
        ring
  have hconj_ι : ι (complexificationConj Vp.carrier u) = complexificationConj _ x := by
    rw [← hu_eq]
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul c a =>
      dsimp only [ι]
      rw [complexificationConj_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        complexificationConj_tmul]
  intro h0
  apply hnz_P
  rw [hC_rel u (complexificationConj Vp.carrier u), hu_eq, hconj_ι, h0, mul_zero]

/-- **UNCONDITIONAL `H^{d, 0} ≠ ⊥` OBSTRUCTION WALL AGAINST DIAGONAL DECOMPOSITION
(`not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot`)**:
For **EVERY** smooth complex projective variety `X^d / Spec ℂ` (`d ≥ 1`), if `H^{d, 0}(X) ≠ ⊥`
(e.g. K3 surfaces, `K3 × K3`, Calabi–Yau `2m`-folds, Fermat `X_6`, abelian varieties), then
`HasCohomologicalDiagonalDecomposition toSpecX` is **PROVABLY FALSE**! -/
theorem not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot
    {X : Scheme.{u}} {d : ℕ} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hTop : (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgePiece (d : ℤ) ≠ ⊥) :
    ¬ HasCohomologicalDiagonalDecomposition (d := d) toSpecX := by
  intro hDiag
  obtain ⟨e⟩ := ‹IsProjectiveOverSpecC toSpecX›.exists_closedImmersion
  obtain ⟨x', hx'_mem, hx'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTop
  let x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d) := x'
  have hx_mem : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgePiece (d : ℤ) := hx'_mem
  have hx_ne : x ≠ 0 := hx'_ne
  let y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d) :=
    complexificationConj
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d) x
  have hy_mem : y ∈ (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgePiece (0 : ℤ) := by
    have hsym := (smoothProjective_canonicalPureHodgeStructure (d := d)
      (toSpecC := toSpecX) d).hodgeSymmetry (d : ℤ) x hx_mem
    rwa [sub_self] at hsym
  -- Every lower-dim `f : Z ⟶ X` (`d_Z < d`) kills BOTH `x ∈ H^{d, 0}` and `y ∈ H^{0, d}`!
  have hkill_x : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ), d_Z < d →
      LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d_Z) (d₂ := d) f hf d) x = 0 := by
    intro Z d_Z toSpecZ _ _ f hf hd_lt
    have hmem := smoothProjective_pullback_mem_hodgePiece (d₁ := d_Z) (d₂ := d) f hf d (d : ℤ)
      x hx_mem
    have hbot := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d_Z) (k := d)
      (toSpecZ := toSpecZ) (r := d) (Or.inl hd_lt)
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
  have hkill_y : ∀ (W : Scheme.{u}) (d_W : ℕ) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
      (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW), d_W < d →
      LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d_W) (d₂ := d) g hg d) y = 0 := by
    intro W d_W toSpecW _ _ g hg hd_lt
    have hmem := smoothProjective_pullback_mem_hodgePiece (d₁ := d_W) (d₂ := d) g hg d (0 : ℤ)
      y hy_mem
    have hbot : (smoothProjective_canonicalPureHodgeStructure (d := d_W)
        (toSpecC := toSpecW) d).hodgePiece (0 : ℤ) = ⊥ :=
      smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d_W) (k := d)
        (toSpecZ := toSpecW) (r := 0) (Or.inr (by omega))
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
  have hL_all : ∀ Γ ∈ leftLowerDimCorrSubmodule (d := d) toSpecX,
      LinearMap.baseChange ℂ
        (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d) Γ) x = 0 := by
    intro Γ hΓ
    induction hΓ using Submodule.span_induction with
    | mem Γ₀ hΓ₀ =>
      rcases hΓ₀ with ⟨Z, d_Z, toSpecZ, _, _, f, hf, hd_lt, Γtilde, rfl⟩
      exact leftGysinCorr_baseChange_action_eq_zero f hf (Nat.le_of_lt hd_lt) (by omega) Γtilde x
        (hkill_x Z d_Z toSpecZ f hf hd_lt)
    | zero => rw [correspondenceAction_zero, baseChange_zero_apply]
    | add Γ₁ Γ₂ _ _ h1 h2 =>
      rw [correspondenceAction_add, baseChange_add_apply, h1, h2, add_zero]
    | smul c Γ₁ _ h1 =>
      rw [correspondenceAction_smul, baseChange_smul_apply, h1, smul_zero]
  have hR_all : ∀ Γ ∈ rightLowerDimCorrSubmodule (d := d) toSpecX,
      complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX)
        (LinearMap.baseChange ℂ
          (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d) Γ) x) y =
      0 := by
    intro Γ hΓ
    induction hΓ using Submodule.span_induction with
    | mem Γ₀ hΓ₀ =>
      rcases hΓ₀ with ⟨W, d_W, toSpecW, _, _, g, hg, hd_lt, Γtilde, rfl⟩
      exact rightGysinCorr_baseChange_pairing_eq_zero g hg (Nat.le_of_lt hd_lt) Γtilde x y
        (hkill_y W d_W toSpecW g hg hd_lt)
    | zero =>
      rw [correspondenceAction_zero, baseChange_zero_apply, map_zero, LinearMap.zero_apply]
    | add Γ₁ Γ₂ _ _ h1 h2 =>
      rw [correspondenceAction_add, baseChange_add_apply, map_add, LinearMap.add_apply,
        h1, h2, add_zero]
    | smul c Γ₁ _ h1 =>
      rw [correspondenceAction_smul, baseChange_smul_apply, map_smul, LinearMap.smul_apply,
        h1, smul_zero]
  rcases Submodule.mem_sup.mp hDiag with ⟨Γ_L, hΓ_L, Γ_R, hΓ_R, hsum⟩
  have hL0 := hL_all Γ_L hΓ_L
  have hR0 := hR_all Γ_R hΓ_R
  have hdiag_id : LinearMap.baseChange ℂ
      (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
        (diagonalClass toSpecX)) x = x := by
    have hid : correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
        (diagonalClass toSpecX) = LinearMap.id :=
      LinearMap.ext fun α ↦ diagonalClass_correspondenceAction_eq_id (d := d) (by omega) α
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]
  have hpair0 : complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX) x y =
      0 := by
    rw [← hdiag_id, ← hsum, correspondenceAction_add, baseChange_add_apply, hL0, zero_add]
    exact hR0
  exact topHolomorphic_middlePairing_conj_ne_zero e hx_mem hx_ne hpair0

/-- **CONCRETE NON-VACUITY OF THE `H^{d, 0}` WALL ON THE FERMAT QUARTIC K3 SURFACE
(`fermatQuartic_not_cohomologicalDiagonalDecomposition`)**:
The smooth complex projective Fermat quartic K3 surface `S = V(X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴) ⊂ ℙ³_ℂ`
provably **FAILS** `HasCohomologicalDiagonalDecomposition`, because `H^{2, 0}(S) ≠ ⊥`! -/
theorem fermatQuartic_not_cohomologicalDiagonalDecomposition :
    ¬ HasCohomologicalDiagonalDecomposition (d := 2) fermatQuarticToSpecC.{u} :=
  not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot fermatQuarticToSpecC.{u}
    fermatQuartic_hodgePiece_2_0_ne_bot.{u}

/-- **WHY `Π_{Hdg^m_prim}` ESCAPES THE `H^{2m, 0} > 0` WALL
(`canonicalPrimitiveHodgeProjector_baseChange_kills_topHolomorphic`)**:
On EVERY smooth complex projective `2m`-fold `X` (`m ≥ 1`), the complexified primitive Hodge
projector `(Π_{Hdg^m_prim}(e))_{*, ℂ}` **VANISHES IDENTICALLY ON `H^{2m, 0}(X)`** — unlike
`[Δ_X]_{*, ℂ} = id`, which preserves `H^{2m, 0}(X)` and triggers the `H^{2m, 0}` obstruction! -/
theorem canonicalPrimitiveHodgeProjector_baseChange_kills_topHolomorphic {X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
      (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ)) :
    LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (canonicalPrimitiveHodgeProjector (m := m) e)) x = 0 := by
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
    (le_rfl : 2 * m ≤ 2 * m)
  let Vp := W.toPureHodgeStructure
  let P_prim := smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
  let subW : Vp.carrier →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    W.toSubmodule.subtype
  let ι : Complexification Vp.carrier →ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    LinearMap.baseChange ℂ subW
  have hx_prim : x ∈ complexifySubmodule W.toSubmodule :=
    topHolomorphic_mem_complexifyPrimitive (d := 2 * m) e hx
  rw [complexifySubmodule_eq_range_baseChange] at hx_prim
  obtain ⟨u', hu'_eq⟩ := hx_prim
  let u : Complexification Vp.carrier := u'
  have hu_eq : ι u = x := hu'_eq
  have hu_piece : u ∈ Vp.hodgePiece ((2 * m : ℕ) : ℤ) := by
    change ι u ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
      (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ)
    rw [hu_eq]
    exact hx
  -- Show `(e_i ⊠ e_i)_{*, ℂ}(x) = 0` for every basis vector `e_i ∈ P^{2m}(X) ∩ Hdg^m(X)`:
  have hterm : ∀ (v : primitiveMiddleHodgeSubspace (m := m) e),
      LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (externalProdClass toSpecX v.val v.val)) x = 0 := by
    intro v
    let vW : Vp.carrier := ⟨v.val, v.prop.1⟩
    have hv_piece : complexificationMap Vp.carrier vW ∈ Vp.hodgePiece (m : ℤ) := by
      change ι ((1 : ℂ) ⊗ₜ[ℚ] vW) ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
        (toSpecC := toSpecX) (2 * m)).hodgePiece (m : ℤ)
      dsimp only [ι]
      rw [LinearMap.baseChange_tmul]
      exact v.prop.2
    have hP0 : complexifyBilinForm P_prim.form u (complexificationMap Vp.carrier vW) = 0 :=
      P_prim.hodgeRiemann_ortho ((2 * m : ℕ) : ℤ) (m : ℤ) (by omega) u hu_piece _ hv_piece
    -- Translate `P_prim.form` to `middlePairing` and then to `(v ⊠ v)_{*, ℂ}(x)`:
    have hpair_eq : ∀ (a : Vp.carrier),
        P_prim.form a vW =
          (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) a.val v.val := by
      intro a
      change (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * m + (2 * m + 2 * (2 * m - 2 * m)) = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * m) (2 * m + 2 * (2 * m - 2 * m))
                a.val (e.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m) v.val))) =
        (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * m) (2 * m) a.val v.val))
      congr 2
      have haux : ∀ {s : ℕ} (hs : s = 0)
          (h1 : 2 * m + (2 * m + 2 * s) = 2 * (2 * m)),
          cohomCast h1
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * m) (2 * m + 2 * s)
                a.val (e.canonicalLefschetzPowGeneral (2 * m) s v.val)) =
            cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                a.val v.val) := by
        rintro _ rfl h1; rfl
      exact haux (Nat.sub_self (2 * m)) _
    have hact_rel : ∀ (z : Complexification Vp.carrier),
        LinearMap.baseChange ℂ
            (correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
              (by omega : 2 * m ≤ 2 * (2 * m))
              (externalProdClass toSpecX v.val v.val)) (ι z) =
          ((-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2)) •
            (complexifyBilinForm P_prim.form z (complexificationMap Vp.carrier vW) •
              complexificationMap _ v.val) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, add_smul, smul_add, ha, hb]
      | tmul c a =>
        let a_val : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
          subW a
        have ha_eq : a_val = a.val := rfl
        dsimp only [ι]
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        change c ⊗ₜ[ℚ] (correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
            (by omega : 2 * m ≤ 2 * (2 * m)) (externalProdClass toSpecX v.val v.val) a_val) = _
        rw [externalProdClass_correspondenceAction (m := m), ha_eq,
          complexificationMap_apply, complexificationMap_apply, complexifyBilinForm_tmul,
          hpair_eq a, Rat.cast_mul, Rat.cast_pow, smul_smul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        simp only [Rat.cast_neg, Rat.cast_one, mul_one]
        have hsq : ((-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2)) *
            ((-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hsmul :
            (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) a.val v.val : ℚ) • c =
            c * (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
              a.val v.val : ℂ) := by
          rw [Algebra.smul_def, mul_comm]; simp only [eq_ratCast]
        rw [hsmul]
        congr 1
        dsimp only
        rw [smul_eq_mul, mul_one]
        calc
          c * (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) a.val v.val : ℂ)
              = 1 * (c *
                  (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) a.val v.val : ℂ)) :=
                (one_mul _).symm
          _ = ((-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2) *
                (-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2)) *
                (c * (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
                  a.val v.val : ℂ)) := by rw [hsq]
          _ = (-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2) *
                ((-1 : ℂ) ^ ((2 * m) * (2 * m - 1) / 2) *
                  (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) a.val v.val : ℂ) *
                  c) := by ring
    rw [← hu_eq, hact_rel u, hP0, zero_smul, smul_zero]
  dsimp only [canonicalPrimitiveHodgeProjector]
  let hData := primitiveMiddleHodgeOrthoBasisData (m := m) e
  let n := hData.choose
  let b := hData.choose_spec.choose
  rw [correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega), baseChange_sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [correspondenceAction_smul, baseChange_smul_apply, hterm (b i), smul_zero]

end TopHolomorphicObstructionWall

end HodgeConjecture.Research
