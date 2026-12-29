/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CorrespondenceCalculus
public import HodgeConjecture.Research.CohomologicalDiagonalHodgeTheorem
public import HodgeConjecture.Research.QFactorialDefectAndHypersurfaceBlindness

/-!
# Phase 27D: Higher Even-Dimensional Global `ℚ`-Factoriality Defect, Inductive Middle-Codimension Reduction,
# and the Calabi–Yau 6-Fold (`D = 8`) Rigidity Threshold (`HigherDimDefectAndLefschetzPencilFrontier`)

This module combines the 4-fold `GlobalQFactorialDefect` theory of Phase 26C with the general
main equivalence of Phase 27B-2 (`ClayMillenniumHodgeConjecture ↔ EvenDimMiddleHodgeConjecture`)
and the diagonal / Hodge projector theorems of Phase 27C, generalizing them to **all even
dimensions (`d = 2m`, `m ≥ 2`)**:

1. **Global `ℚ`-Factoriality Defect and Blindness in All Even Dimensions (`2m ≥ 4`) (`SECTION 1`)**:
   - For arbitrary `m ≥ 2` and an arbitrary morphism from a smooth projective `(2m - 1)`-fold
     `f : Y^{2m-1} ⟶ X^{2m}`, defines `ambientPullbackMiddleClasses`, `contractedMiddleClasses`,
     `qFactorialTrivialMiddleClasses`, and
     **`GlobalQFactorialDefectAt m f hi`** (`Hdg^{m-1}(Y) ⧸ (im(f^*|_{Hdg^{m-1}(X)}) ⊔ Exc_{m-1})`).
   - **`evenDim_primitive_blind_of_subsingleton_defect`**: Unconditionally for **ALL `m ≥ 2`**, if
     `f_*(1_Y) = k • H` and `Subsingleton (GlobalQFactorialDefectAt m f hi)` hold, then `f^* γ = 0`
     identically on every primitive middle Hodge class `γ ∈ P^{2m}(X) ∩ Hdg^m(X)`!
   - **`evenDim_primitive_detection_forces_nontrivial_defect`**: On every `2m`-fold with
     `b_2(X) = 1` (including all smooth hypersurfaces `X_D ⊂ ℙ^{2m+1}`), the condition `f^* γ ≠ 0`
     **unconditionally** forces `Nontrivial (GlobalQFactorialDefectAt m f hi)`!
   - **`evenDim_defect_capture_dichotomy`**: When the `p = m - 1` Hodge Conjecture holds on
     `Y^{2m-1}` (e.g. unconditional Lefschetz `(1, 1)` for `m = 2`), `f^* γ ≠ 0` occurs **if and
     only if** a non-contracted irreducible cycle `η ∈ Y` (`coheight η = m - 1`, `coheight (f η) = m`)
     representing a nonzero class in `GlobalQFactorialDefectAt m f hi` yields `⟨cl_m([f(η)]), γ⟩_X ≠ 0`
     on `X`!
2. **General Even-Dimensional Primitive Phantom-Absence Reduction (`SECTION 2`)**:
   - Defines `NoEvenDimPrimitivePhantom m toSpecX` and proves the exact
     `lower-dimension (≤ 2m - 2) ∨ defective (2m - 1)-fold` characterization for `b_2(X) = 1`
     (**`noEvenDimPrimitivePhantom_iff_lower_or_defective_of_finrank_H2_eq_one`**).
   - Inductive step (**`evenDim_middle_of_no_primitive_phantom_of_lower_codim`** and
     **`evenDim_middle_of_cohomologicalDiagonalDecomposition_of_lower_codim`**): if lower
     codimensions `q < m` are known, then on any irreducible `2m`-fold, `NoEvenDimPrimitivePhantom m`
     (or `HasCohomologicalDiagonalDecomposition`) yields the middle-codimension
     `SatisfiesClayHodgeConjectureAt (2*m) m` theorem!
3. **The Calabi–Yau 6-Fold (`D = 8`) Threshold and Fermat `X_6` 3+3 Shioda–Aoki Splitting (`SECTION 3`)**:
   - **`calabiYau_sixfold_octic_isolation_threshold`**: Proves in a machine-checked (`decide`) manner
     that for smooth 6-fold hypersurfaces `X_D ⊂ ℙ⁷` of degrees `D = 3..7`, `h^{6,0} = 0` and
     `h^{5,1} < dim ℳ_D`, whereas precisely at the `D = 8` Calabi–Yau octic threshold,
     `h^{6,0}(X_8) = 1`, `h^{5,1}(X_8) = dim ℳ_8 = 6371`, and `h^{3,3}_prim(X_8) = 398567`!
   - **`fermatSextic_shiodaAoki_threePlusThree_splitting`**: Machine-verifies that the sporadic
     Shioda witness `α = (1, 1, 3, 4, 4, 5)` from Phase 26C, despite being orthogonal to all
     linear planes `ℙ² ⊂ X_6`, admits an exact 3+3 Shioda–Aoki curve-product splitting
     `X_6 ⤏ C_6 × C_6` given by `{0, 1, 3} ⊔ {2, 4, 5}` (`1 + 1 + 4 = 6`, `3 + 4 + 5 = 12`)!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Global `ℚ`-Factoriality Defect and Unconditional Blindness in All Even Dimensions ===

section HigherDimQFactorialDefect

/-- Ambient codimension-`(m - 1)` Hodge classes on a smooth projective `(2m - 1)`-fold `Y` pulled
back from a smooth projective `2m`-fold `X` along `f : Y ⟶ X`:
`im(f^* : Hdg^{m - 1}(X) → Hdg^{m - 1}(Y))`. -/
def ambientPullbackMiddleClasses {Y X : Scheme.{u}} (m : ℕ)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) :
    Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        (m - 1)).hodgeClasses :=
  let φ : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m) (toSpecC := toSpecX)
        (m - 1)).hodgeClasses →ₗ[ℚ]
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        (m - 1)).hodgeClasses :=
    { toFun := fun D ↦
        ⟨smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * (m - 1)) D.val,
          smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
            (m - 1) D.prop⟩
      map_add' := fun D₁ D₂ ↦ Subtype.ext (map_add _ D₁.val D₂.val)
      map_smul' := fun q D ↦ Subtype.ext (map_smul _ q D.val) }
  LinearMap.range φ

/-- Contracted / exceptional codimension-`(m - 1)` Hodge classes on a smooth projective
`(2m - 1)`-fold `Y` over a smooth projective `2m`-fold `X`: generated by all irreducible
codimension-`(m - 1)` subvarieties `η ∈ Y` (`dim Z_Y = m`) whose image `f(Z_Y) ⊆ X` drops
dimension strictly (`Order.coheight (f.base η) ≥ m + 1`, i.e. `dim f(Z_Y) ≤ m - 1`). -/
def contractedMiddleClasses {Y X : Scheme.{u}} (m : ℕ)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (_hi : f ≫ toSpecX = toSpecY) :
    Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        (m - 1)).hodgeClasses :=
  Submodule.span ℚ
    { D : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
            (m - 1)).hodgeClasses |
      ∃ (η : Y) (hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞)) (p_X : ℕ),
        m + 1 ≤ p_X ∧ Order.coheight (f.base η) = (p_X : ℕ∞) ∧
        D.val = irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη }

/-- Trivial (ambient + contracted-exceptional) codimension-`(m - 1)` Hodge subspace inside
`Hdg^{m - 1}(Y)` for a `(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}`:
`Triv_{m-1}(f) := im(f^*|_{Hdg^{m-1}(X)}) ⊔ Exc_{m-1}(f)`. -/
def qFactorialTrivialMiddleClasses {Y X : Scheme.{u}} (m : ℕ)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) :
    Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        (m - 1)).hodgeClasses :=
  ambientPullbackMiddleClasses m f hi ⊔ contractedMiddleClasses m f hi

/-- **All-Even-Dimensional Global `ℚ`-Factoriality / Middle-Cycle Defect Module
(`GlobalQFactorialDefectAt m f hi`)**:
for ANY `m ≥ 2` and ANY smooth projective `(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}`,
`Def_{m}(f) := Hdg^{m-1}(Y) ⧸ (im(f^*|_{Hdg^{m-1}(X)}) ⊔ Exc_{m-1}(f))`.
At `m = 2`, this recovers Phase 26C's `GlobalQFactorialDefect f hi` (`Hdg¹(Y) ⧸ (im f^* ⊔ Exc)`). -/
abbrev GlobalQFactorialDefectAt {Y X : Scheme.{u}} (m : ℕ)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) : Type u :=
  (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
    (m - 1)).hodgeClasses ⧸ qFactorialTrivialMiddleClasses m f hi

/-- Helper: submodule inclusion into a finite sum of submodules. -/
private lemma hd_submodule_le_finset_sum_of_mem {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty i hi).elim
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact le_sup_left
    · exact le_trans (ih hit) le_sup_right

/-- Every codimension-`(m - 1)` subvariety `η ∈ Y^{2m-1}` contracted by `f : Y^{2m-1} ⟶ X^{2m}`
to codimension `p_X ≥ m + 1` pushes forward to `0` in `H^{2m}(X, ℚ)` by Phase 26A's dimension-drop
vanishing theorem! -/
theorem contractedMiddleCycle_gysinPushforward_eq_zero {Y X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η : Y) (hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞))
    {p_X : ℕ} (hpX : m + 1 ≤ p_X) (hηX : Order.coheight (f.base η) = (p_X : ℕ∞)) :
    smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
        (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) = 0 := by
  have hraw := smoothProjective_gysinPushforward_irreducibleCycleClass_of_dim_drop
    (d_Y := 2 * m - 1) (d_X := 2 * m) (p := m - 1) (p_X := p_X) f hi η hη hηX
    (by omega) (by omega)
  have haux : ∀ {b : ℕ} (hb : b = m) (hb_le : 2 * b ≤ 2 * (2 * m))
      (hd : 2 * (2 * m - 1) - 2 * (m - 1) = 2 * (2 * m) - 2 * b),
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
          (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) hb_le hd
          (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) = 0 →
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
          (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
          (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) = 0 := by
    rintro _ rfl _ _ h; exact h
  exact haux (by omega : 2 * m - (2 * m - 1 - (m - 1)) = m) (by omega) (by omega) hraw

/-- Helper: casts the codimension of `smoothProjective_gysinPushforward_irreducibleCycleClass`
from `(m - 1) + (2m - (2m - 1))` to `m` without unfolding cohomology. -/
private lemma evenDim_gysinPushforward_irreducibleCycleClass {Y X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η : Y) (hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞))
    (hηX : Order.coheight (f.base η) = (m : ℕ∞)) :
    smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
        (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) =
      (f.residueDegree η : ℚ) •
        irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) (f.base η) hηX := by
  have hraw := smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism
    (d_Y := 2 * m - 1) (d_X := 2 * m) (p := m - 1) (p_X := m) f hi η hη hηX (by omega)
  have haux : ∀ {b : ℕ} (hb : b = m) (hb_le : 2 * b ≤ 2 * (2 * m))
      (hd : 2 * (2 * m - 1) - 2 * (m - 1) = 2 * (2 * m) - 2 * b)
      (hηX' : Order.coheight (f.base η) = (b : ℕ∞)),
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
          (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) hb_le hd
          (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) =
        (f.residueDegree η : ℚ) •
          irreducibleCycleClass (d := 2 * m) (p := b) (toSpecC := toSpecX) (f.base η) hηX' →
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
          (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
          (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) =
        (f.residueDegree η : ℚ) •
          irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) (f.base η) hηX := by
    rintro _ rfl _ _ _ h; exact h
  exact haux (by omega : m = m) (by omega) (by omega) hηX hraw

/-- Helper: general pairing identity `⟨α, f^* γ⟩_Y = ⟨f_* α, γ⟩_X` for codimension `m - 1` on
`Y^{2m-1}` and middle codimension `m` on `X^{2m}`. -/
private lemma evenDim_poincareFunctional_pullback_eq_pushforward {Y X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (m - 1)))
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
        (by omega : m - 1 ≤ 2 * m - 1) α
        (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
          (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)) =
      smoothProjective_poincareFunctional (d := 2 * m) (toSpecC := toSpecX)
        (by omega : m ≤ 2 * m)
        (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
          (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) α)
        (cohomCast (by omega : 2 * m = 2 * (2 * m - m)) γ) := by
  rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply]
  have h1 := smoothProjective_gysinPushforward_pairing (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
    (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
    α (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) γ)
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi b (cohomCast hab u) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi a u) := by
    rintro a _ rfl u; rfl
  rw [hpb_cast, cohomCast_comp] at h1
  rw [cohomCast_comp, cohomCast_comp]
  exact h1.symm

/-- **ALL-EVEN-DIMENSIONAL ORTHOGONALITY TO TRIVIAL MIDDLE CLASSES
(`evenDim_primitive_pullback_ortho_qFactorialTrivial`)**:
For EVERY `m ≥ 2`, EVERY smooth projective `(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}` with
`f_*(1_Y) = k • H`, EVERY primitive middle class `γ ∈ P^{2m}(X, ℚ)`, and EVERY
`D ∈ qFactorialTrivialMiddleClasses m f hi`, `⟨D, f^* γ⟩_Y = 0`! -/
theorem evenDim_primitive_pullback_ortho_qFactorialTrivial {Y X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m))
    {D : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
      (m - 1)).hodgeClasses}
    (hD : D ∈ qFactorialTrivialMiddleClasses m f hi) :
    smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
      (by omega : m - 1 ≤ 2 * m - 1) D.val
      (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)) = 0 := by
  let ℓ : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        (m - 1)).hodgeClasses →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦ smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
        (by omega : m - 1 ≤ 2 * m - 1) u.val
        (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
          (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ))
      map_add' := fun u v ↦ by
        let u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (m - 1)) :=
          u.val
        let v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (m - 1)) :=
          v.val
        change smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
          (by omega : m - 1 ≤ 2 * m - 1) (u' + v') _ = _
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun q u ↦ by
        let u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (m - 1)) :=
          u.val
        change smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
          (by omega : m - 1 ≤ 2 * m - 1) (q • u') _ = _
        rw [map_smul, LinearMap.smul_apply]; rfl }
  change D ∈ LinearMap.ker ℓ
  have hle : qFactorialTrivialMiddleClasses m f hi ≤ LinearMap.ker ℓ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨β, rfl⟩
      exact primitive_pullback_pairing_pullback_eq_zero (by omega) e f hi k hfund hγ β.val
    · rw [contractedMiddleClasses, Submodule.span_le]
      rintro u ⟨η, hη, p_X, hpX, hηX, hu_eq⟩
      change smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
        (by omega : m - 1 ≤ 2 * m - 1) u.val _ = 0
      rw [hu_eq, evenDim_poincareFunctional_pullback_eq_pushforward hm f hi _ γ,
        contractedMiddleCycle_gysinPushforward_eq_zero hm f hi η hη hpX hηX,
        map_zero, LinearMap.zero_apply]
  exact hle hD

/-- **UNIVERSAL ALL-EVEN-DIMENSIONAL `ℚ`-FACTORIALITY BLINDNESS THEOREM
(`evenDim_primitive_blind_of_subsingleton_defect`)**:
UNCONDITIONALLY for **EVERY `m ≥ 2`** (4-folds, 6-folds, 8-folds, ...), EVERY smooth projective
`2m`-fold `X`, and EVERY smooth projective `(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}` with
`f_*(1_Y) = k • e.hyperplaneClass`: if `GlobalQFactorialDefectAt m f hi` is trivial
(`Subsingleton`), then **EVERY primitive middle Hodge class `γ ∈ P^{2m}(X) ∩ Hdg^m(X)` vanishes
identically upon pullback to `Y`: `f^* γ = 0`**! -/
theorem evenDim_primitive_blind_of_subsingleton_defect {Y X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    (hdef0 : Subsingleton (GlobalQFactorialDefectAt m f hi))
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ = 0 := by
  have hpb_hdg : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        m).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi m hγ_hdg
  rw [hodgeClasses_poincarePairing_nondegenerate (d := 2 * m - 1) (toSpecC := toSpecY)
    (by omega : m ≤ 2 * m - 1) hpb_hdg]
  intro D hD_hdg
  have hsub : 2 * m - 1 - m = m - 1 := by omega
  have hD_hdg' : cohomCast (by omega : 2 * (2 * m - 1 - m) = 2 * (m - 1)) D ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
        (m - 1)).hodgeClasses := by
    have haux : ∀ {a : ℕ} (ha : a = m - 1)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a)),
        u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1)
          (toSpecC := toSpecY) a).hodgeClasses →
        cohomCast (by omega : 2 * a = 2 * (m - 1)) u ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1)
            (toSpecC := toSpecY) (m - 1)).hodgeClasses := by
      rintro _ rfl u hu; exact hu
    exact haux hsub D hD_hdg
  let D' : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
      (m - 1)).hodgeClasses :=
    ⟨cohomCast (by omega : 2 * (2 * m - 1 - m) = 2 * (m - 1)) D, hD_hdg'⟩
  have hD_triv : D' ∈ qFactorialTrivialMiddleClasses m f hi := by
    have hq0 : (Submodule.Quotient.mk D' : GlobalQFactorialDefectAt m f hi) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hq0
  have hortho := evenDim_primitive_pullback_ortho_qFactorialTrivial hm e f hi k hfund hγ_prim
    hD_triv
  have hsymm := smoothProjective_poincareFunctional_symm (d := 2 * m - 1) (toSpecC := toSpecY)
    (by omega : m - 1 ≤ 2 * m - 1) D'.val
    (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ))
  rw [hortho] at hsymm
  have hcast_eq : ∀ {a b : ℕ} (ha : a = m) (hb : b = 2 * m - 1 - m)
      (ha_le : a ≤ 2 * m - 1)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a))
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (2 * m - 1 - a))),
      smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY) ha_le u v =
        smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
          (by omega : m ≤ 2 * m - 1) (cohomCast (by omega : 2 * a = 2 * m) u)
          (cohomCast (by omega : 2 * (2 * m - 1 - a) = 2 * (2 * m - 1 - m)) v) := by
    rintro _ _ rfl rfl ha_le u v; rfl
  rw [hcast_eq (by omega : 2 * m - 1 - (m - 1) = m) (by omega : m - 1 = 2 * m - 1 - m)
    (by omega)] at hsymm
  simp only [D', cohomCast_comp] at hsymm
  have hself1 : cohomCast (rfl : 2 * m = 2 * m)
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) =
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ := rfl
  have hself2 : cohomCast (rfl : 2 * (2 * m - 1 - m) = 2 * (2 * m - 1 - m)) D = D := rfl
  rw [hself1, hself2] at hsymm
  exact hsymm.symm

/-- **UNCONDITIONAL ALL-EVEN-DIMENSIONAL DEFECT NECESSITY
(`evenDim_primitive_detection_forces_nontrivial_defect`)**:
On ANY smooth complex projective `2m`-fold `X` (`m ≥ 2`) with `b_2(X) = 1` and `H ≠ 0`
(covering EVERY smooth hypersurface `X_D ⊂ ℙ^{2m+1}` — 4-folds, 6-folds, 8-folds, ...!),
if ANY smooth projective `(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}` detects a primitive
middle Hodge class `γ ∈ P^{2m}(X) ∩ Hdg^m(X)` (`f^* γ ≠ 0`), then **`GlobalQFactorialDefectAt m f
hi` is UNCONDITIONALLY NONTRIVIAL (`Nontrivial`)**! -/
theorem evenDim_primitive_detection_forces_nontrivial_defect {Y X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1)
    (hHne : e.hyperplaneClass ≠ 0)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hdet : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ ≠ 0) :
    Nontrivial (GlobalQFactorialDefectAt m f hi) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  obtain ⟨k, hk⟩ := exists_smul_hyperplaneClass_of_finrank_H2_eq_one (d := 2 * m) e hb2 hHne
    (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
      (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))
  exact hdet (evenDim_primitive_blind_of_subsingleton_defect hm e f hi k hk hsub hγ_prim hγ_hdg)

/-- **ALL-EVEN-DIMENSIONAL EXACT DEFECT CAPTURE DICHOTOMY (`evenDim_defect_capture_dichotomy`)**:
For EVERY `m ≥ 2`, EVERY smooth projective `2m`-fold `X`, and EVERY smooth projective
`(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}` with `f_*(1_Y) = k • H`, assuming codimension
`m - 1` Hodge holds on `Y` (automatic unconditionally at `m = 2` via Lefschetz `(1, 1)`!):
`f^* γ ≠ 0` **IF AND ONLY IF** there exists a non-contracted irreducible codimension-`(m - 1)`
subvariety `η ∈ Y` (`coheight η = m - 1`, `coheight (f.base η) = m`) such that:
1. `cl_{m-1}([η]) ∉ qFactorialTrivialMiddleClasses m f hi` (strictly nonzero class in
   `GlobalQFactorialDefectAt m f hi`), AND
2. Its image `m`-fold `Z = closure {f.base η} ⊆ X` pairs nontrivially with `γ` directly on `X`:
   `⟨cl_m([Z]), γ⟩_X ≠ 0`! -/
theorem evenDim_defect_capture_dichotomy {Y X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    (hHCY : SatisfiesClayHodgeConjectureAt (2 * m - 1) toSpecY (m - 1))
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ ≠ 0 ↔
      ∃ (η : Y) (hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞))
        (hηX : Order.coheight (f.base η) = (m : ℕ∞)),
        (⟨irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη,
          irreducibleCycleClass_mem_hodgeClasses (d := 2 * m - 1) (p := m - 1)
            (toSpecC := toSpecY) η hη⟩ :
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
            (m - 1)).hodgeClasses) ∉ qFactorialTrivialMiddleClasses m f hi ∧
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) (f.base η) hηX)
          γ ≠ 0 := by
  classical
  have hmid_eq_pf : ∀ u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m),
      smoothProjective_poincareFunctional (d := 2 * m) (toSpecC := toSpecX)
        (by omega : m ≤ 2 * m) u (cohomCast (by omega : 2 * m = 2 * (2 * m - m)) γ) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u γ := by
    intro u
    rw [smoothProjective_poincareFunctional_apply]
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
    congr 1
    rw [cohomCast_comp]
    have haux : ∀ {b : ℕ} (hb : 2 * m = b) (hsum : 2 * m + b = 2 * (2 * m)),
        cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * m) b u (cohomCast hb γ)) =
          cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
              (2 * m) (2 * m) u γ) := by
      rintro _ rfl hsum; rfl
    exact haux (by omega) _
  constructor
  · intro hpb_ne
    have hpb_hdg : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
          m).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi m hγ_hdg
    have hex_D : ∃ D : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (m - 1)),
        D ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1)
          (toSpecC := toSpecY) (m - 1)).hodgeClasses ∧
        smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
          (by omega : m - 1 ≤ 2 * m - 1) D
          (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
            (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)) ≠ 0 := by
      by_contra hno; push Not at hno
      apply hpb_ne
      rw [hodgeClasses_poincarePairing_nondegenerate (d := 2 * m - 1) (toSpecC := toSpecY)
        (by omega : m ≤ 2 * m - 1) hpb_hdg]
      intro D hD_hdg
      have hD_hdg' : cohomCast (by omega : 2 * (2 * m - 1 - m) = 2 * (m - 1)) D ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := toSpecY)
            (m - 1)).hodgeClasses := by
        have haux : ∀ {a : ℕ} (ha : a = m - 1)
            (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a)),
            u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1)
              (toSpecC := toSpecY) a).hodgeClasses →
            cohomCast (by omega : 2 * a = 2 * (m - 1)) u ∈
              (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1)
                (toSpecC := toSpecY) (m - 1)).hodgeClasses := by
          rintro _ rfl u hu; exact hu
        exact haux (by omega : 2 * m - 1 - m = m - 1) D hD_hdg
      have hsymm := smoothProjective_poincareFunctional_symm (d := 2 * m - 1) (toSpecC := toSpecY)
        (by omega : m - 1 ≤ 2 * m - 1)
        (cohomCast (by omega : 2 * (2 * m - 1 - m) = 2 * (m - 1)) D)
        (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
          (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ))
      rw [hno _ hD_hdg'] at hsymm
      have hcast_eq : ∀ {a b : ℕ} (ha : a = m) (hb : b = 2 * m - 1 - m) (ha_le : a ≤ 2 * m - 1)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a))
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * (2 * m - 1 - a))),
          smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY) ha_le u v =
            smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
              (by omega : m ≤ 2 * m - 1) (cohomCast (by omega : 2 * a = 2 * m) u)
              (cohomCast (by omega : 2 * (2 * m - 1 - a) = 2 * (2 * m - 1 - m)) v) := by
        rintro _ _ rfl rfl ha_le u v; rfl
      rw [hcast_eq (by omega : 2 * m - 1 - (m - 1) = m) (by omega : m - 1 = 2 * m - 1 - m)
        (by omega)] at hsymm
      simp only [cohomCast_comp] at hsymm
      have hself1 : cohomCast (rfl : 2 * m = 2 * m)
          (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) =
          smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ := rfl
      have hself2 : cohomCast (rfl : 2 * (2 * m - 1 - m) = 2 * (2 * m - 1 - m)) D = D := rfl
      rw [hself1, hself2] at hsymm
      exact hsymm.symm
    obtain ⟨D, hD_hdg, hD_pair⟩ := hex_D
    obtain ⟨z, hz_eq⟩ := hHCY D hD_hdg
    have _ : CompactSpace Y := compactSpace_of_isProperToSpecC toSpecY
    have hfin : (Function.support fun η : Y ↦
        if hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞) then
          (z.val η) • irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη
        else 0).Finite := by
      refine (algebraicCycle_support_finite_of_compact z.val).subset fun η hηs ↦ ?_
      intro h0
      rw [Function.mem_support] at hηs
      apply hηs
      by_cases hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞)
      · simp only [hη, ↓reduceDIte, h0, zero_smul]
      · simp only [hη, ↓reduceDIte]
    have hex_η : ∃ (η : Y) (hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞)),
        smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
          (by omega : m - 1 ≤ 2 * m - 1)
          (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη)
          (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
            (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)) ≠ 0 := by
      by_contra hno; push Not at hno
      apply hD_pair
      rw [← hz_eq]
      change smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
        (by omega : m - 1 ≤ 2 * m - 1)
        (finsum fun η : Y ↦
          if hη : Order.coheight η = ((m - 1 : ℕ) : ℕ∞) then
            (z.val η) •
              irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη
          else 0) _ = 0
      rw [finsum_eq_sum _ hfin, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      split_ifs with hη
      · rw [map_smul, LinearMap.smul_apply, hno η hη, smul_zero]
      · rw [map_zero, LinearMap.zero_apply]
    obtain ⟨η, hη, hη_pair⟩ := hex_η
    obtain ⟨p_X, _, hηX_pX, hdim_le⟩ :=
      smoothProjective_dominant_dim_le (d_Y := 2 * m - 1) (d_X := 2 * m) (p := m - 1) f hi η hη
    have hpX_eq : p_X = m := by
      by_contra hne
      have hpX_ge : m + 1 ≤ p_X := by omega
      have h0 := contractedMiddleCycle_gysinPushforward_eq_zero hm f hi η hη hpX_ge hηX_pX
      rw [evenDim_poincareFunctional_pullback_eq_pushforward hm f hi _ γ, h0, map_zero,
        LinearMap.zero_apply] at hη_pair
      exact hη_pair rfl
    have hηX : Order.coheight (f.base η) = (m : ℕ∞) := hpX_eq ▸ hηX_pX
    let D_η : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1)
        (toSpecC := toSpecY) (m - 1)).hodgeClasses :=
      ⟨irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη,
        irreducibleCycleClass_mem_hodgeClasses (d := 2 * m - 1) (p := m - 1)
          (toSpecC := toSpecY) η hη⟩
    have hnot_triv : D_η ∉ qFactorialTrivialMiddleClasses m f hi := by
      intro hmem
      have hortho := evenDim_primitive_pullback_ortho_qFactorialTrivial hm e f hi k hfund
        hγ_prim hmem
      have hD_val : D_η.val =
          irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη := rfl
      rw [hD_val] at hortho
      exact hη_pair hortho
    have hpush_mor := evenDim_gysinPushforward_irreducibleCycleClass hm f hi η hη hηX
    rw [evenDim_poincareFunctional_pullback_eq_pushforward hm f hi _ γ, hpush_mor, hmid_eq_pf,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at hη_pair
    exact ⟨η, hη, hηX, hnot_triv, right_ne_zero_of_mul hη_pair⟩
  · rintro ⟨η, hη, hηX, _, hS_pair⟩ hpb0
    have hdeg_pos : 0 < f.residueDegree η :=
      residueDegree_pos_of_eq_dim (d_Y := 2 * m - 1) (d_X := 2 * m) (p := m - 1) (p_X := m)
        f hi η hη hηX (by omega)
    have hdeg_ne : (f.residueDegree η : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
    have hpush_mor := evenDim_gysinPushforward_irreducibleCycleClass hm f hi η hη hηX
    have h0 := evenDim_poincareFunctional_pullback_eq_pushforward hm f hi
      (irreducibleCycleClass (d := 2 * m - 1) (p := m - 1) (toSpecC := toSpecY) η hη) γ
    rw [hpb0, map_zero, map_zero, hpush_mor, hmid_eq_pf, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h0
    exact hS_pair ((mul_eq_zero.mp h0.symm).resolve_left hdeg_ne)

end HigherDimQFactorialDefect

-- === SECTION 2: General Even-Dimensional Primitive Phantom-Absence Reduction and Main Equivalence Bridge ===

section EvenDimPrimitiveDetectionAndInduction

/-- **All-Even-Dimensional Primitive Phantom-Vanishing Condition (`NoEvenDimPrimitivePhantom`)**:
On a smooth complex projective `2m`-fold `X / Spec ℂ` (`m ≥ 2`), every primitive middle Hodge class
`γ ∈ P^{2m}(X) ∩ Hdg^m(X)` killed by pullback along EVERY smooth projective morphism
`f : Y^{d_Y} ⟶ X^{2m}` with `m ≤ d_Y < 2m` vanishes (`γ = 0`). -/
def NoEvenDimPrimitivePhantom {X : Scheme.{u}} (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] : Prop :=
  ∀ (e : ProjectiveEmbedding toSpecX)
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
    γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) →
    γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses →
    (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
        m ≤ d_Y → d_Y < 2 * m →
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0) →
    γ = 0

/-- **ALL-EVEN-DIMENSIONAL `b_2 = 1` LOWER-DIM / DEFECTIVE-HYPERSURFACE CHARACTERIZATION
(`noEvenDimPrimitivePhantom_iff_lower_or_defective_of_finrank_H2_eq_one`)**:
Generalizes Phase 26C's `noFourfoldPrimitivePhantom_iff_surface_or_defectiveThreefold_...`
to **EVERY even dimension `2m` (`m ≥ 2`)**: on any smooth projective `2m`-fold `X` with `b_2(X) = 1`
(covering EVERY smooth hypersurface `X_D ⊂ ℙ^{2m+1}`!), `NoEvenDimPrimitivePhantom m toSpecX` holds
**IF AND ONLY IF** every nonzero primitive middle Hodge class `γ ∈ P^{2m}(X) ∩ Hdg^m(X)` is detected
EITHER by:
1. a smooth projective morphism `f : Y^{d_Y} ⟶ X^{2m}` of codimension `≥ 2` (`m ≤ d_Y ≤ 2m - 2`), OR
2. a smooth projective `(2m - 1)`-fold morphism `f : Y^{2m-1} ⟶ X^{2m}` carrying a **STRICTLY
   NONTRIVIAL `GlobalQFactorialDefectAt m f hi`**! -/
theorem noEvenDimPrimitivePhantom_iff_lower_or_defective_of_finrank_H2_eq_one {X : Scheme.{u}}
    {m : ℕ} (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1) :
    NoEvenDimPrimitivePhantom m toSpecX ↔
      ∀ (e : ProjectiveEmbedding toSpecX)
        (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
        γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) →
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) m).hodgeClasses →
        γ ≠ 0 →
        (∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
            (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
            m ≤ d_Y ∧ d_Y ≤ 2 * m - 2 ∧
            smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ ≠ 0) ∨
        (∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension (2 * m - 1) toSpecY)
            (_ : IsProjectiveOverSpecC toSpecY) (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
            Nontrivial (GlobalQFactorialDefectAt m f hi) ∧
            smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ ≠ 0) := by
  constructor
  · intro hNoPrim e γ hγ_prim hγ_hdg hγ_ne
    by_contra hnone
    apply hγ_ne
    refine hNoPrim e γ hγ_prim hγ_hdg fun Y d_Y toSpecY hsm_Y hpr_Y f hi hd_lo hd_hi ↦ ?_
    by_cases htop : d_Y = 2 * m - 1
    · subst htop
      by_contra hpb_ne
      have hHne : e.hyperplaneClass ≠ 0 := by
        intro hH0
        have _ : Module.Finite ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) :=
          smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) 2
        have hpos : 0 < Module.finrank ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) := by omega
        have hnt : Nontrivial
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) :=
          Module.finrank_pos_iff.mp hpos
        obtain ⟨x, hx_ne⟩ := @exists_ne _ hnt 0
        have hinj := (smoothProjective_hardLefschetz_bijective (d := 2 * m) e (k := 2)
          (by omega)).1
        have hLx : e.canonicalLefschetzOpGeneral 2 x = 0 := by
          change rationalSingularCupProduct _ 2 2 x e.hyperplaneClass = 0
          rw [hH0, map_zero]
        have hpow : ∀ s : ℕ, 1 ≤ s → e.canonicalLefschetzPowGeneral 2 s x = 0 := by
          intro s hs
          induction s with
          | zero => omega
          | succ s' ih =>
            by_cases hs' : s' = 0
            · subst hs'; simpa [ProjectiveEmbedding.canonicalLefschetzPowGeneral] using hLx
            · change e.canonicalLefschetzOpGeneral (2 + 2 * s')
                (e.canonicalLefschetzPowGeneral 2 s' x) = 0
              rw [ih (by omega), map_zero]
        exact hx_ne (hinj ((hpow (2 * m - 2) (by omega)).trans (map_zero _).symm))
      have hnt_def := evenDim_primitive_detection_forces_nontrivial_defect hm e hb2 hHne f hi
        hγ_prim hγ_hdg hpb_ne
      exact hnone (Or.inr ⟨Y, toSpecY, hsm_Y, hpr_Y, f, hi, hnt_def, hpb_ne⟩)
    · by_contra hpb_ne
      exact hnone (Or.inl ⟨Y, d_Y, toSpecY, hsm_Y, hpr_Y, f, hi, hd_lo, by omega, hpb_ne⟩)
  · intro hDetect e γ hγ_prim hγ_hdg hKill
    by_contra hγ_ne
    rcases hDetect e γ hγ_prim hγ_hdg hγ_ne with
      ⟨Y, d_Y, toSpecY, _, _, f, hi, hlo, hhi, hne⟩ | ⟨Y, toSpecY, _, _, f, hi, _, hne⟩
    · exact hne (hKill Y d_Y toSpecY f hi hlo (by omega))
    · exact hne (hKill Y (2 * m - 1) toSpecY f hi (by omega) (by omega))

/-- Local helper: finset-sum of `SmoothGysinProbe` ranges inside `H^{2m}(X, ℚ)` from
`NoEvenDimPrimitivePhantom m toSpecX` (on any irreducible `2m`-fold `X`, `m ≥ 2`). -/
private lemma evenDim_hodge_mem_gysinSpan_of_no_primitive_phantom {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [hprojX : IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hNoPrim : NoEvenDimPrimitivePhantom m toSpecX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    α ∈ Submodule.span ℚ
      (Set.ofPred fun β ↦
        ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
          (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : m ≤ d_Y) (_ : d_Y < 2 * m)
          (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * (d_Y - m))),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
            (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
            (by omega) η = β) := by
  classical
  have hle : m ≤ 2 * m := by omega
  let GenSet : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    Set.ofPred fun β ↦
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : m ≤ d_Y) (_ : d_Y < 2 * m)
        (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (d_Y - m))),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) η = β
  let S : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    Submodule.span ℚ GenSet
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  obtain ⟨F, hF_eq⟩ := IsNoetherian.noetherian S
  have hF_fin : ∀ x ∈ F, ∃ t : Finset
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
      (t : Set _) ⊆ GenSet ∧ x ∈ Submodule.span ℚ (t : Set _) := fun x hxF ↦ by
    have hxS : x ∈ Submodule.span ℚ GenSet := by
      have : x ∈ S := by rw [← hF_eq]; exact Submodule.subset_span hxF
      exact this
    rw [Submodule.mem_span_set] at hxS
    obtain ⟨c, hc_supp, hc_sum⟩ := hxS
    refine ⟨c.support, fun y hy ↦ hc_supp hy, ?_⟩
    rw [← hc_sum, Finsupp.sum]
    exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span hy)
  choose t_of ht_sub ht_mem using hF_fin
  let T : Finset (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    F.attach.biUnion fun x ↦ t_of x.val x.prop
  have hT_sub : (T : Set _) ⊆ GenSet := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, _, hy_tx⟩
    exact ht_sub x.val x.prop hy_tx
  have hS_eq_spanT : S = Submodule.span ℚ (T : Set _) := by
    apply le_antisymm
    · rw [← hF_eq, Submodule.span_le]
      intro x hxF
      have hsub : t_of x hxF ⊆ T := fun y hy ↦
        Finset.mem_biUnion.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, hy⟩
      exact Submodule.span_mono (Finset.coe_subset.mpr hsub) (ht_mem x hxF)
    · exact Submodule.span_mono hT_sub
  have hprobe_ex : ∀ β : T,
      ∃ P : SmoothGysinProbe (2 * m) toSpecX m,
        β.val ∈ P.gysinRange hle ∧ P.gysinRange hle ≤ S := by
    intro ⟨β, hβT⟩
    rcases hT_sub hβT with ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hlo, hhi, η, hη⟩
    let P : SmoothGysinProbe (2 * m) toSpecX m :=
      { src := Y, dimSrc := d_Y, toSpecSrc := toSpecY, isSmoothSrc := hsm, isProjSrc := hpr,
        hom := f, comm := hi, codimSrc := d_Y - m, hq := by omega, hdeg := by omega }
    refine ⟨P, ⟨η, hη⟩, ?_⟩
    rintro _ ⟨η', rfl⟩
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hlo, hhi, η', rfl⟩
  choose P_of hP_mem hP_le using hprobe_ex
  have hS_eq_sum : S = ∑ b ∈ T.attach, (P_of b).gysinRange hle := by
    apply le_antisymm
    · rw [hS_eq_spanT, Submodule.span_le]
      intro β hβT
      exact hd_submodule_le_finset_sum_of_mem
        (F := fun b ↦ (P_of b).gysinRange hle)
        (Finset.mem_attach T ⟨β, hβT⟩) (hP_mem ⟨β, hβT⟩)
    · have hsum_le : ∀ (t : Finset {x // x ∈ T}),
          (∑ b ∈ t, (P_of b).gysinRange hle) ≤ S := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact bot_le
        | @insert b₀ t' hb₀ ih =>
          rw [Finset.sum_insert hb₀, Submodule.add_eq_sup]
          exact sup_le (hP_le b₀) ih
      exact hsum_le T.attach
  change α ∈ S
  rw [hS_eq_sum, mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses hle T.attach P_of hα]
  intro γ hγ_hdg hγ_T
  have hγ_S : ∀ u ∈ S,
      smoothProjective_poincareFunctional (d := 2 * m) (toSpecC := toSpecX) hle u γ = 0 := by
    intro u hu
    rw [hS_eq_sum] at hu
    have hrec : ∀ (t : Finset {x // x ∈ T}),
        (∀ b ∈ t, smoothProjective_pullback (d₁ := (P_of b).dimSrc) (d₂ := 2 * m)
          (P_of b).hom (P_of b).comm (2 * (2 * m - m)) γ = 0) →
        ∀ v ∈ (∑ b ∈ t, (P_of b).gysinRange hle),
          smoothProjective_poincareFunctional (d := 2 * m) (toSpecC := toSpecX) hle v γ = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _ v hv
        simp only [Finset.sum_empty] at hv
        rw [(Submodule.mem_bot ℚ).mp hv, map_zero, LinearMap.zero_apply]
      | @insert b₀ t' hb₀ ih =>
        intro ht v hv
        rw [Finset.sum_insert hb₀, Submodule.add_eq_sup, Submodule.mem_sup] at hv
        rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [map_add, LinearMap.add_apply]
        have h1 :=
          (mem_range_gysinPushforward_iff_ortho_ker_pullback (P_of b₀).hom (P_of b₀).comm
            (P_of b₀).hq hle (P_of b₀).hdeg v₁).mp hv₁ γ
            (ht b₀ (Finset.mem_insert_self b₀ t'))
        have h2 := ih (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)) v₂ hv₂
        rw [h1, h2, add_zero]
    exact hrec T.attach hγ_T u hu
  -- Cast `γ` from `2 * (2 * m - m)` to `2 * m` and apply Bertini + `hNoPrim`!
  let γ' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    cohomCast (by omega : 2 * (2 * m - m) = 2 * m) γ
  have hγ'_hdg : γ' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses := by
    have haux : ∀ {a : ℕ} (ha : a = m)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * a)),
        u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) a).hodgeClasses →
        cohomCast (by omega : 2 * a = 2 * m) u ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
            (toSpecC := toSpecX) m).hodgeClasses := by
      rintro _ rfl u hu; exact hu
    exact haux (by omega : 2 * m - m = m) γ hγ_hdg
  have hkill : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY), m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ' = 0 := by
    intro Y d_Y toSpecY _ _ f hi hlo hhi
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi b (cohomCast hab u) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast (by omega : 2 * (2 * m - m) = 2 * m)]
    have hpb0 : smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * (2 * m - m)) γ =
        0 := by
      -- Prove via Poincaré duality nondegeneracy on `Y`!
      have hpair0 : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (d_Y - m)),
          smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
            (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) η
            (cohomCast (by omega : 2 * (2 * m - m) = 2 * d_Y - 2 * (d_Y - m))
              (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * (2 * m - m)) γ)) =
            0 := by
        intro η
        have h1 := hγ_S _ (Submodule.subset_span
          ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, hlo, hhi, η, rfl⟩)
        rw [smoothProjective_poincareFunctional_apply,
          smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hi
            (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega),
          hpb_cast, cohomCast_comp] at h1
        exact h1
      have hlin0 : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
          (by omega : 2 * (d_Y - (d_Y - m)) ≤ 2 * d_Y)
          (cohomCast (by omega : 2 * (2 * m - m) = 2 * (d_Y - (d_Y - m)))
            (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * (2 * m - m)) γ)) =
          0 := by
        apply LinearMap.ext; intro u
        have hu := hpair0 (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - (d_Y - m)) =
          2 * (d_Y - m)) u)
        have hs := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY)
          (by omega : d_Y - m ≤ d_Y)
          (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - (d_Y - m)) = 2 * (d_Y - m)) u)
          (cohomCast (by omega : 2 * (2 * m - m) = 2 * (d_Y - (d_Y - m)))
            (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * (2 * m - m)) γ))
        rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
          cohomCast_comp, cohomCast_comp, cohomCast_comp] at hs
        have hself : cohomCast (rfl : 2 * d_Y - 2 * (d_Y - (d_Y - m)) =
            2 * d_Y - 2 * (d_Y - (d_Y - m))) u = u := rfl
        rw [hself] at hs
        rw [← hs]
        exact hu
      have h0c := smoothProjective_rationalPoincarePairing_nondegenerate (d := d_Y)
        (toSpecC := toSpecY) (by omega : 2 * (d_Y - (d_Y - m)) ≤ 2 * d_Y)
        (hlin0.trans (map_zero _).symm)
      have hback := congrArg (cohomCast (by omega : 2 * (d_Y - (d_Y - m)) = 2 * (2 * m - m))) h0c
      rw [cohomCast_comp, map_zero] at hback
      exact hback
    rw [hpb0, map_zero]
  obtain ⟨e⟩ := hprojX.exists_closedImmersion
  have h2m_succ : 2 * m = (2 * m - 1) + 1 := by omega
  have hγ'_prim : γ' ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m) := by
    have hbert : ∀ (d : ℕ) (hd : d = (2 * m - 1) + 1) [SmoothOfRelativeDimension d toSpecX]
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d),
        (∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [IsProjectiveOverSpecC toSpecY]
          (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY),
          smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := d) i hi d u = 0) →
        u ∈ smoothProjective_rationalPrimitiveSubspace (d := d) e (le_rfl : d ≤ d) := by
      rintro _ rfl _ u hu
      obtain ⟨Y_b, i_b, _, _, _, hi_b_fund⟩ :=
        exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecX) e
      exact bertini_pullback_zero_implies_primitive (d' := 2 * m - 1) (by omega) e i_b rfl
        hi_b_fund (hu Y_b (i_b ≫ toSpecX) i_b rfl)
    exact hbert (2 * m) h2m_succ γ' fun Y toSpecY _ _ i hi ↦
      hkill Y (2 * m - 1) toSpecY i hi (by omega) (by omega)
  have hγ'0 : γ' = 0 := hNoPrim e γ' hγ'_prim hγ'_hdg hkill
  have hγ0 : γ = 0 := by
    have hback := congrArg (cohomCast (by omega : 2 * m = 2 * (2 * m - m))) hγ'0
    dsimp only [γ'] at hback
    rw [cohomCast_comp, map_zero] at hback
    exact hback
  rw [hγ0, map_zero]

/-- Local helper: polarization of `smoothProjective_canonicalPureHodgeStructureEven`. -/
private lemma evenDim_canonicalPolarizationEven_nonempty {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    Nonempty (Polarization (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p)) := by
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p
  obtain ⟨e⟩ := (inferInstance : IsProjectiveOverSpecC toSpecC).exists_closedImmersion
  let P_raw := smoothProjective_canonicalPolarization (d := d) e (2 * p)
  refine ⟨{
    form := P_raw.form
    parity_symm := P_raw.parity_symm
    hodgeRiemann_ortho := fun r₁ r₂ hne u hu v hv ↦
      P_raw.hodgeRiemann_ortho r₁ r₂ hne u hu v hv
    hodgeRiemann_pos := fun u hu ↦ by
      have hweil : V.weilOperator u =
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
            (2 * p)).weilOperator u := by
        classical
        let H2 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * p)
        let du := DirectSum.decompose V.hodgePiece u
        have hsum : u = ∑ r ∈ du.support, (du r : Complexification V.carrier) :=
          (DirectSum.sum_support_decompose V.hodgePiece u).symm
        have hL : V.weilOperator u =
            ∑ r ∈ du.support, V.weilOperator (du r : Complexification V.carrier) := by
          conv_lhs => rw [hsum]
          exact map_sum V.weilOperator _ _
        have hR : H2.weilOperator u =
            ∑ r ∈ du.support, H2.weilOperator (du r : Complexification V.carrier) := by
          conv_lhs => rw [hsum]
          exact map_sum H2.weilOperator _ _
        rw [hL, hR]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [V.weilOperator_apply_of_mem (du r).prop,
          H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier)) (du r).prop]
        congr 2
      rw [hweil]; exact P_raw.hodgeRiemann_pos u hu }⟩

/-- Local helper: polarized Hodge decomposition in a finite sum of Hodge substructures. -/
private lemma evenDim_hodge_decomp_in_finset_sum {p : ℕ}
    (V : PureHodgeStructure.{u} (2 * (p : ℤ))) (P : Polarization V)
    (s : Finset (HodgeSubstructure V)) :
    ∀ x : V.carrier, x ∈ V.hodgeClasses → x ∈ (∑ W ∈ s, W.toSubmodule) →
      ∃ g : HodgeSubstructure V → V.carrier,
        (∀ W ∈ s, g W ∈ W.toSubmodule ∧ g W ∈ V.hodgeClasses) ∧
        ∑ W ∈ s, g W = x := by
  classical
  have hsup_sub : ∀ (A B : HodgeSubstructure V),
      ∃ S : HodgeSubstructure V, S.toSubmodule = A.toSubmodule ⊔ B.toSubmodule := by
    intro A B
    refine ⟨⟨A.toSubmodule ⊔ B.toSubmodule, ?_⟩, rfl⟩
    have hceq : complexifySubmodule (A.toSubmodule ⊔ B.toSubmodule) =
        complexifySubmodule A.toSubmodule ⊔ complexifySubmodule B.toSubmodule := by
      apply le_antisymm
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_sup] at hv
        rcases hv with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup
          (complexificationMap_mem_complexifySubmodule ha)
          (complexificationMap_mem_complexifySubmodule hb)
      · exact sup_le (complexifySubmodule_mono le_sup_left)
          (complexifySubmodule_mono le_sup_right)
    intro z hz r
    rw [hceq] at hz ⊢
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    have hdec_add : (DirectSum.decompose V.hodgePiece (a + b) r : Complexification V.carrier) =
        (DirectSum.decompose V.hodgePiece a r : Complexification V.carrier) +
        (DirectSum.decompose V.hodgePiece b r : Complexification V.carrier) := by
      change (DirectSum.decomposeLinearEquiv V.hodgePiece (a + b) r :
        Complexification V.carrier) = _
      rw [map_add]; rfl
    rw [hdec_add]
    exact Submodule.add_mem_sup (A.hodge_decomp a ha r) (B.hodge_decomp b hb r)
  have hfin_sub : ∀ (u : Finset (HodgeSubstructure V)),
      ∃ U : HodgeSubstructure V, U.toSubmodule = ∑ W ∈ u, W.toSubmodule := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨⟨⊥, fun z hz r ↦ ?_⟩, by simp⟩
      have hbot : complexifySubmodule (⊥ : Submodule ℚ V.carrier) = ⊥ := by
        apply le_antisymm
        · rw [complexifySubmodule, Submodule.span_le]
          rintro _ ⟨v, hv, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_bot] at hv
          subst hv; simp
        · exact bot_le
      rw [hbot, Submodule.mem_bot] at hz ⊢
      subst hz; simp
    | @insert A u' hA ihu =>
      obtain ⟨U', hU'⟩ := ihu
      obtain ⟨S, hS⟩ := hsup_sub A U'
      refine ⟨S, ?_⟩
      rw [Finset.sum_insert hA, hS, hU', Submodule.add_eq_sup]
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hx
    simp only [Finset.sum_empty, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by rw [Finset.sum_empty, hx]⟩
  | @insert W₀ t hW₀ ih_s =>
    intro x hx_hdg hx_mem
    rw [Finset.sum_insert hW₀] at hx_mem
    obtain ⟨U_t, hU_t⟩ := hfin_sub t
    let Vprod := prodPureHodgeStructure W₀.toPureHodgeStructure U_t.toPureHodgeStructure
    let Pprod : Polarization Vprod :=
      (P.restrictSubstructure W₀).prod (P.restrictSubstructure U_t)
    let addMap : Vprod.carrier →ₗ[ℚ] V.carrier :=
      W₀.toSubmodule.subtype.coprod U_t.toSubmodule.subtype
    have hadd_shift : ∀ (r : ℤ) (y : Complexification Vprod.carrier),
        y ∈ Vprod.hodgePiece r →
        LinearMap.baseChange ℂ addMap y ∈ V.hodgePiece (r + ((p : ℤ) - (p : ℤ))) := by
      intro r y hy
      rw [sub_self, add_zero]
      change y ∈ _ ⊔ _ at hy
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [map_add]
      let subW₀ : W₀.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₀.toSubmodule.subtype
      let subUt : U_t.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := U_t.toSubmodule.subtype
      have hL : LinearMap.baseChange ℂ addMap
          (LinearMap.baseChange ℂ
            (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier) a) =
          LinearMap.baseChange ℂ subW₀ a := by
        have hc : addMap.comp (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
            U_t.toPureHodgeStructure.carrier) = subW₀ := by
          ext v; exact add_zero _
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
      have hR : LinearMap.baseChange ℂ addMap
          (LinearMap.baseChange ℂ
            (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier) b) =
          LinearMap.baseChange ℂ subUt b := by
        have hc : addMap.comp (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
            U_t.toPureHodgeStructure.carrier) = subUt := by
          ext v; exact zero_add _
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
      rw [hL, hR]
      exact Submodule.add_mem _ (ha : _ ∈ V.hodgePiece r) (hb : _ ∈ V.hodgePiece r)
    have hx_range : x ∈ LinearMap.range addMap := by
      rw [Submodule.add_eq_sup, ← hU_t, Submodule.mem_sup] at hx_mem
      rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    obtain ⟨⟨a, b⟩, hab_hdg, hab_eq⟩ :=
      exists_hodgeClass_of_mem_range_shift (V₁ := Vprod) (V₂ := V) Pprod addMap
        hadd_shift hx_hdg hx_range
    have ha_hdg : a.val ∈ V.hodgeClasses := by
      have hfst : LinearMap.baseChange ℂ
          (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
            U_t.toPureHodgeStructure.carrier)
          (complexificationMap Vprod.carrier (a, b)) =
          complexificationMap W₀.toPureHodgeStructure.carrier a := by
        change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] (a, b)) = (1 : ℂ) ⊗ₜ[ℚ] a
        rw [LinearMap.baseChange_tmul]; rfl
      have hmem_a : complexificationMap W₀.toPureHodgeStructure.carrier a ∈
          W₀.toPureHodgeStructure.hodgePiece (p : ℤ) := by
        rw [← hfst]
        have hmem : complexificationMap Vprod.carrier (a, b) ∈ Vprod.hodgePiece (p : ℤ) := hab_hdg
        change _ ∈ _ ⊔ _ at hmem
        rw [Submodule.mem_sup] at hmem
        rcases hmem with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩
        rw [← hEq, map_add]
        have h1 : LinearMap.baseChange ℂ
            (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier)
            (LinearMap.baseChange ℂ (LinearMap.inl ℚ _ _) u) = u := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier).comp (LinearMap.inl ℚ _ _) =
              LinearMap.id := by ext _; rfl
          rw [hc, LinearMap.baseChange_id, LinearMap.id_apply]
        have h2 : LinearMap.baseChange ℂ
            (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier)
            (LinearMap.baseChange ℂ (LinearMap.inr ℚ _ _) v) = 0 := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier).comp (LinearMap.inr ℚ _ _) = 0 := by
            ext _; rfl
          rw [hc]; simp
        rw [h1, h2, add_zero]; exact hu
      let a' : W₀.toSubmodule := a
      have hsub_a : LinearMap.baseChange ℂ W₀.toSubmodule.subtype
          (complexificationMap W₀.toPureHodgeStructure.carrier a) =
          complexificationMap V.carrier a.val := by
        change LinearMap.baseChange ℂ W₀.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] a') =
          (1 : ℂ) ⊗ₜ[ℚ] a'.val
        exact LinearMap.baseChange_tmul (R := ℚ) (A := ℂ) W₀.toSubmodule.subtype 1 a'
      change complexificationMap V.carrier a.val ∈ V.hodgePiece (p : ℤ)
      rw [← hsub_a]
      exact hmem_a
    have hb_hdg : b.val ∈ V.hodgeClasses := by
      have hba : b.val = x - a.val := eq_sub_of_add_eq' hab_eq
      rw [hba]
      exact V.hodgeClasses.sub_mem hx_hdg ha_hdg
    have hb_mem : b.val ∈ ∑ W ∈ t, W.toSubmodule := by
      rw [← hU_t]; exact b.prop
    obtain ⟨g_t, hg_t_mem, hg_t_sum⟩ := ih_s b.val hb_hdg hb_mem
    refine ⟨fun W ↦ if W = W₀ then a.val else g_t W, fun W hW ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hW with rfl | hWt
      · simp [a.prop, ha_hdg]
      · have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne, hg_t_mem W hWt]
    · rw [Finset.sum_insert hW₀]
      simp only [↓reduceIte]
      have hsum_t : ∑ W ∈ t, (if W = W₀ then a.val else g_t W) = ∑ W ∈ t, g_t W := by
        refine Finset.sum_congr rfl fun W hWt ↦ ?_
        have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne]
      rw [hsum_t, hg_t_sum]
      exact hab_eq

/-- **INDUCTIVE EVEN-DIMENSIONAL MIDDLE-CODIMENSION STEP
(`evenDim_middle_of_no_primitive_phantom_of_lower_codim`)**:
For ANY `m ≥ 2` and ANY irreducible smooth complex projective `2m`-fold `X / Spec ℂ`, if the Clay
Hodge Conjecture holds in all strictly smaller codimensions `q < m` on lower-dimensional smooth
projective varieties (`d_Y < 2m`), then `NoEvenDimPrimitivePhantom m toSpecX` implies the middle
codimension Clay Hodge Conjecture `SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m`! -/
theorem evenDim_middle_of_no_primitive_phantom_of_lower_codim {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hLower : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY] (q : ℕ),
      d_Y < 2 * m → q < m → SatisfiesClayHodgeConjectureAt d_Y toSpecY q)
    (hNoPrim : NoEvenDimPrimitivePhantom m toSpecX) :
    SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m := by
  classical
  intro α hα
  let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) := α
  have hα_in_S := evenDim_hodge_mem_gysinSpan_of_no_primitive_phantom hm toSpecX hNoPrim α' hα
  rw [Submodule.mem_span_set] at hα_in_S
  obtain ⟨c, hc_supp, hc_sum⟩ := hα_in_S
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m) (toSpecC := toSpecX) m
  obtain ⟨P_V⟩ := evenDim_canonicalPolarizationEven_nonempty (d := 2 * m) (toSpecC := toSpecX) m
  have hgen_sub : ∀ β ∈ c.support,
      ∃ W : HodgeSubstructure V, β ∈ W.toSubmodule ∧
        ∀ x ∈ W.toSubmodule, x ∈ V.hodgeClasses →
          x ∈ canonicalAlgebraicClasses (2 * m) toSpecX m := by
    intro β hβ
    rcases hc_supp hβ with ⟨Y, d_Y, toSpecY, _, _, f, hi, hlo, hhi, η₀, hη₀⟩
    let q := d_Y - m
    have hq_lt : q < m := by omega
    have hq_le : q ≤ d_Y := by omega
    have hdeg_q : d_Y - q = 2 * m - m := by omega
    let gMap : (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
        (toSpecC := toSpecY) q).carrier →ₗ[ℚ] V.carrier :=
      smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
    let W : HodgeSubstructure V :=
      hodgeSubstructure_range_of_shift gMap ((m : ℤ) - (q : ℤ))
        (fun r y hy ↦ by
          have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d_Y) (d₂ := 2 * m)
            f hi (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) r y hy
          have hidx : r + (((2 * m : ℕ) : ℤ) - (d_Y : ℤ)) = r + ((m : ℤ) - (q : ℤ)) := by omega
          rwa [hidx] at h1)
    refine ⟨W, ⟨η₀, hη₀⟩, fun x hxW hx_hdg ↦ ?_⟩
    obtain ⟨η, hη_hdg, hη_eq⟩ :=
      smoothProjective_gysinPushforward_strict_hodgeClasses (d₁ := d_Y) (d₂ := 2 * m)
        (p₁ := q) (p₂ := m) f hi hq_le (by omega) hdeg_q hx_hdg hxW
    have hη_alg : η ∈ canonicalAlgebraicClasses d_Y toSpecY q :=
      hLower Y d_Y toSpecY q hhi hq_lt η hη_hdg
    have hpush := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
      (d_Y := d_Y) (d_X := 2 * m) (q := q) (p_X := m) f hi hq_le (by omega) hdeg_q hη_alg
    rwa [← hη_eq]
  choose W_of hW_mem hW_alg using hgen_sub
  let sW : Finset (HodgeSubstructure V) := c.support.attach.image fun b ↦ W_of b.val b.prop
  have hα_in_sW : (α : V.carrier) ∈ ∑ W ∈ sW, W.toSubmodule := by
    change α' ∈ ∑ W ∈ sW, W.toSubmodule
    rw [← hc_sum, Finsupp.sum]
    refine Submodule.sum_mem _ fun β hβ ↦ ?_
    refine Submodule.smul_mem _ (c β) ?_
    have hWβ : W_of β hβ ∈ sW := Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩
    exact hd_submodule_le_finset_sum_of_mem (F := fun W : HodgeSubstructure V ↦ W.toSubmodule)
      hWβ (hW_mem β hβ)
  obtain ⟨g, hg_mem, hg_sum⟩ := evenDim_hodge_decomp_in_finset_sum V P_V sW α hα hα_in_sW
  change (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) ∈
    canonicalAlgebraicClasses (2 * m) toSpecX m
  rw [← hg_sum]
  refine Submodule.sum_mem _ fun W hWs ↦ ?_
  obtain ⟨⟨β, hβ⟩, _, rfl⟩ := Finset.mem_image.mp hWs
  exact hW_alg β hβ (g (W_of β hβ)) (hg_mem _ hWs).1 (hg_mem _ hWs).2

/-- **HIGHER-EVEN-DIMENSIONAL COHOMOLOGICAL DIAGONAL HODGE STEP
(`evenDim_middle_of_cohomologicalDiagonalDecomposition_of_lower_codim`)**:
For ANY `m ≥ 2` and ANY irreducible smooth projective `2m`-fold `X / Spec ℂ` admitting a
cohomological decomposition of the diagonal (`HasCohomologicalDiagonalDecomposition toSpecX`),
if lower-codimension Hodge (`q < m`) holds on smaller-dimensional varieties, then middle-codimension
`SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m` holds unconditionally! -/
theorem evenDim_middle_of_cohomologicalDiagonalDecomposition_of_lower_codim {X : Scheme.{u}}
    {m : ℕ} (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hLower : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY] (q : ℕ),
      d_Y < 2 * m → q < m → SatisfiesClayHodgeConjectureAt d_Y toSpecY q)
    (hDiag : HasCohomologicalDiagonalDecomposition (d := 2 * m) toSpecX) :
    SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m :=
  evenDim_middle_of_no_primitive_phantom_of_lower_codim hm toSpecX hLower
    fun e _ hprim hhdg hkill ↦
      no_primitive_phantom_of_cohomologicalDiagonalDecomposition e hDiag hprim hhdg hkill

end EvenDimPrimitiveDetectionAndInduction

-- === SECTION 3: Calabi–Yau 6-Fold (`D = 8`) Rigidity Threshold and Fermat `X_6` 3+3 Splitting ===

section SixfoldCalabiYauThresholdAndShiodaAokiSplitting

/-- Primitive `h^{6, 0}(X_D) = dim R_{D - 8}` of a smooth hypersurface sixfold `X_D ⊂ ℙ⁷`. -/
def sixfoldH60 (D : ℕ) : ℕ :=
  if 8 ≤ D then jacRingDim 8 (D - 1) (D - 8) else 0

/-- Primitive `h^{5, 1}(X_D) = dim R_{2D - 8}` of a smooth hypersurface sixfold `X_D ⊂ ℙ⁷`. -/
def sixfoldH51 (D : ℕ) : ℕ :=
  if 8 ≤ 2 * D then jacRingDim 8 (D - 1) (2 * D - 8) else 0

/-- Primitive `h^{3, 3}_prim(X_D) = dim R_{4D - 8}` of a smooth hypersurface sixfold
`X_D ⊂ ℙ⁷`. -/
def sixfoldH33Prim (D : ℕ) : ℕ :=
  if 8 ≤ 4 * D then jacRingDim 8 (D - 1) (4 * D - 8) else 0

/-- Moduli tangent dimension `dim ℳ_D = dim R_D = dim H¹(X_D, T_{X_D})` (for `D ≥ 3`) of smooth
degree-`D` hypersurface sixfolds `X_D ⊂ ℙ⁷`. -/
def sixfoldModuliDim (D : ℕ) : ℕ :=
  jacRingDim 8 (D - 1) D

/-- **EXACT CALABI–YAU 6-FOLD OCTIC (`D = 8`) ISOLATION THRESHOLD THEOREM
(`calabiYau_sixfold_octic_isolation_threshold`)**:
Verifies directly from the Griffiths Jacobian-ring Hilbert series `(1 + t + ... + t^(D - 2))^8`
for smooth hypersurface sixfolds `X_D ⊂ ℙ⁷` (`D = 3..8`) that:
- `D = 3`: `(h^{6,0}, h^{5,1}, h^{3,3}_prim, dim ℳ_3) = (0, 0, 70, 56)`, `h^{5,1} < dim ℳ_3`;
- `D = 4`: `(0, 1, 1107, 266)`, `h^{5,1} < dim ℳ_4`;
- `D = 5`: `(0, 36, 8092, 728)`, `h^{5,1} < dim ℳ_5`;
- `D = 6`: `(0, 330, 38165, 1652)`, `h^{5,1} < dim ℳ_6`;
- `D = 7`: `(0, 1708, 135954, 3368)`, `h^{5,1} < dim ℳ_7`;
- `D = 8` (Calabi–Yau Octic Sixfold): **`(1, 6371, 398567, 6371)`**, where
  **`h^{5,1}(X_8) = dim ℳ_8 = 6371`** is the **EXACT FIRST SIXFOLD DEGREE** reaching Calabi–Yau
  rigidity (`D = 2m + 2 = 8`)! -/
theorem calabiYau_sixfold_octic_isolation_threshold :
    (sixfoldH60 3 = 0 ∧ sixfoldH51 3 = 0 ∧ sixfoldH33Prim 3 = 70 ∧
      sixfoldModuliDim 3 = 56 ∧ sixfoldH51 3 < sixfoldModuliDim 3) ∧
    (sixfoldH60 4 = 0 ∧ sixfoldH51 4 = 1 ∧ sixfoldH33Prim 4 = 1107 ∧
      sixfoldModuliDim 4 = 266 ∧ sixfoldH51 4 < sixfoldModuliDim 4) ∧
    (sixfoldH60 5 = 0 ∧ sixfoldH51 5 = 36 ∧ sixfoldH33Prim 5 = 8092 ∧
      sixfoldModuliDim 5 = 728 ∧ sixfoldH51 5 < sixfoldModuliDim 5) ∧
    (sixfoldH60 6 = 0 ∧ sixfoldH51 6 = 330 ∧ sixfoldH33Prim 6 = 38165 ∧
      sixfoldModuliDim 6 = 1652 ∧ sixfoldH51 6 < sixfoldModuliDim 6) ∧
    (sixfoldH60 7 = 0 ∧ sixfoldH51 7 = 1708 ∧ sixfoldH33Prim 7 = 135954 ∧
      sixfoldModuliDim 7 = 3368 ∧ sixfoldH51 7 < sixfoldModuliDim 7) ∧
    (sixfoldH60 8 = 1 ∧ sixfoldH51 8 = 6371 ∧ sixfoldH33Prim 8 = 398567 ∧
      sixfoldModuliDim 8 = 6371 ∧ sixfoldH51 8 = sixfoldModuliDim 8) := by
  decide

/-- **FERMAT SEXTIC SPORADIC 3+3 SHIODA–AOKI INDUCTIVE SPLITTING WITNESS
(`fermatSextic_shiodaAoki_threePlusThree_splitting`)**:
Although `fermatSexticSporadicTuple = (1, 1, 3, 4, 4, 5)` on `X_6 ⊂ ℙ⁵` is strictly NOT
decomposable into 3 opposite pairs (`¬ IsDecomposableShiodaTuple 6 α`, orthogonal to all linear
`ℙ² ⊂ X_6`), it admits an exact disjoint `3 + 3` Shioda–Aoki curve-join splitting:
`Block A = {0, 1, 3}` (`(1, 1, 4)`, sum `= 6 ≡ 0 mod 6`) `⊔`
`Block B = {2, 4, 5}` (`(3, 4, 5)`, sum `= 12 ≡ 0 mod 6`),
whose residue sums `(t * α_i) % 6` on BOTH blocks remain multiples of `6` for every
`t ∈ (ℤ / 6 ℤ)^×`, matching the inductive Shioda rational join `X_6 ⤏ C_6 × C_6`! -/
theorem fermatSextic_shiodaAoki_threePlusThree_splitting :
    let α := fermatSexticSporadicTuple
    let blockA : Finset (Fin 6) := {0, 1, 3}
    let blockB : Finset (Fin 6) := {2, 4, 5}
    Disjoint blockA blockB ∧
      blockA ∪ blockB = Finset.univ ∧
      blockA.card = 3 ∧
      blockB.card = 3 ∧
      (∀ t : ℕ, 1 ≤ t → t < 6 → Nat.Coprime t 6 →
        ((∑ i ∈ blockA, (t * α i) % 6) % 6 = 0 ∧
         (∑ i ∈ blockB, (t * α i) % 6) % 6 = 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro t ht1 ht6 hcop
  have ht_cases : t = 1 ∨ t = 5 := by
    interval_cases t
    · left; rfl
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · right; rfl
  rcases ht_cases with rfl | rfl <;> decide

end SixfoldCalabiYauThresholdAndShiodaAokiSplitting

end HodgeConjecture.Research
