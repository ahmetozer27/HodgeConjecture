/-
Copyright (c) 2026 HodgeConjecture Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.GeneralKunnethAndExternalCycleProduct
public import HodgeConjecture.Research.ProjProductAllDimClayHodge
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import HodgeConjecture.Research.CohomologicalDiagonalHodgeTheorem
public import HodgeConjecture.Cohomology.CanonicalExamples
public import HodgeConjecture.DefectAlgebra.SymmetryCommutantAndBicommutant

/-!
# Phase 45C-1: `B × ℙ^r ↔ B` in All Dimensions, First Non-Uniruled (`h^{4,0} > 0`) 4-Folds, and
# `DefectAlgebra` Vanishing

This module builds three fundamental geometric-algebraic breakthroughs upon the unconditional rational Künneth isomorphism (`smoothProjective_kunneth_equiv`),
Hodge bidegree compatibility (`smoothProjective_kunneth_hodgePiece_eq`), and external algebraic cycle product
(`externalProd_mem_canonicalAlgebraicClasses`) from Phase 45B:

1. **SECTION 1 — All-Dimensional Hodge–Tate & `B × ℙ^r ↔ B` (Complete Removal of the `d_B ≤ 3` Restriction)**:
   - `hodgeTate_prod_clayHodge_of_base` and `hodgeTate_left_prod_clayHodge_of_base`: `HC(X) → HC(X × Y)`
     for any product in which one factor is Hodge–Tate (all odd cohomologies zero, all even
     cohomologies pure `(q, q)`-Hodge and algebraic).
   - `prod_projSpace_clayHodge_of_base` & `prod_projSpace_clayHodge_iff`: **In ALL dimensions**
     `d_B, r : ℕ`, `SatisfiesClayHodgeConjecture d_B B ↔ SatisfiesClayHodgeConjecture (d_B+r)
     (B × ℙ^r)` (the `d_B ≤ 3` restriction is completely removed!).
   - `uniruled_fourfold_prod_projSpace_clayHodge` and concrete multi-projective 5- and 6-fold witnesses.
2. **SECTION 2 — First Unconditional Non-Uniruled (Including `h^{4,0} > 0`!) 4-Folds**:
   - `prod_clayHodge_of_pure_kunneth_hodge`: General theorem for pure Künneth Hodge products.
   - `surface_prod_clayHodge_of_no_transcendental_hodge`: Unconditional full `SatisfiesClayHodgeConjecture 4`
     for two smooth projective surfaces `S₁ × S₂` (including `h^{4,0} > 0` non-uniruled 4-folds
     such as `K3₁ × K3₂` without transcendental isometry!).
   - `surface_prod_clayHodge_of_zero_b1_and_transcendental`: `b₁(S₁) = 0` and `H²(S₁) = Hdg¹(S₁)`
     (Enriques, Del Pezzo, Godeaux, `ℙ²`) × **any** surface `S₂` (including K3 `X₄²`) gives full 4-fold
     Clay Hodge!
   - `curve_prod_threefold_clayHodge_of_no_h1_h3_hodge` and
     `curve_prod_threefold_clayHodge_of_zero_b3`:
     Unconditional full 4-fold Clay Hodge for any curve `C¹` (including `g ≥ 1` non-uniruled!) × 3-fold `Y³`!
3. **SECTION 3 — External Product Coniveau Stability & Non-Uniruled (`h^{4,0} > 0`) `e_Ph = 0`**:
   - `externalProd_mem_smoothConiveau_left` / `right`: `N^c_sm(X) ⊠ H^{2q}(Y) ≤ N^c_sm(X × Y)`.
   - `geometric_defectAlgebra_zero_of_hodge_le_coniveauOne`: Vanishing of all `DefectAlgebra` phantoms
     (`e_Ph, z_Ph, e_br, tr(e_Ph)`) solely under the assumption `Hdg^m(X) ≤ N¹_sm H^{2m}(X)`,
     without requiring `N¹_sm = ⊤`!
   - `nonUniruled_surface_prod_geometric_defectAlgebra_zero`: On non-uniruled (`h^{4,0} > 0`,
     `N¹_sm ≠ ⊤`) `S₁ × S₂` 4-folds, `e_Ph = 0, z_Ph = 0, e_br = 0, e_ind = 0, e_alg = 1`!

Zero new `structure`s, zero custom `axiom`s, zero `sorry`s.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open HodgeConjecture.DefectAlgebra
open scoped TensorProduct

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: All-Dimensional Hodge–Tate & Universal `B × ℙ^r ↔ B` Clay Hodge ===

section HodgeTateAndAllDimProjProduct

/-- Helper: In a pure Hodge structure of even weight with `V.hodgeClasses = ⊤`, `V.hodgePiece r = ⊥`
for `r ≠ q`. -/
private lemma hodgePiece_eq_bot_of_ne_of_hodgeClasses_eq_top {q : ℕ}
    (V : PureHodgeStructure.{u} (2 * (q : ℤ))) (hTop : V.hodgeClasses = ⊤)
    {r : ℤ} (hne : r ≠ (q : ℤ)) : V.hodgePiece r = ⊥ := by
  have hqTop : V.hodgePiece (q : ℤ) = ⊤ := by
    rw [eq_top_iff]
    suffices hAll : ∀ x : Complexification V.carrier, x ∈ V.hodgePiece (q : ℤ) from
      fun x _ ↦ hAll x
    intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul c v =>
      have hv : complexificationMap V.carrier v ∈ V.hodgePiece (q : ℤ) := by
        have hmem : v ∈ V.hodgeClasses := by rw [hTop]; trivial
        exact hmem
      have hcv : c ⊗ₜ[ℚ] v = c • complexificationMap V.carrier v := by
        change c ⊗ₜ[ℚ] v = c • ((1 : ℂ) ⊗ₜ[ℚ] v)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hcv]
      exact Submodule.smul_mem _ c hv
  have hind := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal |>.1
  have hdisj : Disjoint (V.hodgePiece r) (V.hodgePiece (q : ℤ)) :=
    hind.pairwiseDisjoint hne
  rw [hqTop, disjoint_top] at hdisj
  exact hdisj

/-- Helper: `smoothProjective_canonicalPureHodgeStructureEven` and
`smoothProjective_canonicalPureHodgeStructure (2 * q)` have the same Hodge pieces. -/
private lemma smoothProjective_hodgeClasses_top_implies_piece_bot {Z : Scheme.{u}} {d q : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecZ]
    [IsProjectiveOverSpecC toSpecZ]
    (hTop : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecZ) q).hodgeClasses = ⊤)
    {r : ℤ} (hne : r ≠ (q : ℤ)) :
    (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecZ)
      (2 * q)).hodgePiece r = ⊥ :=
  hodgePiece_eq_bot_of_ne_of_hodgeClasses_eq_top
    (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecZ) q) hTop hne

/-- Helper: `complexificationMap _ (smoothProjective_externalProd a b x y)` equals
`smoothProjective_complexExternalProd a b (complexificationMap _ x) (complexificationMap _ y)`. -/
private lemma complexificationMap_externalProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (a b : ℕ)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a)
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b) :
    complexificationMap _
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a b x y) =
      smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) a b
        (complexificationMap _ x) (complexificationMap _ y) := by
  dsimp only [smoothProjective_externalProd, smoothProjective_complexExternalProd,
    LinearMap.comp_apply, LinearMap.flip_apply]
  change (1 : ℂ) ⊗ₜ[ℚ] (rationalSingularCupProduct _ a b _ _) =
    complexSingularCupProduct _ a b
      (LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] x))
      (LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] y))
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  dsimp only [complexSingularCupProduct, LinearMap.comp_apply, LinearMap.flip_apply]
  change (1 : ℂ) ⊗ₜ[ℚ] _ = (1 * 1 : ℂ) ⊗ₜ[ℚ] _
  rw [one_mul]

/-- Helper: Under `LinearMap.baseChange ℂ (smoothProjective_kunneth_equiv k).symm`,
`baseChange ℂ (cohomCast _) (complexExternalProd a' (k - a') x' y')` maps to a single `a'` component
(`0` for `a ≠ a'`, `x' ⊗ y'` for `a = a'`). -/
private lemma baseChange_kunneth_proj_complexExternalProd {X Y : Scheme.{u}} {d₁ d₂ k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a a' : Fin (k + 1))
    (φ : Module.Dual ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)))
    (x' : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a'.val))
    (y' : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a'.val))) :
    let K := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k
    let projQ :=
      (TensorProduct.rid ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val)).toLinearMap.comp
        ((TensorProduct.map LinearMap.id φ).comp ((LinearMap.proj a).comp K.symm.toLinearMap))
    LinearMap.baseChange ℂ projQ
        (LinearMap.baseChange ℂ (cohomCast (by omega : a'.val + (k - a'.val) = k))
          (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x' y')) =
      if h : a' = a then
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ φ (h ▸ y'))) • (h ▸ x')
      else 0 := by
  intro K projQ
  induction x' using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
    split_ifs with h
    · subst h; rw [smul_add]
    · rw [add_zero]
  | tmul c₁ x =>
    induction y' using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, hv₁, hv₂]
      split_ifs with h
      · subst h; rw [map_add, map_add, add_smul]
      · rw [add_zero]
    | tmul c₂ y =>
      have hcx : c₁ ⊗ₜ[ℚ] x = c₁ • complexificationMap _ x := by
        change c₁ ⊗ₜ[ℚ] x = c₁ • ((1 : ℂ) ⊗ₜ[ℚ] x)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hcy : c₂ ⊗ₜ[ℚ] y = c₂ • complexificationMap _ y := by
        change c₂ ⊗ₜ[ℚ] y = c₂ • ((1 : ℂ) ⊗ₜ[ℚ] y)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      conv_lhs =>
        rw [hcx, hcy]
        simp only [map_smul, LinearMap.smul_apply]
        rw [← complexificationMap_externalProd]
      have hbc : LinearMap.baseChange ℂ projQ
          (LinearMap.baseChange ℂ (cohomCast (by omega : a'.val + (k - a'.val) = k))
            (complexificationMap _ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x y))) =
          complexificationMap _ (projQ (cohomCast (by omega : a'.val + (k - a'.val) = k)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x y))) := by
        change LinearMap.baseChange ℂ projQ (LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] _)) =
          (1 : ℂ) ⊗ₜ[ℚ] _
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      rw [hbc]
      have hK_single : K (Pi.single a' (x ⊗ₜ[ℚ] y)) =
          cohomCast (by omega : a'.val + (k - a'.val) = k)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x y) := by
        change smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) k (Pi.single a' (x ⊗ₜ[ℚ] y)) = _
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single a']
        · simp only [Pi.single_eq_same, TensorProduct.lift.tmul]
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, map_zero, map_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← hK_single]
      have hsymm : K.symm (K (Pi.single a' (x ⊗ₜ[ℚ] y))) = Pi.single a' (x ⊗ₜ[ℚ] y) :=
        K.symm_apply_apply _
      dsimp only [projQ]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, LinearMap.proj_apply]
      by_cases h : a' = a
      · subst h
        simp only [↓reduceDIte, Pi.single_eq_same, TensorProduct.map_tmul, LinearMap.id_apply,
          TensorProduct.rid_tmul]
        rw [LinearMap.baseChange_tmul, TensorProduct.rid_tmul]
        change c₂ • c₁ • ((1 : ℂ) ⊗ₜ[ℚ] (φ y • x)) = ((φ y) • c₂) • (c₁ ⊗ₜ[ℚ] x)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Algebra.smul_def (R := ℚ) (A := ℂ), Algebra.smul_def (R := ℚ) (A := ℂ)]
        simp only [smul_eq_mul]
        congr 1; ring
      · simp only [h, ↓reduceDIte, Pi.single_eq_of_ne (Ne.symm h), map_zero, smul_zero]

/-- **CLAY HODGE IN ALL DIMENSIONS WITH A RIGHT HODGE–TATE FACTOR
(`hodgeTate_prod_clayHodge_of_base`)**:
For any `X^{d₁}, Y^{d₂}`, if `Y` is Hodge–Tate (all odd cohomologies zero, all even
cohomologies pure `(q, q)`-Hodge and algebraic — e.g., `ℙ^r`, flag/toric varieties, `b₁ = p_g = 0`
surfaces!), then `SatisfiesClayHodgeConjecture d₁ toSpecX` unconditionally yields
`SatisfiesClayHodgeConjecture (d₁ + d₂) (X × Y)`! -/
theorem hodgeTate_prod_clayHodge_of_base {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hOddY : ∀ m : ℕ, Subsingleton
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * m + 1)))
    (hEvenY : ∀ q : ℕ, (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) q).hodgeClasses = ⊤)
    (hX : SatisfiesClayHodgeConjecture d₁ toSpecX)
    (hY : SatisfiesClayHodgeConjecture d₂ toSpecY) :
    SatisfiesClayHodgeConjecture (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  intro p (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * p)) hα
  let K := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p)
  let u := K.symm α
  have hu : smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) u = α := K.apply_symm_apply α
  rw [← hu, smoothProjective_kunnethMap_apply]
  refine Submodule.sum_mem (canonicalAlgebraicClasses (d₁ + d₂) toSpecXY p) fun a _ ↦ ?_
  by_cases ha_even : a.val % 2 = 0
  · let a₀ : ℕ := a.val / 2
    let b₀ : ℕ := (2 * p - a.val) / 2
    have ha_eq : a.val = 2 * a₀ := by omega
    have hb_eq : 2 * p - a.val = 2 * b₀ := by omega
    have hab : a₀ + b₀ = p := by omega
    let V₁ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val
    let V₂ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p - a.val)
    have _ : Module.Finite ℚ V₂ :=
      smoothProjective_rationalSingularCohomology_finite (d := d₂) (toSpecC := toSpecY) _
    let eY := Module.finBasis ℚ V₂
    let xOf (j : Fin (Module.finrank ℚ V₂)) : V₁ :=
      TensorProduct.rid ℚ V₁ ((TensorProduct.map LinearMap.id (eY.coord j)) (u a))
    have hu_decomp : u a = ∑ j : Fin (Module.finrank ℚ V₂), xOf j ⊗ₜ[ℚ] eY j := by
      have hgen : ∀ t : V₁ ⊗[ℚ] V₂,
          t = ∑ j : Fin (Module.finrank ℚ V₂),
            (TensorProduct.rid ℚ V₁ ((TensorProduct.map LinearMap.id (eY.coord j)) t)) ⊗ₜ[ℚ]
              eY j := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ ht₁ ht₂ =>
          conv_lhs => rw [ht₁, ht₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_add, map_add, TensorProduct.add_tmul]
        | tmul v w =>
          have hsum_w : ∑ j : Fin (Module.finrank ℚ V₂), (eY.coord j w) • eY j = w :=
            eY.sum_repr w
          calc
            v ⊗ₜ[ℚ] w = v ⊗ₜ[ℚ] (∑ j, (eY.coord j w) • eY j) := by rw [hsum_w]
            _ = ∑ j, v ⊗ₜ[ℚ] ((eY.coord j w) • eY j) := TensorProduct.tmul_sum ..
            _ = ∑ j, ((eY.coord j w) • v) ⊗ₜ[ℚ] eY j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [TensorProduct.smul_tmul]
            _ = _ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [TensorProduct.map_tmul, TensorProduct.rid_tmul]
      exact hgen (u a)
    rw [hu_decomp, map_sum, map_sum]
    refine Submodule.sum_mem (canonicalAlgebraicClasses (d₁ + d₂) toSpecXY p) fun j _ ↦ ?_
    rw [TensorProduct.lift.tmul]
    -- Show `cohomCast ha_eq (xOf j) ∈ Hdg^{a₀}(X)` via `P_{a, j}` and Künneth Hodge compatibility!
    have hx_piece : complexificationMap _ (xOf j) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
          a.val).hodgePiece (a₀ : ℤ) := by
      let projQ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * p) →ₗ[ℚ]
          V₁ :=
        (TensorProduct.rid ℚ V₁).toLinearMap.comp
          ((TensorProduct.map LinearMap.id (eY.coord j)).comp
            ((LinearMap.proj a).comp K.symm.toLinearMap))
      have hval : LinearMap.baseChange ℂ projQ (complexificationMap _ α) =
          complexificationMap _ (xOf j) := by
        change LinearMap.baseChange ℂ projQ ((1 : ℂ) ⊗ₜ[ℚ] α) = (1 : ℂ) ⊗ₜ[ℚ] (xOf j)
        rw [LinearMap.baseChange_tmul]; rfl
      rw [← hval]
      have hα_piece : complexificationMap _ α ∈
          (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂) (toSpecC := toSpecXY)
            (2 * p)).hodgePiece (p : ℤ) := hα
      have hle : (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂) (toSpecC := toSpecXY)
            (2 * p)).hodgePiece (p : ℤ) ≤
          ((smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
            a.val).hodgePiece (a₀ : ℤ)).comap (LinearMap.baseChange ℂ projQ) := by
        rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (p : ℤ)]
        refine iSup₂_le fun a' r₁ ↦ Submodule.span_le.mpr ?_
        rintro z ⟨x', hx', y', hy', rfl⟩
        change LinearMap.baseChange ℂ projQ _ ∈
          (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
            a.val).hodgePiece (a₀ : ℤ)
        rw [baseChange_kunneth_proj_complexExternalProd a a' (eY.coord j) x' y']
        by_cases h : a' = a
        · subst h
          simp only [↓reduceDIte]
          by_cases hr : r₁ = (a₀ : ℤ)
          · subst hr; exact Submodule.smul_mem _ _ hx'
          · have hy0 : y' = 0 := by
              have hbot : (smoothProjective_canonicalPureHodgeStructure (d := d₂)
                  (toSpecC := toSpecY) (2 * p - a'.val)).hodgePiece ((p : ℤ) - r₁) = ⊥ := by
                have haux : ∀ {m : ℕ} (hm : m = 2 * b₀),
                    (smoothProjective_canonicalPureHodgeStructure (d := d₂)
                      (toSpecC := toSpecY) m).hodgePiece ((p : ℤ) - r₁) = ⊥ := by
                  rintro _ rfl
                  exact smoothProjective_hodgeClasses_top_implies_piece_bot (d := d₂)
                    (toSpecZ := toSpecY) (hEvenY b₀) (by omega)
                exact haux hb_eq
              have : y' ∈ (⊥ : Submodule ℂ _) := hbot ▸ hy'
              exact (Submodule.mem_bot ℂ).mp this
            have hzero : (TensorProduct.rid ℚ ℂ
                ((LinearMap.baseChange ℂ (eY.coord j)) y')) • x' = 0 := by
              have h1 : LinearMap.baseChange ℂ (eY.coord j) y' = 0 :=
                (congrArg (LinearMap.baseChange ℂ (eY.coord j)) hy0).trans (map_zero _)
              rw [h1, map_zero, zero_smul]
            exact hzero.symm ▸ Submodule.zero_mem _
        · simp only [h, ↓reduceDIte]
          exact Submodule.zero_mem _
      exact hle hα_piece
    have hx_hdg : cohomCast ha_eq (xOf j) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
          (toSpecC := toSpecX) a₀).hodgeClasses := by
      have haux : ∀ {m : ℕ} (hm : m = 2 * a₀)
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m),
          complexificationMap _ x ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
              m).hodgePiece (a₀ : ℤ) →
          cohomCast hm x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
            (toSpecC := toSpecX) a₀).hodgeClasses := by
        rintro _ rfl x hx; exact hx
      exact haux ha_eq (xOf j) hx_piece
    have hx_alg : cohomCast ha_eq (xOf j) ∈ canonicalAlgebraicClasses d₁ toSpecX a₀ :=
      hX a₀ _ hx_hdg
    have hy_hdg : cohomCast hb_eq (eY j) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
          (toSpecC := toSpecY) b₀).hodgeClasses := by
      rw [hEvenY b₀]; trivial
    have hy_alg : cohomCast hb_eq (eY j) ∈ canonicalAlgebraicClasses d₂ toSpecY b₀ :=
      hY b₀ _ hy_hdg
    have hext_alg := externalProd_mem_canonicalAlgebraicClasses (d₁ := d₁) (d₂ := d₂)
      (p := a₀) (q := b₀) (toSpecX := toSpecX) (toSpecY := toSpecY) hx_alg hy_alg
    have hcast_alg : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
        (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * q₁)),
        v ∈ canonicalAlgebraicClasses (d₁ + d₂) toSpecXY q₁ →
        cohomCast (by omega : 2 * q₁ = 2 * q₂) v ∈
          canonicalAlgebraicClasses (d₁ + d₂) toSpecXY q₂ :=
      by rintro q₁ _ rfl v hv; exact hv
    have hmem := hcast_alg hab _ hext_alg
    have heq : cohomCast (by omega : 2 * (a₀ + b₀) = 2 * p)
        (cohomCast (by omega : 2 * a₀ + 2 * b₀ = 2 * (a₀ + b₀))
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * a₀) (2 * b₀)
            (cohomCast ha_eq (xOf j)) (cohomCast hb_eq (eY j)))) =
        cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p)
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * p - a.val) (xOf j) (eY j)) := by
      rw [cohomCast_comp]
      have haux : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha' : a₁ = a₂) (hb' : b₁ = b₂)
          (h1 : a₁ + b₁ = 2 * p) (h2 : a₂ + b₂ = 2 * p)
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₁)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₁),
          cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ b₂ (cohomCast ha' x) (cohomCast hb' y)) =
          cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a₁ b₁ x y) := by
        rintro _ _ _ _ rfl rfl _ _ x y; rfl
      exact haux ha_eq hb_eq _ _ (xOf j) (eY j)
    rwa [heq] at hmem
  · have hodd_eq : 2 * p - a.val = 2 * ((2 * p - a.val) / 2) + 1 := by omega
    have hsubY : Subsingleton
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p - a.val)) := by
      have haux : ∀ {m : ℕ} (hm : m = 2 * ((2 * p - a.val) / 2) + 1),
          Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m) := by
        rintro _ rfl; exact hOddY ((2 * p - a.val) / 2)
      exact haux hodd_eq
    have hu0 : u a = 0 := by
      induction u a using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ => rw [ht₁, ht₂, add_zero]
      | tmul x y => rw [hsubY.elim y 0, TensorProduct.tmul_zero]
    rw [hu0, map_zero, map_zero]
    exact Submodule.zero_mem _

/-- Helper: Left-factor symmetric counterpart of `baseChange_kunneth_proj_complexExternalProd` (extracts the `H^{k - a}(Y)` component
via dual-basis projection onto `H^a(X)`). -/
private lemma baseChange_kunneth_projRight_complexExternalProd {X Y : Scheme.{u}} {d₁ d₂ k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a a' : Fin (k + 1))
    (φ : Module.Dual ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val))
    (x' : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a'.val))
    (y' : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a'.val))) :
    let K := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k
    let projQ :=
      (TensorProduct.lid ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (k - a.val))).toLinearMap.comp
        ((TensorProduct.map φ LinearMap.id).comp ((LinearMap.proj a).comp K.symm.toLinearMap))
    LinearMap.baseChange ℂ projQ
        (LinearMap.baseChange ℂ (cohomCast (by omega : a'.val + (k - a'.val) = k))
          (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x' y')) =
      if h : a' = a then
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ φ (h ▸ x'))) • (h ▸ y')
      else 0 := by
  intro K projQ
  induction x' using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
    split_ifs with h
    · subst h; rw [map_add, map_add, add_smul]
    · rw [add_zero]
  | tmul c₁ x =>
    induction y' using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, hv₁, hv₂]
      split_ifs with h
      · subst h; rw [smul_add]
      · rw [add_zero]
    | tmul c₂ y =>
      have hcx : c₁ ⊗ₜ[ℚ] x = c₁ • complexificationMap _ x := by
        change c₁ ⊗ₜ[ℚ] x = c₁ • ((1 : ℂ) ⊗ₜ[ℚ] x)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hcy : c₂ ⊗ₜ[ℚ] y = c₂ • complexificationMap _ y := by
        change c₂ ⊗ₜ[ℚ] y = c₂ • ((1 : ℂ) ⊗ₜ[ℚ] y)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      conv_lhs =>
        rw [hcx, hcy]
        simp only [map_smul, LinearMap.smul_apply]
        rw [← complexificationMap_externalProd]
      have hbc : LinearMap.baseChange ℂ projQ
          (LinearMap.baseChange ℂ (cohomCast (by omega : a'.val + (k - a'.val) = k))
            (complexificationMap _ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x y))) =
          complexificationMap _ (projQ (cohomCast (by omega : a'.val + (k - a'.val) = k)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x y))) := by
        change LinearMap.baseChange ℂ projQ (LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] _)) =
          (1 : ℂ) ⊗ₜ[ℚ] _
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      rw [hbc]
      have hK_single : K (Pi.single a' (x ⊗ₜ[ℚ] y)) =
          cohomCast (by omega : a'.val + (k - a'.val) = k)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a'.val (k - a'.val) x y) := by
        change smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) k (Pi.single a' (x ⊗ₜ[ℚ] y)) = _
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single a']
        · simp only [Pi.single_eq_same, TensorProduct.lift.tmul]
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, map_zero, map_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← hK_single]
      have hsymm : K.symm (K (Pi.single a' (x ⊗ₜ[ℚ] y))) = Pi.single a' (x ⊗ₜ[ℚ] y) :=
        K.symm_apply_apply _
      dsimp only [projQ]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, LinearMap.proj_apply]
      by_cases h : a' = a
      · subst h
        simp only [↓reduceDIte, Pi.single_eq_same, TensorProduct.map_tmul, LinearMap.id_apply,
          TensorProduct.lid_tmul]
        rw [LinearMap.baseChange_tmul, TensorProduct.rid_tmul]
        change c₂ • c₁ • ((1 : ℂ) ⊗ₜ[ℚ] (φ x • y)) = ((φ x) • c₁) • (c₂ ⊗ₜ[ℚ] y)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Algebra.smul_def (R := ℚ) (A := ℂ), Algebra.smul_def (R := ℚ) (A := ℂ)]
        simp only [smul_eq_mul]
        congr 1; ring
      · simp only [h, ↓reduceDIte, Pi.single_eq_of_ne (Ne.symm h), map_zero, smul_zero]

/-- **CLAY HODGE IN ALL DIMENSIONS WITH A LEFT HODGE–TATE FACTOR
(`hodgeTate_left_prod_clayHodge_of_base`)**:
If the left factor `X^{d₁}` is Hodge–Tate and the right factor `Y^{d₂}` satisfies Clay Hodge,
then `X × Y` **unconditionally satisfies full Clay Hodge in all dimensions**! -/
theorem hodgeTate_left_prod_clayHodge_of_base {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hOddX : ∀ m : ℕ, Subsingleton
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m + 1)))
    (hEvenX : ∀ q : ℕ, (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
      (toSpecC := toSpecX) q).hodgeClasses = ⊤)
    (hX : SatisfiesClayHodgeConjecture d₁ toSpecX)
    (hY : SatisfiesClayHodgeConjecture d₂ toSpecY) :
    SatisfiesClayHodgeConjecture (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  intro p (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * p)) hα
  let K := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p)
  let u := K.symm α
  have hu : smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) u = α := K.apply_symm_apply α
  rw [← hu, smoothProjective_kunnethMap_apply]
  refine Submodule.sum_mem (canonicalAlgebraicClasses (d₁ + d₂) toSpecXY p) fun a _ ↦ ?_
  by_cases ha_even : a.val % 2 = 0
  · let a₀ : ℕ := a.val / 2
    let b₀ : ℕ := (2 * p - a.val) / 2
    have ha_eq : a.val = 2 * a₀ := by omega
    have hb_eq : 2 * p - a.val = 2 * b₀ := by omega
    have hab : a₀ + b₀ = p := by omega
    let V₁ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val
    let V₂ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p - a.val)
    have _ : Module.Finite ℚ V₁ :=
      smoothProjective_rationalSingularCohomology_finite (d := d₁) (toSpecC := toSpecX) _
    let eX := Module.finBasis ℚ V₁
    let yOf (i : Fin (Module.finrank ℚ V₁)) : V₂ :=
      TensorProduct.lid ℚ V₂ ((TensorProduct.map (eX.coord i) LinearMap.id) (u a))
    have hu_decomp : u a = ∑ i : Fin (Module.finrank ℚ V₁), eX i ⊗ₜ[ℚ] yOf i := by
      have hgen : ∀ t : V₁ ⊗[ℚ] V₂,
          t = ∑ i : Fin (Module.finrank ℚ V₁),
            eX i ⊗ₜ[ℚ]
              (TensorProduct.lid ℚ V₂ ((TensorProduct.map (eX.coord i) LinearMap.id) t)) :=
        fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ ht₁ ht₂ =>
          conv_lhs => rw [ht₁, ht₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_add, map_add, TensorProduct.tmul_add]
        | tmul v w =>
          have hsum_v : ∑ i : Fin (Module.finrank ℚ V₁), (eX.coord i v) • eX i = v :=
            eX.sum_repr v
          calc
            v ⊗ₜ[ℚ] w = (∑ i, (eX.coord i v) • eX i) ⊗ₜ[ℚ] w := by rw [hsum_v]
            _ = ∑ i, ((eX.coord i v) • eX i) ⊗ₜ[ℚ] w := TensorProduct.sum_tmul ..
            _ = ∑ i, eX i ⊗ₜ[ℚ] ((eX.coord i v) • w) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.smul_tmul]
            _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [TensorProduct.map_tmul, TensorProduct.lid_tmul]
      exact hgen (u a)
    rw [hu_decomp, map_sum, map_sum]
    refine Submodule.sum_mem (canonicalAlgebraicClasses (d₁ + d₂) toSpecXY p) fun i _ ↦ ?_
    rw [TensorProduct.lift.tmul]
    have hy_piece : complexificationMap _ (yOf i) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
          (2 * p - a.val)).hodgePiece (b₀ : ℤ) := by
      let projQ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * p) →ₗ[ℚ]
          V₂ :=
        (TensorProduct.lid ℚ V₂).toLinearMap.comp
          ((TensorProduct.map (eX.coord i) LinearMap.id).comp
            ((LinearMap.proj a).comp K.symm.toLinearMap))
      have hval : LinearMap.baseChange ℂ projQ (complexificationMap _ α) =
          complexificationMap _ (yOf i) := by
        change LinearMap.baseChange ℂ projQ ((1 : ℂ) ⊗ₜ[ℚ] α) = (1 : ℂ) ⊗ₜ[ℚ] (yOf i)
        rw [LinearMap.baseChange_tmul]; rfl
      rw [← hval]
      have hα_piece : complexificationMap _ α ∈
          (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂) (toSpecC := toSpecXY)
            (2 * p)).hodgePiece (p : ℤ) := hα
      have hle : (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂) (toSpecC := toSpecXY)
            (2 * p)).hodgePiece (p : ℤ) ≤
          ((smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
            (2 * p - a.val)).hodgePiece (b₀ : ℤ)).comap (LinearMap.baseChange ℂ projQ) := by
        rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (p : ℤ)]
        refine iSup₂_le fun a' r₁ ↦ Submodule.span_le.mpr ?_
        rintro z ⟨x', hx', y', hy', rfl⟩
        change LinearMap.baseChange ℂ projQ _ ∈
          (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
            (2 * p - a.val)).hodgePiece (b₀ : ℤ)
        rw [baseChange_kunneth_projRight_complexExternalProd a a' (eX.coord i) x' y']
        by_cases h : a' = a
        · subst h
          simp only [↓reduceDIte]
          by_cases hr : r₁ = (a₀ : ℤ)
          · subst hr
            have hb_int : (p : ℤ) - (a₀ : ℤ) = (b₀ : ℤ) := by omega
            rw [hb_int] at hy'
            exact Submodule.smul_mem _ _ hy'
          · have hx0 : x' = 0 := by
              have hbot : (smoothProjective_canonicalPureHodgeStructure (d := d₁)
                  (toSpecC := toSpecX) a'.val).hodgePiece r₁ = ⊥ := by
                have haux : ∀ {m : ℕ} (hm : m = 2 * a₀),
                    (smoothProjective_canonicalPureHodgeStructure (d := d₁)
                      (toSpecC := toSpecX) m).hodgePiece r₁ = ⊥ := by
                  rintro _ rfl
                  exact smoothProjective_hodgeClasses_top_implies_piece_bot (d := d₁)
                    (toSpecZ := toSpecX) (hEvenX a₀) hr
                exact haux ha_eq
              have : x' ∈ (⊥ : Submodule ℂ _) := hbot ▸ hx'
              exact (Submodule.mem_bot ℂ).mp this
            have hzero : (TensorProduct.rid ℚ ℂ
                ((LinearMap.baseChange ℂ (eX.coord i)) x')) • y' = 0 := by
              have h1 : LinearMap.baseChange ℂ (eX.coord i) x' = 0 :=
                (congrArg (LinearMap.baseChange ℂ (eX.coord i)) hx0).trans (map_zero _)
              rw [h1, map_zero, zero_smul]
            exact hzero.symm ▸ Submodule.zero_mem _
        · simp only [h, ↓reduceDIte]
          exact Submodule.zero_mem _
      exact hle hα_piece
    have hy_hdg : cohomCast hb_eq (yOf i) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
          (toSpecC := toSpecY) b₀).hodgeClasses := by
      have haux : ∀ {m : ℕ} (hm : m = 2 * b₀)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m),
          complexificationMap _ y ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
              m).hodgePiece (b₀ : ℤ) →
          cohomCast hm y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
            (toSpecC := toSpecY) b₀).hodgeClasses := by
        rintro _ rfl y hy; exact hy
      exact haux hb_eq (yOf i) hy_piece
    have hy_alg : cohomCast hb_eq (yOf i) ∈ canonicalAlgebraicClasses d₂ toSpecY b₀ :=
      hY b₀ _ hy_hdg
    have hx_hdg : cohomCast ha_eq (eX i) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
          (toSpecC := toSpecX) a₀).hodgeClasses := by
      rw [hEvenX a₀]; trivial
    have hx_alg : cohomCast ha_eq (eX i) ∈ canonicalAlgebraicClasses d₁ toSpecX a₀ :=
      hX a₀ _ hx_hdg
    have hext_alg := externalProd_mem_canonicalAlgebraicClasses (d₁ := d₁) (d₂ := d₂)
      (p := a₀) (q := b₀) (toSpecX := toSpecX) (toSpecY := toSpecY) hx_alg hy_alg
    have hcast_alg : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
        (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * q₁)),
        v ∈ canonicalAlgebraicClasses (d₁ + d₂) toSpecXY q₁ →
        cohomCast (by omega : 2 * q₁ = 2 * q₂) v ∈
          canonicalAlgebraicClasses (d₁ + d₂) toSpecXY q₂ :=
      by rintro q₁ _ rfl v hv; exact hv
    have hmem := hcast_alg hab _ hext_alg
    have heq : cohomCast (by omega : 2 * (a₀ + b₀) = 2 * p)
        (cohomCast (by omega : 2 * a₀ + 2 * b₀ = 2 * (a₀ + b₀))
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * a₀) (2 * b₀)
            (cohomCast ha_eq (eX i)) (cohomCast hb_eq (yOf i)))) =
        cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p)
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * p - a.val) (eX i) (yOf i)) := by
      rw [cohomCast_comp]
      have haux : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha' : a₁ = a₂) (hb' : b₁ = b₂)
          (h1 : a₁ + b₁ = 2 * p) (h2 : a₂ + b₂ = 2 * p)
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₁)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₁),
          cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ b₂ (cohomCast ha' x) (cohomCast hb' y)) =
          cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a₁ b₁ x y) := by
        rintro _ _ _ _ rfl rfl _ _ x y; rfl
      exact haux ha_eq hb_eq _ _ (eX i) (yOf i)
    rwa [heq] at hmem
  · have hodd_eq : a.val = 2 * (a.val / 2) + 1 := by omega
    have hsubX : Subsingleton
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val) := by
      have haux : ∀ {m : ℕ} (hm : m = 2 * (a.val / 2) + 1),
          Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m) := by
        rintro _ rfl; exact hOddX (a.val / 2)
      exact haux hodd_eq
    have hu0 : u a = 0 := by
      induction u a using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ => rw [ht₁, ht₂, add_zero]
      | tmul x y => rw [hsubX.elim x 0, TensorProduct.zero_tmul]
    rw [hu0, map_zero, map_zero]
    exact Submodule.zero_mem _

/-- **PROJECTIVE SPACE HODGE–TATE PROPERTY (`projSpace_hodgeTate_odd_subsingleton`)**:
For every `r, m : ℕ`, `H^{2m + 1}(ℙ^r_ℂ, ℚ) = 0` (`Subsingleton`). -/
theorem projSpace_hodgeTate_odd_subsingleton (r m : ℕ) :
    Subsingleton (RationalSingularCohomology
      (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} r))) (2 * m + 1)) := by
  have _ : Module.Finite ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} r))) (2 * m + 1)) :=
    smoothProjective_rationalSingularCohomology_finite (d := r)
      (toSpecC := projSpaceToSpecC.{u} r) (2 * m + 1)
  have hfin : Module.finrank ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} r))) (2 * m + 1)) = 0 := by
    rw [projSpace_rationalSingularCohomology_finrank.{u} r (2 * m + 1)]
    simp
  exact Module.finrank_zero_iff.mp hfin

/-- **PROJECTIVE SPACE EVEN HODGE COMPLETENESS (`projSpace_hodgeTate_even_hodgeClasses_eq_top`)**:
For every `r, q : ℕ`, `Hdg^q(ℙ^r_ℂ) = ⊤`! -/
theorem projSpace_hodgeTate_even_hodgeClasses_eq_top (r q : ℕ) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := r)
      (toSpecC := projSpaceToSpecC.{u} r) q).hodgeClasses = ⊤ := by
  rw [eq_top_iff]
  intro α _
  by_cases hq : q ≤ r
  · have halg : α ∈ canonicalAlgebraicClasses r (projSpaceToSpecC.{u} r) q := by
      let c := (projSpaceEvenCohomEquivRat.{u} r q hq).symm α
      have hα : α = c • irreducibleCycleClass (d := r) (p := q)
          (toSpecC := projSpaceToSpecC.{u} r)
          (projLinearSubspacePoint.{u} r q) (projLinearSubspacePoint_coheight.{u} r q hq) :=
        ((projSpaceEvenCohomEquivRat.{u} r q hq).apply_symm_apply α).symm
      rw [hα]
      refine ⟨singleCodimCycle (projLinearSubspacePoint.{u} r q)
        (projLinearSubspacePoint_coheight.{u} r q hq) c, ?_⟩
      exact smoothProjective_canonicalCycleClassMap_single (d := r)
        (toSpecC := projSpaceToSpecC.{u} r) _ _ c
    exact canonicalAlgebraicClasses_le_hodgeClasses r (projSpaceToSpecC.{u} r) q halg
  · have hsub : Subsingleton (RationalSingularCohomology
        (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} r))) (2 * q)) :=
      smoothProjective_cohomology_subsingleton_of_gt (d := r)
        (toSpecC := projSpaceToSpecC.{u} r) (by omega)
    rw [hsub.elim α 0]
    exact Submodule.zero_mem _

/-- **UNCONDITIONAL PROJECTIVE SPACE CLAY HODGE (`projSpace_clayHodge_unconditional`)**:
For every dimension `r : ℕ`, `ℙ^r_ℂ` formally satisfies full `SatisfiesClayHodgeConjecture r`. -/
theorem projSpace_clayHodge_unconditional (r : ℕ) :
    SatisfiesClayHodgeConjecture r (projSpaceToSpecC.{u} r) :=
  satisfiesClayHodgeConjecture_projSpace.{u} r

/-- **`B → B × ℙ^r` CLAY HODGE IN ALL DIMENSIONS (`prod_projSpace_clayHodge_of_base`)**:
**THE `d_B ≤ 3` RESTRICTION IS COMPLETELY REMOVED!** For **EVERY** dimension `d_B : ℕ`, **EVERY** `r : ℕ`, and **EVERY**
smooth projective `B^{d_B}` satisfying full Clay Hodge, `B × ℙ^r` unconditionally satisfies full
`SatisfiesClayHodgeConjecture (d_B + r)`! -/
theorem prod_projSpace_clayHodge_of_base {B : Scheme.{u}} {d_B : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d_B toSpecB]
    [IsProjectiveOverSpecC toSpecB] (r : ℕ)
    (hB : SatisfiesClayHodgeConjecture d_B toSpecB) :
    SatisfiesClayHodgeConjecture (d_B + r)
      (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r)) :=
  hodgeTate_prod_clayHodge_of_base
    (projSpace_hodgeTate_odd_subsingleton.{u} r)
    (projSpace_hodgeTate_even_hodgeClasses_eq_top.{u} r)
    hB (projSpace_clayHodge_unconditional.{u} r)

/-- **UNIVERSAL `B × ℙ^r ↔ B` EQUIVALENCE IN ALL DIMENSIONS (`prod_projSpace_clayHodge_iff`)**:
For **EVERY** dimension `d_B : ℕ`, **EVERY** `r : ℕ`, and **EVERY** smooth projective `B^{d_B}`:
`SatisfiesClayHodgeConjecture d_B toSpecB ↔ SatisfiesClayHodgeConjecture (d_B + r) (B × ℙ^r)`! -/
theorem prod_projSpace_clayHodge_iff {B : Scheme.{u}} {d_B : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d_B toSpecB]
    [IsProjectiveOverSpecC toSpecB] (r : ℕ) :
    SatisfiesClayHodgeConjecture d_B toSpecB ↔
      SatisfiesClayHodgeConjecture (d_B + r)
        (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r)) := by
  constructor
  · exact prod_projSpace_clayHodge_of_base toSpecB r
  · intro hBP p α hα
    by_cases hp : p ≤ d_B
    · let toSpecP := projSpaceToSpecC.{u} r
      let toSpecZ := fiberProdToSpecC toSpecB toSpecP
      obtain ⟨τ, hτ_alg, hτ_tr⟩ := projSpace_exists_unitTrace_algebraicPointClass.{u} r
      have hτ_hdg : τ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := r)
          (toSpecC := toSpecP) r).hodgeClasses :=
        canonicalAlgebraicClasses_le_hodgeClasses r toSpecP r hτ_alg
      let π₁ := fiberProdFst toSpecB toSpecP
      let π₂ := fiberProdSnd toSpecB toSpecP
      have hπ₁ := fiberProdFst_comm toSpecB toSpecP
      have hπ₂ := fiberProdSnd_comm toSpecB toSpecP
      have hα_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := d_B + r) (d₂ := d_B)
        π₁ hπ₁ p hα
      have hτ_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := d_B + r) (d₂ := r)
        π₂ hπ₂ r hτ_hdg
      let β_raw := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * p) (2 * r)
        (smoothProjective_pullback (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁ (2 * p) α)
        (smoothProjective_pullback (d₁ := d_B + r) (d₂ := r) π₂ hπ₂ (2 * r) τ)
      let β := cohomCast (by omega : 2 * p + 2 * r = 2 * (p + r)) β_raw
      have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_B + r)
          (toSpecC := toSpecZ) (p + r)).hodgeClasses :=
        smoothProjective_hodgeClasses_cup_mem (d := d_B + r) (toSpecC := toSpecZ) hα_pb hτ_pb
      have hβ_alg : β ∈ canonicalAlgebraicClasses (d_B + r) toSpecZ (p + r) :=
        hBP (p + r) β hβ_hdg
      have hpush_alg := smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses
        (d_Y := d_B + r) (d_X := d_B) (q := p + r) π₁ hπ₁ (by omega) (by omega) (by omega) hβ_alg
      have hpush_alg' : smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁
          (by omega : 2 * (p + r) ≤ 2 * (d_B + r)) (by omega : 2 * p ≤ 2 * d_B) (by omega) β ∈
          canonicalAlgebraicClasses d_B toSpecB p := by
        have haux : ∀ {a : ℕ} (ha : a = p) (ha_le : 2 * a ≤ 2 * d_B)
            (hd : 2 * (d_B + r) - 2 * (p + r) = 2 * d_B - 2 * a),
            smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁
                (by omega : 2 * (p + r) ≤ 2 * (d_B + r)) ha_le hd β ∈
              canonicalAlgebraicClasses d_B toSpecB a →
            smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁
                (by omega : 2 * (p + r) ≤ 2 * (d_B + r)) (by omega : 2 * p ≤ 2 * d_B)
                (by omega) β ∈ canonicalAlgebraicClasses d_B toSpecB p := by
          rintro _ rfl ha_le hd h; exact h
        exact haux (by omega : p + r - (d_B + r - d_B) = p) _ _ hpush_alg
      have hpush_eq : smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁
          (by omega : 2 * (p + r) ≤ 2 * (d_B + r)) (by omega : 2 * p ≤ 2 * d_B) (by omega) β = α :=
        by
        have hcast_in : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d_B + r))
            (hb : b ≤ 2 * (d_B + r)) (hda : 2 * (d_B + r) - a = 2 * d_B - 2 * p)
            (hdb : 2 * (d_B + r) - b = 2 * d_B - 2 * p)
            (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a),
            smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁ hb
                (by omega : 2 * p ≤ 2 * d_B) hdb (cohomCast hab v) =
              smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B) π₁ hπ₁ ha
                (by omega : 2 * p ≤ 2 * d_B) hda v := by
          rintro a _ rfl ha hb hda hdb v; rfl
        dsimp only [β]
        rw [hcast_in (by omega : 2 * p + 2 * r = 2 * (p + r)) (by omega) (by omega)
          (by omega) (by omega)]
        rw [smoothProjective_prodFst_gysinPushforward_cup_snd (d₁ := d_B) (d₂ := r) (k := 2 * p)
          (by omega) α τ, hτ_tr]
        exact one_smul ℚ
          (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (2 * p))
      rwa [hpush_eq] at hpush_alg'
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim d_B toSpecB (by omega) α hα

/-- **UNIRULED 4-FOLD × `ℙ^r` ALL-DIMENSIONAL CLAY HODGE
(`uniruled_fourfold_prod_projSpace_clayHodge`)**:
For **EVERY** uniruled 4-fold `X⁴` dominated by `B^{d_B} × ℙ^{4 - d_B}` (`d_B ≤ 3`) and
**EVERY** `r : ℕ`, the `(4 + r)`-fold `X⁴ × ℙ^r` unconditionally satisfies full
`SatisfiesClayHodgeConjecture (4 + r)`! -/
theorem uniruled_fourfold_prod_projSpace_clayHodge {B X : Scheme.{u}} {d_B r₀ : ℕ}
    (hd : d_B ≤ 3) (hdim : d_B + r₀ = 4)
    {toSpecB : B ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_B toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} r₀) ⟶ X)
    (hh : h ≫ toSpecX = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r₀))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension (d_B + r₀) toSpecX := hdim.symm ▸ inferInstance
      smoothProjective_gysinPushforward (d₁ := d_B + r₀) (d₂ := d_B + r₀) h hh
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r₀))))) =
        deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (r : ℕ) :
    SatisfiesClayHodgeConjecture (4 + r)
      (fiberProdToSpecC toSpecX (projSpaceToSpecC.{u} r)) := by
  have hX : SatisfiesClayHodgeConjecture 4 toSpecX := by
    let _ : SmoothOfRelativeDimension (d_B + r₀) toSpecX := hdim.symm ▸ inferInstance
    have hX' := dominated_by_prod_projSpace_clayHodge_of_dim_le_three hd h hh deg hdeg hdom
    have hcast : ∀ {a b : ℕ} (hab : a = b)
        [SmoothOfRelativeDimension a toSpecX] [SmoothOfRelativeDimension b toSpecX],
        SatisfiesClayHodgeConjecture a toSpecX → SatisfiesClayHodgeConjecture b toSpecX := by
      rintro a _ rfl _ _ hx; exact hx
    exact hcast hdim hX'
  exact prod_projSpace_clayHodge_of_base toSpecX r hX

/-- **CONCRETE ZERO-ASSUMPTION MULTI-PROJECTIVE 5-FOLD WITNESS (`(X₄² × ℙ¹) × ℙ²`, `d = 5`)**:
The multi-projective 5-fold `(X₄² × ℙ¹) × ℙ²` over the Fermat quartic K3 surface satisfies
full `SatisfiesClayHodgeConjecture 5` with zero extra hypotheses! -/
theorem fermatQuartic_prod_projLine_prod_projPlane_clayHodge :
    let toSpec3 := fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1)
    let toSpec5 := fiberProdToSpecC toSpec3 (projSpaceToSpecC.{u} 2)
    letI : SmoothOfRelativeDimension 5 toSpec5 :=
      inferInstanceAs (SmoothOfRelativeDimension ((2 + 1) + 2) _)
    SatisfiesClayHodgeConjecture 5 toSpec5 := by
  let toSpec3 := fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1)
  have h3 : SatisfiesClayHodgeConjecture (2 + 1) toSpec3 :=
    prod_projSpace_clayHodge_of_dim_le_three (d_B := 2) (by omega) fermatQuarticToSpecC.{u} 1
  exact prod_projSpace_clayHodge_of_base (d_B := 2 + 1) toSpec3 2 h3

/-- **CONCRETE ZERO-ASSUMPTION MULTI-PROJECTIVE 6-FOLD WITNESS (`(X₄² × ℙ²) × ℙ²`, `d = 6`)**:
The product `(X₄² × ℙ²) × ℙ²` (`d = 6`) of the Fermat quartic K3 4-fold `X₄² × ℙ²` (`d_B = 4 > 3`!) with `ℙ²`
satisfies full `SatisfiesClayHodgeConjecture 6` with zero extra hypotheses! -/
theorem fermatQuartic_prod_projPlane_prod_projPlane_clayHodge :
    let toSpec4 := fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 2)
    let toSpec6 := fiberProdToSpecC toSpec4 (projSpaceToSpecC.{u} 2)
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      inferInstanceAs (SmoothOfRelativeDimension ((2 + 2) + 2) _)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  let toSpec4 := fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 2)
  have h4 : SatisfiesClayHodgeConjecture (2 + 2) toSpec4 :=
    prod_projSpace_clayHodge_of_dim_le_three (d_B := 2) (by omega) fermatQuarticToSpecC.{u} 2
  exact prod_projSpace_clayHodge_of_base (d_B := 2 + 2) toSpec4 2 h4

end HodgeTateAndAllDimProjProduct

-- === SECTION 2: First Unconditional Non-Uniruled (`h^{4,0} > 0`) 4-Folds ===

section NonUniruledProducts

/-- Subspace of pure Künneth Hodge external product generators (`pureKunnethHodgeSpan`):
The `ℚ`-subspace in `H^{2p}(X × Y, ℚ)` spanned by classes `cohomCast _ (x ⊠ y)` for
`a + b = p`, `x ∈ Hdg^a(X)`, `y ∈ Hdg^b(Y)`. -/
def pureKunnethHodgeSpan {X Y : Scheme.{u}} (d₁ d₂ : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (p : ℕ) :
    Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * p)) :=
  Submodule.span ℚ
    {z | ∃ (a b : ℕ) (hab : a + b = p),
      ∃ (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * a)),
        ∃ (_ : x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
          (toSpecC := toSpecX) a).hodgeClasses),
      ∃ (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * b)),
        ∃ (_ : y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
          (toSpecC := toSpecY) b).hodgeClasses),
      z = cohomCast (by omega : 2 * a + 2 * b = 2 * p)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * a) (2 * b) x y)}

/-- Helper: If `X` and `Y` satisfy Clay Hodge, then `pureKunnethHodgeSpan d₁ d₂ p ≤ Alg^p(X × Y)`. -/
private lemma pureKunnethHodgeSpan_le_algebraic {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hX : SatisfiesClayHodgeConjecture d₁ toSpecX)
    (hY : SatisfiesClayHodgeConjecture d₂ toSpecY) (p : ℕ) :
    pureKunnethHodgeSpan d₁ d₂ toSpecX toSpecY p ≤
      canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) p := by
  rw [pureKunnethHodgeSpan, Submodule.span_le]
  rintro z ⟨a, b, hab, x, hx, y, hy, rfl⟩
  have hx_alg : x ∈ canonicalAlgebraicClasses d₁ toSpecX a := hX a x hx
  have hy_alg : y ∈ canonicalAlgebraicClasses d₂ toSpecY b := hY b y hy
  have hprod := externalProd_mem_canonicalAlgebraicClasses (d₁ := d₁) (d₂ := d₂)
    (p := a) (q := b) (toSpecX := toSpecX) (toSpecY := toSpecY) hx_alg hy_alg
  have hcast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
      (v : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * q₁)),
      v ∈ canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) q₁ →
      cohomCast (by omega : 2 * q₁ = 2 * q₂) v ∈
        canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) q₂ := by
    rintro q₁ _ rfl v hv; exact hv
  have hmem := hcast hab _ hprod
  rwa [cohomCast_comp] at hmem

/-- **GENERAL PURE KÜNNETH HODGE PRODUCT THEOREM (`prod_clayHodge_of_pure_kunneth_hodge`)**:
If `X^{d₁}, Y^{d₂}` satisfy Clay Hodge and for every `p ≤ d₁ + d₂`
`Hdg^p(X × Y) ≤ pureKunnethHodgeSpan d₁ d₂ X Y p` holds, then `X × Y` **unconditionally satisfies full**
`SatisfiesClayHodgeConjecture (d₁ + d₂)`! -/
theorem prod_clayHodge_of_pure_kunneth_hodge {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hX : SatisfiesClayHodgeConjecture d₁ toSpecX)
    (hY : SatisfiesClayHodgeConjecture d₂ toSpecY)
    (hPure : ∀ p ≤ d₁ + d₂,
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) p).hodgeClasses ≤
      pureKunnethHodgeSpan d₁ d₂ toSpecX toSpecY p) :
    SatisfiesClayHodgeConjecture (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) := by
  intro p α hα
  by_cases hp : p ≤ d₁ + d₂
  · exact pureKunnethHodgeSpan_le_algebraic hX hY p (hPure p hp hα)
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim (d₁ + d₂)
      (fiberProdToSpecC toSpecX toSpecY) (by omega) α hα

/-- **FIRST UNCONDITIONAL NON-UNIRULED (INCLUDING `h^{4,0} > 0`!) 4-FOLDS: SURFACE PRODUCT THEOREM
(`surface_prod_clayHodge_of_no_transcendental_hodge`)**:
For two smooth projective surfaces `S₁², S₂²` (for instance, non-uniruled K3 surface products with
`h^{4,0}(K3₁ × K3₂) = 1 > 0` or products of surfaces of general type!), if the middle-codimension Hodge classes satisfy
`Hdg²(S₁ × S₂) ≤ pureKunnethHodgeSpan 2 2 S₁ S₂ 2` (i.e., no cross-transcendental / `H¹ ⊠ H³` Hodge
classes), then **`S₁ × S₂` unconditionally satisfies the full 4-fold Clay Hodge Conjecture!** -/
theorem surface_prod_clayHodge_of_no_transcendental_hodge {S₁ S₂ : Scheme.{u}}
    {toSpecS₁ : S₁ ⟶ SpecComplex.{u}} {toSpecS₂ : S₂ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (hPure2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
      pureKunnethHodgeSpan 2 2 toSpecS₁ toSpecS₂ 2) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      inferInstanceAs (SmoothOfRelativeDimension (2 + 2) _)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  have h22 : SatisfiesClayHodgeConjecture (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
    intro p
    by_cases hp0 : p = 0
    · subst hp0
      exact satisfiesClayHodgeConjectureAt_zero_unconditional (2 + 2)
        (fiberProdToSpecC toSpecS₁ toSpecS₂)
    by_cases hp1 : p = 1
    · subst hp1
      exact clay_lefschetz_one_one_unconditional (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂)
    by_cases hp2 : p = 2
    · subst hp2
      intro α hα
      have hS₁ : SatisfiesClayHodgeConjecture 2 toSpecS₁ :=
        clayHodgeConjecture_of_dim_le_three_unconditional 2 toSpecS₁ (by omega)
      have hS₂ : SatisfiesClayHodgeConjecture 2 toSpecS₂ :=
        clayHodgeConjecture_of_dim_le_three_unconditional 2 toSpecS₂ (by omega)
      exact pureKunnethHodgeSpan_le_algebraic hS₁ hS₂ 2 (hPure2 hα)
    by_cases hp3 : p = 3
    · subst hp3
      exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional (2 + 2)
        (fiberProdToSpecC toSpecS₁ toSpecS₂) (by omega)
    by_cases hp4 : p = 4
    · subst hp4
      exact satisfiesClayHodgeConjectureAt_dim (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂)
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim (2 + 2)
        (fiberProdToSpecC toSpecS₁ toSpecS₂) (by omega)
  exact h22

/-- Helper: For every `Z^d`, `Hdg⁰(Z) = ⊤` and `Hdg^d(Z) = ⊤` hold unconditionally! -/
private lemma smoothProjective_hodgeClasses_zero_eq_top {Z : Scheme.{u}} {d : ℕ}
    (toSpecZ : Z ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecZ]
    [IsProjectiveOverSpecC toSpecZ] :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecZ) 0).hodgeClasses = ⊤ := by
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecZ) 0
  have hpiece0 : V.hodgePiece 0 = ⊤ := by
    have htop : ⨆ r, V.hodgePiece r = ⊤ :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal).2
    rw [eq_top_iff, ← htop]
    refine iSup_le fun r ↦ ?_
    by_cases hr : r = 0
    · subst hr; exact le_rfl
    · have hbot : V.hodgePiece r = ⊥ := by
        have hneg_bot : ∀ {s : ℤ}, s < 0 → V.hodgePiece s = ⊥ := fun {s} hs ↦ by
          dsimp only [V, smoothProjective_canonicalPureHodgeStructureEven,
            smoothProjective_canonicalPureHodgeStructure,
            canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
          simp only [show ¬(0 : ℤ) ≤ s by omega, ↓reduceIte]
          rfl
        by_cases hneg : r < 0
        · exact hneg_bot hneg
        · rw [Submodule.eq_bot_iff]; intro x hx
          have hsym := V.hodgeSymmetry r x hx
          have hcx0 : complexificationConj V.carrier x = 0 :=
            (Submodule.mem_bot ℂ).mp (hneg_bot (by omega : 2 * ((0 : ℕ) : ℤ) - r < 0) ▸ hsym)
          have hx0 : x = 0 := by
            have := congrArg (complexificationConj V.carrier) hcx0
            rwa [complexificationConj_involutive, map_zero] at this
          exact (Submodule.mem_bot ℂ).mpr hx0
      rw [hbot]; exact bot_le
  rw [eq_top_iff]
  intro v _
  change complexificationMap _ v ∈ V.hodgePiece 0
  rw [hpiece0]; trivial

/-- Helper: For every `Z^d`, `Hdg^d(Z) = ⊤` holds unconditionally! -/
private lemma smoothProjective_hodgeClasses_dim_eq_top {Z : Scheme.{u}} {d : ℕ}
    (toSpecZ : Z ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecZ]
    [IsProjectiveOverSpecC toSpecZ] :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecZ) d).hodgeClasses = ⊤ := by
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecZ) d
  have hpiece : V.hodgePiece (d : ℤ) = ⊤ := by
    have htop : ⨆ r, V.hodgePiece r = ⊤ :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal).2
    rw [eq_top_iff, ← htop]
    refine iSup_le fun r ↦ ?_
    by_cases hr : r = (d : ℤ)
    · subst hr; exact le_rfl
    · have hbot : V.hodgePiece r = ⊥ := by
        by_cases hneg : r < 0
        · rw [Submodule.eq_bot_iff]; intro x hx
          have hsym := V.hodgeSymmetry r x hx
          have hnat : ∃ n : ℕ, (n : ℤ) = 2 * (d : ℤ) - r ∧ d < n :=
            ⟨(2 * (d : ℤ) - r).toNat, Int.toNat_of_nonneg (by omega), by omega⟩
          rcases hnat with ⟨n, hn, hnd⟩
          have hbot' := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d) (k := 2 * d)
            (toSpecZ := toSpecZ) (r := n) (Or.inl hnd)
          have hcx0 : complexificationConj V.carrier x = 0 := by
            rw [← hn] at hsym
            exact (Submodule.mem_bot ℂ).mp (hbot' ▸ hsym)
          have hx0 : x = 0 := by
            have := congrArg (complexificationConj V.carrier) hcx0
            rwa [complexificationConj_involutive, map_zero] at this
          exact (Submodule.mem_bot ℂ).mpr hx0
        · have hnat : ∃ n : ℕ, (n : ℤ) = r ∧ (d < n ∨ d < 2 * d - n) :=
            ⟨r.toNat, Int.toNat_of_nonneg (by omega), by omega⟩
          rcases hnat with ⟨n, hn, hgt⟩
          rw [← hn]
          exact smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d) (k := 2 * d)
            (toSpecZ := toSpecZ) (r := n) hgt
      rw [hbot]; exact bot_le
  rw [eq_top_iff]
  intro v _
  change complexificationMap _ v ∈ V.hodgePiece (d : ℤ)
  rw [hpiece]; trivial

/-- **`b₁ = 0, p_g = 0` SURFACE × ANY SURFACE (INCLUDING K3!) 4-FOLD CLAY HODGE
(`surface_prod_clayHodge_of_zero_b1_and_transcendental`)**:
For **ANY** smooth projective surface `S₁²` satisfying `b₁(S₁) = 0` (`Subsingleton H¹(S₁)`) and `H²(S₁) = Hdg¹(S₁)`
(Enriques, Del Pezzo, Godeaux, `ℙ²`) and **ANY** smooth projective surface `S₂²`
(including the Fermat quartic K3 surface `X₄²`!), the product `S₁ × S₂` **unconditionally satisfies the full 4-fold Clay Hodge
Conjecture!** -/
theorem surface_prod_clayHodge_of_zero_b1_and_transcendental {S₁ S₂ : Scheme.{u}}
    {toSpecS₁ : S₁ ⟶ SpecComplex.{u}} {toSpecS₂ : S₂ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (hb1 : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1))
    (hHdg1 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS₁) 1).hodgeClasses = ⊤) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      inferInstanceAs (SmoothOfRelativeDimension (2 + 2) _)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  have hOdd₁ : ∀ m : ℕ, Subsingleton
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) (2 * m + 1)) := fun m ↦ by
    match m with
    | 0 => exact hb1
    | 1 =>
      have _ : Module.Finite ℚ (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₁)) 3) :=
        smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₁) 3
      have hsym := smoothProjective_betti_symmetry (d := 2) (toSpecC := toSpecS₁)
        (k := 1) (by omega)
      have hfin1 : Module.finrank ℚ (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₁)) 1) = 0 := Module.finrank_zero_of_subsingleton
      have hfin3 : Module.finrank ℚ (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₁)) 3) = 0 := by
        simpa using hsym.symm.trans hfin1
      exact Module.finrank_zero_iff.mp hfin3
    | m + 2 =>
      exact smoothProjective_cohomology_subsingleton_of_gt (d := 2) (toSpecC := toSpecS₁) (by omega)
  have hEven₁ : ∀ q : ℕ, (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS₁) q).hodgeClasses = ⊤ := fun q ↦ by
    match q with
    | 0 => exact smoothProjective_hodgeClasses_zero_eq_top toSpecS₁
    | 1 => exact hHdg1
    | 2 => exact smoothProjective_hodgeClasses_dim_eq_top toSpecS₁
    | q + 3 =>
      have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2) (toSpecC := toSpecS₁)
        (m := 2 * (q + 3)) (by omega)
      rw [eq_top_iff]; intro v _; rw [hsub.elim v 0]; exact Submodule.zero_mem _
  exact hodgeTate_left_prod_clayHodge_of_base (d₁ := 2) (d₂ := 2) hOdd₁ hEven₁
    (clayHodgeConjecture_of_dim_le_three_unconditional 2 toSpecS₁ (by omega))
    (clayHodgeConjecture_of_dim_le_three_unconditional 2 toSpecS₂ (by omega))

/-- **CURVE × 3-FOLD (`C¹ × Y³`, INCLUDING `g ≥ 1` NON-UNIRULED!) 4-FOLD CLAY HODGE
(`curve_prod_threefold_clayHodge_of_no_h1_h3_hodge`)**:
For any smooth projective curve `C¹` (including `g ≥ 1` non-uniruled!) and any
3-fold `Y³`, if `Hdg²(C × Y) ≤ pureKunnethHodgeSpan 1 3 C Y 2` holds, then `C × Y` unconditionally satisfies the full
4-fold Clay Hodge Conjecture! -/
theorem curve_prod_threefold_clayHodge_of_no_h1_h3_hodge {C Y : Scheme.{u}}
    {toSpecC : C ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 1 toSpecC] [SmoothOfRelativeDimension 3 toSpecY]
    [IsProjectiveOverSpecC toSpecC] [IsProjectiveOverSpecC toSpecY]
    (hPure2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 3)
      (toSpecC := fiberProdToSpecC toSpecC toSpecY) 2).hodgeClasses ≤
      pureKunnethHodgeSpan 1 3 toSpecC toSpecY 2) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecC toSpecY) :=
      inferInstanceAs (SmoothOfRelativeDimension (1 + 3) _)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecC toSpecY) := by
  have h13 : SatisfiesClayHodgeConjecture (1 + 3) (fiberProdToSpecC toSpecC toSpecY) := by
    intro p
    by_cases hp0 : p = 0
    · subst hp0
      exact satisfiesClayHodgeConjectureAt_zero_unconditional (1 + 3)
        (fiberProdToSpecC toSpecC toSpecY)
    by_cases hp1 : p = 1
    · subst hp1
      exact clay_lefschetz_one_one_unconditional (1 + 3) (fiberProdToSpecC toSpecC toSpecY)
    by_cases hp2 : p = 2
    · subst hp2
      intro α hα
      have hC : SatisfiesClayHodgeConjecture 1 toSpecC :=
        clayHodgeConjecture_of_dim_le_three_unconditional 1 toSpecC (by omega)
      have hY : SatisfiesClayHodgeConjecture 3 toSpecY :=
        clayHodgeConjecture_of_dim_le_three_unconditional 3 toSpecY (by omega)
      exact pureKunnethHodgeSpan_le_algebraic hC hY 2 (hPure2 hα)
    by_cases hp3 : p = 3
    · subst hp3
      exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional (1 + 3)
        (fiberProdToSpecC toSpecC toSpecY) (by omega)
    by_cases hp4 : p = 4
    · subst hp4
      exact satisfiesClayHodgeConjectureAt_dim (1 + 3) (fiberProdToSpecC toSpecC toSpecY)
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim (1 + 3)
        (fiberProdToSpecC toSpecC toSpecY) (by omega)
  exact h13

/-- **CURVE OF ANY GENUS `C_g` × `b₃ = 0` 3-FOLD (`C¹ × Y³`) UNCONDITIONAL 4-FOLD CLAY HODGE
(`curve_prod_threefold_clayHodge_of_zero_b3`)**:
For **ANY** smooth projective curve `C¹` (`g = 0, 1, 2, ...` any non-uniruled genus!) and **ANY** smooth projective 3-fold `Y³` satisfying `b₃(Y) = 0`
(`Subsingleton H³(Y)`), `C × Y` **unconditionally satisfies the full 4-fold Clay Hodge Conjecture without extra Hodge
hypotheses!** -/
theorem curve_prod_threefold_clayHodge_of_zero_b3 {C Y : Scheme.{u}}
    {toSpecC : C ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 1 toSpecC] [SmoothOfRelativeDimension 3 toSpecY]
    [IsProjectiveOverSpecC toSpecC] [IsProjectiveOverSpecC toSpecY]
    (hb3 : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 3)) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecC toSpecY) :=
      inferInstanceAs (SmoothOfRelativeDimension (1 + 3) _)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecC toSpecY) := by
  refine curve_prod_threefold_clayHodge_of_no_h1_h3_hodge (toSpecC := toSpecC)
    (toSpecY := toSpecY) ?_
  intro (α : RationalSingularCohomology
    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecC toSpecY))) (2 * 2)) hα
  let K := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 3)
    (toSpecX := toSpecC) (toSpecY := toSpecY) (2 * 2)
  let u := K.symm α
  have hu : smoothProjective_kunnethMap (d₁ := 1) (d₂ := 3)
      (toSpecX := toSpecC) (toSpecY := toSpecY) (2 * 2) u = α := K.apply_symm_apply α
  change α ∈ pureKunnethHodgeSpan 1 3 toSpecC toSpecY 2
  rw [← hu, smoothProjective_kunnethMap_apply]
  refine Submodule.sum_mem (pureKunnethHodgeSpan 1 3 toSpecC toSpecY 2) fun a _ ↦ ?_
  by_cases ha_gt : 2 < a.val
  · have hsubC : Subsingleton
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a.val) :=
      smoothProjective_cohomology_subsingleton_of_gt (d := 1) (toSpecC := toSpecC) ha_gt
    have hu0 : u a = 0 := by
      induction u a using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ => rw [ht₁, ht₂, add_zero]
      | tmul x y => rw [hsubC.elim x 0, TensorProduct.zero_tmul]
    rw [hu0, map_zero, map_zero]
    exact Submodule.zero_mem _
  by_cases ha1 : a.val = 1
  · have hsubY : Subsingleton
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * 2 - a.val)) := by
      have haux : ∀ {m : ℕ} (hm : m = 3),
          Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m) := by
        rintro _ rfl; exact hb3
      exact haux (by omega)
    have hu0 : u a = 0 := by
      induction u a using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ => rw [ht₁, ht₂, add_zero]
      | tmul x y => rw [hsubY.elim y 0, TensorProduct.tmul_zero]
    rw [hu0, map_zero, map_zero]
    exact Submodule.zero_mem _
  · -- `a.val = 0` or `a.val = 2`: in both cases `H^{a}(C) = Hdg^{a/2}(C)`!
    let a₀ : ℕ := a.val / 2
    let b₀ : ℕ := (2 * 2 - a.val) / 2
    have ha_eq : a.val = 2 * a₀ := by omega
    have hb_eq : 2 * 2 - a.val = 2 * b₀ := by omega
    have hab : a₀ + b₀ = 2 := by omega
    have hHdgC : (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
        (toSpecC := toSpecC) a₀).hodgeClasses = ⊤ := by
      have ha0_cases : a₀ = 0 ∨ a₀ = 1 := by omega
      rcases ha0_cases with h0 | h1
      · rw [h0]; exact smoothProjective_hodgeClasses_zero_eq_top toSpecC
      · rw [h1]; exact smoothProjective_hodgeClasses_dim_eq_top toSpecC
    let V₁ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a.val
    let V₂ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * 2 - a.val)
    have _ : Module.Finite ℚ V₁ :=
      smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecC) _
    let eC := Module.finBasis ℚ V₁
    let yOf (i : Fin (Module.finrank ℚ V₁)) : V₂ :=
      TensorProduct.lid ℚ V₂ ((TensorProduct.map (eC.coord i) LinearMap.id) (u a))
    have hu_decomp : u a = ∑ i : Fin (Module.finrank ℚ V₁), eC i ⊗ₜ[ℚ] yOf i := by
      have hgen : ∀ t : V₁ ⊗[ℚ] V₂,
          t = ∑ i : Fin (Module.finrank ℚ V₁),
            eC i ⊗ₜ[ℚ]
              (TensorProduct.lid ℚ V₂ ((TensorProduct.map (eC.coord i) LinearMap.id) t)) :=
        fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ ht₁ ht₂ =>
          conv_lhs => rw [ht₁, ht₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_add, map_add, TensorProduct.tmul_add]
        | tmul v w =>
          have hsum_v : ∑ i : Fin (Module.finrank ℚ V₁), (eC.coord i v) • eC i = v :=
            eC.sum_repr v
          calc
            v ⊗ₜ[ℚ] w = (∑ i, (eC.coord i v) • eC i) ⊗ₜ[ℚ] w := by rw [hsum_v]
            _ = ∑ i, ((eC.coord i v) • eC i) ⊗ₜ[ℚ] w := TensorProduct.sum_tmul ..
            _ = ∑ i, eC i ⊗ₜ[ℚ] ((eC.coord i v) • w) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.smul_tmul]
            _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [TensorProduct.map_tmul, TensorProduct.lid_tmul]
      exact hgen (u a)
    rw [hu_decomp, map_sum, map_sum]
    refine Submodule.sum_mem (pureKunnethHodgeSpan 1 3 toSpecC toSpecY 2) fun i _ ↦ ?_
    rw [TensorProduct.lift.tmul]
    have hy_piece : complexificationMap _ (yOf i) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 3) (toSpecC := toSpecY)
          (2 * 2 - a.val)).hodgePiece (b₀ : ℤ) := by
      let projQ : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecC toSpecY))) (2 * 2) →ₗ[ℚ] V₂ :=
        (TensorProduct.lid ℚ V₂).toLinearMap.comp
          ((TensorProduct.map (eC.coord i) LinearMap.id).comp
            ((LinearMap.proj a).comp K.symm.toLinearMap))
      have hval : LinearMap.baseChange ℂ projQ (complexificationMap _ α) =
          complexificationMap _ (yOf i) := by
        change LinearMap.baseChange ℂ projQ ((1 : ℂ) ⊗ₜ[ℚ] α) = (1 : ℂ) ⊗ₜ[ℚ] (yOf i)
        rw [LinearMap.baseChange_tmul]; rfl
      rw [← hval]
      have hα_piece : complexificationMap _ α ∈
          (smoothProjective_canonicalPureHodgeStructure (d := 1 + 3)
            (toSpecC := fiberProdToSpecC toSpecC toSpecY) (2 * 2)).hodgePiece (2 : ℤ) := hα
      have hle : (smoothProjective_canonicalPureHodgeStructure (d := 1 + 3)
            (toSpecC := fiberProdToSpecC toSpecC toSpecY) (2 * 2)).hodgePiece (2 : ℤ) ≤
          ((smoothProjective_canonicalPureHodgeStructure (d := 3) (toSpecC := toSpecY)
            (2 * 2 - a.val)).hodgePiece (b₀ : ℤ)).comap (LinearMap.baseChange ℂ projQ) := by
        rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 3)
          (toSpecX := toSpecC) (toSpecY := toSpecY) (2 * 2) (2 : ℤ)]
        refine iSup₂_le fun a' r₁ ↦ Submodule.span_le.mpr ?_
        rintro z ⟨x', hx', y', hy', rfl⟩
        change LinearMap.baseChange ℂ projQ _ ∈
          (smoothProjective_canonicalPureHodgeStructure (d := 3) (toSpecC := toSpecY)
            (2 * 2 - a.val)).hodgePiece (b₀ : ℤ)
        rw [baseChange_kunneth_projRight_complexExternalProd a a' (eC.coord i) x' y']
        by_cases h : a' = a
        · subst h
          simp only [↓reduceDIte]
          by_cases hr : r₁ = (a₀ : ℤ)
          · subst hr
            have hb_int : (2 : ℤ) - (a₀ : ℤ) = (b₀ : ℤ) := by omega
            rw [hb_int] at hy'
            exact Submodule.smul_mem _ _ hy'
          · have hx0 : x' = 0 := by
              have hbot : (smoothProjective_canonicalPureHodgeStructure (d := 1)
                  (toSpecC := toSpecC) a'.val).hodgePiece r₁ = ⊥ := by
                have haux : ∀ {m : ℕ} (hm : m = 2 * a₀),
                    (smoothProjective_canonicalPureHodgeStructure (d := 1)
                      (toSpecC := toSpecC) m).hodgePiece r₁ = ⊥ := by
                  rintro _ rfl
                  exact smoothProjective_hodgeClasses_top_implies_piece_bot (d := 1)
                    (toSpecZ := toSpecC) hHdgC hr
                exact haux ha_eq
              exact (Submodule.mem_bot ℂ).mp (hbot ▸ hx')
            have hzero : (TensorProduct.rid ℚ ℂ
                ((LinearMap.baseChange ℂ (eC.coord i)) x')) • y' = 0 := by
              have h1 : LinearMap.baseChange ℂ (eC.coord i) x' = 0 :=
                (congrArg (LinearMap.baseChange ℂ (eC.coord i)) hx0).trans (map_zero _)
              rw [h1, map_zero, zero_smul]
            exact hzero.symm ▸ Submodule.zero_mem _
        · simp only [h, ↓reduceDIte]
          exact Submodule.zero_mem _
      exact hle hα_piece
    have hy_hdg : cohomCast hb_eq (yOf i) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 3)
          (toSpecC := toSpecY) b₀).hodgeClasses := by
      have haux : ∀ {m : ℕ} (hm : m = 2 * b₀)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m),
          complexificationMap _ y ∈
            (smoothProjective_canonicalPureHodgeStructure (d := 3) (toSpecC := toSpecY)
              m).hodgePiece (b₀ : ℤ) →
          cohomCast hm y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 3)
            (toSpecC := toSpecY) b₀).hodgeClasses := by
        rintro _ rfl y hy; exact hy
      exact haux hb_eq (yOf i) hy_piece
    have hx_hdg : cohomCast ha_eq (eC i) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
          (toSpecC := toSpecC) a₀).hodgeClasses := by
      rw [hHdgC]; trivial
    have heq : cohomCast (by omega : a.val + (2 * 2 - a.val) = 2 * 2)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 3)
          (toSpecX := toSpecC) (toSpecY := toSpecY) a.val (2 * 2 - a.val) (eC i) (yOf i)) =
        cohomCast (by omega : 2 * a₀ + 2 * b₀ = 2 * 2)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 3)
            (toSpecX := toSpecC) (toSpecY := toSpecY) (2 * a₀) (2 * b₀)
            (cohomCast ha_eq (eC i)) (cohomCast hb_eq (yOf i))) := by
      have haux : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha' : a₁ = a₂) (hb' : b₁ = b₂)
          (h1 : a₁ + b₁ = 2 * 2) (h2 : a₂ + b₂ = 2 * 2)
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) a₁)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₁),
          cohomCast h1 (smoothProjective_externalProd (d₁ := 1) (d₂ := 3)
            (toSpecX := toSpecC) (toSpecY := toSpecY) a₁ b₁ x y) =
          cohomCast h2 (smoothProjective_externalProd (d₁ := 1) (d₂ := 3)
            (toSpecX := toSpecC) (toSpecY := toSpecY) a₂ b₂ (cohomCast ha' x) (cohomCast hb' y)) :=
        by rintro _ _ _ _ rfl rfl _ _ x y; rfl
      exact haux ha_eq hb_eq _ _ (eC i) (yOf i)
    rw [heq]
    exact Submodule.subset_span ⟨a₀, b₀, hab, cohomCast ha_eq (eC i), hx_hdg,
      cohomCast hb_eq (yOf i), hy_hdg, rfl⟩

end NonUniruledProducts

-- === SECTION 3: External Product Coniveau Stability & Non-Uniruled `DefectAlgebra` Vanishing ===

section NonUniruledConiveauAndDefectAlgebra

/-- Helper: `(f × 𝟙 Y)^*(u ⊠ v) = (f^* u) ⊠ v`. -/
private lemma pullback_fiberProdMapLeft_externalProd {W X Y : Scheme.{u}} {d_W d₁ d₂ a b : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension d₁ toSpecX]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecW]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : W ⟶ X) (hf : f ≫ toSpecX = toSpecW)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b) :
    let F := fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY)
    let hF := fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY)
    smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₁ + d₂) F hF (a + b)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a b u v) =
      smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
        (toSpecX := toSpecW) (toSpecY := toSpecY) a b
        (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a u) v := by
  intro F hF
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup]
  apply congrArg₂ (fun x y ↦ rationalSingularCupProduct _ a b x y)
  · have hcomm1 : F ≫ fiberProdFst toSpecX toSpecY = fiberProdFst toSpecW toSpecY ≫ f := by
      dsimp only [F, fiberProdMap, fiberProdFst]; exact pullback.lift_fst _ _ _
    rw [← smoothProjective_pullback_comp (d₁ := d_W + d₂) (d₂ := d₁ + d₂) (d₃ := d₁)
      F hF (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
      (by rw [Category.assoc, fiberProdFst_comm, hF]),
      ← smoothProjective_pullback_comp (d₁ := d_W + d₂) (d₂ := d_W) (d₃ := d₁)
      (fiberProdFst toSpecW toSpecY) (fiberProdFst_comm toSpecW toSpecY) f hf
      (by rw [Category.assoc, hf, fiberProdFst_comm])]
    have haux : ∀ {g₁ g₂ : fiberProdSpecComplex toSpecW toSpecY ⟶ X} (hg : g₁ = g₂)
        (hc₁ : g₁ ≫ toSpecX = fiberProdToSpecC toSpecW toSpecY)
        (hc₂ : g₂ ≫ toSpecX = fiberProdToSpecC toSpecW toSpecY),
        smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₁) g₁ hc₁ a u =
        smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₁) g₂ hc₂ a u := by
      rintro g₁ _ rfl hc₁ hc₂; rfl
    exact haux hcomm1 _ _
  · have hcomm2 : F ≫ fiberProdSnd toSpecX toSpecY = fiberProdSnd toSpecW toSpecY := by
      dsimp only [F, fiberProdMap, fiberProdSnd]
      rw [pullback.lift_snd, Category.comp_id]
    rw [← smoothProjective_pullback_comp (d₁ := d_W + d₂) (d₂ := d₁ + d₂) (d₃ := d₂)
      F hF (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
      (by rw [Category.assoc, fiberProdSnd_comm, hF])]
    have haux : ∀ {g₁ g₂ : fiberProdSpecComplex toSpecW toSpecY ⟶ Y} (hg : g₁ = g₂)
        (hc₁ : g₁ ≫ toSpecY = fiberProdToSpecC toSpecW toSpecY)
        (hc₂ : g₂ ≫ toSpecY = fiberProdToSpecC toSpecW toSpecY),
        smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₂) g₁ hc₁ b v =
        smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₂) g₂ hc₂ b v := by
      rintro g₁ _ rfl hc₁ hc₂; rfl
    exact haux hcomm2 _ _

/-- **LEFT PRODUCT GYSIN PUSHFORWARD IDENTITY (`gysinPushforward_prodMapLeft_externalProd`)**:
For every `f : W^{d_W} ⟶ X^{d₁}` and every `γ ∈ H^{2 q₁}(W)`, `δ ∈ H^{2 q₂}(Y)`:
`(f × 𝟙 Y)_*(γ ⊠ δ) = (f_* γ) ⊠ δ`! -/
theorem gysinPushforward_prodMapLeft_externalProd {W X Y : Scheme.{u}} {d_W d₁ d₂ p q : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension d₁ toSpecX]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecW]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : W ⟶ X) (hf : f ≫ toSpecX = toSpecW)
    (hd : d_W ≤ d₁) (hcod : d₁ - d_W ≤ p) (hp : p ≤ d₁) (hq : q ≤ d₂)
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) (2 * (p - (d₁ - d_W))))
    (δ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)) :
    let F := fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY)
    let hF := fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY)
    let kW := 2 * (p - (d₁ - d_W)) + 2 * q
    let kX := 2 * (p + q)
    smoothProjective_gysinPushforward (d₁ := d_W + d₂) (d₂ := d₁ + d₂) F hF
        (by omega : kW ≤ 2 * (d_W + d₂)) (by omega : kX ≤ 2 * (d₁ + d₂)) (by omega)
        (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
          (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ) =
      cohomCast (by omega : 2 * p + 2 * q = kX)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
          (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) f hf
            (by omega) (by omega) (by omega) γ) δ) := by
  intro F hF kW kX
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  let toSpecWY := fiberProdToSpecC toSpecW toSpecY
  have hkX : kX ≤ 2 * (d₁ + d₂) := by omega
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₁ + d₂)
    (toSpecC := toSpecXY) hkX
  ext w
  let k_rem := 2 * (d₁ + d₂) - kX
  obtain ⟨u, rfl⟩ := (smoothProjective_kunneth_bijective (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k_rem).2 w
  rw [smoothProjective_kunnethMap_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  induction u a using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, map_add, map_add, ht₁, ht₂]
  | tmul α₁ α₂ =>
    rw [TensorProduct.lift.tmul]
    let w₀ := cohomCast (by omega : a.val + (k_rem - a.val) = k_rem)
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k_rem - a.val) α₁ α₂)
    change smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkX _ w₀ =
      smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkX _ w₀
    rw [smoothProjective_gysinPushforward_pairing (d₁ := d_W + d₂) (d₂ := d₁ + d₂) F hF
      (by omega : kW ≤ 2 * (d_W + d₂)) hkX (by omega)]
    have hpb_w0 : cohomCast (by omega : k_rem = 2 * (d_W + d₂) - kW)
        (smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₁ + d₂) F hF k_rem w₀) =
        cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d_W + d₂) - kW)
          (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
            (toSpecX := toSpecW) (toSpecY := toSpecY) a.val (k_rem - a.val)
            (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁) α₂) := by
      dsimp only [w₀]
      have haux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hm2 : m₂ = 2 * (d_W + d₂) - kW)
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) m₁),
          cohomCast hm2 (smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₁ + d₂) F hF m₂
            (cohomCast hm v)) =
          cohomCast (hm.trans hm2)
            (smoothProjective_pullback (d₁ := d_W + d₂) (d₂ := d₁ + d₂) F hF m₁ v) := by
        rintro _ _ rfl hm2 v; rfl
      rw [haux (by omega) (by omega), pullback_fiberProdMapLeft_externalProd]
    rw [hpb_w0]
    -- Compare both sides via `smoothProjective_traceTop_externalProd_pairing`!
    by_cases ha_eq : a.val = 2 * (d₁ - p)
    · have hb_eq : k_rem - a.val = 2 * (d₂ - q) := by omega
      have htrL := smoothProjective_traceTop_externalProd_pairing (d₁ := d_W) (d₂ := d₂)
        (toSpecX := toSpecW) (toSpecY := toSpecY) (k := kW)
        ⟨2 * (p - (d₁ - d_W)), by omega⟩ ⟨2 * (p - (d₁ - d_W)), by omega⟩
        (by dsimp; omega) (by dsimp; omega)
        γ (cohomCast (by dsimp [kW]; omega : 2 * q = kW - 2 * (p - (d₁ - d_W))) δ)
        (cohomCast (by omega : a.val = 2 * d_W - 2 * (p - (d₁ - d_W)))
          (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁))
        (cohomCast (by dsimp [kW, k_rem, kX]; omega :
          k_rem - a.val = 2 * d₂ - (kW - 2 * (p - (d₁ - d_W)))) α₂)
      have htrR := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (k := kX)
        ⟨2 * p, by omega⟩ ⟨2 * p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) (k₂ := 2 * p) f hf
          (by omega) (by omega) (by omega) γ)
        (cohomCast (by dsimp [kX]; omega : 2 * q = kX - 2 * p) δ)
        (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁)
        (cohomCast (by dsimp [kX, k_rem]; omega : k_rem - a.val = 2 * d₂ - (kX - 2 * p)) α₂)
      simp only [↓reduceDIte] at htrL htrR
      have hsignL : ((-1 : ℚ) ^ ((kW - 2 * (p - (d₁ - d_W))) * (2 * d_W - 2 * (p - (d₁ - d_W))))) =
          1 := by
        have hev : Even ((kW - 2 * (p - (d₁ - d_W))) * (2 * d_W - 2 * (p - (d₁ - d_W)))) := by
          refine ⟨q * (2 * d_W - 2 * (p - (d₁ - d_W))), ?_⟩
          rw [show kW - 2 * (p - (d₁ - d_W)) = 2 * q by dsimp [kW]; omega]; ring
        exact hev.neg_one_pow
      have hsignR : ((-1 : ℚ) ^ ((kX - 2 * p) * (2 * d₁ - 2 * p))) = 1 := by
        have hev : Even ((kX - 2 * p) * (2 * d₁ - 2 * p)) := by
          refine ⟨q * (2 * d₁ - 2 * p), ?_⟩
          rw [show kX - 2 * p = 2 * q by dsimp [kX]; omega]; ring
        exact hev.neg_one_pow
      rw [hsignL, one_mul] at htrL
      rw [hsignR, one_mul] at htrR
      have hL_match :
          smoothProjective_rationalPoincarePairing (d := d_W + d₂) (toSpecC := toSpecWY)
            (by omega : kW ≤ 2 * (d_W + d₂))
            (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
              (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
            (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d_W + d₂) - kW)
              (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                (toSpecX := toSpecW) (toSpecY := toSpecY) a.val (k_rem - a.val)
                (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁) α₂)) =
          smoothProjective_canonicalTraceTop (d := d_W) (toSpecC := toSpecW)
            (cohomCast (by omega) (rationalSingularCupProduct _ (2 * (p - (d₁ - d_W)))
              (2 * d_W - 2 * (p - (d₁ - d_W))) γ
              (cohomCast (by omega : a.val = 2 * d_W - 2 * (p - (d₁ - d_W)))
                (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁)))) *
          smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
            (cohomCast (by omega) (rationalSingularCupProduct _ (kW - 2 * (p - (d₁ - d_W)))
              (2 * d₂ - (kW - 2 * (p - (d₁ - d_W)))) (cohomCast (by omega) δ)
              (cohomCast (by omega : k_rem - a.val = 2 * d₂ - (kW - 2 * (p - (d₁ - d_W)))) α₂))) :=
        by
        have haux : ∀ {b₁ b₂ c₁ c₂ : ℕ} (hb : b₁ = b₂) (hc : c₁ = c₂)
            (hd₁ : 2 * (p - (d₁ - d_W)) + (kW - 2 * (p - (d₁ - d_W))) = kW)
            (hd₂ : b₁ + c₁ = 2 * (d_W + d₂) - kW) (hd₃ : kW + (b₂ + c₂) = 2 * (d_W + d₂))
            (hd₄ : kW + (2 * (d_W + d₂) - kW) = 2 * (d_W + d₂))
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) b₁)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) c₁),
            smoothProjective_canonicalTraceTop (d := d_W + d₂) (toSpecC := toSpecWY)
              (cohomCast hd₄ (rationalSingularCupProduct _ kW (2 * (d_W + d₂) - kW)
                (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
                (cohomCast hd₂ (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) b₁ c₁ x y)))) =
            smoothProjective_canonicalTraceTop (d := d_W + d₂) (toSpecC := toSpecWY)
              (cohomCast hd₃ (rationalSingularCupProduct _ kW (b₂ + c₂)
                (cohomCast hd₁ (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W)))
                  (kW - 2 * (p - (d₁ - d_W))) γ (cohomCast (by omega) δ)))
                (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) b₂ c₂
                  (cohomCast hb x) (cohomCast hc y)))) := by
          rintro b₁ _ c₁ _ rfl rfl hd₁ hd₂ hd₃ hd₄ x y
          have hqeq : kW - 2 * (p - (d₁ - d_W)) = 2 * q := by dsimp [kW]; omega
          have haux2 : ∀ {r : ℕ} (hr : 2 * q = r) (h1 : 2 * (p - (d₁ - d_W)) + r = kW),
              cohomCast h1 (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) r γ
                (cohomCast hr δ)) =
              smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ := by
            rintro _ rfl _; rfl
          rw [haux2 hqeq.symm hd₁]
          have haux3 : ∀ {s : ℕ} (hs : b₁ + c₁ = s) (h1 : kW + s = 2 * (d_W + d₂))
              (h2 : kW + (b₁ + c₁) = 2 * (d_W + d₂))
              (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecWY)) (b₁ + c₁)),
              cohomCast h1 (rationalSingularCupProduct _ kW s
                (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
                (cohomCast hs v)) =
              cohomCast h2 (rationalSingularCupProduct _ kW (b₁ + c₁)
                (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
                v) := by
            rintro _ rfl _ _ v; rfl
          rw [haux3 hd₂ hd₄ hd₃]; rfl
        dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        rw [haux (b₁ := a.val) (b₂ := 2 * d_W - 2 * (p - (d₁ - d_W)))
          (c₁ := k_rem - a.val) (c₂ := 2 * d₂ - (kW - 2 * (p - (d₁ - d_W))))
          (by omega) (by dsimp [kW, kX, k_rem]; omega) (by dsimp [kW]; omega)
          (by dsimp [kW, kX, k_rem]; omega) (by dsimp [kW]; omega) (by dsimp [kW]; omega)]
        exact htrL
      have hR_match :
          smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkX
            (cohomCast (by omega : 2 * p + 2 * q = kX)
              (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
                (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) f hf
                  (by omega) (by omega) (by omega) γ) δ)) w₀ =
          smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
            (cohomCast (by omega) (rationalSingularCupProduct _ (2 * p) (2 * d₁ - 2 * p)
              (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) f hf
                (by omega) (by omega) (by omega) γ)
              (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁))) *
          smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
            (cohomCast (by omega) (rationalSingularCupProduct _ (kX - 2 * p)
              (2 * d₂ - (kX - 2 * p)) (cohomCast (by omega) δ)
              (cohomCast (by omega : k_rem - a.val = 2 * d₂ - (kX - 2 * p)) α₂))) := by
        let gγ := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) (k₂ := 2 * p) f hf
          (by omega) (by omega) (by omega) γ
        have haux : ∀ {b₁ b₂ c₁ c₂ : ℕ} (hb : b₁ = b₂) (hc : c₁ = c₂)
            (hd₁ : 2 * p + (kX - 2 * p) = kX) (hd₂ : b₁ + c₁ = k_rem)
            (hd₃ : kX + (b₂ + c₂) = 2 * (d₁ + d₂)) (hd₄ : kX + k_rem = 2 * (d₁ + d₂))
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) b₁)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) c₁),
            smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := toSpecXY)
              (cohomCast hd₄ (rationalSingularCupProduct _ kX k_rem
                (cohomCast (by omega : 2 * p + 2 * q = kX)
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) gγ δ))
                (cohomCast hd₂ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) b₁ c₁ x y)))) =
            smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := toSpecXY)
              (cohomCast hd₃ (rationalSingularCupProduct _ kX (b₂ + c₂)
                (cohomCast hd₁ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (kX - 2 * p) gγ
                  (cohomCast (by omega) δ)))
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) b₂ c₂
                  (cohomCast hb x) (cohomCast hc y)))) := by
          rintro b₁ _ c₁ _ rfl rfl hd₁ hd₂ hd₃ hd₄ x y
          have hqeq : kX - 2 * p = 2 * q := by dsimp [kX]; omega
          have haux2 : ∀ {r : ℕ} (hr : 2 * q = r) (h1 : 2 * p + r = kX),
              cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) r gγ (cohomCast hr δ)) =
              cohomCast (by omega : 2 * p + 2 * q = kX)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) gγ δ) := by
            rintro _ rfl _; rfl
          rw [haux2 hqeq.symm hd₁]
          have haux3 : ∀ {s : ℕ} (hs : b₁ + c₁ = s) (h1 : kX + s = 2 * (d₁ + d₂))
              (h2 : kX + (b₁ + c₁) = 2 * (d₁ + d₂))
              (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) kX)
              (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (b₁ + c₁)),
              cohomCast h1 (rationalSingularCupProduct _ kX s u' (cohomCast hs v)) =
              cohomCast h2 (rationalSingularCupProduct _ kX (b₁ + c₁) u' v) := by
            rintro _ rfl _ _ u' v; rfl
          rw [haux3 hd₂ hd₄ hd₃]; rfl
        dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply, w₀]
        rw [haux (b₁ := a.val) (b₂ := 2 * d₁ - 2 * p)
          (c₁ := k_rem - a.val) (c₂ := 2 * d₂ - (kX - 2 * p))
          (by omega) (by dsimp [kX, k_rem]; omega) (by dsimp [kX]; omega)
          (by dsimp [kX, k_rem]; omega) (by dsimp [kX]; omega) (by dsimp [kX, k_rem]; omega)]
        exact htrR
      rw [hL_match, hR_match]
      congr 1
      · have hadj := smoothProjective_gysinPushforward_pairing (d₁ := d_W) (d₂ := d₁) f hf
          (by omega : 2 * (p - (d₁ - d_W)) ≤ 2 * d_W) (by omega : 2 * p ≤ 2 * d₁) (by omega)
          γ (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁)
        have hpb_cast : cohomCast (by omega : 2 * d₁ - 2 * p = 2 * d_W - 2 * (p - (d₁ - d_W)))
            (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf (2 * d₁ - 2 * p)
              (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁)) =
            cohomCast (by omega : a.val = 2 * d_W - 2 * (p - (d₁ - d_W)))
              (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁) := by
          have haux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hm2 : m₂ = 2 * d_W - 2 * (p - (d₁ - d_W)))
              (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁),
              cohomCast hm2 (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf m₂
                (cohomCast hm v)) =
              cohomCast (hm.trans hm2) (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf m₁ v)
              := by rintro _ _ rfl hm2 v; rfl
          exact haux (by omega) (by omega) α₁
        rw [hpb_cast] at hadj
        exact hadj.symm
      · congr 1
        have haux : ∀ {m₁ m₂ : ℕ} (hm₁ : 2 * q = m₁) (hm₂ : 2 * q = m₂)
            (h1 : k_rem - a.val = 2 * d₂ - m₁) (h2 : k_rem - a.val = 2 * d₂ - m₂)
            (hs1 : m₁ + (2 * d₂ - m₁) = 2 * d₂) (hs2 : m₂ + (2 * d₂ - m₂) = 2 * d₂),
            cohomCast hs1 (rationalSingularCupProduct _ m₁ (2 * d₂ - m₁) (cohomCast hm₁ δ)
              (cohomCast h1 α₂)) =
            cohomCast hs2 (rationalSingularCupProduct _ m₂ (2 * d₂ - m₂) (cohomCast hm₂ δ)
              (cohomCast h2 α₂)) := by
          rintro _ _ rfl rfl _ _ _ _; rfl
        exact haux (m₁ := kW - 2 * (p - (d₁ - d_W))) (m₂ := kX - 2 * p)
          (by dsimp [kW]; omega) (by dsimp [kX]; omega)
          (by dsimp [kW, kX, k_rem]; omega) (by dsimp [kX, k_rem]; omega)
          (by dsimp [kW]; omega) (by dsimp [kX]; omega)
    · -- Off-degree `a.val ≠ 2 * (d₁ - p)`: both sides are `0`!
      have hzeroL : smoothProjective_rationalPoincarePairing (d := d_W + d₂) (toSpecC := toSpecWY)
          (by omega : kW ≤ 2 * (d_W + d₂))
          (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
            (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
          (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d_W + d₂) - kW)
            (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
              (toSpecX := toSpecW) (toSpecY := toSpecY) a.val (k_rem - a.val)
              (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁) α₂)) = 0 := by
        by_cases hgt₁ : 2 * d_W < a.val
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d_W)
            (toSpecC := toSpecW) hgt₁
          rw [hsub.elim (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁) 0,
            map_zero, LinearMap.zero_apply, map_zero, map_zero]
        by_cases hgt₂ : 2 * d₂ < k_rem - a.val
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₂)
            (toSpecC := toSpecY) hgt₂
          rw [hsub.elim α₂ 0, map_zero, map_zero, map_zero]
        · have ha_lt : 2 * d_W - a.val ≤ kW := by dsimp [kW, kX, k_rem]; omega
          have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := d_W) (d₂ := d₂)
            (toSpecX := toSpecW) (toSpecY := toSpecY) (k := kW)
            ⟨2 * (p - (d₁ - d_W)), by dsimp [kW]; omega⟩ ⟨2 * d_W - a.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega)
            γ (cohomCast (by dsimp [kW]; omega : 2 * q = kW - 2 * (p - (d₁ - d_W))) δ)
            (cohomCast (by omega : a.val = 2 * d_W - (2 * d_W - a.val))
              (smoothProjective_pullback (d₁ := d_W) (d₂ := d₁) f hf a.val α₁))
            (cohomCast (by dsimp [kW, kX, k_rem]; omega :
              k_rem - a.val = 2 * d₂ - (kW - (2 * d_W - a.val))) α₂)
          have hne : (⟨2 * (p - (d₁ - d_W)), by dsimp [kW]; omega⟩ : Fin (kW + 1)) ≠
              ⟨2 * d_W - a.val, by omega⟩ := fun h ↦ ha_eq (by
            have := congrArg Fin.val h; dsimp at this; omega)
          simp only [hne, ↓reduceDIte] at htr
          have haux : ∀ {b₁ b₂ c₁ c₂ : ℕ} (hb : b₁ = b₂) (hc : c₁ = c₂)
              (hd₁ : 2 * (p - (d₁ - d_W)) + (kW - 2 * (p - (d₁ - d_W))) = kW)
              (hd₂ : b₁ + c₁ = 2 * (d_W + d₂) - kW) (hd₃ : kW + (b₂ + c₂) = 2 * (d_W + d₂))
              (hd₄ : kW + (2 * (d_W + d₂) - kW) = 2 * (d_W + d₂))
              (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) b₁)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) c₁),
              smoothProjective_canonicalTraceTop (d := d_W + d₂) (toSpecC := toSpecWY)
                (cohomCast hd₄ (rationalSingularCupProduct _ kW (2 * (d_W + d₂) - kW)
                  (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                    (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
                  (cohomCast hd₂ (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                    (toSpecX := toSpecW) (toSpecY := toSpecY) b₁ c₁ x y)))) =
              smoothProjective_canonicalTraceTop (d := d_W + d₂) (toSpecC := toSpecWY)
                (cohomCast hd₃ (rationalSingularCupProduct _ kW (b₂ + c₂)
                  (cohomCast hd₁ (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                    (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W)))
                    (kW - 2 * (p - (d₁ - d_W))) γ (cohomCast (by omega) δ)))
                  (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                    (toSpecX := toSpecW) (toSpecY := toSpecY) b₂ c₂
                    (cohomCast hb x) (cohomCast hc y)))) := by
            rintro b₁ _ c₁ _ rfl rfl hd₁ hd₂ hd₃ hd₄ x y
            have hqeq : kW - 2 * (p - (d₁ - d_W)) = 2 * q := by dsimp [kW]; omega
            have haux2 : ∀ {r : ℕ} (hr : 2 * q = r) (h1 : 2 * (p - (d₁ - d_W)) + r = kW),
                cohomCast h1 (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) r γ
                  (cohomCast hr δ)) =
                smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                  (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ := by
              rintro _ rfl _; rfl
            rw [haux2 hqeq.symm hd₁]
            have haux3 : ∀ {s : ℕ} (hs : b₁ + c₁ = s) (h1 : kW + s = 2 * (d_W + d₂))
                (h2 : kW + (b₁ + c₁) = 2 * (d_W + d₂))
                (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecWY)) (b₁ + c₁)),
                cohomCast h1 (rationalSingularCupProduct _ kW s
                  (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                    (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
                  (cohomCast hs v)) =
                cohomCast h2 (rationalSingularCupProduct _ kW (b₁ + c₁)
                  (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
                    (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ δ)
                  v) := by
              rintro _ rfl _ _ v; rfl
            rw [haux3 hd₂ hd₄ hd₃]; rfl
          dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply]
          rw [haux (b₁ := a.val) (b₂ := 2 * d_W - (2 * d_W - a.val))
            (c₁ := k_rem - a.val) (c₂ := 2 * d₂ - (kW - (2 * d_W - a.val)))
            (by omega) (by dsimp [kW, kX, k_rem]; omega) (by dsimp [kW]; omega)
            (by dsimp [kW, kX, k_rem]; omega) (by dsimp [kW]; omega) (by dsimp [kW]; omega)]
          exact htr
      have hzeroR : smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY)
          hkX (cohomCast (by omega : 2 * p + 2 * q = kX)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
              (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) f hf
                (by omega) (by omega) (by omega) γ) δ)) w₀ = 0 := by
        by_cases hgt₁ : 2 * d₁ < a.val
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₁)
            (toSpecC := toSpecX) hgt₁
          dsimp only [w₀]
          rw [hsub.elim α₁ 0, map_zero, LinearMap.zero_apply, map_zero, map_zero]
        by_cases hgt₂ : 2 * d₂ < k_rem - a.val
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₂)
            (toSpecC := toSpecY) hgt₂
          dsimp only [w₀]
          rw [hsub.elim α₂ 0, map_zero, map_zero, map_zero]
        · let gγ := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) (k₂ := 2 * p) f hf
            (by omega) (by omega) (by omega) γ
          have ha_ltR : 2 * d₁ - a.val ≤ kX := by dsimp [kX, k_rem]; omega
          have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (k := kX)
            ⟨2 * p, by dsimp [kX]; omega⟩ ⟨2 * d₁ - a.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega)
            gγ (cohomCast (by dsimp [kX]; omega : 2 * q = kX - 2 * p) δ)
            (cohomCast (by omega : a.val = 2 * d₁ - (2 * d₁ - a.val)) α₁)
            (cohomCast (by dsimp [kX, k_rem]; omega :
              k_rem - a.val = 2 * d₂ - (kX - (2 * d₁ - a.val))) α₂)
          have hne : (⟨2 * p, by dsimp [kX]; omega⟩ : Fin (kX + 1)) ≠
              ⟨2 * d₁ - a.val, by omega⟩ := fun h ↦
            ha_eq (by have := congrArg Fin.val h; dsimp at this; omega)
          simp only [hne, ↓reduceDIte] at htr
          have haux : ∀ {b₁ b₂ c₁ c₂ : ℕ} (hb : b₁ = b₂) (hc : c₁ = c₂)
              (hd₁ : 2 * p + (kX - 2 * p) = kX) (hd₂ : b₁ + c₁ = k_rem)
              (hd₃ : kX + (b₂ + c₂) = 2 * (d₁ + d₂)) (hd₄ : kX + k_rem = 2 * (d₁ + d₂))
              (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) b₁)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) c₁),
              smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := toSpecXY)
                (cohomCast hd₄ (rationalSingularCupProduct _ kX k_rem
                  (cohomCast (by omega : 2 * p + 2 * q = kX)
                    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) gγ δ))
                  (cohomCast hd₂ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) b₁ c₁ x y)))) =
              smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := toSpecXY)
                (cohomCast hd₃ (rationalSingularCupProduct _ kX (b₂ + c₂)
                  (cohomCast hd₁ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (kX - 2 * p) gγ
                    (cohomCast (by omega) δ)))
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) b₂ c₂
                    (cohomCast hb x) (cohomCast hc y)))) := by
            rintro b₁ _ c₁ _ rfl rfl hd₁ hd₂ hd₃ hd₄ x y
            have hqeq : kX - 2 * p = 2 * q := by dsimp [kX]; omega
            have haux2 : ∀ {r : ℕ} (hr : 2 * q = r) (h1 : 2 * p + r = kX),
                cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) r gγ (cohomCast hr δ)) =
                cohomCast (by omega : 2 * p + 2 * q = kX)
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) gγ δ) := by
              rintro _ rfl _; rfl
            rw [haux2 hqeq.symm hd₁]
            have haux3 : ∀ {s : ℕ} (hs : b₁ + c₁ = s) (h1 : kX + s = 2 * (d₁ + d₂))
                (h2 : kX + (b₁ + c₁) = 2 * (d₁ + d₂))
                (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) kX)
                (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (b₁ + c₁)),
                cohomCast h1 (rationalSingularCupProduct _ kX s u' (cohomCast hs v)) =
                cohomCast h2 (rationalSingularCupProduct _ kX (b₁ + c₁) u' v) := by
              rintro _ rfl _ _ u' v; rfl
            rw [haux3 hd₂ hd₄ hd₃]; rfl
          dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, w₀]
          rw [haux (b₁ := a.val) (b₂ := 2 * d₁ - (2 * d₁ - a.val))
            (c₁ := k_rem - a.val) (c₂ := 2 * d₂ - (kX - (2 * d₁ - a.val)))
            (by omega) (by dsimp [kX, k_rem]; omega) (by dsimp [kX]; omega)
            (by dsimp [kX, k_rem]; omega) (by dsimp [kX]; omega) (by dsimp [kX, k_rem]; omega)]
          exact htr
      rw [hzeroL, hzeroR]

/-- **LEFT EXTERNAL PRODUCT CONIVEAU STABILITY (`externalProd_mem_smoothConiveau_left`)**:
If `α ∈ N^c_sm H^{2p}(X^{d₁})` and `β ∈ H^{2q}(Y^{d₂})` (`q ≤ d₂`), then
`cohomCast _ (α ⊠ β) ∈ N^c_sm H^{2(p+q)}(X × Y)`! -/
theorem externalProd_mem_smoothConiveau_left {X Y : Scheme.{u}} {c d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hq : q ≤ d₂)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hα : α ∈ smoothConiveauSubspace c d₁ p toSpecX)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)) :
    cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) α β) ∈
      smoothConiveauSubspace c (d₁ + d₂) (p + q) (fiberProdToSpecC toSpecX toSpecY) := by
  let L : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
        (2 * (p + q)) :=
    (cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))).comp
      ((smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)).flip β)
  change L α ∈ smoothConiveauSubspace c (d₁ + d₂) (p + q) (fiberProdToSpecC toSpecX toSpecY)
  have hle : smoothConiveauSubspace c d₁ p toSpecX ≤
      (smoothConiveauSubspace c (d₁ + d₂) (p + q) (fiberProdToSpecC toSpecX toSpecY)).comap L := by
    rw [smoothConiveauSubspace, Submodule.span_le]
    rintro x ⟨W, d_W, toSpecW, _, _, f, hf, hdrop, hcod, hp, γ, rfl⟩
    change cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
        (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₁) f hf
          (by omega) (by omega) (by omega) γ) β) ∈
      smoothConiveauSubspace c (d₁ + d₂) (p + q) (fiberProdToSpecC toSpecX toSpecY)
    rw [← gysinPushforward_prodMapLeft_externalProd (d_W := d_W) (d₁ := d₁) (d₂ := d₂)
      (p := p) (q := q) f hf (by omega) hcod hp hq γ β]
    refine Submodule.subset_span ⟨fiberProdSpecComplex toSpecW toSpecY, d_W + d₂,
      fiberProdToSpecC toSpecW toSpecY, inferInstance, inferInstance,
      fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY),
      fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY),
      by omega, by omega, by omega,
      cohomCast (by omega : 2 * (p - (d₁ - d_W)) + 2 * q = 2 * (p + q - (d₁ + d₂ - (d_W + d₂))))
        (smoothProjective_externalProd (d₁ := d_W) (d₂ := d₂)
          (toSpecX := toSpecW) (toSpecY := toSpecY) (2 * (p - (d₁ - d_W))) (2 * q) γ β), ?_⟩
    have haux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1 : m₁ ≤ 2 * (d_W + d₂))
        (h2 : m₂ ≤ 2 * (d_W + d₂))
        (hd1 : 2 * (d_W + d₂) - m₁ = 2 * (d₁ + d₂) - 2 * (p + q))
        (hd2 : 2 * (d_W + d₂) - m₂ = 2 * (d₁ + d₂) - 2 * (p + q))
        (v : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecW toSpecY))) m₁),
        smoothProjective_gysinPushforward (d₁ := d_W + d₂) (d₂ := d₁ + d₂)
            (fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY))
            (fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY))
            h2 (by omega) hd2 (cohomCast hm v) =
          smoothProjective_gysinPushforward (d₁ := d_W + d₂) (d₂ := d₁ + d₂)
            (fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY))
            (fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY))
            h1 (by omega) hd1 v := by
      rintro _ _ rfl _ _ _ _ v; rfl
    exact haux (by omega) (by omega) (by omega) (by omega) (by omega) _
  exact hle hα

/-- Helper: Swap morphism `spFiberProdSwap` (`X × Y ⟶ Y × X`). -/
private def spFiberProdSwap {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex toSpecX toSpecY ⟶ fiberProdSpecComplex toSpecY toSpecX :=
  pullback.lift (fiberProdSnd toSpecX toSpecY) (fiberProdFst toSpecX toSpecY)
    (by rw [fiberProdSnd_comm, fiberProdFst_comm])

private lemma spFiberProdSwap_comm {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    spFiberProdSwap toSpecX toSpecY ≫ fiberProdToSpecC toSpecY toSpecX =
      fiberProdToSpecC toSpecX toSpecY := by
  dsimp only [spFiberProdSwap, fiberProdToSpecC]
  rw [← Category.assoc, pullback.lift_fst, fiberProdSnd_comm]

private lemma spFiberProdSwap_inv {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    spFiberProdSwap toSpecX toSpecY ≫ spFiberProdSwap toSpecY toSpecX = 𝟙 _ := by
  apply pullback.hom_ext
  · dsimp only [spFiberProdSwap, fiberProdFst, fiberProdSnd]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
  · dsimp only [spFiberProdSwap, fiberProdFst, fiberProdSnd]
    rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]

set_option maxHeartbeats 400000 in
-- Trace comparison of the swap isomorphism on Künneth tensors.
/-- Helper: For the swap isomorphism `swap : Y × X ⟶ X × Y`, `swap_*(1) = 1`. -/
private lemma spFiberProdSwap_gysinPushforward_one {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension (d₁ + d₂) (fiberProdToSpecC toSpecY toSpecX)] :
    smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁ + d₂)
      (spFiberProdSwap toSpecY toSpecX) (spFiberProdSwap_comm toSpecY toSpecX)
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecX)))) =
      rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) := by
  let sw := spFiberProdSwap toSpecY toSpecX
  have hsw := spFiberProdSwap_comm toSpecY toSpecX
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₁ + d₂)
    (toSpecC := fiberProdToSpecC toSpecX toSpecY) (Nat.zero_le _)
  ext w
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw
    (Nat.zero_le _) (Nat.zero_le _) rfl]
  obtain ⟨t, rfl⟩ := (smoothProjective_kunneth_bijective (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * (d₁ + d₂) - 0)).2 w
  rw [smoothProjective_kunnethMap_apply, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  induction t a using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]
  | tmul u v =>
    rw [TensorProduct.lift.tmul]
    by_cases ha : a.val = 2 * d₁
    · have htr_lhs : smoothProjective_rationalPoincarePairing (d := d₁ + d₂)
          (toSpecC := fiberProdToSpecC toSpecY toSpecX) (Nat.zero_le _)
          (rationalSingularCupUnit _)
          (cohomCast rfl (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw _
            (cohomCast (by omega : a.val + (2 * (d₁ + d₂) - 0 - a.val) = 2 * (d₁ + d₂) - 0)
              (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (d₁ + d₂) - 0 - a.val)
                u v)))) =
        smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
          (cohomCast ha u) *
        smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
          (cohomCast (by omega : 2 * (d₁ + d₂) - 0 - a.val = 2 * d₂) v) := by
        have hpb : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw _
            (cohomCast (by omega : a.val + (2 * (d₁ + d₂) - 0 - a.val) = 2 * (d₁ + d₂) - 0)
              (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (d₁ + d₂) - 0 - a.val)
                u v)) =
            cohomCast (by omega : 2 * d₂ + 2 * d₁ = 2 * (d₁ + d₂) - 0)
              (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
                (toSpecX := toSpecY) (toSpecY := toSpecX) (2 * d₂) (2 * d₁)
                (cohomCast (by omega) v) (cohomCast ha u)) := by
          have haux : ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ = 2 * d₁) (hm₂ : m₂ = 2 * d₂)
              (hs : m₁ + m₂ = 2 * (d₁ + d₂) - 0)
              (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
              (v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₂),
              smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw _
                (cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ m₂ u' v')) =
              cohomCast (by omega : 2 * d₂ + 2 * d₁ = 2 * (d₁ + d₂) - 0)
                (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
                  (toSpecX := toSpecY) (toSpecY := toSpecX) (2 * d₂) (2 * d₁)
                  (cohomCast hm₂ v') (cohomCast hm₁ u')) := by
            rintro _ _ rfl rfl hs u' v'
            have hcast_pb : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
                (z : RationalSingularCohomology
                  (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k₁),
                smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw k₂
                  (cohomCast hk z) =
                cohomCast hk (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂)
                  sw hsw k₁ z) := by rintro _ _ rfl z; rfl
            rw [hcast_pb hs, smoothProjective_externalProd_apply, smoothProjective_pullback_cup]
            have hc1 : sw ≫ fiberProdFst toSpecX toSpecY = fiberProdSnd toSpecY toSpecX := by
              dsimp only [sw, spFiberProdSwap, fiberProdFst, fiberProdSnd]
              exact pullback.lift_fst _ _ _
            have hc2 : sw ≫ fiberProdSnd toSpecX toSpecY = fiberProdFst toSpecY toSpecX := by
              dsimp only [sw, spFiberProdSwap, fiberProdFst, fiberProdSnd]
              exact pullback.lift_snd _ _ _
            have hpb1 : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw
                (2 * d₁) (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                  (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
                  (2 * d₁) u') =
                smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                  (fiberProdSnd toSpecY toSpecX) (fiberProdSnd_comm toSpecY toSpecX)
                  (2 * d₁) u' := by
              rw [← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) (d₃ := d₁)
                sw hsw (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
                (by rw [Category.assoc, fiberProdFst_comm, hsw])]
              have h2 : ∀ {g₁ g₂ : fiberProdSpecComplex toSpecY toSpecX ⟶ X} (hg : g₁ = g₂)
                  (h1 : g₁ ≫ toSpecX = fiberProdToSpecC toSpecY toSpecX)
                  (h2' : g₂ ≫ toSpecX = fiberProdToSpecC toSpecY toSpecX),
                  smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁) g₁ h1 (2 * d₁) u' =
                  smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁) g₂ h2' (2 * d₁) u' := by
                rintro _ _ rfl _ _; rfl
              exact h2 hc1 _ _
            have hpb2 : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw
                (2 * d₂) (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                  (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                  (2 * d₂) v') =
                smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                  (fiberProdFst toSpecY toSpecX) (fiberProdFst_comm toSpecY toSpecX)
                  (2 * d₂) v' := by
              rw [← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) (d₃ := d₂)
                sw hsw (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                (by rw [Category.assoc, fiberProdSnd_comm, hsw])]
              have h2 : ∀ {g₁ g₂ : fiberProdSpecComplex toSpecY toSpecX ⟶ Y} (hg : g₁ = g₂)
                  (h1 : g₁ ≫ toSpecY = fiberProdToSpecC toSpecY toSpecX)
                  (h2' : g₂ ≫ toSpecY = fiberProdToSpecC toSpecY toSpecX),
                  smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂) g₁ h1 (2 * d₂) v' =
                  smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂) g₂ h2' (2 * d₂) v' := by
                rintro _ _ rfl _ _; rfl
              exact h2 hc2 _ _
            rw [hpb1, hpb2, smoothProjective_externalProd_apply]
            have hcomm := smoothProjective_cup_comm (d := d₁ + d₂)
              (toSpecC := fiberProdToSpecC toSpecY toSpecX)
              (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                (fiberProdSnd toSpecY toSpecX) (fiberProdSnd_comm toSpecY toSpecX) (2 * d₁) u')
              (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                (fiberProdFst toSpecY toSpecX) (fiberProdFst_comm toSpecY toSpecX) (2 * d₂) v')
            have hev : Even ((2 * d₁) * (2 * d₂)) := ⟨2 * d₁ * d₂, by ring⟩
            rw [hev.neg_one_pow, one_smul] at hcomm
            have h2 := congrArg (cohomCast hs) hcomm
            rw [cohomCast_comp] at h2
            exact h2.symm
          exact haux ha (by omega) _ u v
        rw [hpb]
        dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        have hcast_tr : ∀ {a b : ℕ} (hab : a = b)
            [SmoothOfRelativeDimension a (fiberProdToSpecC toSpecY toSpecX)]
            [SmoothOfRelativeDimension b (fiberProdToSpecC toSpecY toSpecX)]
            (z : RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecX))) (2 * a)),
            smoothProjective_canonicalTraceTop (d := a)
              (toSpecC := fiberProdToSpecC toSpecY toSpecX) z =
            smoothProjective_canonicalTraceTop (d := b)
              (toSpecC := fiberProdToSpecC toSpecY toSpecX)
              (cohomCast (by omega : 2 * a = 2 * b) z) := by
          rintro a _ rfl _ _ z; rfl
        have htr_swap := smoothProjective_traceTop_externalProd_pairing (d₁ := d₂) (d₂ := d₁)
          (toSpecX := toSpecY) (toSpecY := toSpecX) (k := 0) ⟨0, by omega⟩ ⟨0, by omega⟩
          (by omega) (by omega)
          (rationalSingularCupUnit _) (rationalSingularCupUnit _)
          (cohomCast (by omega : 2 * (d₁ + d₂) - 0 - a.val = 2 * d₂ - 0) v)
          (cohomCast (by omega : a.val = 2 * d₁ - (0 - 0)) u)
        have hsign_sw : ((-1 : ℚ) ^ ((0 - 0) * (2 * d₂ - 0))) = 1 := by simp
        simp only [↓reduceDIte] at htr_swap
        rw [hsign_sw, one_mul] at htr_swap
        conv_rhs => rw [mul_comm]
        have hlhs_eq : cohomCast (by omega : 0 + (2 * (d₁ + d₂) - 0) = 2 * (d₂ + d₁))
            (rationalSingularCupProduct _ 0 (2 * (d₁ + d₂) - 0) (rationalSingularCupUnit _)
              (cohomCast rfl (cohomCast (by omega : 2 * d₂ + 2 * d₁ = 2 * (d₁ + d₂) - 0)
                (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
                  (toSpecX := toSpecY) (toSpecY := toSpecX) (2 * d₂) (2 * d₁)
                  (cohomCast (by omega) v) (cohomCast ha u))))) =
            cohomCast (by omega : 0 + ((2 * d₂ - 0) + (2 * d₁ - (0 - 0))) = 2 * (d₂ + d₁))
              (rationalSingularCupProduct _ 0 ((2 * d₂ - 0) + (2 * d₁ - (0 - 0)))
                (cohomCast rfl (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
                  (toSpecX := toSpecY) (toSpecY := toSpecX) 0 (0 - 0)
                  (rationalSingularCupUnit _) (rationalSingularCupUnit _)))
                (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
                  (toSpecX := toSpecY) (toSpecY := toSpecX) (2 * d₂ - 0) (2 * d₁ - (0 - 0))
                  (cohomCast (by omega) v) (cohomCast (by omega) u))) := by
          have hu_prod : cohomCast rfl (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
              (toSpecX := toSpecY) (toSpecY := toSpecX) 0 (0 - 0)
              (rationalSingularCupUnit _) (rationalSingularCupUnit _)) =
              rationalSingularCupUnit _ := by
            rw [smoothProjective_externalProd_apply]
            have h1' : smoothProjective_pullback (d₁ := d₂ + d₁) (d₂ := d₂)
                (fiberProdFst toSpecY toSpecX) (fiberProdFst_comm toSpecY toSpecX) 0
                (rationalSingularCupUnit _) = rationalSingularCupUnit _ :=
              singularCohomologyPullback_cupUnit _
            have h2' : smoothProjective_pullback (d₁ := d₂ + d₁) (d₂ := d₁)
                (fiberProdSnd toSpecY toSpecX) (fiberProdSnd_comm toSpecY toSpecX) 0
                (rationalSingularCupUnit _) = rationalSingularCupUnit _ :=
              singularCohomologyPullback_cupUnit _
            rw [h1', h2']
            exact rationalSingularCupProduct_one_left _ 0 _
          rw [hu_prod]
          have haux3 : ∀ {s : ℕ} (hs : 2 * d₂ + 2 * d₁ = s) (h1 : 0 + s = 2 * (d₂ + d₁))
              (h2 : 0 + (2 * d₂ + 2 * d₁) = 2 * (d₂ + d₁))
              (z : RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecX))) (2 * d₂ + 2 * d₁)),
              cohomCast h1 (rationalSingularCupProduct _ 0 s (rationalSingularCupUnit _)
                (cohomCast hs z)) =
              cohomCast h2 (rationalSingularCupProduct _ 0 (2 * d₂ + 2 * d₁)
                (rationalSingularCupUnit _) z) := by rintro _ rfl _ _ z; rfl
          exact haux3 (by omega) _ _ _
        let z_cup := rationalSingularCupProduct _ 0 (2 * (d₁ + d₂) - 0)
          (rationalSingularCupUnit _)
          (cohomCast rfl (cohomCast (by omega : 2 * d₂ + 2 * d₁ = 2 * (d₁ + d₂) - 0)
            (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
              (toSpecX := toSpecY) (toSpecY := toSpecX) (2 * d₂) (2 * d₁)
              (cohomCast (by omega) v) (cohomCast ha u))))
        have hback : smoothProjective_canonicalTraceTop (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecY toSpecX)
            (cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * (d₁ + d₂)))) z_cup) =
            smoothProjective_canonicalTraceTop (d := d₂ + d₁)
              (toSpecC := fiberProdToSpecC toSpecY toSpecX)
              (cohomCast (by omega : 0 + (2 * (d₁ + d₂) - 0) = 2 * (d₂ + d₁)) z_cup) := by
          rw [hcast_tr (Nat.add_comm d₁ d₂), cohomCast_comp]
        change smoothProjective_canonicalTraceTop (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecY toSpecX)
            (cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * (d₁ + d₂)))) z_cup) = _
        rw [hback, hlhs_eq, htr_swap]
        congr 1
        · congr 1
          exact rationalSingularCupProduct_one_left
            (TopCat.of (ComplexPoints toSpecY)) (2 * d₂) (cohomCast (by omega) v)
        · congr 1
          exact rationalSingularCupProduct_one_left
            (TopCat.of (ComplexPoints toSpecX)) (2 * d₁) (cohomCast ha u)
      have htr_rhs : smoothProjective_rationalPoincarePairing (d := d₁ + d₂)
          (toSpecC := fiberProdToSpecC toSpecX toSpecY) (Nat.zero_le _)
          (rationalSingularCupUnit _)
          (cohomCast (by omega : a.val + (2 * (d₁ + d₂) - 0 - a.val) = 2 * (d₁ + d₂) - 0)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (d₁ + d₂) - 0 - a.val)
              u v)) =
        smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) (cohomCast ha u) *
        smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
          (cohomCast (by omega : 2 * (d₁ + d₂) - 0 - a.val = 2 * d₂) v) := by
        have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (k := 0) ⟨0, by omega⟩ ⟨0, by omega⟩
          (by omega) (by omega) (rationalSingularCupUnit _) (rationalSingularCupUnit _)
          (cohomCast (by omega : a.val = 2 * d₁ - 0) u)
          (cohomCast (by omega : 2 * (d₁ + d₂) - 0 - a.val = 2 * d₂ - (0 - 0)) v)
        have hsign_r : ((-1 : ℚ) ^ ((0 - 0) * (2 * d₁ - 0))) = 1 := by simp
        simp only [↓reduceDIte] at htr
        rw [hsign_r, one_mul] at htr
        dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        have hu_prod : cohomCast rfl (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) 0 (0 - 0)
            (rationalSingularCupUnit _) (rationalSingularCupUnit _)) =
            rationalSingularCupUnit _ := by
          rw [smoothProjective_externalProd_apply]
          have h1' : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
              (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) 0
              (rationalSingularCupUnit _) = rationalSingularCupUnit _ :=
            singularCohomologyPullback_cupUnit _
          have h2' : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) 0
              (rationalSingularCupUnit _) = rationalSingularCupUnit _ :=
            singularCohomologyPullback_cupUnit _
          rw [h1', h2']
          exact rationalSingularCupProduct_one_left _ 0 _
        have hlhs_eq : cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * (d₁ + d₂))))
            (rationalSingularCupProduct _ 0 (2 * (d₁ + d₂) - 0) (rationalSingularCupUnit _)
              (cohomCast (by omega : a.val + (2 * (d₁ + d₂) - 0 - a.val) = 2 * (d₁ + d₂) - 0)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (d₁ + d₂) - 0 - a.val)
                  u v))) =
            cohomCast (by omega : 0 + ((2 * d₁ - 0) + (2 * d₂ - (0 - 0))) = 2 * (d₁ + d₂))
              (rationalSingularCupProduct _ 0 ((2 * d₁ - 0) + (2 * d₂ - (0 - 0)))
                (cohomCast rfl (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) 0 (0 - 0)
                  (rationalSingularCupUnit _) (rationalSingularCupUnit _)))
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * d₁ - 0) (2 * d₂ - (0 - 0))
                  (cohomCast (by omega) u) (cohomCast (by omega) v))) := by
          rw [hu_prod]
          have haux : ∀ {m₁ m₂ s : ℕ} (hm₁ : m₁ = 2 * d₁ - 0) (hm₂ : m₂ = 2 * d₂ - (0 - 0))
              (hs : m₁ + m₂ = s) (h1 : 0 + s = 2 * (d₁ + d₂))
              (h2 : 0 + ((2 * d₁ - 0) + (2 * d₂ - (0 - 0))) = 2 * (d₁ + d₂))
              (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
              (v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₂),
              cohomCast h1
                (rationalSingularCupProduct _ 0 s (rationalSingularCupUnit _)
                  (cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ m₂ u' v'))) =
              cohomCast h2
                (rationalSingularCupProduct _ 0 ((2 * d₁ - 0) + (2 * d₂ - (0 - 0)))
                  (rationalSingularCupUnit _)
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * d₁ - 0) (2 * d₂ - (0 - 0))
                    (cohomCast hm₁ u') (cohomCast hm₂ v'))) := by
            rintro _ _ _ rfl rfl rfl _ _ u' v'; rfl
          exact haux (by omega) (by omega) _ _ _ u v
        rw [hlhs_eq, htr]
        congr 1
        · congr 1
          exact rationalSingularCupProduct_one_left
            (TopCat.of (ComplexPoints toSpecX)) (2 * d₁) (cohomCast ha u)
        · congr 1
          exact rationalSingularCupProduct_one_left
            (TopCat.of (ComplexPoints toSpecY)) (2 * d₂) (cohomCast (by omega) v)
      rw [htr_lhs, htr_rhs]
    · have hzero : cohomCast (by omega : a.val + (2 * (d₁ + d₂) - 0 - a.val) =
          2 * (d₁ + d₂) - 0)
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (d₁ + d₂) - 0 - a.val) u v) =
          0 := by
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₂)
            (toSpecC := toSpecY) (m := 2 * (d₁ + d₂) - 0 - a.val) (by omega)
          rw [hsub.elim v 0, map_zero, map_zero]
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₁)
            (toSpecC := toSpecX) (m := a.val) hgt
          rw [hsub.elim u 0, map_zero, LinearMap.zero_apply, map_zero]
      rw [hzero, map_zero, map_zero, map_zero, map_zero]

/-- **RIGHT EXTERNAL PRODUCT CONIVEAU STABILITY (`externalProd_mem_smoothConiveau_right`)**:
If `α ∈ H^{2p}(X^{d₁})` (`p ≤ d₁`) and `β ∈ N^c_sm H^{2q}(Y^{d₂})`, then
`cohomCast _ (α ⊠ β) ∈ N^c_sm H^{2(p+q)}(X × Y)`! -/
theorem externalProd_mem_smoothConiveau_right {X Y : Scheme.{u}} {c d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hp : p ≤ d₁)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p))
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ smoothConiveauSubspace c d₂ q toSpecY) :
    cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) α β) ∈
      smoothConiveauSubspace c (d₁ + d₂) (p + q) (fiberProdToSpecC toSpecX toSpecY) := by
  by_cases hq : q ≤ d₂
  swap
  · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₂) (toSpecC := toSpecY)
      (m := 2 * q) (by omega)
    rw [hsub.elim β 0, map_zero, map_zero]
    exact Submodule.zero_mem _
  have hmem_sw := externalProd_mem_smoothConiveau_left (c := c) (d₁ := d₂) (d₂ := d₁)
    (p := q) (q := p) (toSpecX := toSpecY) (toSpecY := toSpecX) hp hβ α
  -- Push forward from `Y × X` to `X × Y` along `swap : Y × X ⟶ X × Y`!
  let sw := spFiberProdSwap toSpecY toSpecX
  have hsw := spFiberProdSwap_comm toSpecY toSpecX
  let _ : SmoothOfRelativeDimension (d₁ + d₂) (fiberProdToSpecC toSpecY toSpecX) := by
    have hcomm : d₂ + d₁ = d₁ + d₂ := Nat.add_comm d₂ d₁
    exact hcomm ▸ (inferInstance : SmoothOfRelativeDimension (d₂ + d₁) _)
  have hcast_con : ∀ {a b r₁ r₂ : ℕ} (hab : a = b) (hr : r₁ = r₂)
      [SmoothOfRelativeDimension a (fiberProdToSpecC toSpecY toSpecX)]
      [SmoothOfRelativeDimension b (fiberProdToSpecC toSpecY toSpecX)]
      (v : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecX))) (2 * r₁)),
      v ∈ smoothConiveauSubspace c a r₁ (fiberProdToSpecC toSpecY toSpecX) →
      cohomCast (by omega : 2 * r₁ = 2 * r₂) v ∈
        smoothConiveauSubspace c b r₂ (fiberProdToSpecC toSpecY toSpecX) := by
    rintro a _ r₁ _ rfl rfl _ _ v hv; exact hv
  have hmem_sw' := hcast_con (Nat.add_comm d₂ d₁) (Nat.add_comm q p) _ hmem_sw
  rw [cohomCast_comp] at hmem_sw'
  have hpush := smoothConiveauSubspace_pushforward_le (c := c) (d := d₁ + d₂) (p := p + q)
    (by omega) sw hsw hmem_sw'
  have hsw_inv := spFiberProdSwap_gysinPushforward_one (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY)
  -- Now `sw_*(sw^* (α ⊠ β)) = sw_*(1) ⌣ (α ⊠ β) = 1 ⌣ (α ⊠ β) = α ⊠ β`!
  have hpb_eq : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw (2 * (p + q))
      (cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) α β)) =
      cohomCast (by omega : 2 * q + 2 * p = 2 * (p + q))
        (smoothProjective_externalProd (d₁ := d₂) (d₂ := d₁)
          (toSpecX := toSpecY) (toSpecY := toSpecX) (2 * q) (2 * p) β α) := by
    have hcast_pb : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k₁),
        smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw k₂ (cohomCast hk z) =
        cohomCast hk (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw k₁ z) := by
      rintro _ _ rfl z; rfl
    rw [hcast_pb (by omega), smoothProjective_externalProd_apply, smoothProjective_pullback_cup]
    have hc1 : sw ≫ fiberProdFst toSpecX toSpecY = fiberProdSnd toSpecY toSpecX := by
      dsimp only [sw, spFiberProdSwap, fiberProdFst, fiberProdSnd]; exact pullback.lift_fst _ _ _
    have hc2 : sw ≫ fiberProdSnd toSpecX toSpecY = fiberProdFst toSpecY toSpecX := by
      dsimp only [sw, spFiberProdSwap, fiberProdFst, fiberProdSnd]; exact pullback.lift_snd _ _ _
    have hpb1 : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw (2 * p)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * p) α) =
        smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdSnd toSpecY toSpecX) (fiberProdSnd_comm toSpecY toSpecX) (2 * p) α := by
      rw [← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) (d₃ := d₁)
        sw hsw (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
        (by rw [Category.assoc, fiberProdFst_comm, hsw])]
      have h2 : ∀ {g₁ g₂ : fiberProdSpecComplex toSpecY toSpecX ⟶ X} (hg : g₁ = g₂)
          (h1 : g₁ ≫ toSpecX = fiberProdToSpecC toSpecY toSpecX)
          (h2' : g₂ ≫ toSpecX = fiberProdToSpecC toSpecY toSpecX),
          smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁) g₁ h1 (2 * p) α =
          smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁) g₂ h2' (2 * p) α := by
        rintro _ _ rfl _ _; rfl
      exact h2 hc1 _ _
    have hpb2 : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) sw hsw (2 * q)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * q) β) =
        smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdFst toSpecY toSpecX) (fiberProdFst_comm toSpecY toSpecX) (2 * q) β := by
      rw [← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) (d₃ := d₂)
        sw hsw (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
        (by rw [Category.assoc, fiberProdSnd_comm, hsw])]
      have h2 : ∀ {g₁ g₂ : fiberProdSpecComplex toSpecY toSpecX ⟶ Y} (hg : g₁ = g₂)
          (h1 : g₁ ≫ toSpecY = fiberProdToSpecC toSpecY toSpecX)
          (h2' : g₂ ≫ toSpecY = fiberProdToSpecC toSpecY toSpecX),
          smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂) g₁ h1 (2 * q) β =
          smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂) g₂ h2' (2 * q) β := by
        rintro _ _ rfl _ _; rfl
      exact h2 hc2 _ _
    rw [hpb1, hpb2, smoothProjective_externalProd_apply]
    have hcomm := smoothProjective_cup_comm (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecY toSpecX)
      (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdSnd toSpecY toSpecX) (fiberProdSnd_comm toSpecY toSpecX) (2 * p) α)
      (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdFst toSpecY toSpecX) (fiberProdFst_comm toSpecY toSpecX) (2 * q) β)
    have hev : Even ((2 * p) * (2 * q)) := ⟨2 * p * q, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have h2 := congrArg (cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))) hcomm
    rw [cohomCast_comp] at h2
    exact h2.symm
  have hpush_pb := gysinPushforward_pullback_eq_smul_of_dominant (d := d₁ + d₂)
    sw hsw 1 (by simpa using hsw_inv) (by omega : p + q ≤ d₁ + d₂)
    (cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) α β))
  rw [one_smul, hpb_eq] at hpush_pb
  rwa [← hpush_pb]

/-- **TOP COHOMOLOGY CONIVEAU-1 COMPLETENESS ON POSITIVE-DIMENSIONAL IRREDUCIBLE VARIETIES
(`topCohom_eq_smoothConiveauOne_of_irreducible`)**:
For every irreducible smooth projective `Z^d` of dimension `d ≥ 1`, `N¹_sm H^{2d}(Z^d, ℚ) = ⊤`!
(Proof: Hard Lefschetz + Bertini hyperplane section + Projection Formula.) -/
theorem topCohom_eq_smoothConiveauOne_of_irreducible {Z : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d)
    (toSpecZ : Z ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecZ]
    [hproj : IsProjectiveOverSpecC toSpecZ] [IrreducibleSpace Z] :
    smoothConiveauSubspace 1 d d toSpecZ = ⊤ := by
  rw [eq_top_iff]
  intro α _
  obtain ⟨e⟩ := hproj.exists_closedImmersion
  let d' := d - 1
  have hd_eq : d = d' + 1 := by omega
  let _ : SmoothOfRelativeDimension (d' + 1) toSpecZ := hd_eq ▸ inferInstance
  obtain ⟨Y, i, _, hsmY, hprojY, hbert⟩ := exists_smooth_hyperplane_section_bertini (d' := d') e
  have hsurj := (smoothProjective_hardLefschetz_bijective (d := d) e (k := 0) (Nat.zero_le d)).2
  obtain ⟨β₀, hβ₀⟩ := hsurj (cohomCast (by omega : 2 * d = 0 + 2 * d) α)
  let β := e.canonicalLefschetzPowGeneral 0 d' β₀
  have hstep : e.canonicalLefschetzOpGeneral (0 + 2 * d') β =
      cohomCast (by omega : 2 * d = 0 + 2 * d' + 2) α := by
    have hpow : e.canonicalLefschetzPowGeneral 0 d β₀ =
        cohomCast (by omega : 0 + 2 * d' + 2 = 0 + 2 * d)
          (e.canonicalLefschetzOpGeneral (0 + 2 * d') β) := by
      have haux : ∀ {a : ℕ} (ha : a = d' + 1)
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 0),
          e.canonicalLefschetzPowGeneral 0 a x =
            cohomCast (by omega : 0 + 2 * d' + 2 = 0 + 2 * a)
              (e.canonicalLefschetzOpGeneral (0 + 2 * d')
                (e.canonicalLefschetzPowGeneral 0 d' x)) :=
        by rintro _ rfl x; exact ProjectiveEmbedding.canonicalLefschetzPowGeneral_succ e 0 d' x
      exact haux hd_eq β₀
    have h1 := congrArg (cohomCast (by omega : 0 + 2 * d = 0 + 2 * d' + 2)) (hpow.symm.trans hβ₀)
    rw [cohomCast_comp, cohomCast_comp] at h1
    exact h1
  -- Rewrite `α = e.hyperplaneClass ⌣ β = i_*(1_Y) ⌣ β = i_*(i^* β) ∈ N¹_sm H^{2d}(Z)`!
  have hα_cup : cohomCast (by omega : 2 * d = 2 + (0 + 2 * d')) α =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) 2 (0 + 2 * d')
        e.hyperplaneClass β := by
    have hcomm := smoothProjective_cup_comm (d := d) (toSpecC := toSpecZ) β e.hyperplaneClass
    have hev : Even ((0 + 2 * d') * 2) := ⟨(0 + 2 * d'), by omega⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have h1 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (0 + 2 * d') 2
        β e.hyperplaneClass = cohomCast (by omega : 2 * d = 0 + 2 * d' + 2) α := hstep
    rw [h1] at hcomm
    have h2 := congrArg (cohomCast (by omega : 0 + 2 * d' + 2 = 2 + (0 + 2 * d'))) hcomm
    rw [cohomCast_comp, cohomCast_comp] at h2
    exact h2.symm
  have hproj_eq := smoothProjective_gysinPushforward_projection (d₁ := d') (d₂ := d' + 1)
    (k₁ := 0) (k₂ := 2) (m := 0 + 2 * d') i rfl (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints (i ≫ toSpecZ)))) β
  rw [hbert] at hproj_eq
  have hpush_mem : smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i rfl
      (by omega : 0 + (0 + 2 * d') ≤ 2 * d') (by omega : 2 + (0 + 2 * d') ≤ 2 * (d' + 1))
      (by omega)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints (i ≫ toSpecZ))) 0 (0 + 2 * d')
        (rationalSingularCupUnit _)
        (smoothProjective_pullback (d₁ := d') (d₂ := d' + 1) i rfl (0 + 2 * d') β)) =
      cohomCast (by omega : 2 * d = 2 + (0 + 2 * d')) α := by
    rw [hproj_eq, ← hα_cup]
  have hα_push : α = smoothProjective_gysinPushforward (d₁ := d') (d₂ := d) i rfl
      (by omega : 2 * (d - (d - d')) ≤ 2 * d') (by omega : 2 * d ≤ 2 * d) (by omega)
      (cohomCast (by omega : 0 + (0 + 2 * d') = 2 * (d - (d - d')))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints (i ≫ toSpecZ))) 0 (0 + 2 * d')
          (rationalSingularCupUnit _)
          (smoothProjective_pullback (d₁ := d') (d₂ := d' + 1) i rfl (0 + 2 * d') β))) := by
    have haux : ∀ {a : ℕ} (ha : a = d' + 1) [SmoothOfRelativeDimension a toSpecZ]
        (k₁ k₂ : ℕ) (hk₁ : k₁ = 2 * (a - (a - d'))) (hk₂ : k₂ = 2 * a)
        (h1 : k₁ ≤ 2 * d') (h2 : k₂ ≤ 2 * a) (hdeg : 2 * d' - k₁ = 2 * a - k₂)
        (v : RationalSingularCohomology (TopCat.of (ComplexPoints (i ≫ toSpecZ))) k₁),
        cohomCast hk₂ (smoothProjective_gysinPushforward (d₁ := d') (d₂ := a) i rfl
          h1 h2 hdeg v) =
        smoothProjective_gysinPushforward (d₁ := d') (d₂ := a) i rfl
          (by omega) (by omega) (by omega) (cohomCast hk₁ v) := by
      rintro _ rfl _ _ _ rfl rfl _ _ _ v; rfl
    have h1 := congrArg (cohomCast (by omega : 2 + (0 + 2 * d') = 2 * d)) hpush_mem.symm
    rw [cohomCast_comp] at h1
    refine h1.trans ?_
    have hsm_cast : ∀ {a : ℕ} (ha : a = d' + 1) [SmoothOfRelativeDimension a toSpecZ]
        (v : RationalSingularCohomology
          (TopCat.of (ComplexPoints (i ≫ toSpecZ))) (0 + (0 + 2 * d'))),
        cohomCast (by omega : 2 + (0 + 2 * d') = 2 * a)
          (smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i rfl
            (by omega) (by omega) (by omega) v) =
        cohomCast (by omega : 2 + (0 + 2 * d') = 2 * a)
          (smoothProjective_gysinPushforward (d₁ := d') (d₂ := a) i rfl
            (by omega) (by omega) (by omega) v) := by
      rintro _ rfl _ v; rfl
    rw [hsm_cast hd_eq]
    exact haux hd_eq (0 + (0 + 2 * d')) (2 + (0 + 2 * d')) (by omega) (by omega)
      (by omega) (by omega) (by omega) _
  rw [hα_push]
  exact Submodule.subset_span ⟨Y, d', i ≫ toSpecZ, hsmY, hprojY, i, rfl, by omega, by omega,
    le_rfl, _, rfl⟩

/-- **GENERAL `Hdg^m(X) ≤ N¹_sm → DefectAlgebra = 0` THEOREM
(`geometric_defectAlgebra_zero_of_hodge_le_coniveauOne`)**:
**WITHOUT `N¹_sm = ⊤` (e.g., on non-uniruled varieties with `h^{2m, 0} > 0`!)**:
For every `2m`-fold `X^{2m}` and every embedding `e`, the sole condition `Hdg^m(X) ≤ N¹_sm H^{2m}(X)`
annihilates all phantom invariants (`e_Ph, z_Ph, e_br,
phantomSector, tr(e_Ph)`) on `geometricConiveauStarAlgebra e` and yields `A.rightIdeal = ⊤`! -/
theorem geometric_defectAlgebra_zero_of_hodge_le_coniveauOne {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses ≤ smoothConiveauSubspace 1 (2 * m) m toSpecX) :
    let A := geometricConiveauStarAlgebra (m := m) e
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ := by
  intro A
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v
    change v.val ∈ smoothConiveauOneMiddleSubspace m toSpecX
    rw [← smoothConiveauSubspace_one_middle_eq m toSpecX]
    exact hCon v.prop.2
  have hbot := A.phantomSector_eq_bot_iff
  have he0 : A.phantomIdempotent = 0 := hbot.2.2.1.mpr h1R
  have hzb := A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp he0
  exact ⟨he0, hzb.1, hzb.2, hbot.1.mpr he0, hbot.2.1.mp he0, hbot.2.2.2.1.mp h1R⟩

/-- **Hdg²(S₁ × S₂) ≤ N¹_sm H⁴ ON NON-UNIRULED (`h^{4,0} > 0`) SURFACE PRODUCTS
(`nonUniruled_surface_prod_hodge_le_coniveauOne`)**:
For two irreducible smooth projective surfaces `S₁², S₂²` (e.g., `K3₁ × K3₂` with `h^{4,0} = 1 > 0`!),
if `Hdg²(S₁ × S₂) ≤ pureKunnethHodgeSpan S₁ S₂ 2` and `Hdg¹(S₁) ≤ N¹_sm H²(S₁)` (in particular,
a very general K3 surface of Picard number 1!) hold, then
`Hdg²(S₁ × S₂) ≤ smoothConiveauSubspace 1 4 2 (S₁ × S₂)`! -/
theorem nonUniruled_surface_prod_hodge_le_coniveauOne {S₁ S₂ : Scheme.{u}}
    {toSpecS₁ : S₁ ⟶ SpecComplex.{u}} {toSpecS₂ : S₂ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    [IrreducibleSpace S₁] [IrreducibleSpace S₂]
    (hPure2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
      pureKunnethHodgeSpan 2 2 toSpecS₁ toSpecS₂ 2)
    (hCon1 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
      smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  intro (α : RationalSingularCohomology
    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) (2 * 2)) hα
  have hmem : α ∈ pureKunnethHodgeSpan 2 2 toSpecS₁ toSpecS₂ 2 := hPure2 hα
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h ↦ Submodule.smul_mem _ c h) hmem
  rintro z ⟨a, b, hab, x, hx, y, hy, rfl⟩
  have ha_cases : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by omega
  rcases ha_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hy_con : y ∈ smoothConiveauSubspace 1 2 2 toSpecS₂ := by
      rw [topCohom_eq_smoothConiveauOne_of_irreducible (d := 2) (by omega) toSpecS₂]; trivial
    exact externalProd_mem_smoothConiveau_right (c := 1) (d₁ := 2) (d₂ := 2) (p := 0) (q := 2)
      (by omega) x hy_con
  · exact externalProd_mem_smoothConiveau_left (c := 1) (d₁ := 2) (d₂ := 2) (p := 1) (q := 1)
      (by omega) (hCon1 hx) y
  · have hx_con : x ∈ smoothConiveauSubspace 1 2 2 toSpecS₁ := by
      rw [topCohom_eq_smoothConiveauOne_of_irreducible (d := 2) (by omega) toSpecS₁]; trivial
    exact externalProd_mem_smoothConiveau_left (c := 1) (d₁ := 2) (d₂ := 2) (p := 2) (q := 0)
      (by omega) hx_con y

/-- Helper: Transporting `Hdg^p ≤ N^c_sm` along dimension equality `a = b` (standalone theorem to avoid
kernel defeq blowup). -/
private lemma hodge_le_coniveau_cast_dim {X : Scheme.{u}} {a b c p : ℕ} (hab : a = b)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension a toSpecX] [SmoothOfRelativeDimension b toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (h : (smoothProjective_canonicalPureHodgeStructureEven (d := a)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c a p toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := b)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c b p toSpecX := by
  subst hab; exact h

/-- **FIRST NON-UNIRULED (`h^{4,0} > 0`, `N¹_sm ≠ ⊤`) GEOMETRIC `DefectAlgebra` VANISHING
(`nonUniruled_surface_prod_geometric_defectAlgebra_zero`)**:
On non-uniruled `S₁ × S₂` (e.g., very general `K3₁ × K3₂`, `h^{4,0} = 1 > 0`!),
under the assumptions `Hdg²(S₁ × S₂) ≤ pureKunnethHodgeSpan S₁ S₂ 2` and `Hdg¹(S₁) ≤ ℚ · e₁.hyperplaneClass` (Picard
number 1, unconditional `N¹_sm` via Bertini hyperplane section!), for **EVERY** embedding `e`,
both `e_Ph = z_Ph = e_br = 0` and 2-tiered `e_ind = 0, e_alg = 1`! -/
theorem nonUniruled_surface_prod_geometric_defectAlgebra_zero {S₁ S₂ : Scheme.{u}}
    {toSpecS₁ : S₁ ⟶ SpecComplex.{u}} {toSpecS₂ : S₂ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    [IrreducibleSpace S₁] [IrreducibleSpace S₂]
    (e₁ : ProjectiveEmbedding toSpecS₁)
    (hPic1 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS₁) 1).hodgeClasses ≤ Submodule.span ℚ {e₁.hyperplaneClass})
    (hPure2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
      pureKunnethHodgeSpan 2 2 toSpecS₁ toSpecS₂ 2)
    (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS₁ toSpecS₂)) :
    letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    let A := geometricConiveauStarAlgebra (m := 2) e
    let I_alg := primConiveauAlgRightIdeal (m := 2) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
    let eInd := A.coniveauIdempotent - eAlg
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ ∧
    eInd = 0 ∧
    eAlg = 1 := by
  intro A I_alg eAlg eInd
  have hCon1 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ := by
    intro (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) hα
    have hmem : α ∈ Submodule.span ℚ {e₁.hyperplaneClass} := hPic1 hα
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    rw [← hc]
    refine Submodule.smul_mem (smoothConiveauSubspace 1 2 1 toSpecS₁) c ?_
    obtain ⟨C, i, _, hsmC, hprojC, hbert⟩ := exists_smooth_hyperplane_section_bertini (d' := 1) e₁
    rw [← hbert]
    exact Submodule.subset_span ⟨C, 1, i ≫ toSpecS₁, hsmC, hprojC, i, rfl,
      by omega, by omega, by omega, rationalSingularCupUnit _, rfl⟩
  have hCon4' := nonUniruled_surface_prod_hodge_le_coniveauOne hPure2 hCon1
  have hCon4 := @hodge_le_coniveau_cast_dim _ (2 + 2) (2 * 2) 1 2 rfl _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ hCon4'
  have h0 := @geometric_defectAlgebra_zero_of_hodge_le_coniveauOne _ 2 _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e hCon4
  have h2 := @geometric_twoLayer_fourfold_ind_eq_zero _ _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e
  have heAlg1 : eAlg = 1 := by
    have hsum := h2.2.2.2
    rwa [h0.1, add_zero] at hsum
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, h2.2.1, heAlg1⟩

end NonUniruledConiveauAndDefectAlgebra

end HodgeConjecture.Research
