/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.SurfaceProductTranscendentalClayHodge
public import HodgeConjecture.Research.EllipticFourthPowerClayHodge
public import HodgeConjecture.Research.FivefoldBirationalAndHigherBlowupInvariance
public import HodgeConjecture.Research.NonUniruledProductAndAllDimProjClayHodge

/-!
# Phase 46D — Hodge–Tate Closure Monoid, Non-Uniruled 5/6-Fold Families & All-Dimensional Blowups

This module proves four new closure layers on the project's **SOLE OFFICIAL** zero-free-field
`ClayMillenniumHodgeConjecture` target with zero new `structure`s (`0 sorry`, `0 admit`, `0` custom
`axiom`s, `0 opaque`s):

1. **Hodge–Tate Closure Monoid (`IsHodgeTateVariety`, `Prop`)**:
   - Closed under `ℙ^r`, `b₁ = p_g = 0` surfaces (Enriques, Del Pezzo, Godeaux, rational surfaces),
     arbitrary finite products `X × Y`, and Manin blowups along Hodge–Tate centers.
   - Universal bidirectional equivalence for every nonempty Hodge–Tate `T^{d_T}`:
     `HC(d_X, X) ↔ HC(d_X + d_T, X × T)` and `HC(d_Y, Y) ↔ HC(d_T + d_Y, T × Y)`!
2. **Unconditional Non-Uniruled 5-Fold and 6-Fold Families**:
   - `S_HT × Y³`: Every Hodge–Tate surface × **EVERY** smooth projective 3-fold (including all
     Calabi–Yau 3-folds `h^{3,0} = 1` and all Abelian 3-folds!) + `SmoothBlowupChain5` closure!
   - `S_HT × X⁴`: Every Hodge–Tate surface × every Clay-Hodge 4-fold — in particular, unconditional
     full 6-fold Clay Hodge for `S_HT × E⁴` (every elliptic curve `E`), `S_HT × (S × S)` (generic &
     CM `K3 × K3`), `S_HT × (S₁ × S₂)` (`p_g = 0`, arbitrary `b₁`), and `S_HT × (C × Y³)` (`b₃ = 0`)!
3. **All-Dimensional Birational Blowup Chain (`SmoothBlowupChainGeneral`)**:
   - Finite blowup/blowdown zigzag chains whose centers satisfy `SatisfiesClayHodgeConjecture`
     preserve the full Clay Hodge Conjecture in all dimensions `d : ℕ`!
4. **Concrete Zero-Assumption Multi-Factor 5- and 6-Fold Witnesses**:
   - `(ℙ² × ℙ¹) × X₄²` (`d = 5`), `(ℙ² × ℙ²) × X₄²` (`d = 6`), `X₄² × (ℙ¹ × (ℙ¹ × ℙ¹))` (`d = 5`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open scoped TensorProduct BigOperators DirectSum

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Hodge–Tate Closure Monoid (`IsHodgeTateVariety`) ===

section HodgeTateMonoid

/-- Helper: Transport of `SatisfiesClayHodgeConjecture` between equal dimensions (`d₁ = d₂`). -/
private lemma ht_cast_clayHodge {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecX] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h1 : SmoothOfRelativeDimension d₁ toSpecX)
    (h2 : SmoothOfRelativeDimension d₂ toSpecX) :
    @SatisfiesClayHodgeConjecture _ d₁ toSpecX h1 _ ↔
      @SatisfiesClayHodgeConjecture _ d₂ toSpecX h2 _ := by
  subst hd
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  exact Iff.rfl

/-- Helper: Transport of `hodgeClasses` between equal dimensions (`d₁ = d₂`). -/
private lemma ht_cast_hodgeClasses {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecX] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h1 : SmoothOfRelativeDimension d₁ toSpecX)
    (h2 : SmoothOfRelativeDimension d₂ toSpecX) (p : ℕ) :
    (@smoothProjective_canonicalPureHodgeStructureEven _ d₁ toSpecX h1 _ p).hodgeClasses =
      (@smoothProjective_canonicalPureHodgeStructureEven _ d₂ toSpecX h2 _ p).hodgeClasses := by
  subst hd
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  rfl

/-- Helper: For any smooth projective `X^d`, `H^{r, k - r}(X) = ⊥` when `r < 0` or `r > k`. -/
private lemma ht_hodgePiece_eq_bot_of_out {X : Scheme.{u}} {d k : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    {r : ℤ} (hr : r < 0 ∨ (k : ℤ) < r) :
    (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) k).hodgePiece r =
      ⊥ := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) k
  have hneg : ∀ s : ℤ, s < 0 → V.hodgePiece s = ⊥ := fun s hs ↦ by
    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ s by omega, ↓reduceIte]
    rfl
  rcases hr with hlt | hgt
  · exact hneg r hlt
  · rw [Submodule.eq_bot_iff]
    intro z hz
    have hzc : complexificationConj V.carrier z ∈ V.hodgePiece ((k : ℤ) - r) :=
      V.hodgeSymmetry r z hz
    rw [hneg ((k : ℤ) - r) (by omega), Submodule.mem_bot] at hzc
    have h1 := congrArg (complexificationConj V.carrier) hzc
    rwa [complexificationConj_involutive, map_zero] at h1

/-- Helper: `Hdg⁰(X) = ⊤` on any smooth projective `X^d`. -/
private lemma ht_hodgeClasses_zero_eq_top {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX] :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 0).hodgeClasses = ⊤ := by
  rw [eq_top_iff]; intro α _
  let H0 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) 0
  have htop : H0.hodgePiece 0 = ⊤ := by
    have h := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      H0.isInternal).2
    rw [eq_top_iff, ← h]
    refine iSup_le fun r ↦ ?_
    by_cases hr : r = 0
    · subst hr; exact le_rfl
    · rw [ht_hodgePiece_eq_bot_of_out (d := d) (k := 0) toSpecX (by omega)]; exact bot_le
  change complexificationMap H0.carrier α ∈ H0.hodgePiece 0
  rw [htop]; trivial

/-- Helper: `Hdg^d(X) = ⊤` in the top degree on any smooth projective `X^d`. -/
private lemma ht_hodgeClasses_top_eq_top {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX] :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) d).hodgeClasses = ⊤ := by
  rw [eq_top_iff]; intro α _
  let Hd := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) (2 * d)
  have htop : Hd.hodgePiece (d : ℤ) = ⊤ := by
    have h := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      Hd.isInternal).2
    rw [eq_top_iff, ← h]
    refine iSup_le fun r ↦ ?_
    by_cases hr : r = (d : ℤ)
    · subst hr; exact le_rfl
    · by_cases hout : r < 0 ∨ ((2 * d : ℕ) : ℤ) < r
      · rw [ht_hodgePiece_eq_bot_of_out (d := d) (k := 2 * d) toSpecX hout]; exact bot_le
      · by_cases hgt : (d : ℤ) < r
        · have hnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
          have hbot : Hd.hodgePiece (r.toNat : ℤ) = ⊥ :=
            smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d) (k := 2 * d)
              (toSpecZ := toSpecX) (r := r.toNat) (Or.inl (by omega))
          rw [hnat] at hbot
          rw [hbot]; exact bot_le
        · have hbot : Hd.hodgePiece r = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro z hz
            have hsym : complexificationConj Hd.carrier z ∈ Hd.hodgePiece ((2 * d : ℤ) - r) :=
              Hd.hodgeSymmetry r z hz
            have hnat : (((2 * d : ℤ) - r).toNat : ℤ) = (2 * d : ℤ) - r :=
              Int.toNat_of_nonneg (by omega)
            have hbot' : Hd.hodgePiece ((((2 * d : ℤ) - r).toNat : ℤ)) = ⊥ :=
              smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d) (k := 2 * d)
                (toSpecZ := toSpecX) (r := ((2 * d : ℤ) - r).toNat) (Or.inl (by omega))
            rw [hnat] at hbot'
            rw [hbot', Submodule.mem_bot] at hsym
            have hz0 := congrArg (complexificationConj Hd.carrier) hsym
            rwa [complexificationConj_involutive, map_zero] at hz0
          rw [hbot]; exact bot_le
  change complexificationMap Hd.carrier α ∈ Hd.hodgePiece (d : ℤ)
  rw [htop]; trivial

/-- **HODGE–TATE VARIETY PREDICATE (`IsHodgeTateVariety`, `0` new `structure`s)**:
A smooth projective `X^d / Spec ℂ` is **Hodge–Tate** when it satisfies these three conditions:
1. All odd-degree rational cohomologies vanish (`∀ m, Subsingleton H^{2m+1}(X)`),
2. All even-degree cohomologies are pure `(q, q)`-Hodge classes (`∀ q, Hdg^q(X) = ⊤`),
3. The official full `SatisfiesClayHodgeConjecture d toSpecX` holds. -/
def IsHodgeTateVariety (X : Scheme.{u}) (d : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX] : Prop :=
  (∀ m : ℕ, Subsingleton
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m + 1))) ∧
  (∀ q : ℕ, (smoothProjective_canonicalPureHodgeStructureEven (d := d)
    (toSpecC := toSpecX) q).hodgeClasses = ⊤) ∧
  SatisfiesClayHodgeConjecture d toSpecX

/-- Helper: Transport of `IsHodgeTateVariety` between equal dimensions (`d₁ = d₂`). -/
private lemma ht_cast_isHodgeTate {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecX] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h1 : SmoothOfRelativeDimension d₁ toSpecX)
    (h2 : SmoothOfRelativeDimension d₂ toSpecX) :
    @IsHodgeTateVariety X d₁ toSpecX h1 _ ↔ @IsHodgeTateVariety X d₂ toSpecX h2 _ := by
  subst hd
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  exact Iff.rfl

/-- **PROJECTIVE SPACE HODGE–TATE MEMBERSHIP (`isHodgeTateVariety_projSpace`)**:
For every `r : ℕ`, `ℙ^r_ℂ` unconditionally satisfies `IsHodgeTateVariety`. -/
theorem isHodgeTateVariety_projSpace (r : ℕ) :
    IsHodgeTateVariety (ProjSpaceComplex.{u} r) r (projSpaceToSpecC.{u} r) :=
  ⟨projSpace_hodgeTate_odd_subsingleton.{u} r,
   projSpace_hodgeTate_even_hodgeClasses_eq_top.{u} r,
   projSpace_clayHodge_unconditional.{u} r⟩

/-- **`b₁ = p_g = 0` SURFACES HODGE–TATE MEMBERSHIP (`isHodgeTateVariety_surface_of_b1_pg_zero`)**:
**EVERY** smooth projective surface `S²` satisfying `Subsingleton H¹(S)` (`b₁ = 0`) and
`H^{2, 0}(S) = ⊥` (`p_g = 0`) (Enriques, Del Pezzo, Godeaux, rational surfaces!) unconditionally
satisfies `IsHodgeTateVariety S 2 toSpecS`! -/
theorem isHodgeTateVariety_surface_of_b1_pg_zero {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]
    (hb1 : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 1))
    (h20 : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2 = ⊥) :
    IsHodgeTateVariety S 2 toSpecS := by
  refine ⟨?_, ?_, clayHodgeConjecture_of_dim_le_three_unconditional 2 toSpecS (by omega)⟩
  · intro m
    match m with
    | 0 => exact hb1
    | 1 =>
      obtain ⟨e⟩ := hprojS.exists_closedImmersion
      have hbij := smoothProjective_hardLefschetz_bijective (d := 2) e (k := 1) (by omega)
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨x', rfl⟩ := hbij.2 x
      obtain ⟨y', rfl⟩ := hbij.2 y
      rw [hb1.elim x' y']
    | m' + 2 =>
      exact smoothProjective_cohomology_subsingleton_of_gt (d := 2) (toSpecC := toSpecS)
        (m := 2 * (m' + 2) + 1) (by omega)
  · intro q
    match q with
    | 0 => exact ht_hodgeClasses_zero_eq_top toSpecS
    | 1 => exact (surface_transcendental_eq_bot_of_hodgePiece_2_0_eq_bot toSpecS h20).1
    | 2 => exact ht_hodgeClasses_top_eq_top toSpecS
    | q' + 3 =>
      rw [eq_top_iff]; intro α _
      have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2) (toSpecC := toSpecS)
        (m := 2 * (q' + 3)) (by omega)
      rw [hsub.elim α 0]
      exact Submodule.zero_mem _

/-- **HODGE–TATE PRODUCT CLOSURE (`isHodgeTateVariety_prod`)**:
If `X^{d₁}` and `Y^{d₂}` are Hodge–Tate, then `X × Y` is also a `(d₁ + d₂)`-dimensional
Hodge–Tate variety!
(Arbitrary finite products `ℙ^{r₁} × … × ℙ^{r_k}`, `S_HT × ℙ^r`, `S_{HT,1} × S_{HT,2}`!) -/
theorem isHodgeTateVariety_prod {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hX : IsHodgeTateVariety X d₁ toSpecX)
    (hY : IsHodgeTateVariety Y d₂ toSpecY) :
    IsHodgeTateVariety (fiberProdSpecComplex toSpecX toSpecY) (d₁ + d₂)
      (fiberProdToSpecC toSpecX toSpecY) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  have hHC : SatisfiesClayHodgeConjecture (d₁ + d₂) toSpecXY :=
    hodgeTate_prod_clayHodge_of_base hY.1 hY.2.1 hX.2.2 hY.2.2
  refine ⟨?_, ?_, hHC⟩
  · intro m
    refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY))
        (2 * m + 1), z = 0 by rw [h0 x, h0 y]
    intro z
    rw [kunneth_decomp_sum (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY (2 * m + 1) z]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    generalize (smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * m + 1)).symm z a = t
    by_cases ha : a.val % 2 = 1
    · have hsub : Subsingleton
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val) := by
        have haux : ∀ {n : ℕ}, 2 * (a.val / 2) + 1 = n →
            Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) n) := by
          rintro _ rfl; exact hX.1 (a.val / 2)
        exact haux (by omega)
      have ht0 : t = 0 := by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => rw [h₁, h₂, add_zero]
        | tmul u v => rw [hsub.elim u 0, TensorProduct.zero_tmul]
      rw [ht0, map_zero]
    · have hsub : Subsingleton
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * m + 1 - a.val)) := by
        have haux : ∀ {n : ℕ}, 2 * ((2 * m + 1 - a.val) / 2) + 1 = n →
            Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) n) := by
          rintro _ rfl; exact hY.1 ((2 * m + 1 - a.val) / 2)
        exact haux (by omega)
      have ht0 : t = 0 := by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => rw [h₁, h₂, add_zero]
        | tmul u v => rw [hsub.elim v 0, TensorProduct.tmul_zero]
      rw [ht0, map_zero]
  · intro q
    rw [eq_top_iff]; intro α _
    rw [kunneth_decomp_sum (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY (2 * q) α]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    generalize (smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * q)).symm α a = t
    by_cases ha : a.val % 2 = 0
    · let a₀ : ℕ := a.val / 2
      let b₀ : ℕ := (2 * q - a.val) / 2
      have ha_eq : a.val = 2 * a₀ := by omega
      have hb_eq : 2 * q - a.val = 2 * b₀ := by omega
      have hab : a₀ + b₀ = q := by omega
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul u v =>
        have hmem_alg : kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY (2 * q) a
            (u ⊗ₜ[ℚ] v) ∈ canonicalAlgebraicClasses (d₁ + d₂) toSpecXY q := by
          have haux : ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ = 2 * a₀) (hm₂ : m₂ = 2 * b₀)
              (hsum : m₁ + m₂ = 2 * q) (hsum' : 2 * a₀ + 2 * b₀ = 2 * (a₀ + b₀))
              (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
              (v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₂),
              cohomCast hsum (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ m₂ u' v') ∈
                canonicalAlgebraicClasses (d₁ + d₂) toSpecXY q := by
            rintro _ _ rfl rfl hsum hsum' u' v'
            have hu_alg : u' ∈ canonicalAlgebraicClasses d₁ toSpecX a₀ :=
              hX.2.2 a₀ u' (by rw [hX.2.1 a₀]; trivial)
            have hv_alg : v' ∈ canonicalAlgebraicClasses d₂ toSpecY b₀ :=
              hY.2.2 b₀ v' (by rw [hY.2.1 b₀]; trivial)
            have hex := externalProd_mem_canonicalAlgebraicClasses (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) (p := a₀) (q := b₀) hu_alg hv_alg
            have hq : ∀ {r : ℕ} (hr : a₀ + b₀ = r) (hs : 2 * a₀ + 2 * b₀ = 2 * r)
                (h1 : 2 * a₀ + 2 * b₀ = 2 * (a₀ + b₀)),
                cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * a₀) (2 * b₀) u' v') ∈
                  canonicalAlgebraicClasses (d₁ + d₂) toSpecXY (a₀ + b₀) →
                cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * a₀) (2 * b₀) u' v') ∈
                  canonicalAlgebraicClasses (d₁ + d₂) toSpecXY r := by
              rintro _ rfl _ _ h; exact h
            exact hq hab hsum hsum' hex
          dsimp only [kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [TensorProduct.lift.tmul, cohomCastEquiv_apply]
          exact haux ha_eq hb_eq (by omega) (by omega) u v
        exact canonicalAlgebraicClasses_le_hodgeClasses (d₁ + d₂) toSpecXY q hmem_alg
    · have hsub : Subsingleton
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val) := by
        have haux : ∀ {n : ℕ}, 2 * (a.val / 2) + 1 = n →
            Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) n) := by
          rintro _ rfl; exact hX.1 (a.val / 2)
        exact haux (by omega)
      have ht0 : t = 0 := by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => rw [h₁, h₂, add_zero]
        | tmul u v => rw [hsub.elim u 0, TensorProduct.zero_tmul]
      rw [ht0, map_zero]
      exact Submodule.zero_mem _

/-- **MANIN CENTER-BLOWUP ODD-DEGREE EXCEPTIONAL SUBSPACE (`centerBlowupOddExceptionalSpan`)**:
The `ℚ`-subspace arising via Manin correspondences `H^{2j+1}(Z) → H^{2m+1}(X̃)` from blowup
centers (`d_Z + 2 ≤ d`) satisfying condition `P` (`0` new `structure`s). -/
def centerBlowupOddExceptionalSpan {Xt : Scheme.{u}} (d m : ℕ)
    (toSpecXt : Xt ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecXt]
    [IsProjectiveOverSpecC toSpecXt]
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop) :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * m + 1)) :=
  Submodule.span ℚ
    (Set.ofPred fun β ↦
      ∃ (Z : Scheme.{u}) (d_Z j : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Z toSpecZ) (_ : IsProjectiveOverSpecC toSpecZ)
        (_ : d_Z + 2 ≤ d) (_ : j < m) (_ : P Z d_Z toSpecZ)
        (T : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * j + 1) →ₗ[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * m + 1)),
        β ∈ LinearMap.range T)

/-- **HODGE–TATE CENTERED BLOWUP CLOSURE (`isHodgeTateVariety_blowup_of_hodgeTate_center`)**:
The Manin blowup `π : X̃^d ⟶ X^d` of a Hodge–Tate variety `X^d` along Hodge–Tate centers
(with both even- and odd-degree Manin center decomposition) is again **Hodge–Tate**! -/
theorem isHodgeTateVariety_blowup_of_hodgeTate_center {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinCenterBlowupCohomology (d := d) π hπ IsHodgeTateVariety)
    (hOddManin : ∀ (m : ℕ) (hm : 2 * m + 1 ≤ 2 * d)
      (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * m + 1)),
      α - smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * m + 1)
          (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ hm hm rfl α) ∈
        centerBlowupOddExceptionalSpan d m toSpecXt IsHodgeTateVariety)
    (hPull : ∀ p ≤ d, ∀ β ∈ canonicalAlgebraicClasses d toSpecX p,
      smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p) β ∈
        canonicalAlgebraicClasses d toSpecXt p ⊔
          centerBlowupExceptionalSpan d p toSpecXt IsHodgeTateVariety)
    (hX : IsHodgeTateVariety X d toSpecX) :
    IsHodgeTateVariety Xt d toSpecXt := by
  have hHC : SatisfiesClayHodgeConjecture d toSpecXt :=
    general_clayHodge_blowup_backward_of_center_clayHodge π hπ IsHodgeTateVariety hManin hPull
      (fun _ _ _ _ _ _ hZ ↦ hZ.2.2) hX.2.2
  refine ⟨?_, ?_, hHC⟩
  · intro m
    by_cases hm : 2 * m + 1 ≤ 2 * d
    · have hspan_bot : centerBlowupOddExceptionalSpan d m toSpecXt IsHodgeTateVariety = ⊥ := by
        rw [eq_bot_iff, centerBlowupOddExceptionalSpan, Submodule.span_le]
        rintro β ⟨Z, d_Z, j, toSpecZ, _, _, _, _, hPZ, T, γ, rfl⟩
        rw [(hPZ.1 j).elim γ 0, map_zero]
        exact Submodule.zero_mem _
      refine ⟨fun x y ↦ ?_⟩
      suffices h0 : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt))
          (2 * m + 1), α = 0 by rw [h0 x, h0 y]
      intro α
      have hmem := hOddManin m hm α
      rw [hspan_bot, Submodule.mem_bot] at hmem
      have hpush0 : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ hm hm rfl α = 0 :=
        (hX.1 m).elim _ 0
      rw [hpush0, map_zero, sub_zero] at hmem
      exact hmem
    · exact smoothProjective_cohomology_subsingleton_of_gt (d := d) (toSpecC := toSpecXt)
        (m := 2 * m + 1) (by omega)
  · intro q
    rw [eq_top_iff]
    intro (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * q)) _
    by_cases hq : q ≤ d
    · have hex_le : ∀ β ∈ centerBlowupExceptionalSpan d q toSpecXt IsHodgeTateVariety,
          β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecXt) q).hodgeClasses := by
        intro β hβ
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hβ
        rintro _ ⟨Z, d_Z, q', toSpecZ, _, _, _, _, hPZ, T, hT_shift, _, γ, rfl⟩
        have hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_Z)
            (toSpecC := toSpecZ) q').hodgeClasses := by rw [hPZ.2.1 q']; trivial
        have hshift := hT_shift (q' : ℤ) (complexificationMap _ γ) hγ_hdg
        have hidx : (q' : ℤ) + ((q : ℤ) - (q' : ℤ)) = (q : ℤ) := by ring
        rw [hidx] at hshift
        change complexificationMap _ (T γ) ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecXt) q).hodgePiece (q : ℤ)
        have hbc : complexificationMap _ (T γ) =
            LinearMap.baseChange ℂ T (complexificationMap _ γ) := by
          simp [complexificationMap]
        rw [hbc]
        exact hshift
      have hpb_hdg : smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * q)
          (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
            (by omega : 2 * q ≤ 2 * d) (by omega : 2 * q ≤ 2 * d) rfl α) ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecXt) q).hodgeClasses :=
        smoothProjective_pullback_mem_hodgeClasses (d₁ := d) (d₂ := d) π hπ q
          (by rw [hX.2.1 q]; trivial)
      have hexc_hdg := hex_le _ (hManin.2 q hq α)
      have hsum : α = (α - smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * q)
            (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
              (by omega : 2 * q ≤ 2 * d) (by omega : 2 * q ≤ 2 * d) rfl α)) +
          smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * q)
            (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
              (by omega : 2 * q ≤ 2 * d) (by omega : 2 * q ≤ 2 * d) rfl α) :=
        (sub_add_cancel _ _).symm
      rw [hsum]
      exact Submodule.add_mem _ hexc_hdg hpb_hdg
    · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d) (toSpecC := toSpecXt)
        (m := 2 * q) (by omega)
      rw [hsub.elim α 0]
      exact Submodule.zero_mem _

/-- Helper: On every nonempty Hodge–Tate variety `T^{d_T}`, there exists an algebraic point class
`τ ∈ Alg^{d_T}(T)` satisfying `traceTop τ = 1`! -/
private lemma hodgeTate_exists_unitTrace_algebraicPointClass {T : Scheme.{u}} {d_T : ℕ}
    (toSpecT : T ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_T toSpecT] [IsProjectiveOverSpecC toSpecT]
    [Nonempty (ComplexPoints toSpecT)]
    (hT : IsHodgeTateVariety T d_T toSpecT) :
    ∃ τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecT)) (2 * d_T),
      τ ∈ canonicalAlgebraicClasses d_T toSpecT d_T ∧
      smoothProjective_canonicalTraceTop (d := d_T) (toSpecC := toSpecT) τ = 1 := by
  have hne : smoothProjective_canonicalTraceTop (d := d_T) (toSpecC := toSpecT) ≠ 0 :=
    smoothProjective_canonicalTraceTop_ne_zero (d := d_T) (toSpecC := toSpecT)
  have hex : ∃ α, smoothProjective_canonicalTraceTop (d := d_T) (toSpecC := toSpecT) α ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (LinearMap.ext fun α ↦ hall α)
  rcases hex with ⟨α, hα_ne⟩
  let c : ℚ := smoothProjective_canonicalTraceTop (d := d_T) (toSpecC := toSpecT) α
  have hα_alg : α ∈ canonicalAlgebraicClasses d_T toSpecT d_T :=
    hT.2.2 d_T α (by rw [hT.2.1 d_T]; trivial)
  refine ⟨c⁻¹ • α, Submodule.smul_mem _ c⁻¹ hα_alg, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hα_ne]

/-- **UNIVERSAL `X × T ↔ X` HODGE–TATE EQUIVALENCE (`clayHodge_prod_hodgeTate_iff`)**:
For **EVERY** nonempty Hodge–Tate variety `T^{d_T}` and **EVERY** smooth projective `X^{d_X}` in
**EVERY** dimension `d_X : ℕ`:
`SatisfiesClayHodgeConjecture d_X toSpecX ↔ SatisfiesClayHodgeConjecture (d_X + d_T) (X × T)`! -/
theorem clayHodge_prod_hodgeTate_iff {X T : Scheme.{u}} {d_X d_T : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecT : T ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_X toSpecX] [SmoothOfRelativeDimension d_T toSpecT]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecT]
    [Nonempty (ComplexPoints toSpecT)]
    (hT : IsHodgeTateVariety T d_T toSpecT) :
    SatisfiesClayHodgeConjecture d_X toSpecX ↔
      SatisfiesClayHodgeConjecture (d_X + d_T) (fiberProdToSpecC toSpecX toSpecT) := by
  constructor
  · intro hX
    exact hodgeTate_prod_clayHodge_of_base hT.1 hT.2.1 hX hT.2.2
  · intro hXT p α hα
    by_cases hp : p ≤ d_X
    · let toSpecZ := fiberProdToSpecC toSpecX toSpecT
      obtain ⟨τ, hτ_alg, hτ_tr⟩ := hodgeTate_exists_unitTrace_algebraicPointClass toSpecT hT
      have hτ_hdg : τ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_T)
          (toSpecC := toSpecT) d_T).hodgeClasses :=
        canonicalAlgebraicClasses_le_hodgeClasses d_T toSpecT d_T hτ_alg
      let π₁ := fiberProdFst toSpecX toSpecT
      let π₂ := fiberProdSnd toSpecX toSpecT
      have hπ₁ := fiberProdFst_comm toSpecX toSpecT
      have hπ₂ := fiberProdSnd_comm toSpecX toSpecT
      have hα_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := d_X + d_T) (d₂ := d_X)
        π₁ hπ₁ p hα
      have hτ_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := d_X + d_T) (d₂ := d_T)
        π₂ hπ₂ d_T hτ_hdg
      let β_raw := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * p) (2 * d_T)
        (smoothProjective_pullback (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁ (2 * p) α)
        (smoothProjective_pullback (d₁ := d_X + d_T) (d₂ := d_T) π₂ hπ₂ (2 * d_T) τ)
      let β := cohomCast (by omega : 2 * p + 2 * d_T = 2 * (p + d_T)) β_raw
      have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_X + d_T)
          (toSpecC := toSpecZ) (p + d_T)).hodgeClasses :=
        smoothProjective_hodgeClasses_cup_mem (d := d_X + d_T) (toSpecC := toSpecZ) hα_pb hτ_pb
      have hβ_alg : β ∈ canonicalAlgebraicClasses (d_X + d_T) toSpecZ (p + d_T) :=
        hXT (p + d_T) β hβ_hdg
      have hpush_alg := smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses
        (d_Y := d_X + d_T) (d_X := d_X) (q := p + d_T) π₁ hπ₁ (by omega) (by omega) (by omega)
        hβ_alg
      have hpush_alg' : smoothProjective_gysinPushforward (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁
          (by omega : 2 * (p + d_T) ≤ 2 * (d_X + d_T)) (by omega : 2 * p ≤ 2 * d_X) (by omega) β ∈
          canonicalAlgebraicClasses d_X toSpecX p := by
        have haux : ∀ {a : ℕ} (ha : a = p) (ha_le : 2 * a ≤ 2 * d_X)
            (hd : 2 * (d_X + d_T) - 2 * (p + d_T) = 2 * d_X - 2 * a),
            smoothProjective_gysinPushforward (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁
                (by omega : 2 * (p + d_T) ≤ 2 * (d_X + d_T)) ha_le hd β ∈
              canonicalAlgebraicClasses d_X toSpecX a →
            smoothProjective_gysinPushforward (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁
                (by omega : 2 * (p + d_T) ≤ 2 * (d_X + d_T)) (by omega : 2 * p ≤ 2 * d_X)
                (by omega) β ∈ canonicalAlgebraicClasses d_X toSpecX p := by
          rintro _ rfl ha_le hd h; exact h
        exact haux (by omega : p + d_T - (d_X + d_T - d_X) = p) _ _ hpush_alg
      have hpush_eq : smoothProjective_gysinPushforward (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁
          (by omega : 2 * (p + d_T) ≤ 2 * (d_X + d_T)) (by omega : 2 * p ≤ 2 * d_X) (by omega) β =
          α := by
        have hcast_in : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d_X + d_T))
            (hb : b ≤ 2 * (d_X + d_T)) (hda : 2 * (d_X + d_T) - a = 2 * d_X - 2 * p)
            (hdb : 2 * (d_X + d_T) - b = 2 * d_X - 2 * p)
            (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a),
            smoothProjective_gysinPushforward (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁ hb
                (by omega : 2 * p ≤ 2 * d_X) hdb (cohomCast hab v) =
              smoothProjective_gysinPushforward (d₁ := d_X + d_T) (d₂ := d_X) π₁ hπ₁ ha
                (by omega : 2 * p ≤ 2 * d_X) hda v := by
          rintro a _ rfl ha hb hda hdb v; rfl
        dsimp only [β]
        rw [hcast_in (by omega : 2 * p + 2 * d_T = 2 * (p + d_T)) (by omega) (by omega)
          (by omega) (by omega)]
        rw [smoothProjective_prodFst_gysinPushforward_cup_snd (d₁ := d_X) (d₂ := d_T) (k := 2 * p)
          (by omega) α τ, hτ_tr]
        exact one_smul ℚ
          (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p))
      rwa [hpush_eq] at hpush_alg'
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim d_X toSpecX (by omega) α hα

/-- **UNIVERSAL `T × Y ↔ Y` EQUIVALENCE WITH LEFT HODGE–TATE FACTOR
(`clayHodge_left_hodgeTate_prod_iff`)**:
For **EVERY** nonempty Hodge–Tate variety `T^{d_T}` and **EVERY** smooth projective `Y^{d_Y}`:
`SatisfiesClayHodgeConjecture d_Y toSpecY ↔ SatisfiesClayHodgeConjecture (d_T + d_Y) (T × Y)`! -/
theorem clayHodge_left_hodgeTate_prod_iff {T Y : Scheme.{u}} {d_T d_Y : ℕ}
    {toSpecT : T ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_T toSpecT] [SmoothOfRelativeDimension d_Y toSpecY]
    [IsProjectiveOverSpecC toSpecT] [IsProjectiveOverSpecC toSpecY]
    [Nonempty (ComplexPoints toSpecT)]
    (hT : IsHodgeTateVariety T d_T toSpecT) :
    SatisfiesClayHodgeConjecture d_Y toSpecY ↔
      SatisfiesClayHodgeConjecture (d_T + d_Y) (fiberProdToSpecC toSpecT toSpecY) := by
  constructor
  · intro hY
    exact hodgeTate_left_prod_clayHodge_of_base hT.1 hT.2.1 hT.2.2 hY
  · intro hTY p α hα
    by_cases hp : p ≤ d_Y
    · let toSpecZ := fiberProdToSpecC toSpecT toSpecY
      obtain ⟨τ, hτ_alg, hτ_tr⟩ := hodgeTate_exists_unitTrace_algebraicPointClass toSpecT hT
      have hτ_hdg : τ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_T)
          (toSpecC := toSpecT) d_T).hodgeClasses :=
        canonicalAlgebraicClasses_le_hodgeClasses d_T toSpecT d_T hτ_alg
      let π₁ := fiberProdFst toSpecT toSpecY
      let π₂ := fiberProdSnd toSpecT toSpecY
      have hπ₁ := fiberProdFst_comm toSpecT toSpecY
      have hπ₂ := fiberProdSnd_comm toSpecT toSpecY
      have hτ_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := d_T + d_Y) (d₂ := d_T)
        π₁ hπ₁ d_T hτ_hdg
      have hα_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := d_T + d_Y) (d₂ := d_Y)
        π₂ hπ₂ p hα
      let β_raw := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * d_T) (2 * p)
        (smoothProjective_pullback (d₁ := d_T + d_Y) (d₂ := d_T) π₁ hπ₁ (2 * d_T) τ)
        (smoothProjective_pullback (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂ (2 * p) α)
      let β := cohomCast (by omega : 2 * d_T + 2 * p = 2 * (d_T + p)) β_raw
      have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_T + d_Y)
          (toSpecC := toSpecZ) (d_T + p)).hodgeClasses :=
        smoothProjective_hodgeClasses_cup_mem (d := d_T + d_Y) (toSpecC := toSpecZ) hτ_pb hα_pb
      have hβ_alg : β ∈ canonicalAlgebraicClasses (d_T + d_Y) toSpecZ (d_T + p) :=
        hTY (d_T + p) β hβ_hdg
      have hpush_alg := smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses
        (d_Y := d_T + d_Y) (d_X := d_Y) (q := d_T + p) π₂ hπ₂ (by omega) (by omega) (by omega)
        hβ_alg
      have hpush_alg' : smoothProjective_gysinPushforward (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂
          (by omega : 2 * (d_T + p) ≤ 2 * (d_T + d_Y)) (by omega : 2 * p ≤ 2 * d_Y) (by omega) β ∈
          canonicalAlgebraicClasses d_Y toSpecY p := by
        have haux : ∀ {a : ℕ} (ha : a = p) (ha_le : 2 * a ≤ 2 * d_Y)
            (hd : 2 * (d_T + d_Y) - 2 * (d_T + p) = 2 * d_Y - 2 * a),
            smoothProjective_gysinPushforward (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂
                (by omega : 2 * (d_T + p) ≤ 2 * (d_T + d_Y)) ha_le hd β ∈
              canonicalAlgebraicClasses d_Y toSpecY a →
            smoothProjective_gysinPushforward (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂
                (by omega : 2 * (d_T + p) ≤ 2 * (d_T + d_Y)) (by omega : 2 * p ≤ 2 * d_Y)
                (by omega) β ∈ canonicalAlgebraicClasses d_Y toSpecY p := by
          rintro _ rfl ha_le hd h; exact h
        exact haux (by omega : d_T + p - (d_T + d_Y - d_Y) = p) _ _ hpush_alg
      have hpush_eq : smoothProjective_gysinPushforward (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂
          (by omega : 2 * (d_T + p) ≤ 2 * (d_T + d_Y)) (by omega : 2 * p ≤ 2 * d_Y) (by omega) β =
          α := by
        have hcast_in : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d_T + d_Y))
            (hb : b ≤ 2 * (d_T + d_Y)) (hda : 2 * (d_T + d_Y) - a = 2 * d_Y - 2 * p)
            (hdb : 2 * (d_T + d_Y) - b = 2 * d_Y - 2 * p)
            (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a),
            smoothProjective_gysinPushforward (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂ hb
                (by omega : 2 * p ≤ 2 * d_Y) hdb (cohomCast hab v) =
              smoothProjective_gysinPushforward (d₁ := d_T + d_Y) (d₂ := d_Y) π₂ hπ₂ ha
                (by omega : 2 * p ≤ 2 * d_Y) hda v := by
          rintro a _ rfl ha hb hda hdb v; rfl
        dsimp only [β]
        rw [hcast_in (by omega : 2 * d_T + 2 * p = 2 * (d_T + p)) (by omega) (by omega)
          (by omega) (by omega)]
        rw [smoothProjective_prodSnd_gysinPushforward_fst_cup (d₁ := d_T) (d₂ := d_Y) (k := 2 * p)
          (by omega) τ α, hτ_tr]
        exact one_smul ℚ
          (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p))
      rwa [hpush_eq] at hpush_alg'
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim d_Y toSpecY (by omega) α hα

end HodgeTateMonoid

-- === SECTION 2: Unconditional Non-Uniruled 5/6-Fold Families, All-Dimensional Blowups & Witnesses ===

section HigherDimFamiliesAndWitnesses

/-- **UNCONDITIONAL 5-FOLD `S_HT × Y³` CLAY HODGE + BIRATIONAL CLOSURE
(`hodgeTateSurface_prod_threefold_clayHodge`)**:
For **EVERY** Hodge–Tate surface `S_HT` (Enriques, Del Pezzo, Godeaux, `ℙ²`, `ℙ¹ × ℙ¹`, rational
surfaces!) and **EVERY** smooth projective 3-fold `Y³` (including all **Calabi–Yau 3-folds**
`h^{3,0} = 1` and all **Abelian 3-folds**!):
1. The 5-fold `S_HT × Y³` unconditionally satisfies full `SatisfiesClayHodgeConjecture 5`,
2. **EVERY** 5-fold connected to `S_HT × Y³` by a finite `SmoothBlowupChain5` satisfies full Clay Hodge! -/
theorem hodgeTateSurface_prod_threefold_clayHodge {S Y : Scheme.{u}}
    {toSpecS : S ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS] [SmoothOfRelativeDimension 3 toSpecY]
    [IsProjectiveOverSpecC toSpecS] [IsProjectiveOverSpecC toSpecY]
    (hHT : IsHodgeTateVariety S 2 toSpecS) :
    let toSpec5 := fiberProdToSpecC toSpecS toSpecY
    letI : SmoothOfRelativeDimension 5 toSpec5 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 3)
    SatisfiesClayHodgeConjecture 5 toSpec5 ∧
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SmoothBlowupChain5 X toSpecX _ toSpec5 →
      SatisfiesClayHodgeConjecture 5 toSpecX) := by
  intro toSpec5
  let _ : SmoothOfRelativeDimension 5 toSpec5 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 3)
  have hY : SatisfiesClayHodgeConjecture 3 toSpecY :=
    clayHodgeConjecture_of_dim_le_three_unconditional 3 toSpecY (by omega)
  have h5' : SatisfiesClayHodgeConjecture (2 + 3) toSpec5 :=
    hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hY
  have h5 : @SatisfiesClayHodgeConjecture _ 5 toSpec5
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 3)) _ :=
    (ht_cast_clayHodge toSpec5 (by omega : 2 + 3 = 5) _ _).mp h5'
  exact ⟨h5, fun X toSpecX _ _ hChain ↦ fivefold_clayHodge_of_smoothBlowupChain5 hChain h5⟩

/-- **UNCONDITIONAL 6-FOLD `S_HT × X⁴` CLAY HODGE (`hodgeTateSurface_prod_clayFourfold_clayHodge`)**:
For **EVERY** Hodge–Tate surface `S_HT` and **EVERY** smooth projective 4-fold `X⁴` satisfying full
Clay Hodge, the 6-fold `S_HT × X⁴` unconditionally satisfies full `SatisfiesClayHodgeConjecture 6`! -/
theorem hodgeTateSurface_prod_clayFourfold_clayHodge {S X : Scheme.{u}}
    {toSpecS : S ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS] [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecS] [IsProjectiveOverSpecC toSpecX]
    (hHT : IsHodgeTateVariety S 2 toSpecS)
    (hX : SatisfiesClayHodgeConjecture 4 toSpecX) :
    let toSpec6 := fiberProdToSpecC toSpecS toSpecX
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 4)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpec6
  have h6' : SatisfiesClayHodgeConjecture (2 + 4) toSpec6 :=
    hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hX
  exact (ht_cast_clayHodge toSpec6 (by omega : 2 + 4 = 6) _ _).mp h6'

/-- **6-FOLD `S_HT × E⁴` UNCONDITIONAL CLAY HODGE
(`hodgeTateSurface_prod_ellipticFourthPower_clayHodge`)**:
For every Hodge–Tate surface `S_HT` and **EVERY** elliptic curve `E` (CM or non-CM!), the 6-fold
`S_HT × ((E × E) × (E × E))` unconditionally satisfies full `SatisfiesClayHodgeConjecture 6`! -/
theorem hodgeTateSurface_prod_ellipticFourthPower_clayHodge {S E : Scheme.{u}}
    {toSpecS : S ⟶ SpecComplex.{u}} {toSpecE : E ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hHT : IsHodgeTateVariety S 2 toSpecS)
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2) :
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let toSpecE4 := fiberProdToSpecC toSpecEE toSpecEE
    letI : SmoothOfRelativeDimension 4 toSpecE4 :=
      letI : SmoothOfRelativeDimension 2 toSpecEE :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    let toSpec6 := fiberProdToSpecC toSpecS toSpecE4
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 4)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpecEE toSpecE4 toSpec6
  let _ : SmoothOfRelativeDimension 2 toSpecEE :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 4 toSpecE4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hE4 := ellipticCurve_fourthPower_clayHodge_unconditional toSpecE hdim
  exact hodgeTateSurface_prod_clayFourfold_clayHodge hHT hE4

/-- **6-FOLD `S_HT × (S × S)` GENERIC `K3 × K3` UNCONDITIONAL CLAY HODGE
(`hodgeTateSurface_prod_genericK3SelfProd_clayHodge`)**:
For every Hodge–Tate surface `S_HT` and every surface `S` satisfying
`dim_ℚ((T(S) ⊗ T(S)) ∩ Hdg²(S × S)) ≤ 1` (generic K3, generic `d ≥ 4` surface!), the 6-fold
`S_HT × (S × S)` unconditionally satisfies full Clay Hodge! -/
theorem hodgeTateSurface_prod_genericK3SelfProd_clayHodge {S_HT S : Scheme.{u}}
    {toSpecHT : S_HT ⟶ SpecComplex.{u}} {toSpecS : S ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecHT] [IsProjectiveOverSpecC toSpecHT]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hHT : IsHodgeTateVariety S_HT 2 toSpecHT)
    (hDimLeOne : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 1) :
    let toSpec4 := fiberProdToSpecC toSpecS toSpecS
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    let toSpec6 := fiberProdToSpecC toSpecHT toSpec4
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 4)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpec4 toSpec6
  let _ : SmoothOfRelativeDimension 4 toSpec4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have h4' : SatisfiesClayHodgeConjecture (2 + 2) toSpec4 :=
    (surface_selfProd_clayHodge_of_endT_dim_le_one toSpecS hDimLeOne).1
  have h4 : SatisfiesClayHodgeConjecture 4 toSpec4 :=
    (ht_cast_clayHodge toSpec4 (by omega : 2 + 2 = 4) _ _).mp h4'
  exact hodgeTateSurface_prod_clayFourfold_clayHodge hHT h4

/-- **6-FOLD `S_HT × (S × S)` SINGULAR/CM `K3 × K3` UNCONDITIONAL CLAY HODGE
(`hodgeTateSurface_prod_cmK3SelfProd_clayHodge`)**:
For every Hodge–Tate surface `S_HT` and every singular/CM surface `S` with `dim T(S) = 2, h^{2,0} = 1`
and a non-scalar automorphism, the 6-fold `S_HT × (S × S)` unconditionally satisfies full Clay Hodge! -/
theorem hodgeTateSurface_prod_cmK3SelfProd_clayHodge {S_HT S : Scheme.{u}}
    {toSpecHT : S_HT ⟶ SpecComplex.{u}} {toSpecS : S ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecHT] [IsProjectiveOverSpecC toSpecHT]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hHT : IsHodgeTateVariety S_HT 2 toSpecHT)
    (hdimT : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 2)
    (hdim20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (σ : S ⟶ S) (hσ : σ ≫ toSpecS = toSpecS)
    (hNonScalar : ¬ ∃ q : ℚ, ∀ v ∈ surfaceTranscendentalSubspace toSpecS,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = q • v) :
    let toSpec4 := fiberProdToSpecC toSpecS toSpecS
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    let toSpec6 := fiberProdToSpecC toSpecHT toSpec4
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 4)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpec4 toSpec6
  let _ : SmoothOfRelativeDimension 4 toSpec4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have h4' : SatisfiesClayHodgeConjecture (2 + 2) toSpec4 :=
    (surface_selfProd_clayHodge_of_dimT_two_and_nonscalar_aut toSpecS hdimT hdim20 σ hσ
      hNonScalar).1
  have h4 : SatisfiesClayHodgeConjecture 4 toSpec4 :=
    (ht_cast_clayHodge toSpec4 (by omega : 2 + 2 = 4) _ _).mp h4'
  exact hodgeTateSurface_prod_clayFourfold_clayHodge hHT h4

/-- **6-FOLD `S_HT × (S₁ × S₂)` (`p_g(S₁) = 0`, ARBITRARY `b₁`) UNCONDITIONAL CLAY HODGE
(`hodgeTateSurface_prod_pgZeroSurfaceProd_clayHodge`)**:
For every Hodge–Tate surface `S_HT`, every surface `S₁` satisfying `p_g(S₁) = 0` (arbitrary `b₁`!),
and **EVERY** smooth projective surface `S₂` (K3, Abelian, general type!), the 6-fold `S_HT × (S₁ × S₂)`
unconditionally satisfies full Clay Hodge! -/
theorem hodgeTateSurface_prod_pgZeroSurfaceProd_clayHodge {S_HT S₁ S₂ : Scheme.{u}}
    {toSpecHT : S_HT ⟶ SpecComplex.{u}} {toSpecS₁ : S₁ ⟶ SpecComplex.{u}}
    {toSpecS₂ : S₂ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecHT] [IsProjectiveOverSpecC toSpecHT]
    [SmoothOfRelativeDimension 2 toSpecS₁] [IsProjectiveOverSpecC toSpecS₁]
    [SmoothOfRelativeDimension 2 toSpecS₂] [IsProjectiveOverSpecC toSpecS₂]
    (hHT : IsHodgeTateVariety S_HT 2 toSpecHT)
    (h20 : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
      2).hodgePiece 2 = ⊥) :
    let toSpec4 := fiberProdToSpecC toSpecS₁ toSpecS₂
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    let toSpec6 := fiberProdToSpecC toSpecHT toSpec4
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 4)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpec4 toSpec6
  let _ : SmoothOfRelativeDimension 4 toSpec4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have h4' : SatisfiesClayHodgeConjecture (2 + 2) toSpec4 :=
    (surface_prod_clayHodge_of_pg_zero_arbitrary_b1 toSpecS₁ toSpecS₂ h20).1
  have h4 : SatisfiesClayHodgeConjecture 4 toSpec4 :=
    (ht_cast_clayHodge toSpec4 (by omega : 2 + 2 = 4) _ _).mp h4'
  exact hodgeTateSurface_prod_clayFourfold_clayHodge hHT h4

/-- **6-FOLD `S_HT × (C × Y³)` (`b₃(Y³) = 0`) UNCONDITIONAL CLAY HODGE
(`hodgeTateSurface_prod_curveZeroB3Threefold_clayHodge`)**:
For every Hodge–Tate surface `S_HT`, curve `C` of arbitrary genus, and 3-fold `Y³` satisfying
`b₃(Y³) = 0`, the 6-fold `S_HT × (C × Y³)` unconditionally satisfies full Clay Hodge! -/
theorem hodgeTateSurface_prod_curveZeroB3Threefold_clayHodge {S_HT C Y : Scheme.{u}}
    {toSpecHT : S_HT ⟶ SpecComplex.{u}} {toSpecC : C ⟶ SpecComplex.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 2 toSpecHT] [IsProjectiveOverSpecC toSpecHT]
    [SmoothOfRelativeDimension 1 toSpecC] [IsProjectiveOverSpecC toSpecC]
    [SmoothOfRelativeDimension 3 toSpecY] [IsProjectiveOverSpecC toSpecY]
    (hHT : IsHodgeTateVariety S_HT 2 toSpecHT)
    (hb3 : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 3)) :
    let toSpec4 := fiberProdToSpecC toSpecC toSpecY
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 3)
    let toSpec6 := fiberProdToSpecC toSpecHT toSpec4
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 4)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpec4 toSpec6
  let _ : SmoothOfRelativeDimension 4 toSpec4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 3)
  have h4' := curve_prod_threefold_clayHodge_of_zero_b3
    (toSpecC := toSpecC) (toSpecY := toSpecY) hb3
  have h4 : SatisfiesClayHodgeConjecture 4 toSpec4 :=
    (ht_cast_clayHodge toSpec4 rfl _ _).mp h4'
  exact hodgeTateSurface_prod_clayFourfold_clayHodge hHT h4

/-- **CLAY-HODGE BLOWUP CENTER PREDICATE (`ClayHodgeCenter`)**:
Center predicate in any dimension requiring `SatisfiesClayHodgeConjecture d_Z toSpecZ` on the blowup
center `Z^{d_Z}` (`0` new `structure`s). -/
def ClayHodgeCenter : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop :=
  fun _ d_Z toSpecZ _ _ ↦ SatisfiesClayHodgeConjecture d_Z toSpecZ

/-- **FINITE SMOOTH BLOWUP/BLOWDOWN CHAIN IN ALL DIMENSIONS (`SmoothBlowupChainGeneral`)**:
In any dimension `d : ℕ`, the inductive birational zigzag relation connecting two smooth projective
`d`-folds via finitely many Manin blowups (`blowup`) and blowdowns (`blowdown`) whose centers
satisfy Clay Hodge (`Prop`, `0` new `structure`s). -/
inductive SmoothBlowupChainGeneral (d : ℕ) :
    ∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY], Prop
  | refl (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX] :
      SmoothBlowupChainGeneral d X toSpecX X toSpecX
  | blowdown {Xt X Y : Scheme.{u}}
      {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
      {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
      (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
      (hManin : HasManinCenterBlowupCohomology (d := d) π hπ ClayHodgeCenter)
      (hPull : ∀ p ≤ d, ∀ β ∈ canonicalAlgebraicClasses d toSpecX p,
        smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p) β ∈
          canonicalAlgebraicClasses d toSpecXt p ⊔
            centerBlowupExceptionalSpan d p toSpecXt ClayHodgeCenter) :
      SmoothBlowupChainGeneral d X toSpecX Y toSpecY →
      SmoothBlowupChainGeneral d Xt toSpecXt Y toSpecY
  | blowup {Xt X Y : Scheme.{u}}
      {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
      {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
      (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
      (hManin : HasManinCenterBlowupCohomology (d := d) π hπ ClayHodgeCenter) :
      SmoothBlowupChainGeneral d Xt toSpecXt Y toSpecY →
      SmoothBlowupChainGeneral d X toSpecX Y toSpecY

/-- **ALL-DIMENSIONAL BLOWUP-CHAIN CLAY HODGE INVARIANCE
(`allDim_smoothBlowupChain_clayHodge`)**:
In **EVERY** dimension `d : ℕ`, if `SmoothBlowupChainGeneral d X Y` holds and `Y^d` satisfies full
Clay Hodge, then `X^d` also satisfies full `SatisfiesClayHodgeConjecture d toSpecX`! -/
theorem allDim_smoothBlowupChain_clayHodge {d : ℕ} {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (hChain : SmoothBlowupChainGeneral d X toSpecX Y toSpecY)
    (hY : SatisfiesClayHodgeConjecture d toSpecY) :
    SatisfiesClayHodgeConjecture d toSpecX := by
  induction hChain with
  | refl _ _ => exact hY
  | blowdown π hπ hManin hPull _ ih =>
    exact general_clayHodge_blowup_backward_of_center_clayHodge π hπ ClayHodgeCenter hManin hPull
      (fun _ _ _ _ _ _ hZ ↦ hZ) (ih hY)
  | blowup π hπ hManin _ ih =>
    exact general_clayHodge_blowup_forward_of_center π hπ ClayHodgeCenter hManin (ih hY)

/-- **CONCRETE ZERO-ASSUMPTION MULTI-FACTOR 5-FOLD WITNESS (`(ℙ² × ℙ¹) × X₄²`, `d = 5`)**:
The product `(ℙ² × ℙ¹) × X₄²` of the Hodge–Tate monoid `(ℙ² × ℙ¹)` and the Fermat quartic K3
surface `X₄²` satisfies full `SatisfiesClayHodgeConjecture 5` with zero additional hypotheses! -/
theorem projPlane_prod_projLine_prod_fermatQuartic_clayHodge :
    let toSpecHT := fiberProdToSpecC (projSpaceToSpecC.{u} 2) (projSpaceToSpecC.{u} 1)
    let toSpec5 := fiberProdToSpecC toSpecHT fermatQuarticToSpecC.{u}
    letI : SmoothOfRelativeDimension 5 toSpec5 :=
      inferInstanceAs (SmoothOfRelativeDimension ((2 + 1) + 2) _)
    SatisfiesClayHodgeConjecture 5 toSpec5 := by
  intro toSpecHT toSpec5
  have hHT : IsHodgeTateVariety _ (2 + 1) toSpecHT :=
    isHodgeTateVariety_prod (isHodgeTateVariety_projSpace.{u} 2)
      (isHodgeTateVariety_projSpace.{u} 1)
  have hQ : SatisfiesClayHodgeConjecture 2 fermatQuarticToSpecC.{u} :=
    clayHodgeConjecture_of_dim_le_three_unconditional 2 fermatQuarticToSpecC.{u} (by omega)
  have h5' : SatisfiesClayHodgeConjecture ((2 + 1) + 2) toSpec5 :=
    hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hQ
  exact (ht_cast_clayHodge toSpec5 (by omega : (2 + 1) + 2 = 5) _ _).mp h5'

/-- **CONCRETE ZERO-ASSUMPTION MULTI-FACTOR 6-FOLD WITNESS (`(ℙ² × ℙ²) × X₄²`, `d = 6`)**:
The product `(ℙ² × ℙ²) × X₄²` of the Hodge–Tate 4-fold `ℙ² × ℙ²` and the Fermat quartic K3
surface `X₄²` satisfies full `SatisfiesClayHodgeConjecture 6` with zero additional hypotheses! -/
theorem projPlane_prod_projPlane_prod_fermatQuartic_clayHodge :
    let toSpecHT := fiberProdToSpecC (projSpaceToSpecC.{u} 2) (projSpaceToSpecC.{u} 2)
    let toSpec6 := fiberProdToSpecC toSpecHT fermatQuarticToSpecC.{u}
    letI : SmoothOfRelativeDimension 6 toSpec6 :=
      inferInstanceAs (SmoothOfRelativeDimension ((2 + 2) + 2) _)
    SatisfiesClayHodgeConjecture 6 toSpec6 := by
  intro toSpecHT toSpec6
  have hHT : IsHodgeTateVariety _ (2 + 2) toSpecHT :=
    isHodgeTateVariety_prod (isHodgeTateVariety_projSpace.{u} 2)
      (isHodgeTateVariety_projSpace.{u} 2)
  have hQ : SatisfiesClayHodgeConjecture 2 fermatQuarticToSpecC.{u} :=
    clayHodgeConjecture_of_dim_le_three_unconditional 2 fermatQuarticToSpecC.{u} (by omega)
  have h6' : SatisfiesClayHodgeConjecture ((2 + 2) + 2) toSpec6 :=
    hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hQ
  exact (ht_cast_clayHodge toSpec6 (by omega : (2 + 2) + 2 = 6) _ _).mp h6'

/-- **CONCRETE ZERO-ASSUMPTION 3-CUBE 5-FOLD WITNESS (`X₄² × (ℙ¹ × (ℙ¹ × ℙ¹))`, `d = 5`)**:
The product of the Fermat quartic K3 surface `X₄²` and the 3-fold Hodge–Tate cube
`ℙ¹ × (ℙ¹ × ℙ¹)` satisfies full `SatisfiesClayHodgeConjecture 5` with zero additional hypotheses! -/
theorem fermatQuartic_prod_projLineCubed_clayHodge :
    let toSpecP11 := fiberProdToSpecC (projSpaceToSpecC.{u} 1) (projSpaceToSpecC.{u} 1)
    let toSpecP111 := fiberProdToSpecC (projSpaceToSpecC.{u} 1) toSpecP11
    let toSpec5 := fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecP111
    letI : SmoothOfRelativeDimension 5 toSpec5 :=
      inferInstanceAs (SmoothOfRelativeDimension (2 + (1 + (1 + 1))) _)
    SatisfiesClayHodgeConjecture 5 toSpec5 := by
  intro toSpecP11 toSpecP111 toSpec5
  have hP11 : IsHodgeTateVariety _ (1 + 1) toSpecP11 :=
    isHodgeTateVariety_prod (isHodgeTateVariety_projSpace.{u} 1)
      (isHodgeTateVariety_projSpace.{u} 1)
  have hP111 : IsHodgeTateVariety _ (1 + (1 + 1)) toSpecP111 :=
    isHodgeTateVariety_prod (isHodgeTateVariety_projSpace.{u} 1) hP11
  have hQ : SatisfiesClayHodgeConjecture 2 fermatQuarticToSpecC.{u} :=
    clayHodgeConjecture_of_dim_le_three_unconditional 2 fermatQuarticToSpecC.{u} (by omega)
  have h5' : SatisfiesClayHodgeConjecture (2 + (1 + (1 + 1))) toSpec5 :=
    hodgeTate_prod_clayHodge_of_base hP111.1 hP111.2.1 hQ hP111.2.2
  exact (ht_cast_clayHodge toSpec5 (by omega : 2 + (1 + (1 + 1)) = 5) _ _).mp h5'

end HigherDimFamiliesAndWitnesses

end HodgeConjecture.Research
