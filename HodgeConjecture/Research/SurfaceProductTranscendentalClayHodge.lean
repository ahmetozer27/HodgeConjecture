/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.NonUniruledProductAndAllDimProjClayHodge
public import HodgeConjecture.Cohomology.FermatQuarticNonCollapse
public import HodgeConjecture.DefectAlgebra.DoubleCommutantAndMoritaDefect

/-!
# Phase 46B: Removal of the `b₁ = 0` Restriction on All Surface Products, Transcendental `H²_tr ⊗ H²_tr`
# Graph Algebraicity (`K3 × K3`), and Concrete `X₄² × X₄²` Witnesses

This module establishes three foundational breakthroughs toward the formal zero-free-field
`ClayMillenniumHodgeConjecture` goal built atop the general Künneth isomorphism and external cup
product of Phases 45B–45C (`0` new `structure`s, `0 sorry`, `0 admit`, `0` custom `axiom`s, `0 opaque`):

1. **Section 1 — Complete Removal of the `b₁ = 0` Restriction & Transcendental Surface Subspace `T(S)`**:
   - `surfaceTranscendentalSubspace`: Embedding-independent Poincaré-orthogonal transcendental
     subspace `T(S) = Hdg¹(S)^⊥` for every smooth projective surface `S²`,
     `surface_H2_isCompl_ns_transcendental` (`H²(S) = Hdg¹(S) ⊕ T(S)`).
   - `hyperplaneClass_mem_smoothGysinSpan`: For every `X^{d'+1}` WITHOUT the `[IrreducibleSpace]`
     assumption, `e.hyperplaneClass` is a sum of smooth `d'`-fold Gysin pushforwards.
   - `gysinPushforward_prodMapRight_externalProd`: `(𝟙 X × g)_*(γ ⊠ δ) = γ ⊠ (g_* δ)`.
   - `surface_prod_H1_H3_hodge_mem_algebraic_and_coniveauOne` and `..._H3_H1_...`: For **ANY** two
     smooth projective surfaces `S₁, S₂` (**WITHOUT `b₁ = 0`!**), the classes `(H¹ ⊗ H³) ∩ Hdg²`
     and `(H³ ⊗ H¹) ∩ Hdg²` lie **unconditionally in `Alg²(S₁ × S₂) ∩ N¹_sm H⁴(S₁ × S₂)`** via
     Bertini section + Hard Lefschetz + 3-fold Lefschetz (1,1)!
   - `surface_prod_clayHodge_iff_transcendental_algebraic`: For all `S₁ × S₂` with arbitrary `b₁`,
     `HC(4, S₁ × S₂) ↔ (T(S₁) ⊗ T(S₂)) ∩ Hdg²(S₁ × S₂) ≤ Alg²(S₁ × S₂)`.
   - `surface_prod_clayHodge_of_pg_zero_arbitrary_b1`: Unconditional full 4-fold Clay Hodge for
     `H^{2,0}(S₁) = ⊥` (`p_g(S₁) = 0`, arbitrary `b₁(S₁)`!) × arbitrary surface `S₂`!
2. **Section 2 — Morphism Graph Classes `[Γ_f]`, Transcendental Component Algebraicity & `K3 × K3`**:
   - `morphismGraphClass f` & `morphismTransposeGraphClass f`: Membership in
     `Alg²(S₁ × S₂) ∩ N¹_sm H⁴(S₁ × S₂)` and correspondence actions (`[Γ_f^t]_* = f^*`).
   - `transcendental_part_mem_algebraic_and_coniveauOne`: For every class in `Alg² ∩ N¹_sm`
     (in particular `[Δ_S]`, `[Γ_f]`, `[Γ_f^t]`), its pure transcendental `(T₁ ⊗ T₂)` component
     also lies in `Alg² ∩ N¹_sm`!
   - `surface_selfProd_clayHodge_of_endT_dim_le_one`: **First 4-fold Clay Hodge theorem with
     transcendental Hodge classes (`h^{4,0} > 0`, `[Δ_S]_tr ≠ 0`)** — unconditional full
     `HC(4, S × S)` for every surface satisfying `dim_ℚ ((T(S) ⊗ T(S)) ∩ Hdg²) ≤ 1` (`general K3 × K3`,
     general degree `d ≥ 4` hypersurface), and `DefectAlgebra = 0` under Picard-1 / `Hdg¹ ≤ N¹_sm`!
   - `surface_selfProd_clayHodge_of_dimT_two_and_nonscalar_aut`: Full `HC(4, S × S)` in the presence
     of `dim_ℚ T(S) = 2, h^{2,0} = 1` (singular / CM K3) and a non-scalar `σ : S ⟶ S` on `T(S)`!
3. **Section 3 — Concrete Zero-Assumption `X₄² × X₄²` (`h^{4,0} > 0`) & Transcendental Diagonal Witnesses**:
   - `fermatQuartic_selfProd_hodgePiece_4_0_ne_bot`,
   - `fermatQuartic_selfProd_not_cohomologicalDiagonalDecomposition`,
   - `fermatQuartic_selfProd_transcendental_diagonal_algebraic_ne_zero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open HodgeConjecture.DefectAlgebra
open scoped TensorProduct BigOperators DirectSum

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Surface Transcendental Subspace T(S), Hyperplane Pushforward & Removal of b₁ = 0 ===

section SurfaceTranscendentalAndArbitraryB1

/-- **SURFACE TRANSCENDENTAL SUBSPACE (`surfaceTranscendentalSubspace`)**:
For every smooth projective surface `S² / Spec ℂ`, the embedding-independent canonical
Poincaré-orthogonal transcendental cohomology subspace `T(S) := Hdg¹(S)^{⊥_Poincaré} ≤ H²(S, ℚ)`. -/
def surfaceTranscendentalSubspace {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS] :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) where
  carrier := {x | ∀ (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
    y ∈ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) →
    smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) x y = 0}
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) (x₁ + x₂) y = 0
    rw [map_add, LinearMap.add_apply, hx₁ y hy, hx₂ y hy, add_zero]
  zero_mem' y _ := by
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) 0 y = 0
    rw [map_zero, LinearMap.zero_apply]
  smul_mem' q {x} hx y hy := by
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) (q • x) y = 0
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx y hy, mul_zero]

/-- Helper: `Hdg⁰(Z) = ⊤` for every `Z^d` (non-opaque helper reconstruction). -/
private lemma sp_hodgeClasses_zero_top {Z : Scheme.{u}} {d : ℕ}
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
    · have hneg_bot : ∀ {s : ℤ}, s < 0 → V.hodgePiece s = ⊥ := fun {s} hs ↦ by
        dsimp only [V, smoothProjective_canonicalPureHodgeStructureEven,
          smoothProjective_canonicalPureHodgeStructure,
          canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
        simp only [show ¬(0 : ℤ) ≤ s by omega, ↓reduceIte]
        rfl
      have hbot : V.hodgePiece r = ⊥ := by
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
  rw [eq_top_iff]; intro v _
  change complexificationMap _ v ∈ V.hodgePiece 0
  rw [hpiece0]; trivial

/-- Helper: `Hdg^d(Z) = ⊤` is unconditional for every `Z^d`. -/
private lemma sp_hodgeClasses_dim_top {Z : Scheme.{u}} {d : ℕ}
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
  rw [eq_top_iff]; intro v _
  change complexificationMap _ v ∈ V.hodgePiece (d : ℤ)
  rw [hpiece]; trivial

/-- Helper: `smoothProjective_pullback` preserves the unit class `1` in degree `0`. -/
private lemma smoothProjective_pullback_unit {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf 0
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) :=
  singularCohomologyPullback_cupUnit _

/-- Helper: `complexificationConj` carries complex scalar multiplication conjugate-linearly. -/
private lemma complexificationConj_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : ℂ) (x : Complexification V) :
    complexificationConj V (c • x) = (starRingEnd ℂ c) • complexificationConj V x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | tmul z v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, complexificationConj_tmul, map_mul,
      complexificationConj_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- Helper: transport `SatisfiesClayHodgeConjecture` across a dimension equality `a = b`. -/
private lemma satisfiesClayHodgeConjecture_cast_dim {X : Scheme.{u}} {a b : ℕ} (hab : a = b)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension a toSpecX] [SmoothOfRelativeDimension b toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (h : SatisfiesClayHodgeConjecture a toSpecX) :
    SatisfiesClayHodgeConjecture b toSpecX := by
  subst hab; exact h

/-- Helper: transport `Hdg^p ≤ N^c_sm` across a dimension equality `a = b`. -/
private lemma sp_hodge_le_coniveau_cast_dim {X : Scheme.{u}} {a b c p : ℕ} (hab : a = b)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension a toSpecX] [SmoothOfRelativeDimension b toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (h : (smoothProjective_canonicalPureHodgeStructureEven (d := a)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c a p toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := b)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c b p toSpecX := by
  subst hab; exact h

/-- Helper: degree bridge between `4` and `2 * 2` over abstract `toSpecX` (avoids kernel unfolding). -/
private lemma sp_clayHodgeAt_two_apply {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hHC : SatisfiesClayHodgeConjecture d toSpecX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 2).hodgeClasses) :
    α ∈ canonicalAlgebraicClasses d toSpecX 2 :=
  hHC 2 α hα

/-- Helper: `SatisfiesClayHodgeConjectureAt 2` from a degree-`4` proof over abstract `toSpecX`. -/
private lemma sp_clayHodgeAt_two_of {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4,
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) 2).hodgeClasses →
      α ∈ canonicalAlgebraicClasses d toSpecX 2) :
    SatisfiesClayHodgeConjectureAt d toSpecX 2 :=
  fun α hα ↦ h α hα

/-- Helper: `Hdg² ≤ N¹_sm` from a degree-`4` proof over abstract `toSpecX`. -/
private lemma sp_hodge2_le_coniveau_of {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4,
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) 2).hodgeClasses →
      α ∈ smoothConiveauSubspace 1 d 2 toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 d 2 toSpecX :=
  fun α hα ↦ h α hα

/-- Helper: `canonicalAlgebraicClasses` bridge between `2 * 2` and `4` over abstract `toSpecX`. -/
private lemma sp_alg2_cast_4 {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * 2)}
    (h : α ∈ canonicalAlgebraicClasses d toSpecX 2) :
    (cohomCast (rfl : 2 * 2 = 4) α) ∈ canonicalAlgebraicClasses d toSpecX 2 :=
  h

/-- Helper: `W = ⊥ → W ≤ canonicalAlgebraicClasses d toSpecX 2` over abstract `toSpecX`. -/
private lemma sp_le_alg2_of_eq_bot {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    {W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)}
    (hW : W = ⊥) :
    W ≤ canonicalAlgebraicClasses d toSpecX 2 := by
  subst hW; exact bot_le

/-- Helper: `(0, 2, 2)` Gysin composition over abstract `Y → Z → X` (avoids deep unfolding). -/
private lemma sp_gysin_comp_022 {Y Z X : Scheme.{u}} {d' : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecZ : Z ⟶ SpecComplex.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d' toSpecY] [SmoothOfRelativeDimension (d' + 1) toSpecZ]
    [SmoothOfRelativeDimension (d' + 1) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecZ]
    [IsProjectiveOverSpecC toSpecX]
    (i : Y ⟶ Z) (hi : i ≫ toSpecZ = toSpecY)
    (j : Z ⟶ X) (hj : j ≫ toSpecX = toSpecZ)
    (hij : (i ≫ j) ≫ toSpecX = toSpecY) :
    smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1) j hj
        (by omega : 2 ≤ 2 * (d' + 1)) (by omega : 2 ≤ 2 * (d' + 1)) rfl
        (smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) i hi
          (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))) =
      smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) (i ≫ j) hij
        (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) :=
  (smoothProjective_gysinPushforward_comp (d₁ := d') (d₂ := d' + 1) (d₃ := d' + 1)
    (k₁ := 0) (k₂ := 2) (k₃ := 2) i hi j hj hij (Nat.zero_le (2 * d'))
    (by omega : 2 ≤ 2 * (d' + 1)) (by omega : 2 ≤ 2 * (d' + 1)) (by omega) rfl
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))).symm

/-- Helper: signed positivity of the primitive Hodge self-intersection for a surface (`d = 2`, `2 = 2 * 1`). -/
private lemma surface_prim_hodge_selfPairing_pos {S : Scheme.{u}} {d k : ℕ}
    (hd : d = 2 * 1) (hk : k = 2 * 1)
    {toSpecS : S ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecS]
    [IsProjectiveOverSpecC toSpecS] (e : ProjectiveEmbedding toSpecS)
    {x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) k}
    (hprim : x ∈ smoothProjective_rationalPrimitiveSubspace (d := d) e (k := k) (by omega))
    (hhdg : cohomCast hk x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecS) 1).hodgeClasses) (hx0 : x ≠ 0) :
    0 < (-1 : ℚ) ^ 1 * smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecS)
      (k := k) (by omega) x (cohomCast (by omega : k = 2 * d - k) x) := by
  subst hd; subst hk
  exact primitive_hodgeClasses_poincareSelfPairing_pos (m := 1) e hprim hhdg hx0

/-- **UNCONDITIONAL COMPLEMENTARY DECOMPOSITION `H²(S) = Hdg¹(S) ⊕ T(S)` ON A SURFACE
(`surface_H2_isCompl_ns_transcendental`)**:
For every smooth projective surface `S² / Spec ℂ` (without `[IrreducibleSpace]`!),
`Hdg¹(S)` and `surfaceTranscendentalSubspace toSpecS` are complementary! -/
theorem surface_H2_isCompl_ns_transcendental {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS] :
    IsCompl
      ((smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
        1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      (surfaceTranscendentalSubspace toSpecS) := by
  let NS : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1).hodgeClasses
  let T := surfaceTranscendentalSubspace toSpecS
  let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
  have hdisj : Disjoint NS T := by
    rw [Submodule.disjoint_def]
    intro x hxNS hxT
    -- Show `x ∈ ker (L_e : H² → H⁴)` using Poincaré nondegeneracy at `k = 4`:
    have hx_prim : x ∈ smoothProjective_rationalPrimitiveSubspace (d := 2) e (k := 2)
        (by omega) := by
      change e.canonicalLefschetzPowGeneral 2 (2 - 2 + 1) x = 0
      change rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
        x e.hyperplaneClass = 0
      apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
        (k := 4) (by omega)
      ext c
      rw [map_zero, LinearMap.zero_apply]
      change smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
        (cohomCast (by omega : 4 + 0 = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 4 0
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
              x e.hyperplaneClass) c)) = 0
      have hassoc := smoothProjective_cup_assoc (d := 2) (toSpecC := toSpecS)
        x e.hyperplaneClass (cohomCast (by omega : 2 * 2 - 4 = 0) c)
      have hcast_eq : cohomCast (by omega : 4 + 0 = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 4 0
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
              x e.hyperplaneClass) (cohomCast (by omega : 2 * 2 - 4 = 0) c)) =
          cohomCast (by omega : 2 + 2 = 2 * 2)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
              x (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 0
                e.hyperplaneClass (cohomCast (by omega : 2 * 2 - 4 = 0) c))) := by
        have h1 := congrArg (cohomCast (by omega : 2 + (2 + 0) = 2 * 2)) hassoc
        rw [cohomCast_comp] at h1
        exact h1
      have hc_id : cohomCast (by omega : 2 * 2 - 4 = 0) c = c := rfl
      rw [← hc_id, hcast_eq]
      have hHc_mem : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 0
          e.hyperplaneClass (cohomCast (by omega : 2 * 2 - 4 = 0) c) ∈ NS := by
        have hc0 : cohomCast (by omega : 2 * 2 - 4 = 0) c ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
              (toSpecC := toSpecS) 0).hodgeClasses := by
          rw [sp_hodgeClasses_zero_top toSpecS]; trivial
        have hH1 : e.hyperplaneClass ∈ NS :=
          smoothProjective_hyperplaneClass_mem_hodgePiece (d := 2) e
        exact smoothProjective_hodgeClasses_cup_mem (d := 2) (toSpecC := toSpecS)
          (p₁ := 1) (p₂ := 0) hH1 hc0
      exact hxT _ hHc_mem
    -- Now `x ∈ primitiveMiddleHodgeSubspace (m := 1) e`, where `-⟨x, x⟩ > 0` for `x ≠ 0`!
    by_contra hx0
    have hpos := surface_prim_hodge_selfPairing_pos (d := 2) (k := 2) rfl rfl e hx_prim hxNS hx0
    have hzero : smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) x (cohomCast (by omega : 2 = 2 * 2 - 2) x) = 0 := hxT x hxNS
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hcodisj : Codisjoint NS T := by
    rw [codisjoint_iff]
    let res : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 →ₗ[ℚ]
        Module.Dual ℚ NS :=
      { toFun := fun x ↦
          { toFun := fun y ↦
              smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
                (by omega) x y.val
            map_add' := fun a b ↦ map_add _ a.val b.val
            map_smul' := fun q a ↦ by
              change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
                (by omega) x (q • a.val) = q • _
              rw [map_smul] }
        map_add' := fun x₁ x₂ ↦ by
          apply LinearMap.ext; intro y
          change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
            (by omega) (x₁ + x₂) y.val =
            smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
              (by omega) x₁ y.val +
            smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
              (by omega) x₂ y.val
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun q x ↦ by
          apply LinearMap.ext; intro y
          change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
            (by omega) (q • x) y.val =
            q * smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
              (by omega) x y.val
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
    have hker : LinearMap.ker res = T := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
      rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [hker] at hrn
    have hrg_le : Module.finrank ℚ (LinearMap.range res) ≤ Module.finrank ℚ NS := by
      calc Module.finrank ℚ (LinearMap.range res)
          ≤ Module.finrank ℚ (Module.Dual ℚ NS) := Submodule.finrank_le _
        _ = Module.finrank ℚ NS := Subspace.dual_finrank_eq
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq NS T
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup_dim
    have hge : Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) ≤
        Module.finrank ℚ (↥(NS ⊔ T)) := by omega
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)
  exact ⟨hdisj, hcodisj⟩

/-- Helper: linear projection onto `Hdg¹(S)` of the surface decomposition `H²(S) = Hdg¹(S) ⊕ T(S)`. -/
def surfaceNSProj {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 :=
  Submodule.subtype _ |>.comp
    (Submodule.projectionOnto _ _ (surface_H2_isCompl_ns_transcendental toSpecS))

/-- Helper: linear projection onto `T(S)` of the surface decomposition `H²(S) = Hdg¹(S) ⊕ T(S)`. -/
def surfaceTranscendentalProj {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 :=
  Submodule.subtype _ |>.comp
    (Submodule.projectionOnto _ _ (surface_H2_isCompl_ns_transcendental toSpecS).symm)

private lemma surfaceNSProj_mem {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    surfaceNSProj toSpecS x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :=
  (Submodule.projectionOnto _ _ (surface_H2_isCompl_ns_transcendental toSpecS) x).prop

private lemma surfaceTranscendentalProj_mem {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    surfaceTranscendentalProj toSpecS x ∈ surfaceTranscendentalSubspace toSpecS :=
  (Submodule.projectionOnto _ _ (surface_H2_isCompl_ns_transcendental toSpecS).symm x).prop

private lemma surfaceNSProj_of_mem {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    {x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses) :
    surfaceNSProj toSpecS x = x := by
  change (Submodule.projectionOnto _ _
    (surface_H2_isCompl_ns_transcendental toSpecS) x).val = x
  have h := Submodule.projectionOnto_apply_left
    (surface_H2_isCompl_ns_transcendental toSpecS) ⟨x, hx⟩
  exact congrArg Subtype.val h

private lemma surfaceTranscendentalProj_of_mem {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    {x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2}
    (hx : x ∈ surfaceTranscendentalSubspace toSpecS) :
    surfaceTranscendentalProj toSpecS x = x := by
  change (Submodule.projectionOnto _ _
    (surface_H2_isCompl_ns_transcendental toSpecS).symm x).val = x
  have h := Submodule.projectionOnto_apply_left
    (surface_H2_isCompl_ns_transcendental toSpecS).symm ⟨x, hx⟩
  exact congrArg Subtype.val h

private lemma surfaceNSProj_add_transcendentalProj {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    surfaceNSProj toSpecS x + surfaceTranscendentalProj toSpecS x = x := by
  let hc := surface_H2_isCompl_ns_transcendental toSpecS
  let f : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 :=
    surfaceNSProj toSpecS + surfaceTranscendentalProj toSpecS
  have hNS_le : ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) ≤
      LinearMap.eqLocus f LinearMap.id := by
    intro (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) hu
    change surfaceNSProj toSpecS u + surfaceTranscendentalProj toSpecS u = u
    have hu0 : surfaceTranscendentalProj toSpecS u = 0 := by
      change (Submodule.projectionOnto _ _ hc.symm u).val = 0
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hc.symm ⟨u, hu⟩)
    rw [surfaceNSProj_of_mem toSpecS hu, hu0, add_zero]
  have hT_le : surfaceTranscendentalSubspace toSpecS ≤ LinearMap.eqLocus f LinearMap.id := by
    intro v hv
    change surfaceNSProj toSpecS v + surfaceTranscendentalProj toSpecS v = v
    have hv0 : surfaceNSProj toSpecS v = 0 := by
      change (Submodule.projectionOnto _ _ hc v).val = 0
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hc ⟨v, hv⟩)
    rw [hv0, surfaceTranscendentalProj_of_mem toSpecS hv, zero_add]
  have htop : (⊤ : Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).carrier) ≤
      LinearMap.eqLocus f LinearMap.id := by
    rw [← hc.codisjoint.eq_top]
    exact sup_le hNS_le hT_le
  exact htop (Submodule.mem_top (x := x))

/-- Helper: on a surface, if `H^{2,0}(S) = ⊥`, then `Hdg¹(S) = ⊤` and `T(S) = ⊥`! -/
theorem surface_transcendental_eq_bot_of_hodgePiece_2_0_eq_bot {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2 = ⊥) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses = ⊤ ∧
    surfaceTranscendentalSubspace toSpecS = ⊥ := by
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1
  have hpiece1 : V.hodgePiece 1 = ⊤ := by
    have htop : ⨆ r, V.hodgePiece r = ⊤ :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal).2
    rw [eq_top_iff, ← htop]
    refine iSup_le fun r ↦ ?_
    by_cases hr1 : r = 1
    · subst hr1; exact le_rfl
    · have hbot : V.hodgePiece r = ⊥ := by
        by_cases hr2 : r = 2
        · subst hr2; exact h20
        · by_cases hr0 : r = 0
          · subst hr0
            rw [Submodule.eq_bot_iff]; intro x hx
            have hsym := V.hodgeSymmetry 0 x hx
            have hcx0 : complexificationConj V.carrier x = 0 :=
              (Submodule.mem_bot ℂ).mp (h20 ▸ hsym)
            have hx0 : x = 0 := by
              have := congrArg (complexificationConj V.carrier) hcx0
              rwa [complexificationConj_involutive, map_zero] at this
            exact (Submodule.mem_bot ℂ).mpr hx0
          · by_cases hneg : r < 0
            · dsimp only [V, smoothProjective_canonicalPureHodgeStructureEven,
                smoothProjective_canonicalPureHodgeStructure,
                canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
              simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]
              rfl
            · have hgt : 2 < r.toNat := by omega
              have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
              rw [← hcast]
              exact smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 2) (k := 2)
                (toSpecZ := toSpecS) (r := r.toNat) (Or.inl hgt)
      rw [hbot]; exact bot_le
  have hNS_top : V.hodgeClasses = ⊤ := by
    rw [eq_top_iff]; intro v _
    change complexificationMap _ v ∈ V.hodgePiece 1
    rw [hpiece1]; trivial
  have hT_bot : surfaceTranscendentalSubspace toSpecS = ⊥ := by
    have hc := surface_H2_isCompl_ns_transcendental toSpecS
    rw [hNS_top] at hc
    exact disjoint_top.mp hc.disjoint.symm
  exact ⟨hNS_top, hT_bot⟩

/-- Helper: on a surface, if `H^{2,0}(S) ≠ ⊥`, then `T(S) ≠ ⊥`! -/
theorem surface_transcendental_ne_bot_of_hodgePiece_2_0_ne_bot {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2 ≠ ⊥) :
    surfaceTranscendentalSubspace toSpecS ≠ ⊥ := by
  intro hbot
  have hc := surface_H2_isCompl_ns_transcendental toSpecS
  rw [hbot] at hc
  have hNStop : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses = ⊤ := codisjoint_bot.mp hc.codisjoint
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1
  have h1top : V.hodgePiece 1 = ⊤ := by
    rw [eq_top_iff]
    have hall : ∀ x : Complexification V.carrier, x ∈ V.hodgePiece 1 := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => exact Submodule.add_mem _ ha hb
      | tmul c v =>
        have hv : complexificationMap V.carrier v ∈ V.hodgePiece 1 := by
          have hmem : v ∈ V.hodgeClasses := by rw [hNStop]; trivial
          exact hmem
        have hcv : c ⊗ₜ[ℚ] v = c • complexificationMap V.carrier v := by
          change c ⊗ₜ[ℚ] v = c • ((1 : ℂ) ⊗ₜ[ℚ] v)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hcv]; exact Submodule.smul_mem _ c hv
    intro x _; exact hall x
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    V.isInternal).1
  have hdisj : Disjoint (V.hodgePiece 2) (V.hodgePiece 1) :=
    hind.pairwiseDisjoint (by omega : (2 : ℤ) ≠ 1)
  rw [h1top, disjoint_top] at hdisj
  exact h20 hdisj

/-- Helper: the hyperplane piece on a single irreducible component lies in `GSpan`. -/
private lemma hyperplanePiece_mem_smoothGysinSpan {X : Scheme.{u}} {d' : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (d' + 1) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) (η : X)
    [SmoothOfRelativeDimension (d' + 1) (subvarietyToSpecC toSpecX η)] :
    smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1)
        (toSpecX := subvarietyToSpecC toSpecX η) (subvarietyIncl η) rfl
        (by omega : 2 ≤ 2 * (d' + 1)) (by omega : 2 ≤ 2 * (d' + 1)) rfl
        (smoothProjective_pullback (d₁ := d' + 1) (d₂ := d' + 1)
          (toSpecX := subvarietyToSpecC toSpecX η) (subvarietyIncl η) rfl 2
          e.hyperplaneClass) ∈
      Submodule.span ℚ
        {c : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2 |
          ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension d' toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
            (g : Y ⟶ X) (hg : g ≫ toSpecX = toSpecY),
            c = smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
              (toSpecX := toSpecY) (toSpecY := toSpecX) g hg
              (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
              (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))} := by
  let eη : ProjectiveEmbedding (subvarietyToSpecC toSpecX η) :=
    { ambientDim := e.ambientDim
      hom := subvarietyIncl η ≫ e.hom
      isClosedImmersion := inferInstance
      comm := by rw [Category.assoc, e.comm]; rfl }
  have hpb_H : smoothProjective_pullback (d₁ := d' + 1) (d₂ := d' + 1)
      (toSpecX := subvarietyToSpecC toSpecX η) (subvarietyIncl η) rfl 2
      e.hyperplaneClass = eη.hyperplaneClass := by
    change singularCohomologyPullback
        (smoothProjective_pullbackTopMap (d₁ := d' + 1) (d₂ := d' + 1)
          (toSpecX := subvarietyToSpecC toSpecX η) (subvarietyIncl η) rfl) 2
        (singularCohomologyPullback e.analyticTopMap 2 (projHyperplaneClass e.ambientDim)) =
      singularCohomologyPullback eη.analyticTopMap 2 (projHyperplaneClass e.ambientDim)
    rw [← Cohomology.singularCohomologyPullback_comp]
    have hmap : smoothProjective_pullbackTopMap (d₁ := d' + 1) (d₂ := d' + 1)
        (toSpecX := subvarietyToSpecC toSpecX η) (subvarietyIncl η) rfl ≫
        e.analyticTopMap = eη.analyticTopMap := by
      ext x; rfl
    rw [hmap]
  obtain ⟨Y, i, hci, hsmY, hprojY, hbert⟩ :=
    exists_smooth_hyperplane_section_bertini (d' := d')
      (toSpecC := subvarietyToSpecC toSpecX η) eη
  clear hci
  rw [hpb_H, ← hbert, ← @smoothProjective_gysinPushforward_comp Y (subvarietyScheme η) X
    d' (d' + 1) (d' + 1) 0 2 2
    (i ≫ subvarietyToSpecC toSpecX η) (subvarietyToSpecC toSpecX η) toSpecX
    hsmY _ _ hprojY _ _ i rfl (subvarietyIncl η) rfl (by rw [Category.assoc]; rfl)
    (Nat.zero_le (2 * d')) (by omega) (by omega) (by omega) rfl]
  exact Submodule.subset_span ⟨Y, i ≫ subvarietyToSpecC toSpecX η, hsmY, hprojY,
    i ≫ subvarietyIncl η, by rw [Category.assoc]; rfl, rfl⟩

/-- Helper: the class `e.hyperplaneClass` (WITHOUT `[IrreducibleSpace]` assumption!) lies in the `ℚ`-span
of Gysin pushforwards of `1_Y` from smooth `d'`-folds. -/
theorem hyperplaneClass_mem_smoothGysinSpan {X : Scheme.{u}} {d' : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (d' + 1) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    e.hyperplaneClass ∈
      Submodule.span ℚ
        {c : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2 |
          ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension d' toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
            (g : Y ⟶ X) (hg : g ≫ toSpecX = toSpecY),
            c = smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
              (toSpecX := toSpecY) (toSpecY := toSpecX) g hg
              (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
              (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))} := by
  classical
  obtain ⟨hM₀_fin, _, _, hsmooth⟩ :=
    minimalPoints_partition_and_smooth (d := d' + 1) (toSpecC := toSpecX)
  let S₀ : Finset X := hM₀_fin.toFinset
  have hS₀_mem : ∀ η : X, η ∈ S₀ ↔ Order.coheight η = ((0 : ℕ) : ℕ∞) := fun η ↦
    hM₀_fin.mem_toFinset
  let GSpan := Submodule.span ℚ
    {c : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2 |
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d' toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (g : Y ⟶ X) (hg : g ≫ toSpecX = toSpecY),
        c = smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
          (toSpecX := toSpecY) (toSpecY := toSpecX) g hg
          (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))}
  let piece : S₀ → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2 :=
    fun η ↦
      have _ : SmoothOfRelativeDimension (d' + 1) (subvarietyToSpecC toSpecX η.val) :=
        hsmooth η.val ((hS₀_mem η.val).mp η.prop)
      smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1)
        (toSpecX := subvarietyToSpecC toSpecX η.val) (subvarietyIncl η.val) rfl
        (by omega : 2 ≤ 2 * (d' + 1)) (by omega : 2 ≤ 2 * (d' + 1)) rfl
        (smoothProjective_pullback (d₁ := d' + 1) (d₂ := d' + 1)
          (toSpecX := subvarietyToSpecC toSpecX η.val) (subvarietyIncl η.val) rfl 2
          e.hyperplaneClass)
  have hpiece_mem : ∀ η : S₀, piece η ∈ GSpan := fun η ↦ by
    have _ : SmoothOfRelativeDimension (d' + 1) (subvarietyToSpecC toSpecX η.val) :=
      hsmooth η.val ((hS₀_mem η.val).mp η.prop)
    exact hyperplanePiece_mem_smoothGysinSpan (d' := d') e η.val
  -- Prove `∑ η : S₀, piece η = e.hyperplaneClass` via `rationalSingularCupUnit_eq_sum_codimZero`:
  have hsum_eq : ∑ η : S₀, piece η = e.hyperplaneClass := by
    have hpiece_cup : ∀ η : S₀,
        piece η = cohomCast (Nat.zero_add 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 0 2
            (irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecX)
              η.val ((hS₀_mem η.val).mp η.prop)) e.hyperplaneClass) := by
      intro η
      let Z := subvarietyScheme η.val
      let toSpecZ := subvarietyToSpecC toSpecX η.val
      let j : Z ⟶ X := subvarietyIncl η.val
      have _ : SmoothOfRelativeDimension (d' + 1) toSpecZ :=
        hsmooth η.val ((hS₀_mem η.val).mp η.prop)
      let ηZ : Z := genericPoint Z
      have hηZ_coh : Order.coheight ηZ = ((0 : ℕ) : ℕ∞) := by
        change Order.coheight ηZ = (0 : ℕ∞)
        rw [Order.coheight_eq_zero]
        intro y _
        exact specializes_iff_mem_closure.mpr (by rw [genericPoint_spec Z]; exact Set.mem_univ y)
      have hunit_Z :
          irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecZ) ηZ hηZ_coh =
            rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ)) := by
        have hS0Z : ∀ z : Z, z ∈ ({ηZ} : Finset Z) ↔ Order.coheight z = ((0 : ℕ) : ℕ∞) := by
          intro z
          simp only [Finset.mem_singleton]
          constructor
          · rintro rfl; exact hηZ_coh
          · intro hz
            have hspec : ηZ ⤳ z := specializes_iff_mem_closure.mpr (by
              rw [genericPoint_spec Z]; exact Set.mem_univ z)
            have hspec' : z ⤳ ηZ := Order.coheight_eq_zero.mp hz hspec
            exact (hspec.antisymm hspec').symm.eq
        have hsumZ := rationalSingularCupUnit_eq_sum_codimZero (d := d' + 1) (toSpecC := toSpecZ)
          {ηZ} hS0Z
        rw [hsumZ, Finset.sum_eq_single (⟨ηZ, Finset.mem_singleton_self ηZ⟩ : ({ηZ} : Finset Z))]
        · intro z _ hne
          exact (hne (Subtype.ext (Finset.mem_singleton.mp z.prop))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hpush_unit :
          smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1) (toSpecX := toSpecZ)
              j rfl (Nat.zero_le _) (Nat.zero_le _) rfl
              (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ))) =
            irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecX)
              η.val ((hS₀_mem η.val).mp η.prop) := by
        rw [← hunit_Z]
        have hgi := smoothProjective_gysinPushforward_irreducibleCycleClass
          (d_Y := d' + 1) (d_X := d' + 1) (p := 0) (toSpecY := toSpecZ) j rfl ηZ hηZ_coh
        have hbase : j.base ηZ = η.val := subvarietyIncl_genericPoint (toSpecC := toSpecX) η.val
        have haux : ∀ {a : ℕ} (ha : a = 0) {ξ : X} (hξ : ξ = η.val)
            (hcoh : Order.coheight ξ = (a : ℕ∞)) (hle : 2 * a ≤ 2 * (d' + 1))
            (hd : 2 * (d' + 1) - 2 * 0 = 2 * (d' + 1) - 2 * a),
            smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1) (toSpecX := toSpecZ)
                j rfl (Nat.zero_le _) hle hd
                (irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecZ) ηZ hηZ_coh) =
              irreducibleCycleClass (d := d' + 1) (p := a) (toSpecC := toSpecX) ξ hcoh →
            smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1) (toSpecX := toSpecZ)
                j rfl (Nat.zero_le _) (Nat.zero_le _) rfl
                (irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecZ) ηZ hηZ_coh) =
              irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecX)
                η.val ((hS₀_mem η.val).mp η.prop) := by
          rintro _ rfl _ rfl hcoh hle hd h; exact h
        exact haux (by omega : (d' + 1) - ((d' + 1) - 0) = 0) hbase _ _ _ hgi
      have hproj := smoothProjective_gysinPushforward_projection (d₁ := d' + 1) (d₂ := d' + 1)
        (k₁ := 0) (k₂ := 0) (m := 2) (toSpecX := toSpecZ) j rfl
        (by omega) (by omega) rfl (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ)))
        e.hyperplaneClass
      rw [hpush_unit] at hproj
      have hcast_push : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d' + 1)) (hb : b ≤ 2 * (d' + 1))
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a),
          cohomCast hab (smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1)
              (toSpecX := toSpecZ) j rfl ha ha rfl u) =
            smoothProjective_gysinPushforward (d₁ := d' + 1) (d₂ := d' + 1) (toSpecX := toSpecZ)
              j rfl hb hb rfl (cohomCast hab u) := by
        rintro a _ rfl ha hb u; simp [cohomCast]
      have hL := congrArg (cohomCast (Nat.zero_add 2)) hproj
      rw [hcast_push (Nat.zero_add 2) _ (by omega), rationalSingularCupProduct_one_left] at hL
      exact hL
    have hsum_unit :
        ∑ η : S₀, irreducibleCycleClass (d := d' + 1) (p := 0) (toSpecC := toSpecX)
          η.val ((hS₀_mem η.val).mp η.prop) =
        rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) :=
      (rationalSingularCupUnit_eq_sum_codimZero (d := d' + 1) (toSpecC := toSpecX) S₀ hS₀_mem).symm
    simp_rw [hpiece_cup]
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, hsum_unit]
    exact rationalSingularCupProduct_one_left _ 2 e.hyperplaneClass
  rw [← hsum_eq]
  exact Submodule.sum_mem GSpan fun η _ ↦ hpiece_mem η

/-- Helper: the class `e.hyperplaneClass` (without `[IrreducibleSpace]`!) lies in `N¹_sm H²(X)`. -/
theorem hyperplaneClass_mem_smoothConiveauOne {X : Scheme.{u}} {d' : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (d' + 1) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    e.hyperplaneClass ∈ smoothConiveauSubspace 1 (d' + 1) 1 toSpecX := by
  have hmem := hyperplaneClass_mem_smoothGysinSpan (d' := d') e
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun q _ _ h ↦ Submodule.smul_mem _ q h) hmem
  rintro _ ⟨Y, toSpecY, hsmY, hprojY, g, hg, rfl⟩
  have haux : ∀ {a : ℕ} (ha : a = 0)
      (h1 : a ≤ 2 * d') (h2 : 2 * 1 ≤ 2 * (d' + 1)) (hd : 2 * d' - a = 2 * (d' + 1) - 2 * 1),
      ∃ u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a,
        smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
            (toSpecX := toSpecY) (toSpecY := toSpecX) g hg h1 h2 hd u =
          smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
            (toSpecX := toSpecY) (toSpecY := toSpecX) g hg
            (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) := by
    rintro _ rfl h1 h2 hd
    exact ⟨rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)), rfl⟩
  obtain ⟨u, hu⟩ := haux (a := 2 * (1 - ((d' + 1) - d')))
    (by omega) (by omega) (by omega) (by omega)
  exact Submodule.subset_span ⟨Y, d', toSpecY, hsmY, hprojY, g, hg, by omega, by omega,
    by omega, u, hu⟩

/-- Helper: pullback along the right product `𝟙 X × g` preserves the external product. -/
private lemma pullback_fiberProdMapRight_externalProd {X W Y : Scheme.{u}} {d₁ d_W d₂ a b : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d_W toSpecW]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecY]
    (g : W ⟶ Y) (hg : g ≫ toSpecY = toSpecW)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b) :
    let F := fiberProdMap (𝟙 X) g (Category.id_comp toSpecX) hg
    let hF := fiberProdMap_comm (𝟙 X) g (Category.id_comp toSpecX) hg
    smoothProjective_pullback (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF (a + b)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a b u v) =
      smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
        (toSpecX := toSpecX) (toSpecY := toSpecW) a b u
        (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg b v) := by
  intro F hF
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF a b]
  congr 1
  · have hcomm1 : F ≫ fiberProdFst toSpecX toSpecY = fiberProdFst toSpecX toSpecW := by
      dsimp only [F, fiberProdMap, fiberProdFst]
      rw [pullback.lift_fst, Category.comp_id]
    rw [← smoothProjective_pullback_comp (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) (d₃ := d₁)
      F hF (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
      (by rw [Category.assoc, fiberProdFst_comm, hF]),
      smoothProjective_pullback_congr hcomm1 _ _ a]
  · have hcomm2 : F ≫ fiberProdSnd toSpecX toSpecY = fiberProdSnd toSpecX toSpecW ≫ g := by
      dsimp only [F, fiberProdMap, fiberProdSnd]
      rw [pullback.lift_snd]
    rw [← smoothProjective_pullback_comp (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) (d₃ := d₂)
      F hF (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
      (by rw [Category.assoc, fiberProdSnd_comm, hF]),
      ← smoothProjective_pullback_comp (d₁ := d₁ + d_W) (d₂ := d_W) (d₃ := d₂)
      (fiberProdSnd toSpecX toSpecW) (fiberProdSnd_comm toSpecX toSpecW) g hg
      (by rw [Category.assoc, hg, fiberProdSnd_comm]),
      smoothProjective_pullback_congr hcomm2 _ _ b]

/-- Helper: cup product of external products
`(u₁ ⊠ v₁) ⌣ (u₂ ⊠ v₂) = (-1)^{b₁ a₂} (u₁ ⌣ u₂) ⊠ (v₁ ⌣ v₂)`. -/
private lemma smoothProjective_externalProd_cup_externalProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a₁ b₁ a₂ b₂ : ℕ)
    (u₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₁)
    (v₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₁)
    (u₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₂)
    (v₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₂) :
    cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂))
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (a₁ + b₁) (a₂ + b₂)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a₁ b₁ u₁ v₁)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ b₂ u₂ v₂)) =
    ((-1 : ℚ) ^ (b₁ * a₂)) •
      smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (a₁ + a₂) (b₁ + b₂)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) a₁ a₂ u₁ u₂)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) b₁ b₂ v₁ v₂) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  let U₁ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₁ u₁
  let V₁ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₁ v₁
  let U₂ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₂ u₂
  let V₂ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₂ v₂
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₁ a₂ u₁ u₂,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₁ b₂ v₁ v₂]
  change cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂))
      (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
        (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
        (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
    ((-1 : ℚ) ^ (b₁ * a₂)) •
      rationalSingularCupProduct _ (a₁ + a₂) (b₁ + b₂)
        (rationalSingularCupProduct _ a₁ a₂ U₁ U₂)
        (rationalSingularCupProduct _ b₁ b₂ V₁ V₂)
  have h1 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY)
    U₁ V₁ (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)
  have h2 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY) V₁ U₂ V₂
  have h3 := smoothProjective_cup_comm (d := d₁ + d₂) (toSpecC := toSpecXY) U₂ V₁
  have h4 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY) U₂ V₁ V₂
  have h5 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY)
    U₁ U₂ (rationalSingularCupProduct _ b₁ b₂ V₁ V₂)
  have hmid :
      cohomCast (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂))
        (rationalSingularCupProduct _ b₁ (a₂ + b₂) V₁
          (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) •
        rationalSingularCupProduct _ a₂ (b₁ + b₂) U₂
          (rationalSingularCupProduct _ b₁ b₂ V₁ V₂) := by
    rw [← h2, ← h4]
    have hswap : ∀ {m : ℕ} (hm : b₁ + a₂ = m) (hsum : m + b₂ = a₂ + (b₁ + b₂))
        (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (b₁ + a₂)),
        cohomCast (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂))
          (cohomCast (Nat.add_assoc b₁ a₂ b₂) (rationalSingularCupProduct _ (b₁ + a₂) b₂ w V₂)) =
        cohomCast hsum (rationalSingularCupProduct _ m b₂ (cohomCast hm w) V₂) := by
      rintro _ rfl hsum w; rw [cohomCast_comp]; rfl
    rw [hswap (Nat.add_comm b₁ a₂) (Nat.add_assoc a₂ b₁ b₂), h3, map_smul, LinearMap.smul_apply,
      map_smul, mul_comm a₂ b₁]
  have hstep1 :
      cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = a₁ + (a₂ + (b₁ + b₂)))
        (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
          (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
          (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) •
        rationalSingularCupProduct _ a₁ (a₂ + (b₁ + b₂)) U₁
          (rationalSingularCupProduct _ a₂ (b₁ + b₂) U₂
            (rationalSingularCupProduct _ b₁ b₂ V₁ V₂)) := by
    have haux1 :
        cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = a₁ + (a₂ + (b₁ + b₂)))
          (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
            (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
            (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
        cohomCast (by omega : a₁ + (b₁ + (a₂ + b₂)) = a₁ + (a₂ + (b₁ + b₂)))
          (cohomCast (Nat.add_assoc a₁ b₁ (a₂ + b₂))
            (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
              (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
              (rationalSingularCupProduct _ a₂ b₂ U₂ V₂))) := by
      rw [cohomCast_comp]
    rw [haux1, h1]
    have haux2 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hs : a₁ + m₁ = a₁ + m₂)
        (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) m₁),
        cohomCast hs (rationalSingularCupProduct _ a₁ m₁ U₁ w) =
        rationalSingularCupProduct _ a₁ m₂ U₁ (cohomCast hm w) := by
      rintro _ _ rfl _ w; rfl
    rw [haux2 (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂)) _, hmid, map_smul]
  have hstep2 := congrArg
    (cohomCast (by omega : a₁ + (a₂ + (b₁ + b₂)) = (a₁ + a₂) + (b₁ + b₂))) hstep1
  rw [cohomCast_comp] at hstep2
  rw [hstep2, map_smul, ← h5, cohomCast_comp]
  rfl

/-- **RIGHT-PRODUCT GYSIN PUSHFORWARD IDENTITY (`gysinPushforward_prodMapRight_externalProd`)**:
For every `g : W^{d_W} ⟶ Y^{d₂}` and all `γ ∈ H^{2p}(X)`, `δ ∈ H^{2(q - (d₂ - d_W))}(W)`:
`(𝟙 X × g)_*(γ ⊠ δ) = γ ⊠ (g_* δ)`! -/
theorem gysinPushforward_prodMapRight_externalProd {X W Y : Scheme.{u}} {d₁ d_W d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d_W toSpecW]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecY]
    (g : W ⟶ Y) (hg : g ≫ toSpecY = toSpecW)
    (hd : d_W ≤ d₂) (hcod : d₂ - d_W ≤ q) (hp : p ≤ d₁) (hq : q ≤ d₂)
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p))
    (δ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) (2 * (q - (d₂ - d_W)))) :
    let F := fiberProdMap (𝟙 X) g (Category.id_comp toSpecX) hg
    let hF := fiberProdMap_comm (𝟙 X) g (Category.id_comp toSpecX) hg
    let kW := 2 * p + 2 * (q - (d₂ - d_W))
    let kY := 2 * (p + q)
    smoothProjective_gysinPushforward (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF
        (by omega : kW ≤ 2 * (d₁ + d_W)) (by omega : kY ≤ 2 * (d₁ + d₂)) (by omega)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
          (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ) =
      cohomCast (by omega : 2 * p + 2 * q = kY)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) γ
          (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) g hg
            (by omega) (by omega) (by omega) δ)) := by
  intro F hF kW kY
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  have hkY : kY ≤ 2 * (d₁ + d₂) := by omega
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₁ + d₂)
    (toSpecC := toSpecXY) hkY
  ext w
  let k_rem := 2 * (d₁ + d₂) - kY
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
    change smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkY _ w₀ =
      smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkY _ w₀
    rw [smoothProjective_gysinPushforward_pairing (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF
      (by omega : kW ≤ 2 * (d₁ + d_W)) hkY (by omega)]
    have hpb_w0 : cohomCast (by omega : k_rem = 2 * (d₁ + d_W) - kW)
        (smoothProjective_pullback (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF k_rem w₀) =
        cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d₁ + d_W) - kW)
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
            (toSpecX := toSpecX) (toSpecY := toSpecW) a.val (k_rem - a.val) α₁
            (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂)) := by
      dsimp only [w₀]
      have haux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hm2 : m₂ = 2 * (d₁ + d_W) - kW)
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) m₁),
          cohomCast hm2 (smoothProjective_pullback (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF m₂
            (cohomCast hm v)) =
          cohomCast (hm.trans hm2)
            (smoothProjective_pullback (d₁ := d₁ + d_W) (d₂ := d₁ + d₂) F hF m₁ v) := by
        rintro _ _ rfl hm2 v; rfl
      rw [haux (by omega) (by omega), pullback_fiberProdMapRight_externalProd]
    rw [hpb_w0]
    by_cases ha_eq : a.val = 2 * (d₁ - p)
    · have htrL := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d_W)
        (toSpecX := toSpecX) (toSpecY := toSpecW) (k := kW)
        ⟨2 * p, by omega⟩ ⟨2 * p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        γ (cohomCast (by dsimp [kW]; omega : 2 * (q - (d₂ - d_W)) = kW - 2 * p) δ)
        (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁)
        (cohomCast (by dsimp [kW, k_rem, kY]; omega :
          k_rem - a.val = 2 * d_W - (kW - 2 * p))
          (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂))
      have htrR := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (k := kY)
        ⟨2 * p, by omega⟩ ⟨2 * p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        γ (cohomCast (by dsimp [kY]; omega : 2 * q = kY - 2 * p)
          (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
            (by omega) (by omega) (by omega) δ))
        (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁)
        (cohomCast (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - (kY - 2 * p)) α₂)
      simp only [↓reduceDIte] at htrL htrR
      have hsignL : ((-1 : ℚ) ^ ((kW - 2 * p) * (2 * d₁ - 2 * p))) = 1 := by
        apply Even.neg_one_pow
        exact Even.mul_left ⟨d₁ - p, by omega⟩ _
      have hsignR : ((-1 : ℚ) ^ ((kY - 2 * p) * (2 * d₁ - 2 * p))) = 1 := by
        apply Even.neg_one_pow
        exact Even.mul_left ⟨d₁ - p, by omega⟩ _
      rw [hsignL, one_mul] at htrL
      rw [hsignR, one_mul] at htrR
      have hcast_L :
          smoothProjective_rationalPoincarePairing (d := d₁ + d_W)
              (toSpecC := fiberProdToSpecC toSpecX toSpecW) (by omega : kW ≤ 2 * (d₁ + d_W))
              (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ)
              (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d₁ + d_W) - kW)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                  (toSpecX := toSpecX) (toSpecY := toSpecW) a.val (k_rem - a.val) α₁
                  (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂))) =
            smoothProjective_rationalPoincarePairing (d := d₁) (toSpecC := toSpecX)
              (by omega : 2 * p ≤ 2 * d₁) γ (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁) *
            smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW)
              (by omega : kW - 2 * p ≤ 2 * d_W)
              (cohomCast (by dsimp [kW]; omega : 2 * (q - (d₂ - d_W)) = kW - 2 * p) δ)
              (cohomCast (by dsimp [kW, k_rem, kY]; omega :
                k_rem - a.val = 2 * d_W - (kW - 2 * p))
                (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂)) := by
        dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        rw [← htrL]
        congr 1
        have haux : ∀ {n₁ m₁ m₂ s : ℕ} (hn₁ : n₁ = kW - 2 * p)
            (hm₁ : m₁ = 2 * d₁ - 2 * p)
            (hm₂ : m₂ = 2 * d_W - (kW - 2 * p)) (hs : m₁ + m₂ = s)
            (h1 : 2 * p + n₁ = kW) (h2 : 2 * p + (kW - 2 * p) = kW)
            (h3 : kW + s = 2 * (d₁ + d_W))
            (h4 : kW + ((2 * d₁ - 2 * p) + (2 * d_W - (kW - 2 * p))) = 2 * (d₁ + d_W))
            (d' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) n₁)
            (a1 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
            (a2 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) m₂),
            cohomCast h3
              (rationalSingularCupProduct _ kW s
                (cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                  (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) n₁ γ d'))
                (cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                  (toSpecX := toSpecX) (toSpecY := toSpecW) m₁ m₂ a1 a2))) =
            cohomCast h4
              (rationalSingularCupProduct _ kW ((2 * d₁ - 2 * p) + (2 * d_W - (kW - 2 * p)))
                (cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                  (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (kW - 2 * p) γ
                  (cohomCast hn₁ d')))
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                  (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * d₁ - 2 * p)
                  (2 * d_W - (kW - 2 * p))
                  (cohomCast hm₁ a1) (cohomCast hm₂ a2))) := by
          rintro _ _ _ _ rfl rfl rfl rfl _ _ _ _ d' a1 a2
          simp only [cohomCast, LinearMap.id_apply]
        exact haux (by dsimp [kW]; omega) (by omega) (by dsimp [kW, k_rem, kY]; omega)
          (by omega) rfl (by dsimp [kW]; omega) _ _ δ α₁ _
      have hcast_R :
          smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkY
              (cohomCast (by omega : 2 * p + 2 * q = kY)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) γ
                  (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
                    (by omega) (by omega) (by omega) δ))) w₀ =
            smoothProjective_rationalPoincarePairing (d := d₁) (toSpecC := toSpecX)
              (by omega : 2 * p ≤ 2 * d₁) γ (cohomCast (by omega : a.val = 2 * d₁ - 2 * p) α₁) *
            smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY)
              (by omega : kY - 2 * p ≤ 2 * d₂)
              (cohomCast (by dsimp [kY]; omega : 2 * q = kY - 2 * p)
                (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
                  (by omega) (by omega) (by omega) δ))
              (cohomCast (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - (kY - 2 * p))
                α₂) := by
        dsimp only [smoothProjective_rationalPoincarePairing, w₀, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        rw [← htrR]
        congr 1
        have haux : ∀ {n₁ m₁ m₂ s : ℕ} (hn₁ : n₁ = kY - 2 * p)
            (hm₁ : m₁ = 2 * d₁ - 2 * p) (hm₂ : m₂ = 2 * d₂ - (kY - 2 * p)) (hs : m₁ + m₂ = s)
            (h1 : 2 * p + n₁ = kY) (h2 : 2 * p + (kY - 2 * p) = kY)
            (h3 : kY + s = 2 * (d₁ + d₂))
            (h4 : kY + ((2 * d₁ - 2 * p) + (2 * d₂ - (kY - 2 * p))) = 2 * (d₁ + d₂))
            (d' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) n₁)
            (a1 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
            (a2 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₂),
            cohomCast h3
              (rationalSingularCupProduct _ kY s
                (cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) n₁ γ d'))
                (cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ m₂ a1 a2))) =
            cohomCast h4
              (rationalSingularCupProduct _ kY ((2 * d₁ - 2 * p) + (2 * d₂ - (kY - 2 * p)))
                (cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (kY - 2 * p) γ
                  (cohomCast hn₁ d')))
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * d₁ - 2 * p) (2 * d₂ - (kY - 2 * p))
                  (cohomCast hm₁ a1) (cohomCast hm₂ a2))) := by
          rintro _ _ _ _ rfl rfl rfl rfl _ _ _ _ d' a1 a2; rfl
        exact haux (by dsimp [kY]; omega) (by omega) (by dsimp [k_rem, kY]; omega)
          (by omega) (by omega) (by omega) _ _ _ α₁ α₂
      rw [hcast_L, hcast_R]
      congr 1
      have hg_pair := smoothProjective_gysinPushforward_pairing (d₁ := d_W) (d₂ := d₂) g hg
        (by omega : 2 * (q - (d₂ - d_W)) ≤ 2 * d_W) (by omega : 2 * q ≤ 2 * d₂) (by omega)
        δ (cohomCast (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - 2 * q) α₂)
      have haux_pair :
          smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW)
              (by omega : kW - 2 * p ≤ 2 * d_W)
              (cohomCast (by dsimp [kW]; omega : 2 * (q - (d₂ - d_W)) = kW - 2 * p) δ)
              (cohomCast (by dsimp [kW, k_rem, kY]; omega :
                k_rem - a.val = 2 * d_W - (kW - 2 * p))
                (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂)) =
            smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW)
              (by omega : 2 * (q - (d₂ - d_W)) ≤ 2 * d_W) δ
              (cohomCast (by omega : 2 * d₂ - 2 * q = 2 * d_W - 2 * (q - (d₂ - d_W)))
                (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (2 * d₂ - 2 * q)
                  (cohomCast (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - 2 * q)
                    α₂))) := by
        have h1 : ∀ {m₁ m₂ r₁ r₂ : ℕ} (hm : m₁ = m₂) (hr : r₁ = r₂)
            (h1 : m₁ ≤ 2 * d_W) (h2 : m₂ ≤ 2 * d_W) (he1 : r₁ = 2 * d_W - m₁)
            (he2 : r₂ = 2 * d_W - m₂)
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) m₁)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) r₁),
            smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW) h2
              (cohomCast hm x) (cohomCast he2 (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g
                hg r₂ (cohomCast hr y))) =
            smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW) h1 x
              (cohomCast he1 (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg r₁ y)) := by
          rintro _ _ _ _ rfl rfl _ _ _ _ x y; rfl
        have h2 := h1 (by dsimp [kW]; omega : 2 * (q - (d₂ - d_W)) = kW - 2 * p)
          (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - 2 * q)
          (by omega) (by omega) (by dsimp [kW, k_rem, kY]; omega)
          (by dsimp [kW]; omega) δ α₂
        have h3 : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (he : r₂ = 2 * d_W - 2 * (q - (d₂ - d_W)))
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) r₁),
            cohomCast (hr.trans he) (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg r₁ y) =
            cohomCast he (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg r₂
              (cohomCast hr y)) := by
          rintro _ _ rfl _ y; rfl
        rw [← h3 (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - 2 * q)
          (by omega : 2 * d₂ - 2 * q = 2 * d_W - 2 * (q - (d₂ - d_W))) α₂]
        have h4 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1 : m₁ ≤ 2 * d_W) (h2 : m₂ ≤ 2 * d_W)
            (e1 : k_rem - a.val = 2 * d_W - m₁) (e2 : k_rem - a.val = 2 * d_W - m₂)
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) m₁)
            (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) (k_rem - a.val)),
            smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW) h2
              (cohomCast hm x) (cohomCast e2 z) =
            smoothProjective_rationalPoincarePairing (d := d_W) (toSpecC := toSpecW) h1 x
              (cohomCast e1 z) := by
          rintro _ _ rfl _ _ _ _ x z; rfl
        exact h4 (by dsimp [kW]; omega) (by omega) (by omega)
          (by dsimp [k_rem, kY]; omega) (by dsimp [kW, k_rem, kY]; omega) δ _
      have haux_pairR :
          smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY)
              (by omega : kY - 2 * p ≤ 2 * d₂)
              (cohomCast (by dsimp [kY]; omega : 2 * q = kY - 2 * p)
                (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
                  (by omega) (by omega) (by omega) δ))
              (cohomCast (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - (kY - 2 * p))
                α₂) =
            smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY)
              (by omega : 2 * q ≤ 2 * d₂)
              (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
                (by omega) (by omega) (by omega) δ)
              (cohomCast (by dsimp [k_rem, kY]; omega : k_rem - a.val = 2 * d₂ - 2 * q) α₂) := by
        have h4 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1 : m₁ ≤ 2 * d₂) (h2 : m₂ ≤ 2 * d₂)
            (e1 : k_rem - a.val = 2 * d₂ - m₁) (e2 : k_rem - a.val = 2 * d₂ - m₂)
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₁)
            (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k_rem - a.val)),
            smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY) h2
              (cohomCast hm x) (cohomCast e2 z) =
            smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY) h1 x
              (cohomCast e1 z) := by
          rintro _ _ rfl _ _ _ _ x z; rfl
        exact h4 (by dsimp [kY]; omega) (by omega) (by omega)
          (by dsimp [k_rem, kY]; omega) (by dsimp [k_rem, kY]; omega) _ α₂
      rw [haux_pair, haux_pairR, hg_pair]
    · -- Off-diagonal Künneth degree `a ≠ 2 * (d₁ - p)`: both pairings vanish!
      have hL0 :
          smoothProjective_rationalPoincarePairing (d := d₁ + d_W)
              (toSpecC := fiberProdToSpecC toSpecX toSpecW) (by omega : kW ≤ 2 * (d₁ + d_W))
              (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ)
              (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d₁ + d_W) - kW)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                  (toSpecX := toSpecX) (toSpecY := toSpecW) a.val (k_rem - a.val) α₁
                  (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂))) =
            0 := by
        by_cases hbound : 2 * p + a.val ≤ 2 * d₁ ∧
            2 * (q - (d₂ - d_W)) + (k_rem - a.val) ≤ 2 * d_W
        · omega
        · by_cases hgt1 : 2 * d₁ < 2 * p + a.val
          · -- Cup on `X` vanishes since degree > `2 d₁`:
            dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.comp_apply]
            have hcup0 : cohomCast (by omega : kW + (2 * (d₁ + d_W) - kW) = 2 * (d₁ + d_W))
                (rationalSingularCupProduct _ kW (2 * (d₁ + d_W) - kW)
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                    (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ)
                  (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d₁ + d_W) - kW)
                    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                      (toSpecX := toSpecX) (toSpecY := toSpecW) a.val (k_rem - a.val) α₁
                      (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg
                        (k_rem - a.val) α₂)))) =
                0 := by
              have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₁)
                (toSpecC := toSpecX) (m := 2 * p + a.val) hgt1
              have hprod :
                  rationalSingularCupProduct _ (2 * p) a.val γ α₁ = 0 := hsub.elim _ 0
              have hre := smoothProjective_externalProd_cup_externalProd (d₁ := d₁) (d₂ := d_W)
                (toSpecX := toSpecX) (toSpecY := toSpecW)
                (2 * p) (2 * (q - (d₂ - d_W))) a.val (k_rem - a.val)
                γ δ α₁ (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂)
              have hcast_cup :
                  cohomCast (by omega : kW + (2 * (d₁ + d_W) - kW) = 2 * (d₁ + d_W))
                    (rationalSingularCupProduct _ kW (2 * (d₁ + d_W) - kW)
                      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                        (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p)
                        (2 * (q - (d₂ - d_W))) γ δ)
                      (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d₁ + d_W) - kW)
                        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                          (toSpecX := toSpecX) (toSpecY := toSpecW) a.val (k_rem - a.val) α₁
                          (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg
                            (k_rem - a.val) α₂)))) =
                  cohomCast (by omega : (2 * p + a.val) +
                      (2 * (q - (d₂ - d_W)) + (k_rem - a.val)) = 2 * (d₁ + d_W))
                    (((-1 : ℚ) ^ (2 * (q - (d₂ - d_W)) * a.val)) •
                      smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                        (toSpecX := toSpecX) (toSpecY := toSpecW)
                        (2 * p + a.val) (2 * (q - (d₂ - d_W)) + (k_rem - a.val))
                        (rationalSingularCupProduct _ (2 * p) a.val γ α₁)
                        (rationalSingularCupProduct _ (2 * (q - (d₂ - d_W))) (k_rem - a.val) δ
                          (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg
                            (k_rem - a.val) α₂))) := by
                have haux : ∀ {s : ℕ} (hs : a.val + (k_rem - a.val) = s)
                    (h1 : kW + s = 2 * (d₁ + d_W))
                    (h2 : (2 * p + 2 * (q - (d₂ - d_W))) + (a.val + (k_rem - a.val)) =
                      (2 * p + a.val) + (2 * (q - (d₂ - d_W)) + (k_rem - a.val)))
                    (h3 : (2 * p + a.val) + (2 * (q - (d₂ - d_W)) + (k_rem - a.val)) =
                      2 * (d₁ + d_W))
                    (u : RationalSingularCohomology _ (a.val + (k_rem - a.val))),
                    cohomCast h1 (rationalSingularCupProduct _ kW s
                      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                        (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p)
                        (2 * (q - (d₂ - d_W))) γ δ)
                      (cohomCast hs u)) =
                    cohomCast h3 (cohomCast h2 (rationalSingularCupProduct _
                      (2 * p + 2 * (q - (d₂ - d_W))) (a.val + (k_rem - a.val))
                      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                        (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p)
                        (2 * (q - (d₂ - d_W))) γ δ)
                      u)) := by
                  rintro _ rfl h1 h2 h3 u; rw [cohomCast_comp]; rfl
                rw [haux (by omega) _ (by omega) (by omega), hre]
              rw [hcast_cup, hprod, map_zero, LinearMap.zero_apply, smul_zero, map_zero]
            rw [hcup0, map_zero]
          · have hgt2 : 2 * d_W < 2 * (q - (d₂ - d_W)) + (k_rem - a.val) := by omega
            dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.comp_apply]
            have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d_W)
              (toSpecC := toSpecW) (m := 2 * (q - (d₂ - d_W)) + (k_rem - a.val)) hgt2
            have hprod : rationalSingularCupProduct _ (2 * (q - (d₂ - d_W))) (k_rem - a.val) δ
                (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂) = 0 :=
              hsub.elim _ 0
            have hre := smoothProjective_externalProd_cup_externalProd (d₁ := d₁) (d₂ := d_W)
              (toSpecX := toSpecX) (toSpecY := toSpecW)
              (2 * p) (2 * (q - (d₂ - d_W))) a.val (k_rem - a.val)
              γ δ α₁ (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg (k_rem - a.val) α₂)
            have hcup0 : cohomCast (by omega : kW + (2 * (d₁ + d_W) - kW) = 2 * (d₁ + d_W))
                (rationalSingularCupProduct _ kW (2 * (d₁ + d_W) - kW)
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                    (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ)
                  (cohomCast (by omega : a.val + (k_rem - a.val) = 2 * (d₁ + d_W) - kW)
                    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                      (toSpecX := toSpecX) (toSpecY := toSpecW) a.val (k_rem - a.val) α₁
                      (smoothProjective_pullback (d₁ := d_W) (d₂ := d₂) g hg
                        (k_rem - a.val) α₂)))) = 0 := by
              have haux : ∀ {s : ℕ} (hs : a.val + (k_rem - a.val) = s)
                  (h1 : kW + s = 2 * (d₁ + d_W))
                  (h2 : (2 * p + 2 * (q - (d₂ - d_W))) + (a.val + (k_rem - a.val)) =
                    (2 * p + a.val) + (2 * (q - (d₂ - d_W)) + (k_rem - a.val)))
                  (h3 : (2 * p + a.val) + (2 * (q - (d₂ - d_W)) + (k_rem - a.val)) =
                    2 * (d₁ + d_W))
                  (u : RationalSingularCohomology _ (a.val + (k_rem - a.val))),
                  cohomCast h1 (rationalSingularCupProduct _ kW s
                    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                      (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ)
                    (cohomCast hs u)) =
                  cohomCast h3 (cohomCast h2 (rationalSingularCupProduct _
                    (2 * p + 2 * (q - (d₂ - d_W))) (a.val + (k_rem - a.val))
                    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d_W)
                      (toSpecX := toSpecX) (toSpecY := toSpecW) (2 * p) (2 * (q - (d₂ - d_W))) γ δ)
                    u)) := by
                rintro _ rfl h1 h2 h3 u; rw [cohomCast_comp]; rfl
              rw [haux (by omega) _ (by omega) (by omega), hre, hprod, map_zero, smul_zero,
                map_zero]
            rw [hcup0, map_zero]
      have hR0 :
          smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hkY
              (cohomCast (by omega : 2 * p + 2 * q = kY)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) γ
                  (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
                    (by omega) (by omega) (by omega) δ))) w₀ = 0 := by
        let gδ := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d₂) (k₂ := 2 * q) g hg
          (by omega) (by omega) (by omega) δ
        dsimp only [smoothProjective_rationalPoincarePairing, w₀, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        have hre := smoothProjective_externalProd_cup_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) a.val (k_rem - a.val)
          γ gδ α₁ α₂
        have hcup_eq : cohomCast (by omega : kY + k_rem = 2 * (d₁ + d₂))
            (rationalSingularCupProduct _ kY k_rem
              (cohomCast (by omega : 2 * p + 2 * q = kY)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) γ gδ))
              (cohomCast (by omega : a.val + (k_rem - a.val) = k_rem)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k_rem - a.val) α₁ α₂))) =
            cohomCast (by omega : (2 * p + a.val) + (2 * q + (k_rem - a.val)) = 2 * (d₁ + d₂))
              (((-1 : ℚ) ^ (2 * q * a.val)) •
                smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY)
                  (2 * p + a.val) (2 * q + (k_rem - a.val))
                  (rationalSingularCupProduct _ (2 * p) a.val γ α₁)
                  (rationalSingularCupProduct _ (2 * q) (k_rem - a.val) gδ α₂)) := by
          have haux : ∀ {s₁ s₂ : ℕ} (hs₁ : 2 * p + 2 * q = s₁) (hs₂ : a.val + (k_rem - a.val) = s₂)
              (h1 : s₁ + s₂ = 2 * (d₁ + d₂))
              (h2 : (2 * p + 2 * q) + (a.val + (k_rem - a.val)) =
                (2 * p + a.val) + (2 * q + (k_rem - a.val)))
              (h3 : (2 * p + a.val) + (2 * q + (k_rem - a.val)) = 2 * (d₁ + d₂))
              (u₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (2 * p + 2 * q))
              (u₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY))
                (a.val + (k_rem - a.val))),
              cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                s₁ s₂ (cohomCast hs₁ u₁) (cohomCast hs₂ u₂)) =
              cohomCast h3 (cohomCast h2 (rationalSingularCupProduct
                (TopCat.of (ComplexPoints toSpecXY))
                (2 * p + 2 * q) (a.val + (k_rem - a.val)) u₁ u₂)) := by
            rintro _ _ rfl rfl h1 h2 h3 u₁ u₂; rw [cohomCast_comp]; rfl
          rw [haux (by omega) (by omega) _ (by omega) (by omega), hre]
        rw [hcup_eq]
        by_cases hgt1 : 2 * d₁ < 2 * p + a.val
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₁)
            (toSpecC := toSpecX) (m := 2 * p + a.val) hgt1
          rw [hsub.elim (rationalSingularCupProduct _ (2 * p) a.val γ α₁) 0, map_zero,
            LinearMap.zero_apply, smul_zero, map_zero, map_zero]
        · have hgt2 : 2 * d₂ < 2 * q + (k_rem - a.val) := by omega
          have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₂)
            (toSpecC := toSpecY) (m := 2 * q + (k_rem - a.val)) hgt2
          rw [hsub.elim (rationalSingularCupProduct _ (2 * q) (k_rem - a.val) gδ α₂) 0,
            map_zero, smul_zero, map_zero, map_zero]
      rw [hL0, hR0]

/-- Helper: embedding of the general Künneth `a`-component
`kunnethSummandMap a : H^a(X) ⊗ H^{k - a}(Y) →ₗ[ℚ] H^k(X × Y)`. -/
def kunnethSummandMap {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (k : ℕ) (a : Fin (k + 1)) :
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k :=
  (cohomCastEquiv (by omega : a.val + (k - a.val) = k)).toLinearMap.comp
    (TensorProduct.lift (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)))

/-- Helper: the `ℂ`-base change of an injective `ℚ`-linear map is injective. -/
private lemma baseChange_injective_of_injective {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    {f : M →ₗ[ℚ] N} (hf : Function.Injective f) :
    Function.Injective (LinearMap.baseChange ℂ f) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have h1 := congrArg (LinearMap.baseChange ℂ g) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id,
    LinearMap.id_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg,
    LinearMap.baseChange_id, LinearMap.id_apply] at h1
  exact h1

/-- Helper: the `ℂ`-dimension of the complexified subspace equals the rational dimension. -/
private lemma finrank_complexifySubmodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (W : Submodule ℚ V) :
    Module.finrank ℂ (complexifySubmodule W) = Module.finrank ℚ W := by
  have hrange : complexifySubmodule W = LinearMap.range (LinearMap.baseChange ℂ W.subtype) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨complexificationMap W ⟨w, hw⟩, rfl⟩
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul c w => exact tmul_mem_complexifySubmodule c w.prop
  have hinj : Function.Injective (LinearMap.baseChange ℂ W.subtype) :=
    baseChange_injective_of_injective W.injective_subtype
  let e : Complexification W ≃ₗ[ℂ] complexifySubmodule W :=
    (LinearEquiv.ofInjective (LinearMap.baseChange ℂ W.subtype) hinj).trans
      (LinearEquiv.ofEq _ _ hrange.symm)
  rw [← e.finrank_eq]
  let b := Module.finBasis ℚ W
  have hfinC : Module.finrank ℂ (Complexification W) = Fintype.card (Fin (Module.finrank ℚ W)) :=
    Module.finrank_eq_card_basis (b.baseChange ℂ)
  rw [hfinC, Fintype.card_fin]

/-- Helper: the complexification of a finite-dimensional `ℚ`-space is finite-dimensional over `ℂ`. -/
private lemma finite_complexification {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : Module.Finite ℂ (Complexification V) :=
  Module.Finite.of_basis ((Module.finBasis ℚ V).baseChange ℂ)

/-- Helper: the complexified subspace is finite-dimensional over `ℂ`. -/
private lemma finite_complexifySubmodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (W : Submodule ℚ V) :
    Module.Finite ℂ (complexifySubmodule W) := by
  have hrange : complexifySubmodule W = LinearMap.range (LinearMap.baseChange ℂ W.subtype) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨complexificationMap W ⟨w, hw⟩, rfl⟩
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul c w => exact tmul_mem_complexifySubmodule c w.prop
  have hinj : Function.Injective (LinearMap.baseChange ℂ W.subtype) :=
    baseChange_injective_of_injective W.injective_subtype
  let e : Complexification W ≃ₗ[ℂ] complexifySubmodule W :=
    (LinearEquiv.ofInjective (LinearMap.baseChange ℂ W.subtype) hinj).trans
      (LinearEquiv.ofEq _ _ hrange.symm)
  exact Module.Finite.of_basis (((Module.finBasis ℚ W).baseChange ℂ).map e)

/-- Helper: an element in a supremum of finite submodules is written as a finite sum. -/
private lemma mem_finset_sup_exists_sum {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {f : ι → Submodule R M} {x : M}
    (hx : x ∈ s.sup f) :
    ∃ g : ι → M, (∀ i ∈ s, g i ∈ f i) ∧ x = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sup_empty, Submodule.mem_bot] at hx
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simpa using hx⟩
  | insert a t ha ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    obtain ⟨g, hg, rfl⟩ := ih hz
    refine ⟨fun i ↦ if i = a then y else g i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa using hy
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
        simpa [hne] using hg i hit
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hne]

/-- Helper: component decomposition of `smoothProjective_kunneth_equiv` via `kunnethSummandMap`. -/
lemma kunneth_decomp_sum {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ)
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k) :
    α = ∑ a : Fin (k + 1),
      kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY k a
        ((smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) k).symm α a) := by
  let e := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k
  conv_lhs => rw [← e.apply_symm_apply α]
  change smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k (e.symm α) = _
  rw [smoothProjective_kunnethMap_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [cohomCastEquiv_apply]

/-- **HODGE CLASS PRESERVATION OF KÜNNETH COMPONENTS (`kunneth_component_mem_hodgeClasses`)**:
For all `X^{d₁}, Y^{d₂}` and every `α ∈ Hdg^p(X × Y)`, the `a : Fin (2 * p + 1)` Künneth
component of `α` alone lies in `Hdg^p(X × Y)`! -/
theorem kunneth_component_mem_hodgeClasses {X Y : Scheme.{u}} {d₁ d₂ p : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecX toSpecY) p).hodgeClasses)
    (a : Fin (2 * p + 1)) :
    kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY (2 * p) a
        ((smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p)).symm α a) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) p).hodgeClasses := by
  let k := 2 * p
  let HXY := smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
    (toSpecC := fiberProdToSpecC toSpecX toSpecY) k
  let HX (j : ℕ) := smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX) j
  let HY (j : ℕ) := smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY) j
  let e := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k
  let κ (b : Fin (k + 1)) := kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY k b
  let pieceC (b : Fin (k + 1)) :
      Submodule ℂ (Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k)) :=
    ⨆ (r₁ : ℤ), Submodule.span ℂ
      {z | ∃ x ∈ (HX b.val).hodgePiece r₁, ∃ y ∈ (HY (k - b.val)).hodgePiece ((p : ℤ) - r₁),
        z = LinearMap.baseChange ℂ (cohomCast (by omega : b.val + (k - b.val) = k))
          (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val) x y)}
  have hpieceC_le_range : ∀ b : Fin (k + 1),
      pieceC b ≤ LinearMap.range (LinearMap.baseChange ℂ (κ b)) := by
    intro b
    refine iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨x, _, y, _, rfl⟩
    have hall : ∀ (x' : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecX)) b.val))
        (y' : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecY)) (k - b.val))),
        LinearMap.baseChange ℂ (cohomCast (by omega : b.val + (k - b.val) = k))
          (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val) x' y') ∈
          LinearMap.range (LinearMap.baseChange ℂ (κ b)) := by
      intro x' y'
      induction x' using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, LinearMap.add_apply, map_add]
        exact Submodule.add_mem _ hx₁ hx₂
      | tmul c₁ u₁ =>
        induction y' using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ =>
          rw [map_add, map_add]
          exact Submodule.add_mem _ hy₁ hy₂
        | tmul c₂ u₂ =>
          refine ⟨(c₁ * c₂) ⊗ₜ[ℚ] (u₁ ⊗ₜ[ℚ] u₂), ?_⟩
          have hce : smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val)
              (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] u₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val) u₁ u₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          rw [hce, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          change (c₁ * c₂) ⊗ₜ[ℚ] (κ b (u₁ ⊗ₜ[ℚ] u₂)) = _
          dsimp only [κ, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
            LinearEquiv.coe_toLinearMap]
          rw [cohomCastEquiv_apply]
    exact hall x y
  have hα_sup : complexificationMap _ α ∈ ⨆ b : Fin (k + 1), pieceC b := by
    have hEq := smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k (p : ℤ)
    have hmem : complexificationMap _ α ∈ HXY.hodgePiece (p : ℤ) := hα
    rw [hEq] at hmem
    exact hmem
  have hex_z : ∃ z : Fin (k + 1) → Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k),
      (∀ b, z b ∈ pieceC b) ∧ complexificationMap _ α = ∑ b : Fin (k + 1), z b := by
    have hmem_fin : complexificationMap _ α ∈
        (Finset.univ : Finset (Fin (k + 1))).sup pieceC := by
      rw [Finset.sup_eq_iSup]
      simpa using hα_sup
    obtain ⟨z, hz_mem, hz_sum⟩ := mem_finset_sup_exists_sum hmem_fin
    exact ⟨z, fun b ↦ hz_mem b (Finset.mem_univ b), hz_sum⟩
  rcases hex_z with ⟨z, hz_mem, hz_sum⟩
  have hex_w : ∀ b : Fin (k + 1), ∃ w, LinearMap.baseChange ℂ (κ b) w = z b :=
    fun b ↦ hpieceC_le_range b (hz_mem b)
  choose w hw using hex_w
  have hsum_eq :
      ∑ b : Fin (k + 1), LinearMap.baseChange ℂ (κ b) (complexificationMap _ (e.symm α b)) =
      ∑ b : Fin (k + 1), LinearMap.baseChange ℂ (κ b) (w b) := by
    have hL : ∑ b : Fin (k + 1),
        LinearMap.baseChange ℂ (κ b) (complexificationMap _ (e.symm α b)) =
        complexificationMap _ α := by
      conv_rhs => rw [kunneth_decomp_sum (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY k α, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (1 : ℂ) ⊗ₜ[ℚ] (κ b (e.symm α b)) = (1 : ℂ) ⊗ₜ[ℚ] (κ b (e.symm α b))
      rfl
    rw [hL, hz_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (hw b).symm
  -- Project both sides to summand `a` via `LinearMap.baseChange ℂ ((LinearMap.proj a) ∘ e.symm)`!
  let projA := (LinearMap.proj a).comp e.symm.toLinearMap
  have hprojA_κ : ∀ (b : Fin (k + 1)) (v : RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecX)) b.val ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - b.val)),
      e.symm (κ b v) = Pi.single b v := by
    intro b v
    apply e.injective
    rw [e.apply_symm_apply]
    change κ b v = smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k (Pi.single b v)
    rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single b]
    · simp [κ, kunnethSummandMap]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hprojA_same : projA.comp (κ a) = LinearMap.id := by
    apply LinearMap.ext; intro v
    dsimp only [projA, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply]
    rw [hprojA_κ a v, Pi.single_eq_same]
  have hprojA_ne : ∀ b : Fin (k + 1), b ≠ a → projA.comp (κ b) = 0 := by
    intro b hba; apply LinearMap.ext; intro v
    dsimp only [projA, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearMap.zero_apply]
    rw [hprojA_κ b v, Pi.single_eq_of_ne (Ne.symm hba)]
  have hwa : complexificationMap _ (e.symm α a) = w a := by
    have h1 := congrArg (LinearMap.baseChange ℂ projA) hsum_eq
    rw [map_sum, map_sum, Finset.sum_eq_single a, Finset.sum_eq_single a] at h1
    · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojA_same,
        LinearMap.baseChange_id, LinearMap.id_apply, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hprojA_same, LinearMap.baseChange_id,
        LinearMap.id_apply] at h1
      exact h1
    · intro b _ hba
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojA_ne b hba,
        LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro h; exact (h (Finset.mem_univ a)).elim
    · intro b _ hba
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojA_ne b hba,
        LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have ha_eq : complexificationMap _ (κ a (e.symm α a)) = z a := by
    have h1 : complexificationMap _ (κ a (e.symm α a)) =
        LinearMap.baseChange ℂ (κ a) (complexificationMap _ (e.symm α a)) := rfl
    rw [h1, hwa, hw a]
  change complexificationMap _ (κ a (e.symm α a)) ∈ HXY.hodgePiece (p : ℤ)
  rw [ha_eq, smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k (p : ℤ)]
  exact le_iSup pieceC a (hz_mem a)

/-- Helper: the complexification of a Hodge class in a single Künneth summand stays within
that summand's Hodge piece `pieceC a`! -/
private lemma kunneth_single_mem_pieceC {X Y : Scheme.{u}} {d₁ d₂ p : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a : Fin (2 * p + 1))
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p - a.val))
    (hHdg : kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY (2 * p) a u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) p).hodgeClasses) :
    complexificationMap _
        (kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY (2 * p) a u) ∈
      ⨆ (r₁ : ℤ), Submodule.span ℂ
        {z : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * p)) |
          ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁)
              (toSpecC := toSpecX) a.val).hodgePiece r₁,
          ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂)
              (toSpecC := toSpecY) (2 * p - a.val)).hodgePiece ((p : ℤ) - r₁),
            z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p))
              (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * p - a.val) x y)} := by
  let k := 2 * p
  let e := smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k
  let κ (b : Fin (k + 1)) := kunnethSummandMap (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY k b
  let pieceC (b : Fin (k + 1)) :
      Submodule ℂ (Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k)) :=
    ⨆ (r₁ : ℤ), Submodule.span ℂ
      {z | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁)
            (toSpecC := toSpecX) b.val).hodgePiece r₁,
           ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂)
            (toSpecC := toSpecY) (k - b.val)).hodgePiece ((p : ℤ) - r₁),
        z = LinearMap.baseChange ℂ (cohomCast (by omega : b.val + (k - b.val) = k))
          (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val) x y)}
  have hmem_fin : complexificationMap _ (κ a u) ∈
      (Finset.univ : Finset (Fin (k + 1))).sup pieceC := by
    rw [Finset.sup_eq_iSup]
    have hmem : complexificationMap _ (κ a u) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
          (toSpecC := fiberProdToSpecC toSpecX toSpecY) k).hodgePiece (p : ℤ) := hHdg
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k (p : ℤ)] at hmem
    have hmem' : complexificationMap _ (κ a u) ∈ ⨆ b : Fin (k + 1), pieceC b := hmem
    simpa using hmem'
  obtain ⟨z, hz_mem, hz_sum⟩ := mem_finset_sup_exists_sum hmem_fin
  have hpieceC_le_range : ∀ b : Fin (k + 1),
      pieceC b ≤ LinearMap.range (LinearMap.baseChange ℂ (κ b)) := by
    intro b
    refine iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨x, _, y, _, rfl⟩
    have hall : ∀ (x' : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecX)) b.val))
        (y' : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecY)) (k - b.val))),
        LinearMap.baseChange ℂ (cohomCast (by omega : b.val + (k - b.val) = k))
          (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val) x' y') ∈
          LinearMap.range (LinearMap.baseChange ℂ (κ b)) := by
      intro x' y'
      induction x' using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, LinearMap.add_apply, map_add]; exact Submodule.add_mem _ hx₁ hx₂
      | tmul c₁ u₁ =>
        induction y' using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hy₁ hy₂
        | tmul c₂ u₂ =>
          refine ⟨(c₁ * c₂) ⊗ₜ[ℚ] (u₁ ⊗ₜ[ℚ] u₂), ?_⟩
          have hce : smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val)
              (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] u₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) b.val (k - b.val) u₁ u₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          rw [hce, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          change (c₁ * c₂) ⊗ₜ[ℚ] (κ b (u₁ ⊗ₜ[ℚ] u₂)) = _
          dsimp only [κ, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
            LinearEquiv.coe_toLinearMap]
          rw [cohomCastEquiv_apply]
    exact hall x y
  choose w hw using fun b ↦ hpieceC_le_range b (hz_mem b (Finset.mem_univ b))
  let projA := (LinearMap.proj a).comp e.symm.toLinearMap
  have hprojA_κ : ∀ (b : Fin (k + 1)) (v : RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecX)) b.val ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - b.val)),
      e.symm (κ b v) = Pi.single b v := by
    intro b v
    apply e.injective; rw [e.apply_symm_apply]
    change κ b v = smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k (Pi.single b v)
    rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single b]
    · simp [κ, kunnethSummandMap]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hprojA_same : projA.comp (κ a) = LinearMap.id := by
    apply LinearMap.ext; intro v
    dsimp only [projA, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply]
    rw [hprojA_κ a v, Pi.single_eq_same]
  have hprojA_ne : ∀ b : Fin (k + 1), b ≠ a → projA.comp (κ b) = 0 := by
    intro b hba; apply LinearMap.ext; intro v
    dsimp only [projA, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearMap.zero_apply]
    rw [hprojA_κ b v, Pi.single_eq_of_ne (Ne.symm hba)]
  have hsum_eq : LinearMap.baseChange ℂ (κ a) (complexificationMap _ u) =
      ∑ b : Fin (k + 1), LinearMap.baseChange ℂ (κ b) (w b) := by
    change complexificationMap _ (κ a u) = _
    rw [hz_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (hw b).symm
  have hwa : complexificationMap _ u = w a := by
    have h1 := congrArg (LinearMap.baseChange ℂ projA) hsum_eq
    rw [map_sum, Finset.sum_eq_single a] at h1
    · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojA_same,
        LinearMap.baseChange_id, LinearMap.id_apply, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hprojA_same, LinearMap.baseChange_id,
        LinearMap.id_apply] at h1
      exact h1
    · intro b _ hba
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hprojA_ne b hba,
        LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have ha_eq : complexificationMap _ (κ a u) = z a := by
    have h1 : complexificationMap _ (κ a u) =
        LinearMap.baseChange ℂ (κ a) (complexificationMap _ u) := rfl
    rw [h1, hwa, hw a]
  rw [ha_eq]
  exact hz_mem a (Finset.mem_univ a)

/-- Helper: the formula `(κ2 s') ⌣ π₂^* c = κ4 ((id ⊗ (· ⌣ c)) s')`. -/
private lemma surface_prod_kunneth_H1_H1_cup_snd {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (s' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1)
    (c : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :
    cohomCast (by omega : 2 + 2 = 4)
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2
        (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 2 (1 : Fin 3) s')
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c)) =
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5)
      ((TensorProduct.map LinearMap.id
        ((rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 1 2).flip c)) s') := by
  induction s' using TensorProduct.inductionOn with
  | add s₁ s₂ hs₁ hs₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [hs₁, hs₂]
  | tmul u v =>
    dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
      LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply]
    rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply]
    have hcast : cohomCast (by omega : 2 + 2 = 4)
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2
          (cohomCast (by omega : 1 + 1 = 2)
            (rationalSingularCupProduct _ 1 1
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂) 1 u)
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 1 v)))
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c)) =
        cohomCast (by omega : 1 + 3 = 4)
          (rationalSingularCupProduct _ 1 3
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂) 1 u)
            (rationalSingularCupProduct _ 1 2
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 1 v)
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c))) := by
      have hassoc := smoothProjective_cup_assoc (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂)
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂) 1 u)
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 1 v)
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c)
      have h1 := congrArg (cohomCast (by omega : 1 + (1 + 2) = 4)) hassoc
      rw [cohomCast_comp] at h1
      exact h1
    change cohomCast (by omega : 2 + 2 = 4)
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2
          (cohomCast (by omega : 1 + 1 = 2)
            (rationalSingularCupProduct _ 1 1
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂) 1 u)
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 1 v)))
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c)) = _
    rw [hcast, ← smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2)
      (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 1 2 v c]
    rfl

/-- Helper: every Hodge component of a class in `H¹(S₁) ⊠ H¹(S₂)` again lies in `range (κ2)_ℂ`. -/
private lemma surface_prod_H1_H1_kunneth_hodgePiece_range {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (s : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1) (r : ℤ) :
    let H12_2 := smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2
    let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 2 (1 : Fin 3)
    ((DirectSum.decompose H12_2.hodgePiece) (complexificationMap _ (κ2 s)) r :
        Complexification H12_2.carrier) ∈
      LinearMap.range (LinearMap.baseChange ℂ κ2) := by
  classical
  intro H12_2 κ2
  let dβ := (DirectSum.decompose H12_2.hodgePiece) (complexificationMap _ (κ2 s))
  let HX1 := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁) 1
  let HY1 := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂) 1
  have hmem_span : ∀ x : Complexification HX1.carrier, ∀ y : Complexification HY1.carrier,
      ∃ f : ℤ → Complexification H12_2.carrier,
        (∀ q, f q ∈ H12_2.hodgePiece q ⊓ LinearMap.range (LinearMap.baseChange ℂ κ2)) ∧
        (∀ q, q ∉ ({0, 1, 2} : Finset ℤ) → f q = 0) ∧
        LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
          (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 x y) =
          f 0 + f 1 + f 2 := by
    intro x y
    let dx := DirectSum.decompose HX1.hodgePiece x
    let dy := DirectSum.decompose HY1.hodgePiece y
    have hpiece_mem : ∀ (r₁ r₂ : ℤ),
        LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
          (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 (dx r₁).val (dy r₂).val) ∈
        H12_2.hodgePiece (r₁ + r₂) ⊓ LinearMap.range (LinearMap.baseChange ℂ κ2) := by
      intro r₁ r₂
      constructor
      · have hmem_sup : LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
            (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 (dx r₁).val (dy r₂).val) ∈
            ⨆ (a : Fin (2 + 1)) (r₁' : ℤ), Submodule.span ℂ
              {z : Complexification (RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2) |
                ∃ x' ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
                  (toSpecC := toSpecS₁) a.val).hodgePiece r₁',
                ∃ y' ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
                  (toSpecC := toSpecS₂) (2 - a.val)).hodgePiece (r₁ + r₂ - r₁'),
                z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 - a.val) = 2))
                  (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) a.val (2 - a.val) x' y')} := by
          refine Submodule.mem_iSup_of_mem (1 : Fin 3)
            (Submodule.mem_iSup_of_mem r₁ (Submodule.subset_span ?_))
          refine ⟨(dx r₁).val, (dx r₁).prop, (dy r₂).val, ?_, rfl⟩
          have hsub : r₁ + r₂ - r₁ = r₂ := by ring
          rw [hsub]; exact (dy r₂).prop
        have hEq := smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 (r₁ + r₂)
        exact hEq.symm ▸ hmem_sup
      · have haux : ∀ u : Complexification
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1),
            ∀ v : Complexification
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1),
            LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
              (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 u v) ∈
            LinearMap.range (LinearMap.baseChange ℂ κ2) := by
          intro u v
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ hu₁ hu₂ =>
            rw [map_add, LinearMap.add_apply, map_add]; exact Submodule.add_mem _ hu₁ hu₂
          | tmul c₁ a₁ =>
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hv₁ hv₂
            | tmul c₂ a₂ =>
              refine ⟨(c₁ * c₂) ⊗ₜ[ℚ] (a₁ ⊗ₜ[ℚ] a₂), ?_⟩
              change (c₁ * c₂) ⊗ₜ[ℚ] (κ2 (a₁ ⊗ₜ[ℚ] a₂)) = _
              have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1
                  (c₁ ⊗ₜ[ℚ] a₁) (c₂ ⊗ₜ[ℚ] a₂) =
                  (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 a₁ a₂ := by
                dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
                  LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
                exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
              rw [hce, LinearMap.baseChange_tmul]
              dsimp only [κ2, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
                LinearEquiv.coe_toLinearMap]
              rw [cohomCastEquiv_apply]; rfl
        exact haux (dx r₁).val (dy r₂).val
    have hzero_piece : ∀ (H : PureHodgeStructure (1 : ℤ)) (q : ℤ),
        (q < 0 ∨ 1 < q) → H = HX1 ∨ H = HY1 → H.hodgePiece q = ⊥ := by
      intro H q hq hH
      rcases hH with rfl | rfl
      · by_cases hneg : q < 0
        · dsimp only [HX1, smoothProjective_canonicalPureHodgeStructure,
            canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
          simp only [show ¬(0 : ℤ) ≤ q by omega, ↓reduceIte]; rfl
        · rw [Submodule.eq_bot_iff]; intro z hz
          have hsym := HX1.hodgeSymmetry q z hz
          have hbot : HX1.hodgePiece (((1 : ℕ) : ℤ) - q) = ⊥ := by
            dsimp only [HX1, smoothProjective_canonicalPureHodgeStructure,
              canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
            simp only [show ¬(0 : ℤ) ≤ ((1 : ℕ) : ℤ) - q by omega, ↓reduceIte]; rfl
          have hcz0 : complexificationConj HX1.carrier z = 0 :=
            (Submodule.mem_bot ℂ).mp (hbot ▸ hsym)
          have := congrArg (complexificationConj HX1.carrier) hcz0
          rwa [complexificationConj_involutive, map_zero] at this
      · by_cases hneg : q < 0
        · dsimp only [HY1, smoothProjective_canonicalPureHodgeStructure,
            canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
          simp only [show ¬(0 : ℤ) ≤ q by omega, ↓reduceIte]; rfl
        · rw [Submodule.eq_bot_iff]; intro z hz
          have hsym := HY1.hodgeSymmetry q z hz
          have hbot : HY1.hodgePiece (((1 : ℕ) : ℤ) - q) = ⊥ := by
            dsimp only [HY1, smoothProjective_canonicalPureHodgeStructure,
              canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
            simp only [show ¬(0 : ℤ) ≤ ((1 : ℕ) : ℤ) - q by omega, ↓reduceIte]; rfl
          have hcz0 : complexificationConj HY1.carrier z = 0 :=
            (Submodule.mem_bot ℂ).mp (hbot ▸ hsym)
          have := congrArg (complexificationConj HY1.carrier) hcz0
          rwa [complexificationConj_involutive, map_zero] at this
    have hx01 : x = (dx 0).val + (dx 1).val := by
      have hx_sum : x = ∑ q ∈ dx.support, (dx q).val := by
        have h1 := DirectSum.sum_support_of dx
        have h2 := congrArg (DirectSum.decomposeLinearEquiv HX1.hodgePiece).symm h1
        rw [map_sum, DirectSum.decomposeLinearEquiv_symm_apply] at h2
        dsimp only [dx] at h2
        rw [Equiv.symm_apply_apply] at h2
        refine h2.symm.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
        rw [DirectSum.decomposeLinearEquiv_symm_apply,
          ← DirectSum.decompose_of_mem HX1.hodgePiece (dx q).prop, Equiv.symm_apply_apply]
      have hsub : dx.support ⊆ ({0, 1} : Finset ℤ) := by
        intro q hq
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        have hq_out : q < 0 ∨ 1 < q := by omega
        have hbot := hzero_piece HX1 q hq_out (Or.inl rfl)
        have hz0 : (dx q).val = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ (dx q).prop)
        exact (DFinsupp.mem_support_iff.mp hq) (Subtype.ext hz0)
      rw [hx_sum, Finset.sum_subset hsub (fun q _ hq ↦ by
        rw [DFinsupp.notMem_support_iff.mp hq]; rfl)]
      simp
    have hy01 : y = (dy 0).val + (dy 1).val := by
      have hy_sum : y = ∑ q ∈ dy.support, (dy q).val := by
        have h1 := DirectSum.sum_support_of dy
        have h2 := congrArg (DirectSum.decomposeLinearEquiv HY1.hodgePiece).symm h1
        rw [map_sum, DirectSum.decomposeLinearEquiv_symm_apply] at h2
        dsimp only [dy] at h2
        rw [Equiv.symm_apply_apply] at h2
        refine h2.symm.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
        rw [DirectSum.decomposeLinearEquiv_symm_apply,
          ← DirectSum.decompose_of_mem HY1.hodgePiece (dy q).prop, Equiv.symm_apply_apply]
      have hsub : dy.support ⊆ ({0, 1} : Finset ℤ) := by
        intro q hq
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        have hq_out : q < 0 ∨ 1 < q := by omega
        have hbot := hzero_piece HY1 q hq_out (Or.inr rfl)
        have hz0 : (dy q).val = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ (dy q).prop)
        exact (DFinsupp.mem_support_iff.mp hq) (Subtype.ext hz0)
      rw [hy_sum, Finset.sum_subset hsub (fun q _ hq ↦ by
        rw [DFinsupp.notMem_support_iff.mp hq]; rfl)]
      simp
    let p00 := LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
      (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 (dx 0).val (dy 0).val)
    let p01 := LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
      (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 (dx 0).val (dy 1).val)
    let p10 := LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
      (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 (dx 1).val (dy 0).val)
    let p11 := LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
      (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 (dx 1).val (dy 1).val)
    let f : ℤ → Complexification H12_2.carrier := fun q ↦
      if q = 0 then p00 else if q = 1 then p01 + p10 else if q = 2 then p11 else 0
    refine ⟨f, ?_, ?_, ?_⟩
    · intro q
      dsimp only [f]
      by_cases h0 : q = 0
      · subst h0; simp only [↓reduceIte]; exact hpiece_mem 0 0
      · by_cases h1 : q = 1
        · subst h1
          simp only [one_ne_zero, ↓reduceIte]
          exact Submodule.add_mem _ (hpiece_mem 0 1) (hpiece_mem 1 0)
        · by_cases h2 : q = 2
          · subst h2
            simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
            exact hpiece_mem 1 1
          · simp only [h0, h1, h2, ↓reduceIte]; exact Submodule.zero_mem _
    · intro q hq
      dsimp only [f]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [hq.1, hq.2.1, hq.2.2]
    · let d0 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₁)) 1) := (dx 0).val
      let d1 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₁)) 1) := (dx 1).val
      let e0 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₂)) 1) := (dy 0).val
      let e1 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS₂)) 1) := (dy 1).val
      have hx' : (x : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1)) = d0 + d1 := hx01
      have hy' : (y : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1)) = e0 + e1 := hy01
      have hf_eq : (f 0 : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)) +
          (f 1 : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)) +
          (f 2 : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)) =
          p00 + (p01 + p10) + p11 := by
        dsimp only [f]
        simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        rfl
      change LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
          (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 x y) =
        (f 0 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)) +
        (f 1 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)) +
        (f 2 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2))
      rw [hf_eq]
      conv_lhs => rw [hx', hy']
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_add, map_add]
      dsimp only [p00, p01, p10, p11, d0, d1, e0, e1]
      abel
  have hex_g : ∃ g : ℤ → Complexification H12_2.carrier,
      (∀ q, g q ∈ H12_2.hodgePiece q ⊓ LinearMap.range (LinearMap.baseChange ℂ κ2)) ∧
      complexificationMap H12_2.carrier (κ2 s) = g 0 + g 1 + g 2 := by
    have hall : ∀ s' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1,
        ∃ g : ℤ → Complexification H12_2.carrier,
          (∀ q, g q ∈ H12_2.hodgePiece q ⊓ LinearMap.range (LinearMap.baseChange ℂ κ2)) ∧
          complexificationMap H12_2.carrier (κ2 s') = g 0 + g 1 + g 2 := fun s' ↦ by
      induction s' using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ =>
        rcases h₁ with ⟨g₁, hg₁, heq₁⟩
        rcases h₂ with ⟨g₂, hg₂, heq₂⟩
        refine ⟨fun q ↦ g₁ q + g₂ q, fun q ↦ Submodule.add_mem _ (hg₁ q) (hg₂ q), ?_⟩
        have hadd_c : complexificationMap H12_2.carrier (κ2 (s₁ + s₂)) =
            complexificationMap H12_2.carrier (κ2 s₁) +
            complexificationMap H12_2.carrier (κ2 s₂) := by
          have hk : κ2 (s₁ + s₂) = κ2 s₁ + κ2 s₂ := map_add κ2 s₁ s₂
          change (1 : ℂ) ⊗ₜ[ℚ] (κ2 (s₁ + s₂)) = (1 : ℂ) ⊗ₜ[ℚ] (κ2 s₁) + (1 : ℂ) ⊗ₜ[ℚ] (κ2 s₂)
          rw [hk, TensorProduct.tmul_add]
        rw [hadd_c, heq₁, heq₂]; dsimp only; abel
      | tmul u v =>
        rcases hmem_span (complexificationMap HX1.carrier u)
            (complexificationMap HY1.carrier v) with
          ⟨f, hf, _, hfeq⟩
        refine ⟨f, hf, ?_⟩
        rw [← hfeq]
        change (1 : ℂ) ⊗ₜ[ℚ] (κ2 (u ⊗ₜ[ℚ] v)) =
          LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
            (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1
              (complexificationMap (RationalSingularCohomology
                (TopCat.of (ComplexPoints toSpecS₁)) 1) u)
              (complexificationMap (RationalSingularCohomology
                (TopCat.of (ComplexPoints toSpecS₂)) 1) v))
        have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1
            (complexificationMap (RationalSingularCohomology
              (TopCat.of (ComplexPoints toSpecS₁)) 1) u)
            (complexificationMap (RationalSingularCohomology
              (TopCat.of (ComplexPoints toSpecS₂)) 1) v) =
            (1 : ℂ) ⊗ₜ[ℚ] (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1 u v) := by
          dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
            LinearMap.flip_apply, LinearMap.comp_apply]
          change complexSingularCupProduct _ 1 1 ((1 : ℂ) ⊗ₜ[ℚ] _) ((1 : ℂ) ⊗ₜ[ℚ] _) =
            (1 : ℂ) ⊗ₜ[ℚ] _
          rw [complexSingularCupProduct_tmul, one_mul]
        rw [hce, LinearMap.baseChange_tmul]; rfl
    exact hall s
  rcases hex_g with ⟨g, hg, hβ_g⟩
  let dg : ⨁ q : ℤ, H12_2.hodgePiece q :=
    DirectSum.of (fun q ↦ H12_2.hodgePiece q) 0 ⟨g 0, (hg 0).1⟩ +
    DirectSum.of (fun q ↦ H12_2.hodgePiece q) 1 ⟨g 1, (hg 1).1⟩ +
    DirectSum.of (fun q ↦ H12_2.hodgePiece q) 2 ⟨g 2, (hg 2).1⟩
  have hdg_eq : dβ = dg := by
    apply (DirectSum.decomposeLinearEquiv H12_2.hodgePiece).symm.injective
    rw [DirectSum.decomposeLinearEquiv_symm_apply]
    dsimp only [dβ]
    rw [Equiv.symm_apply_apply, hβ_g]
    simp [dg, DirectSum.decomposeLinearEquiv_symm_apply]
  change (dβ r : Complexification H12_2.carrier) ∈ _
  rw [hdg_eq]
  dsimp only [dg]
  rw [DirectSum.add_apply, DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h0 : (0 : ℤ) = r
    · subst h0; rw [DirectSum.of_eq_same]; exact (hg 0).2
    · rw [DirectSum.of_eq_of_ne 0 r _ (Ne.symm h0)]; exact Submodule.zero_mem _
  · by_cases h1 : (1 : ℤ) = r
    · subst h1; rw [DirectSum.of_eq_same]; exact (hg 1).2
    · rw [DirectSum.of_eq_of_ne 1 r _ (Ne.symm h1)]; exact Submodule.zero_mem _
  · by_cases h2 : (2 : ℤ) = r
    · subst h2; rw [DirectSum.of_eq_same]; exact (hg 2).2
    · rw [DirectSum.of_eq_of_ne 2 r _ (Ne.symm h2)]; exact Submodule.zero_mem _

/-- Helper: pullback by `L₂⁻¹` maps a Hodge class in `H¹(S₁) ⊗ H³(S₂)` to `Hdg¹(S₁ × S₂)`. -/
private lemma surface_prod_H1_H3_preimage_hodge {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (e₂ : ProjectiveEmbedding toSpecS₂)
    (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 3)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5) t ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    let L₂ := smoothProjective_hardLefschetzEquiv (d := 2) e₂ (k := 1) (by omega)
    let s := (TensorProduct.congr (LinearEquiv.refl ℚ _) L₂.symm) t
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 2 (1 : Fin 3) s ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 1).hodgeClasses := by
  intro L₂ s
  let α := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5) t
  let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 2 (1 : Fin 3)
  let κ4 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5)
  let β := κ2 s
  have hL2_eq : (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 1 2).flip
      e₂.hyperplaneClass = L₂.toLinearMap := by
    ext v; rfl
  have hα_eq_cup : α = cohomCast (by omega : 2 + 2 = 4)
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2 β
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
          e₂.hyperplaneClass)) := by
    rw [surface_prod_kunneth_H1_H1_cup_snd toSpecS₁ toSpecS₂ s e₂.hyperplaneClass, hL2_eq]
    change κ4 t = _
    congr 1
    dsimp only [s]
    change t = (TensorProduct.map LinearMap.id L₂.toLinearMap)
      ((TensorProduct.map LinearMap.id L₂.symm.toLinearMap) t)
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
      LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      TensorProduct.map_id, LinearMap.id_apply]
  let H12_2 := smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2
  let H12_4 := smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4
  let M : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4 :=
    (cohomCastEquiv (by omega : 2 + 2 = 4)).toLinearMap.comp
      ((rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2).flip
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
          e₂.hyperplaneClass))
  let MC := LinearMap.baseChange ℂ M
  have hMβ : MC (complexificationMap _ β) = complexificationMap _ α := by
    change (1 : ℂ) ⊗ₜ[ℚ] (M β) = (1 : ℂ) ⊗ₜ[ℚ] α
    congr 1; exact hα_eq_cup.symm
  have hMC_piece : ∀ (r : ℤ) (z : Complexification
      (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)),
      z ∈ H12_2.hodgePiece r → MC z ∈ H12_4.hodgePiece (r + 1) := by
    intro r z hz
    have hH2_pb : complexificationMap _ (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
        e₂.hyperplaneClass) ∈ H12_2.hodgePiece 1 :=
      smoothProjective_pullback_mem_hodgePiece (d₁ := 2 + 2) (d₂ := 2)
        (toSpecX := fiberProdToSpecC toSpecS₁ toSpecS₂) (toSpecY := toSpecS₂)
        (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 1
        (complexificationMap _ e₂.hyperplaneClass)
        (smoothProjective_hyperplaneClass_mem_hodgePiece (d := 2) e₂)
    by_cases hr0 : 0 ≤ r ∧ r ≤ 2
    · have hr_nat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0.1
      have hcup := canonicalHodgePiece_cup_mem
        (smoothProjective_kahlerMetric (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂))
        (by omega : r.toNat ≤ 2) (by omega : 1 ≤ 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2)
        (smoothProjective_singularToSmoothSingular_bijective (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2)
        (smoothProjective_singularToSmoothSingular_bijective (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4)
        (smoothProjective_singularToSmoothSingular_bijective (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4)
        (hr_nat.symm ▸ hz) hH2_pb
      have hMC_eq : MC z = complexSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2 z
          (complexificationMap _ (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
            e₂.hyperplaneClass)) := by
        have hall : ∀ z' : Complexification (RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2),
            MC z' = complexSingularCupProduct
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2 z'
              (complexificationMap _ (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
                e₂.hyperplaneClass)) := fun z' ↦ by
          induction z' using TensorProduct.inductionOn with
          | add a b ha hb => rw [map_add, ha, hb, map_add, LinearMap.add_apply]
          | tmul c u =>
            change c ⊗ₜ[ℚ] (M u) =
              complexSingularCupProduct _ 2 2 (c ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] _)
            rw [complexSingularCupProduct_tmul, mul_one]; rfl
        exact hall z
      rw [hMC_eq]
      have hr_add : ((r.toNat + 1 : ℕ) : ℤ) = r + 1 := by omega
      rwa [← hr_add]
    · have hz0 : z = 0 := by
        by_cases hneg : r < 0
        · have hbot : H12_2.hodgePiece r = ⊥ := by
            dsimp only [H12_2, smoothProjective_canonicalPureHodgeStructure,
              canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
            simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]
            rfl
          exact (Submodule.mem_bot ℂ).mp (hbot ▸ hz)
        · have hsym := H12_2.hodgeSymmetry r z hz
          have hbot : H12_2.hodgePiece (((2 : ℕ) : ℤ) - r) = ⊥ := by
            dsimp only [H12_2, smoothProjective_canonicalPureHodgeStructure,
              canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
            simp only [show ¬(0 : ℤ) ≤ ((2 : ℕ) : ℤ) - r by omega, ↓reduceIte]
            rfl
          have hcz0 : complexificationConj _ z = 0 :=
            (Submodule.mem_bot ℂ).mp (hbot ▸ hsym)
          have := congrArg (complexificationConj _) hcz0
          rwa [complexificationConj_involutive, map_zero] at this
      rw [hz0, map_zero]; exact Submodule.zero_mem _
  let V₁ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1
  let V₂ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1
  let κ2' : V₁ ⊗[ℚ] V₂ →ₗ[ℚ] RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 :=
    TensorProduct.lift (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 1 1)
  have hκ2'_eq : ∀ v : V₁ ⊗[ℚ] V₂, κ2' v = κ2 v := fun v ↦ by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul x y =>
      dsimp only [κ2', κ2, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply]; rfl
  have hMC_inj_on : ∀ z ∈ LinearMap.range (LinearMap.baseChange ℂ κ2), MC z = 0 → z = 0 := by
    rintro _ ⟨w, rfl⟩ h0
    have hcomm : MC (LinearMap.baseChange ℂ κ2 w) =
        LinearMap.baseChange ℂ κ4
          (LinearMap.baseChange ℂ (TensorProduct.map (LinearMap.id (R := ℚ) (M := V₁))
            L₂.toLinearMap) w) := by
      have hall : ∀ w' : Complexification (V₁ ⊗[ℚ] V₂),
          MC (LinearMap.baseChange ℂ κ2' w') =
            LinearMap.baseChange ℂ κ4
              (LinearMap.baseChange ℂ (TensorProduct.map (LinearMap.id (R := ℚ) (M := V₁))
                L₂.toLinearMap) w') := fun w' ↦ by
        induction w' using TensorProduct.inductionOn with
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, map_add, map_add, hw₁, hw₂]
        | tmul c u =>
          change c ⊗ₜ[ℚ] (M (κ2' u)) =
            c ⊗ₜ[ℚ] (κ4 (TensorProduct.map (LinearMap.id (R := ℚ) (M := V₁)) L₂.toLinearMap u))
          congr 1
          rw [hκ2'_eq u]
          have h := surface_prod_kunneth_H1_H1_cup_snd toSpecS₁ toSpecS₂ u e₂.hyperplaneClass
          rw [hL2_eq] at h
          exact h
      have hw_eq : LinearMap.baseChange ℂ κ2 w = LinearMap.baseChange ℂ κ2' w := by
        have hall2 : ∀ w' : Complexification (V₁ ⊗[ℚ] V₂),
            LinearMap.baseChange ℂ κ2 w' = LinearMap.baseChange ℂ κ2' w' := fun w' ↦ by
          induction w' using TensorProduct.inductionOn with
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | tmul c u =>
            change c ⊗ₜ[ℚ] (κ2 u) = c ⊗ₜ[ℚ] (κ2' u)
            rw [hκ2'_eq]
        exact hall2 w
      rw [hw_eq]
      exact hall w
    rw [hcomm] at h0
    have hκ4_inj : Function.Injective (LinearMap.baseChange ℂ κ4) := by
      have hq : Function.Injective κ4 := by
        intro x₁ x₂ hx
        have hbij := (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).injective
        have heq := hbij (show smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (1 : Fin 5) x₁) =
            smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (1 : Fin 5) x₂) by
          rw [smoothProjective_kunnethMap_apply, smoothProjective_kunnethMap_apply,
            Finset.sum_eq_single (1 : Fin 5), Finset.sum_eq_single (1 : Fin 5)]
          · simpa [κ4, kunnethSummandMap] using hx
          · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim)
        simpa using congrFun heq (1 : Fin 5)
      exact baseChange_injective_of_injective hq
    have hw0 : LinearMap.baseChange ℂ
        (TensorProduct.map (LinearMap.id (R := ℚ) (M := V₁)) L₂.toLinearMap) w = 0 :=
      hκ4_inj (h0.trans (map_zero _).symm)
    have hmap_inj : Function.Injective
        (LinearMap.baseChange ℂ
          (TensorProduct.map (LinearMap.id (R := ℚ) (M := V₁)) L₂.toLinearMap)) := by
      have heq : TensorProduct.map (LinearMap.id (R := ℚ) (M := V₁)) L₂.toLinearMap =
          (TensorProduct.congr (LinearEquiv.refl ℚ V₁) L₂).toLinearMap := rfl
      rw [heq]
      exact baseChange_injective_of_injective
        (TensorProduct.congr (LinearEquiv.refl ℚ V₁) L₂).injective
    have hw_eq0 : (w : Complexification (V₁ ⊗[ℚ] V₂)) = 0 :=
      hmap_inj (hw0.trans (map_zero _).symm)
    have hκ2_0 : LinearMap.baseChange ℂ κ2' w = 0 := by rw [hw_eq0, map_zero]
    have hall2 : ∀ w' : Complexification (V₁ ⊗[ℚ] V₂),
        LinearMap.baseChange ℂ κ2 w' = LinearMap.baseChange ℂ κ2' w' := fun w' ↦ by
      induction w' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul c u =>
        change c ⊗ₜ[ℚ] (κ2 u) = c ⊗ₜ[ℚ] (κ2' u)
        rw [hκ2'_eq]
    rw [hall2 w, hκ2_0]
  classical
  let dβ := (DirectSum.decompose H12_2.hodgePiece) (complexificationMap _ β)
  have hβ_sum : complexificationMap _ β = ∑ r ∈ dβ.support, (dβ r).val := by
    have h1 := DirectSum.sum_support_of dβ
    have h2 := congrArg (DirectSum.decomposeLinearEquiv H12_2.hodgePiece).symm h1
    rw [map_sum, DirectSum.decomposeLinearEquiv_symm_apply] at h2
    dsimp only [dβ] at h2
    rw [Equiv.symm_apply_apply] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [DirectSum.decomposeLinearEquiv_symm_apply,
      ← DirectSum.decompose_of_mem H12_2.hodgePiece (dβ r).prop, Equiv.symm_apply_apply]
  let MC_V : Complexification H12_2.carrier →ₗ[ℂ] Complexification H12_4.carrier := MC
  have hMβ_V : MC_V (complexificationMap H12_2.carrier β) =
      complexificationMap H12_4.carrier α := hMβ
  have hβ_sum_V : complexificationMap H12_2.carrier β = ∑ r ∈ dβ.support, (dβ r).val := hβ_sum
  have hMC_sum : complexificationMap H12_4.carrier α =
      ∑ r ∈ dβ.support, MC_V (dβ r).val := by
    rw [← hMβ_V, hβ_sum_V, map_sum]
  have hdβ_zero_of_ne : ∀ r ∈ dβ.support, r ≠ 1 → (dβ r : Complexification H12_2.carrier) = 0 := by
    intro r hr hne
    apply hMC_inj_on _ (surface_prod_H1_H1_kunneth_hodgePiece_range toSpecS₁ toSpecS₂ s r)
    have hdecomp4 : DirectSum.decompose H12_4.hodgePiece (complexificationMap H12_4.carrier α) =
        DirectSum.of (fun q ↦ H12_4.hodgePiece q) 2
          ⟨complexificationMap H12_4.carrier α, hHdg⟩ := by
      apply (DirectSum.decomposeLinearEquiv H12_4.hodgePiece).symm.injective
      simp [DirectSum.decomposeLinearEquiv_symm_apply]
    have hdecomp4' : DirectSum.decompose H12_4.hodgePiece (complexificationMap H12_4.carrier α) =
        ∑ q ∈ dβ.support, DirectSum.of (fun j ↦ H12_4.hodgePiece j) (q + 1)
          ⟨MC_V (dβ q).val, hMC_piece q (dβ q).val (dβ q).prop⟩ := by
      apply (DirectSum.decomposeLinearEquiv H12_4.hodgePiece).symm.injective
      rw [DirectSum.decomposeLinearEquiv_symm_apply, Equiv.symm_apply_apply, hMC_sum, map_sum]
      simp [DirectSum.decomposeLinearEquiv_symm_apply]
    have hval := congrArg (fun f ↦ (DFinsupp.evalAddMonoidHom (r + 1) f).val)
      (hdecomp4.symm.trans hdecomp4')
    dsimp only at hval
    rw [map_sum] at hval
    change ((DirectSum.of (fun q ↦ H12_4.hodgePiece q) 2
        ⟨complexificationMap H12_4.carrier α, hHdg⟩) (r + 1)).val =
      (∑ q ∈ dβ.support, (DirectSum.of (fun j ↦ H12_4.hodgePiece j) (q + 1)
        ⟨MC_V (dβ q).val, hMC_piece q (dβ q).val (dβ q).prop⟩) (r + 1)).val at hval
    rw [DirectSum.of_eq_of_ne 2 (r + 1) _ (by omega : (r + 1 : ℤ) ≠ 2),
      Finset.sum_eq_single r] at hval
    · simp only [DirectSum.of_eq_same] at hval
      exact hval.symm
    · intro q _ hqr
      rw [DirectSum.of_eq_of_ne (q + 1) (r + 1) _ (by omega : (r + 1 : ℤ) ≠ q + 1)]
    · intro hnot; exact (hnot hr).elim
  change complexificationMap _ β ∈ H12_2.hodgePiece 1
  rw [hβ_sum]
  refine Submodule.sum_mem _ fun r hr ↦ ?_
  by_cases h1 : r = 1
  · subst h1; exact (dβ 1).prop
  · rw [hdβ_zero_of_ne r hr h1]; exact Submodule.zero_mem _

/-- Helper: the cup product of a single curve Gysin pushforward `g_*(1_Y)` with `β ∈ Hdg¹(S₁ × S₂)`
lies in `Alg²(S₁ × S₂) ∩ N¹_sm H⁴(S₁ × S₂)`. -/
private lemma surface_prod_H1_H3_cup_gysin_mem {S₁ S₂ Y : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [SmoothOfRelativeDimension 1 toSpecY]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    [IsProjectiveOverSpecC toSpecY]
    (g : Y ⟶ S₂) (hg : g ≫ toSpecS₂ = toSpecY)
    (β : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2)
    (hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 1).hodgeClasses) :
    let z := cohomCast (by omega : 2 + 2 = 4)
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2 β
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
          (smoothProjective_gysinPushforward (d₁ := 1) (d₂ := 2) g hg
            (Nat.zero_le 2) (by omega : 2 ≤ 4) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))))
    z ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
    z ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  intro z
  let F := fiberProdMap (𝟙 S₁) g (Category.id_comp toSpecS₁) hg
  let hF := fiberProdMap_comm (𝟙 S₁) g (Category.id_comp toSpecS₁) hg
  have hF1 : smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF
      (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 + 2)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecY)))) =
      smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
        (smoothProjective_gysinPushforward (d₁ := 1) (d₂ := 2) g hg
          (Nat.zero_le 2) (by omega : 2 ≤ 4) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))) := by
    have h1Y : rationalSingularCupUnit
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecY))) =
        smoothProjective_externalProd (d₁ := 2) (d₂ := 1)
          (toSpecX := toSpecS₁) (toSpecY := toSpecY) 0 0
          (rationalSingularCupUnit _) (rationalSingularCupUnit _) := by
      rw [smoothProjective_externalProd_apply, smoothProjective_pullback_unit,
        smoothProjective_pullback_unit]
      exact (rationalSingularCupProduct_one_left
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecY))) 0
        (rationalSingularCupUnit _)).symm
    rw [h1Y, gysinPushforward_prodMapRight_externalProd (d₁ := 2) (d_W := 1) (d₂ := 2)
      (p := 0) (q := 1) g hg (by omega) (by omega) (by omega) (by omega)]
    rw [smoothProjective_externalProd_apply, smoothProjective_pullback_unit]
    exact rationalSingularCupProduct_one_left
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 _
  have hproj := smoothProjective_gysinPushforward_projection_evenLeft
    (d₁ := 2 + 1) (d₂ := 2 + 2) (m := 2) (k₁ := 0) (k₂ := 2)
    (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
    (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF
    ⟨0, rfl⟩ ⟨1, rfl⟩ (by omega) (by omega) (by omega)
    β (rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecY))))
  rw [rationalSingularCupProduct_one_right, hF1] at hproj
  have haux_22 : ∀ {a b : ℕ} (ha : a = 2) (hb : b = 4)
      (h1 : a ≤ 2 * (2 + 1)) (h2 : b ≤ 2 * (2 + 2))
      (hd : 2 * (2 + 1) - a = 2 * (2 + 2) - b)
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecY))) a),
      cohomCast hb (smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
        (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF h1 h2 hd u) =
      smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
        (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF
        (by omega : 2 ≤ 2 * (2 + 1)) (by omega : 4 ≤ 2 * (2 + 2)) (by omega)
        (cohomCast ha u) := by
    rintro _ _ rfl rfl _ _ _ u; rfl
  have hz_eq : z = smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
        (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF
        (by omega : 2 ≤ 2 * (2 + 1)) (by omega : 4 ≤ 2 * (2 + 2)) (by omega)
        (smoothProjective_pullback (d₁ := 2 + 1) (d₂ := 2 + 2)
          (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
          (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF 2 β) := by
    have h1 := congrArg (cohomCast (by omega : 2 + 2 = 4)) hproj.symm
    exact h1.trans (haux_22 (a := 2 + 0) (b := 2 + 2) rfl rfl _ _ _ _)
  rw [hz_eq]
  have hFβ_hdg : smoothProjective_pullback (d₁ := 2 + 1) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF 2 β ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 1)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecY) 1).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 + 1) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF 1 hβ_hdg
  have hFβ_alg : smoothProjective_pullback (d₁ := 2 + 1) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF 2 β ∈
      canonicalAlgebraicClasses (2 + 1) (fiberProdToSpecC toSpecS₁ toSpecY) 1 :=
    clay_lefschetz_one_one_unconditional (2 + 1) (fiberProdToSpecC toSpecS₁ toSpecY) _ hFβ_hdg
  refine ⟨?_, ?_⟩
  · exact smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
      (d_Y := 2 + 1) (d_X := 2 + 2) (q := 1)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecY)
      (toSpecX := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF (by omega) (by omega) hFβ_alg
  · exact Submodule.subset_span ⟨fiberProdSpecComplex toSpecS₁ toSpecY, 2 + 1,
      fiberProdToSpecC toSpecS₁ toSpecY, inferInstance, inferInstance, F, hF,
      by omega, by omega, by omega,
      smoothProjective_pullback (d₁ := 2 + 1) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC toSpecS₁ toSpecY)
        (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) F hF 2 β, rfl⟩

/-- **UNCONDITIONAL ALGEBRAICITY OF `H¹(S₁) ⊗ H³(S₂)` HODGE CLASSES ON ALL SURFACE PRODUCTS
(`surface_prod_H1_H3_hodge_mem_algebraic_and_coniveauOne`)**:
**WITHOUT `b₁ = 0` AND `[IrreducibleSpace]` ASSUMPTIONS**:
For any two smooth projective surfaces `S₁², S₂² / Spec ℂ`, every Hodge class in the `H¹(S₁) ⊗ H³(S₂)`
Künneth summand lies in both `Alg²(S₁ × S₂)` and `N¹_sm H⁴(S₁ × S₂)`! -/
theorem surface_prod_H1_H3_hodge_mem_algebraic_and_coniveauOne {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [hprojS₂ : IsProjectiveOverSpecC toSpecS₂]
    (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 3)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5) t ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    let α := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5) t
    α ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
    α ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  intro α
  let e₂ : ProjectiveEmbedding toSpecS₂ := Classical.choice hprojS₂.exists_closedImmersion
  let L₂ := smoothProjective_hardLefschetzEquiv (d := 2) e₂ (k := 1) (by omega)
  have hL2_eq : (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 1 2).flip
      e₂.hyperplaneClass = L₂.toLinearMap := by
    ext v; rfl
  let s : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1 :=
    (TensorProduct.congr (LinearEquiv.refl ℚ _) L₂.symm) t
  let β : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 :=
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 2 (1 : Fin 3) s
  have hα_eq_cup : α = cohomCast (by omega : 2 + 2 = 4)
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2 β
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
          e₂.hyperplaneClass)) := by
    rw [surface_prod_kunneth_H1_H1_cup_snd toSpecS₁ toSpecS₂ s e₂.hyperplaneClass, hL2_eq]
    change kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (1 : Fin 5) t = _
    congr 1
    dsimp only [s]
    change t = (TensorProduct.map LinearMap.id L₂.toLinearMap)
      ((TensorProduct.map LinearMap.id L₂.symm.toLinearMap) t)
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
      LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      TensorProduct.map_id, LinearMap.id_apply]
  have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 1).hodgeClasses :=
    surface_prod_H1_H3_preimage_hodge toSpecS₁ toSpecS₂ e₂ t hHdg
  have hH2_span := hyperplaneClass_mem_smoothGysinSpan (d' := 1) e₂
  let Target : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :=
    { carrier := {c |
        let z := cohomCast (by omega : 2 + 2 = 4)
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 2 2 β
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c))
        z ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
        z ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)}
      add_mem' := fun {c₁ c₂} h₁ h₂ ↦ by
        have hadd :
            cohomCast (by omega : 2 + 2 = 4)
              (rationalSingularCupProduct _ 2 2 β
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                  (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
                  (c₁ + c₂))) =
            cohomCast (by omega : 2 + 2 = 4)
              (rationalSingularCupProduct _ 2 2 β
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                  (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c₁)) +
            cohomCast (by omega : 2 + 2 = 4)
              (rationalSingularCupProduct _ 2 2 β
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                  (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂)
                  2 c₂)) := by
          rw [map_add, map_add, map_add]
        exact ⟨hadd ▸ Submodule.add_mem _ h₁.1 h₂.1, hadd ▸ Submodule.add_mem _ h₁.2 h₂.2⟩
      zero_mem' := by
        have h0 :
            cohomCast (by omega : 2 + 2 = 4)
              (rationalSingularCupProduct _ 2 2 β
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                  (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 0)) =
            0 := by rw [map_zero, map_zero, map_zero]
        exact ⟨h0 ▸ Submodule.zero_mem _, h0 ▸ Submodule.zero_mem _⟩
      smul_mem' := fun q {c} hc ↦ by
        have hsm :
            cohomCast (by omega : 2 + 2 = 4)
              (rationalSingularCupProduct _ 2 2 β
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                  (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
                  (q • c))) =
            q • cohomCast (by omega : 2 + 2 = 4)
              (rationalSingularCupProduct _ 2 2 β
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                  (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2 c)) := by
          rw [map_smul, map_smul, map_smul]
        exact ⟨hsm ▸ Submodule.smul_mem _ q hc.1, hsm ▸ Submodule.smul_mem _ q hc.2⟩ }
  have hle : Submodule.span ℚ
      {c : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2 |
        ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension 1 toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
          (g : Y ⟶ S₂) (hg : g ≫ toSpecS₂ = toSpecY),
          c = smoothProjective_gysinPushforward (d₁ := 1) (d₂ := 2)
            (toSpecX := toSpecY) (toSpecY := toSpecS₂) g hg
            (Nat.zero_le 2) (by omega : 2 ≤ 4) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))} ≤ Target := by
    rw [Submodule.span_le]
    rintro _ ⟨Y, toSpecY, hsmY, hprojY, g, hg, rfl⟩
    exact surface_prod_H1_H3_cup_gysin_mem toSpecS₁ toSpecS₂ toSpecY g hg β hβ_hdg
  rw [hα_eq_cup]
  exact hle hH2_span

/-- Helper: `sw12_*(1) = 1` for the surface product swap `sw12 : S₂ × S₁ ⟶ S₁ × S₂`. -/
private lemma surface_swap_gysinPushforward_unit {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    let sw12 : fiberProdSpecComplex toSpecS₂ toSpecS₁ ⟶ fiberProdSpecComplex toSpecS₁ toSpecS₂ :=
      pullback.lift (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdFst toSpecS₂ toSpecS₁)
        (by rw [fiberProdSnd_comm, fiberProdFst_comm])
    have hsw12 : sw12 ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ =
        fiberProdToSpecC toSpecS₂ toSpecS₁ := by
      dsimp only [sw12, fiberProdToSpecC]
      rw [pullback.lift_fst_assoc, fiberProdSnd_comm]
    smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12
        (Nat.zero_le _) (Nat.zero_le _) rfl (rationalSingularCupUnit _) =
      rationalSingularCupUnit _ := by
  intro sw12 hsw12
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) (k := 0) (Nat.zero_le _)
  ext w
  rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12
    (Nat.zero_le _) (Nat.zero_le _) rfl]
  dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply]
  rw [rationalSingularCupProduct_one_left, rationalSingularCupProduct_one_left]
  obtain ⟨u, rfl⟩ := (smoothProjective_kunneth_bijective (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 8).2 w
  rw [smoothProjective_kunnethMap_apply]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  induction u a using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul x₁ x₂ =>
    rw [TensorProduct.lift.tmul]
    by_cases ha4 : a.val = 4
    · have hx_cast : cohomCast (by omega : a.val + (8 - a.val) = 8)
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) a.val (8 - a.val) x₁ x₂) =
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 4
            (cohomCast ha4 x₁) (cohomCast (by omega : 8 - a.val = 4) x₂) := by
        have haux : ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ = 4) (hm₂ : m₂ = 4) (hs : m₁ + m₂ = 8)
            (y₁ : RationalSingularCohomology _ m₁) (y₂ : RationalSingularCohomology _ m₂),
            cohomCast hs (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) m₁ m₂ y₁ y₂) =
            smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 4
              (cohomCast hm₁ y₁) (cohomCast hm₂ y₂) := by
          rintro _ _ rfl rfl _ y₁ y₂; rfl
        exact haux ha4 (by omega) _ x₁ x₂
      rw [hx_cast]
      have hpb44 : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 8
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 4
            (cohomCast ha4 x₁) (cohomCast (by omega) x₂)) =
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₂) (toSpecY := toSpecS₁) 4 4
            (cohomCast (by omega) x₂) (cohomCast ha4 x₁) := by
        rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
          smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4 4]
        have hf1 : sw12 ≫ fiberProdFst toSpecS₁ toSpecS₂ = fiberProdSnd toSpecS₂ toSpecS₁ := by
          dsimp only [sw12, fiberProdFst]; rw [pullback.lift_fst]
        have hf2 : sw12 ≫ fiberProdSnd toSpecS₁ toSpecS₂ = fiberProdFst toSpecS₂ toSpecS₁ := by
          dsimp only [sw12, fiberProdSnd]; rw [pullback.lift_snd]
        rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2)
          sw12 hsw12 (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂)
          (by rw [Category.assoc, fiberProdFst_comm, hsw12]),
          smoothProjective_pullback_congr hf1 _ (fiberProdSnd_comm toSpecS₂ toSpecS₁) 4,
          ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2)
          sw12 hsw12 (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂)
          (by rw [Category.assoc, fiberProdSnd_comm, hsw12]),
          smoothProjective_pullback_congr hf2 _ (fiberProdFst_comm toSpecS₂ toSpecS₁) 4]
        have hcomm := smoothProjective_cup_comm (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₂ toSpecS₁) (p := 4) (q := 4)
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdSnd_comm toSpecS₂ toSpecS₁) 4
            (cohomCast ha4 x₁))
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdFst toSpecS₂ toSpecS₁) (fiberProdFst_comm toSpecS₂ toSpecS₁) 4
            (cohomCast (by omega) x₂))
        have hsign : ((-1 : ℚ) ^ (4 * 4)) = 1 := by norm_num
        rw [hsign, one_smul] at hcomm
        exact hcomm.symm
      have htr_id : ∀ {A B : Scheme.{u}} (toSpecA : A ⟶ SpecComplex.{u})
          (toSpecB : B ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension 2 toSpecA] [SmoothOfRelativeDimension 2 toSpecB]
          [IsProjectiveOverSpecC toSpecA] [IsProjectiveOverSpecC toSpecB]
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4)
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 4),
          smoothProjective_canonicalTraceTop (d := 2 + 2)
              (toSpecC := fiberProdToSpecC toSpecA toSpecB)
              (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecA) (toSpecY := toSpecB) 4 4 u v) =
            smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecA) u *
            smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecB) v := by
        intro A B toSpecA toSpecB _ _ _ _ u v
        rw [smoothProjective_externalProd_apply]
        exact smoothProjective_traceTop_prod_cup (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecA) (toSpecY := toSpecB) u v
      have hcast8 : cohomCast (by omega : 2 * (2 + 2) - 0 = 2 * (2 + 2))
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₂) (toSpecY := toSpecS₁) 4 4
            (cohomCast (by omega) x₂) (cohomCast ha4 x₁)) =
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₂) (toSpecY := toSpecS₁) 4 4
            (cohomCast (by omega) x₂) (cohomCast ha4 x₁) := rfl
      rw [hpb44, hcast8, htr_id toSpecS₂ toSpecS₁, htr_id toSpecS₁ toSpecS₂, mul_comm]
    · rcases lt_or_gt_of_ne ha4 with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2)
          (toSpecC := toSpecS₂) (m := 8 - a.val) (by omega)
        simp only [hsub.elim x₂ 0, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2)
          (toSpecC := toSpecS₁) (m := a.val) hgt
        simp only [hsub.elim x₁ 0, map_zero, LinearMap.zero_apply]

/-- Helper: pullback of `H³(S₁) ⊗ H¹(S₂)` under the surface product swap `sw12`
yields `-H¹(S₂) ⊗ H³(S₁)`. -/
private lemma surface_swap_pullback_H3_H1 {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 3 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1) :
    let sw12 : fiberProdSpecComplex toSpecS₂ toSpecS₁ ⟶ fiberProdSpecComplex toSpecS₁ toSpecS₂ :=
      pullback.lift (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdFst toSpecS₂ toSpecS₁)
        (by rw [fiberProdSnd_comm, fiberProdFst_comm])
    have hsw12 : sw12 ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ =
        fiberProdToSpecC toSpecS₂ toSpecS₁ := by
      dsimp only [sw12, fiberProdToSpecC]
      rw [pullback.lift_fst_assoc, fiberProdSnd_comm]
    smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4
        (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (3 : Fin 5) t) =
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₂ toSpecS₁ 4 (1 : Fin 5)
        (-(TensorProduct.comm ℚ _ _ t)) := by
  intro sw12 hsw12
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, neg_add, map_add, h₁, h₂]
  | tmul u v =>
    rw [map_neg]
    dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
      TensorProduct.comm_tmul, LinearEquiv.coe_toLinearMap]
    rw [cohomCastEquiv_apply, cohomCastEquiv_apply, smoothProjective_externalProd_apply,
      smoothProjective_externalProd_apply]
    have hcast_pb : ∀ (x : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) (3 + 1)),
        smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4
          (cohomCast (by omega : 3 + 1 = 4) x) =
        cohomCast (by omega : 3 + 1 = 4)
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 (3 + 1) x) :=
      fun _ ↦ rfl
    rw [hcast_pb]
    change cohomCast (by omega : 3 + 1 = 4)
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 (3 + 1)
          (rationalSingularCupProduct _ 3 1
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂) 3 u)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 1 v))) = _
    rw [smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 3 1]
    have hf1 : sw12 ≫ fiberProdFst toSpecS₁ toSpecS₂ = fiberProdSnd toSpecS₂ toSpecS₁ := by
      dsimp only [sw12, fiberProdFst]; rw [pullback.lift_fst]
    have hf2 : sw12 ≫ fiberProdSnd toSpecS₁ toSpecS₂ = fiberProdFst toSpecS₂ toSpecS₁ := by
      dsimp only [sw12, fiberProdSnd]; rw [pullback.lift_snd]
    rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2)
      sw12 hsw12 (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂)
      (by rw [Category.assoc, fiberProdFst_comm, hsw12]),
      smoothProjective_pullback_congr hf1 _ (fiberProdSnd_comm toSpecS₂ toSpecS₁) 3,
      ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2)
      sw12 hsw12 (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂)
      (by rw [Category.assoc, fiberProdSnd_comm, hsw12]),
      smoothProjective_pullback_congr hf2 _ (fiberProdFst_comm toSpecS₂ toSpecS₁) 1]
    have hcomm := smoothProjective_cup_comm (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₂ toSpecS₁) (p := 3) (q := 1)
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdSnd_comm toSpecS₂ toSpecS₁) 3 u)
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdFst toSpecS₂ toSpecS₁) (fiberProdFst_comm toSpecS₂ toSpecS₁) 1 v)
    have hsign : ((-1 : ℚ) ^ (3 * 1)) = -1 := by norm_num
    rw [hsign, neg_one_smul] at hcomm
    have h1 := congrArg (cohomCast (by omega : 1 + 3 = 4)) hcomm
    rw [cohomCast_comp, map_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm

/-- **UNCONDITIONAL ALGEBRAICITY OF `H³(S₁) ⊗ H¹(S₂)` HODGE CLASSES ON ALL SURFACE PRODUCTS
(`surface_prod_H3_H1_hodge_mem_algebraic_and_coniveauOne`)**:
Symmetrically, via `C₁ × S₂ ⟶ S₁ × S₂`, all Hodge classes in `H³(S₁) ⊗ H¹(S₂)`
lie in `Alg²(S₁ × S₂) ∩ N¹_sm H⁴(S₁ × S₂)` **without `b₁ = 0`**! -/
theorem surface_prod_H3_H1_hodge_mem_algebraic_and_coniveauOne {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 3 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (3 : Fin 5) t ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    let α := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (3 : Fin 5) t
    α ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
    α ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  intro α
  let sw12 : fiberProdSpecComplex toSpecS₂ toSpecS₁ ⟶ fiberProdSpecComplex toSpecS₁ toSpecS₂ :=
    pullback.lift (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdFst toSpecS₂ toSpecS₁)
      (by rw [fiberProdSnd_comm, fiberProdFst_comm])
  have hsw12 : sw12 ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ = fiberProdToSpecC toSpecS₂ toSpecS₁ := by
    dsimp only [sw12, fiberProdToSpecC]
    rw [pullback.lift_fst_assoc, fiberProdSnd_comm]
  let t' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 3 :=
    -(TensorProduct.comm ℚ _ _ t)
  have hpb_eq : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4 α =
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₂ toSpecS₁ 4 (1 : Fin 5) t' :=
    surface_swap_pullback_H3_H1 toSpecS₁ toSpecS₂ t
  have hHdg' : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₂ toSpecS₁ 4 (1 : Fin 5) t' ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₂ toSpecS₁) 2).hodgeClasses := by
    rw [← hpb_eq]
    exact smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 + 2) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC toSpecS₂ toSpecS₁)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) sw12 hsw12 2 hHdg
  have hres := surface_prod_H1_H3_hodge_mem_algebraic_and_coniveauOne toSpecS₂ toSpecS₁ t' hHdg'
  have hpush_id : smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC toSpecS₂ toSpecS₁)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) sw12 hsw12
      (by omega : 4 ≤ 2 * (2 + 2)) (by omega : 4 ≤ 2 * (2 + 2)) rfl
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4 α) = α := by
    have hsw12_one := surface_swap_gysinPushforward_unit toSpecS₁ toSpecS₂
    have hproj := smoothProjective_gysinPushforward_projection_evenLeft
      (d₁ := 2 + 2) (d₂ := 2 + 2) (m := 4) (k₁ := 0) (k₂ := 0)
      (toSpecX := fiberProdToSpecC toSpecS₂ toSpecS₁)
      (toSpecY := fiberProdToSpecC toSpecS₁ toSpecS₂) sw12 hsw12
      ⟨0, rfl⟩ ⟨0, rfl⟩ (by omega : 4 + 0 ≤ 2 * (2 + 2)) (by omega : 4 + 0 ≤ 2 * (2 + 2)) rfl
      α (rationalSingularCupUnit _)
    rw [rationalSingularCupProduct_one_right, hsw12_one,
      rationalSingularCupProduct_one_right] at hproj
    exact hproj
  rw [← hpush_id, hpb_eq]
  have halg_raw := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    (d_Y := 2 + 2) (d_X := 2 + 2) (q := 2)
    (toSpecY := fiberProdToSpecC toSpecS₂ toSpecS₁)
    (toSpecX := fiberProdToSpecC toSpecS₁ toSpecS₂) sw12 hsw12 le_rfl (by omega) hres.1
  have hcon_raw := smoothConiveauSubspace_pushforward_le (c := 1) (d := 2 + 2) (p := 2) (by omega)
    sw12 hsw12 hres.2
  exact ⟨halg_raw, hcon_raw⟩

/-- **TRANSCENDENTAL KÜNNETH SUBSPACE OF A SURFACE PRODUCT (`surfaceProdTranscendentalSubspace`)**:
`T(S₁) ⊠ T(S₂) ≤ H⁴(S₁ × S₂, ℚ)`. -/
def surfaceProdTranscendentalSubspace {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) :=
  Submodule.span ℚ
    {z | ∃ x ∈ surfaceTranscendentalSubspace toSpecS₁,
         ∃ y ∈ surfaceTranscendentalSubspace toSpecS₂,
      z = smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y}

/-- Helper: the `(2, 2)`-Hodge complex piece in the `a = 2` Künneth summand of a surface product. -/
def surfaceProdKunneth2HodgePieceC {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    Submodule ℂ (Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4)) :=
  ⨆ (r₁ : ℤ), Submodule.span ℂ
    {z | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
            2).hodgePiece r₁,
         ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂)
            2).hodgePiece (2 - r₁),
      z = LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
        (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y)}

/-- **TRANSCENDENTAL HODGE CLASSES OF A SURFACE PRODUCT (`surfaceProdTranscendentalHodge`)**:
`(T(S₁) ⊠ T(S₂)) ∩ Hdg²(S₁ × S₂)`. -/
def surfaceProdTranscendentalHodge {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) :=
  surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂ ⊓
    ((surfaceProdKunneth2HodgePieceC toSpecS₁ toSpecS₂).restrictScalars ℚ).comap
      (complexificationMap (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4))

/-- Helper: every class in `surfaceProdTranscendentalHodge` lies in `Hdg²(S₁ × S₂)`! -/
theorem surfaceProdTranscendentalHodge_mem_hodgeClasses {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂) :
    α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses := by
  have h1 : complexificationMap _ α ∈ surfaceProdKunneth2HodgePieceC toSpecS₁ toSpecS₂ := hα.2
  change complexificationMap _ α ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 2
  rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 2]
  exact Submodule.mem_iSup_of_mem (2 : Fin 5) h1

/-- Helper: WITHOUT `[IrreducibleSpace]`, for every `X^d` (`d ≥ 1`),
`H^{2d}(X) = N¹_sm H^{2d}(X)`! -/
theorem topCohom_eq_smoothConiveauOne_unconditional {X : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d)
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [hprojX : IsProjectiveOverSpecC toSpecX] :
    smoothConiveauSubspace 1 d d toSpecX = ⊤ := by
  classical
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  let e : ProjectiveEmbedding toSpecX := Classical.choice hprojX.exists_closedImmersion
  rw [eq_top_iff]
  intro α _
  have hbij := smoothProjective_hardLefschetz_bijective (d := d' + 1) e (k := 0) (by omega)
  obtain ⟨β, hβ⟩ := hbij.2 (cohomCast (by omega : 2 * (d' + 1) = 0 + 2 * (d' + 1)) α)
  -- `L_e^{d'+1}(β) = γ ⌣ e.hyperplaneClass` where `γ = L_e^{d'}(β) ∈ H^{2 d'}(X)`:
  let γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d') :=
    cohomCast (by omega : 0 + 2 * d' = 2 * d') (e.canonicalLefschetzPowGeneral 0 d' β)
  have hα_cup : α = cohomCast (by omega : 2 * d' + 2 = 2 * (d' + 1))
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * d') 2
        γ e.hyperplaneClass) := by
    have h1 := congrArg (cohomCast (by omega : 0 + 2 * (d' + 1) = 2 * (d' + 1))) hβ.symm
    rw [cohomCast_comp] at h1
    refine h1.trans ?_
    change cohomCast (by omega : (0 + 2 * d') + 2 = 2 * (d' + 1))
      (rationalSingularCupProduct _ (0 + 2 * d') 2 (e.canonicalLefschetzPowGeneral 0 d' β)
        e.hyperplaneClass) = _
    have haux : ∀ {a : ℕ} (ha : a = 2 * d') (ha2 : a + 2 = 2 * (d' + 1))
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        cohomCast ha2 (rationalSingularCupProduct _ a 2 u e.hyperplaneClass) =
        cohomCast (by omega : 2 * d' + 2 = 2 * (d' + 1))
          (rationalSingularCupProduct _ (2 * d') 2 (cohomCast ha u) e.hyperplaneClass) := by
      rintro _ rfl _ u; rfl
    exact haux (by omega) _ _
  have hH_span := hyperplaneClass_mem_smoothGysinSpan (d' := d') e
  have hmem : ∀ c ∈ Submodule.span ℚ
      {c : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2 |
        ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension d' toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
          (g : Y ⟶ X) (hg : g ≫ toSpecX = toSpecY),
          c = smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
            (toSpecX := toSpecY) (toSpecY := toSpecX) g hg
            (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))},
      cohomCast (by omega : 2 * d' + 2 = 2 * (d' + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * d') 2 γ c) ∈
      smoothConiveauSubspace 1 (d' + 1) (d' + 1) toSpecX := by
    intro c hc
    refine Submodule.span_induction ?_
      (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ q h) hc
    rintro _ ⟨Y, toSpecY, hsmY, hprojY, g, hg, rfl⟩
    have hproj := smoothProjective_gysinPushforward_projection_evenLeft
      (d₁ := d') (d₂ := d' + 1) (m := 2 * d') (k₁ := 0) (k₂ := 2) g hg
      ⟨0, rfl⟩ ⟨1, rfl⟩ (by omega) (by omega) (by omega) γ (rationalSingularCupUnit _)
    rw [rationalSingularCupProduct_one_right] at hproj
    have hcast : cohomCast (by omega : 2 * d' + 2 = 2 * (d' + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * d') 2 γ
          (smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) g hg
            (Nat.zero_le _) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
            (rationalSingularCupUnit _))) =
        smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) g hg
          (by omega : 2 * ((d' + 1) - ((d' + 1) - d')) ≤ 2 * d') (le_rfl) (by omega)
          (cohomCast (by omega : 2 * d' = 2 * ((d' + 1) - ((d' + 1) - d')))
            (smoothProjective_pullback (d₁ := d') (d₂ := d' + 1) g hg (2 * d') γ)) := by
      have h1 := congrArg (cohomCast (by omega : 2 * d' + 2 = 2 * (d' + 1))) hproj.symm
      refine h1.trans ?_
      have haux : ∀ {a : ℕ} (ha : 2 * d' = a) (ha2 : a + 2 = 2 * (d' + 1))
          (h1 : 2 * d' ≤ 2 * d') (h2 : 2 * d' + 2 ≤ 2 * (d' + 1))
          (hd1 : 2 * d' - 2 * d' = 2 * (d' + 1) - (2 * d' + 2))
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d')),
          cohomCast (by omega : 2 * d' + 2 = 2 * (d' + 1))
            (smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) g hg h1 h2 hd1 v) =
          smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1) g hg
            (by omega : a ≤ 2 * d') le_rfl (by omega) (cohomCast ha v) := by
        rintro _ rfl _ _ _ _ v; rfl
      exact haux (by omega) (by omega) _ _ _ _
    rw [hcast]
    exact Submodule.subset_span ⟨Y, d', toSpecY, hsmY, hprojY, g, hg, by omega, by omega,
      le_rfl, _, rfl⟩
  rw [hα_cup]
  exact hmem _ hH_span

/-- Helper: on a surface, `T(S)` is a `HodgeSubstructure`: if `z ∈ T(S)_ℂ`, then every Hodge piece
satisfies `(dz r).val ∈ T(S)_ℂ`. -/
private lemma surfaceTranscendental_hodge_stable {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (r : ℤ) (z : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ complexifySubmodule (surfaceTranscendentalSubspace toSpecS)) :
    (DirectSum.decompose
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2).hodgePiece
      z r).val ∈ complexifySubmodule (surfaceTranscendentalSubspace toSpecS) := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let NS := (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
    (toSpecC := toSpecS) 1).hodgeClasses
  let pair := smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
    (by omega)
  let pairC := complexifyBilinForm pair
  let trC : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 4) →ₗ[ℚ] ℂ :=
    TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun v ↦ c * (smoothProjective_canonicalTraceTop (d := 2)
              (toSpecC := toSpecS) v : ℂ)
            map_add' := fun v₁ v₂ ↦ by rw [map_add, Rat.cast_add, mul_add]
            map_smul' := fun q v ↦ by
              rw [RingHom.id_apply, map_smul, smul_eq_mul, Rat.cast_mul]
              change c * ((q : ℂ) * _) = q • (c * _)
              rw [Rat.smul_def]; ring }
        map_add' := fun c₁ c₂ ↦ by
          apply LinearMap.ext; intro v
          change (c₁ + c₂) * _ = c₁ * _ + c₂ * _; ring
        map_smul' := fun q c ↦ by
          apply LinearMap.ext; intro v
          change (q • c) * _ = q • (c * _)
          rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hpairC_trC : ∀ a b : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      pairC a b = trC (complexSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 a b) := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, ha₁, ha₂]
    | tmul c₁ u₁ =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ => rw [map_add, map_add, map_add, hb₁, hb₂]
      | tmul c₂ u₂ =>
        rw [complexifyBilinForm_tmul, complexSingularCupProduct_tmul, mul_comm]
        rfl
  have hmem_T_iff : ∀ w : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      w ∈ complexifySubmodule (surfaceTranscendentalSubspace toSpecS) ↔
        ∀ (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
          y ∈ (NS : Submodule ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) →
          pairC w (complexificationMap _ y) = 0 := by
    intro w
    constructor
    · intro hw y hy
      refine Submodule.span_induction (p := fun w' _ ↦
        pairC w' (complexificationMap _ y) = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        change pairC ((1 : ℂ) ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] y) = 0
        rw [complexifyBilinForm_tmul, hu y hy, Rat.cast_zero, zero_mul]
      · rw [map_zero, LinearMap.zero_apply]
      · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    · intro hpair
      rw [mem_complexifySubmodule_iff_forall_retract]
      intro π y hy
      have hcomm : pair (complexificationRetract π w) y =
          π (pairC w (complexificationMap _ y)) := by
        have hall : ∀ w' : Complexification
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
            pair (complexificationRetract π w') y =
              π (pairC w' (complexificationMap _ y)) := fun w' ↦ by
          induction w' using TensorProduct.inductionOn with
          | add a b ha hb =>
            simp only [map_add, LinearMap.add_apply, ha, hb]
          | tmul c u =>
            change pair (π c • u) y = π (pairC (c ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] y))
            have hp : pairC (c ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] y) =
                (pair u y : ℂ) * (c * 1) := complexifyBilinForm_tmul pair c 1 u y
            rw [hp, mul_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
            have hsm : (pair u y : ℂ) * c = (pair u y) • c := (Rat.smul_def (pair u y) c).symm
            rw [hsm, map_smul, smul_eq_mul, mul_comm]
        exact hall w
      rw [hcomm, hpair y hy, map_zero]
  have hpairC_ortho : ∀ (q : ℤ) (a b : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
      a ∈ V.hodgePiece q → b ∈ V.hodgePiece 1 → q ≠ 1 → pairC a b = 0 := by
    intro q a b ha hb hne
    by_cases hq_in : 0 ≤ q ∧ q ≤ 2
    · have hq_nat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_in.1
      have hcup := canonicalHodgePiece_cup_mem
        (smoothProjective_kahlerMetric (d := 2) (toSpecC := toSpecS))
        (by omega : q.toNat ≤ 2) (by omega : 1 ≤ 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
        (smoothProjective_singularToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
        (smoothProjective_singularToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
        (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 4)
        (smoothProjective_singularToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 4)
        (hq_nat.symm ▸ ha) hb
      have hbot4 : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
          4).hodgePiece ((q.toNat + 1 : ℕ) : ℤ) = ⊥ :=
        smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 2) (k := 4)
          (toSpecZ := toSpecS) (r := q.toNat + 1) (by omega)
      have hcup0 : complexSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 a b = 0 :=
        (Submodule.mem_bot ℂ).mp (hbot4 ▸ hcup)
      rw [hpairC_trC, hcup0, map_zero]
    · have ha0 : a = 0 := by
        by_cases hneg : q < 0
        · have hbot : V.hodgePiece q = ⊥ := by
            dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
              canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
            simp only [show ¬(0 : ℤ) ≤ q by omega, ↓reduceIte]; rfl
          exact (Submodule.mem_bot ℂ).mp (hbot ▸ ha)
        · have hsym := V.hodgeSymmetry q a ha
          have hbot : V.hodgePiece (((2 : ℕ) : ℤ) - q) = ⊥ := by
            dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
              canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
            simp only [show ¬(0 : ℤ) ≤ ((2 : ℕ) : ℤ) - q by omega, ↓reduceIte]; rfl
          have hca0 : complexificationConj _ a = 0 :=
            (Submodule.mem_bot ℂ).mp (hbot ▸ hsym)
          have := congrArg (complexificationConj _) hca0
          rwa [complexificationConj_involutive, map_zero] at this
      rw [ha0, map_zero, LinearMap.zero_apply]
  refine (hmem_T_iff _).mpr fun y hy ↦ ?_
  by_cases hr1 : r = 1
  · subst hr1
    classical
    let zV : Complexification V.carrier := z
    let dz := DirectSum.decompose V.hodgePiece zV
    let pairC_V : Complexification V.carrier →ₗ[ℂ] Complexification V.carrier →ₗ[ℂ] ℂ := pairC
    have hsum : zV = ∑ q ∈ dz.support, (dz q).val := by
      have h1 := DirectSum.sum_support_of dz
      have h2 := congrArg (DirectSum.decomposeLinearEquiv V.hodgePiece).symm h1
      rw [map_sum, DirectSum.decomposeLinearEquiv_symm_apply] at h2
      dsimp only [dz] at h2
      rw [Equiv.symm_apply_apply] at h2
      refine h2.symm.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
      rw [DirectSum.decomposeLinearEquiv_symm_apply,
        ← DirectSum.decompose_of_mem V.hodgePiece (dz q).prop, Equiv.symm_apply_apply]
    have hz0 : pairC_V zV (complexificationMap V.carrier y) = 0 :=
      (hmem_T_iff z).mp hz y hy
    rw [hsum, map_sum, LinearMap.sum_apply] at hz0
    by_cases h1mem : (1 : ℤ) ∈ dz.support
    · rw [Finset.sum_eq_single (1 : ℤ)] at hz0
      · exact hz0
      · intro q _ hq1
        exact hpairC_ortho q (dz q).val _ (dz q).prop hy hq1
      · intro hnot; exact (hnot h1mem).elim
    · have hd0 : (dz 1).val = 0 := by
        have h := DFinsupp.notMem_support_iff.mp h1mem
        exact congrArg Subtype.val h
      change pairC_V (dz 1).val (complexificationMap V.carrier y) = 0
      rw [hd0, map_zero, LinearMap.zero_apply]
  · exact hpairC_ortho r _ _ (DirectSum.decompose V.hodgePiece z r).prop hy hr1

/-- Helper: on a surface, the projections `pNS` and `pT` preserve every Hodge piece (morphism of `Hodge` structures). -/
private lemma surface_proj_preserves_hodgePiece {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS] (r : ℤ)
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r) :
    LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r ∧
    LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let hc := surface_H2_isCompl_ns_transcendental toSpecS
  let zN := LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z
  let zT := LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z
  have hsum : zN + zT = z := by
    have hall : ∀ z' : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecS)) 2),
        LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z' +
          LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z' = z' := fun z' ↦ by
      induction z' using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, map_add]
        calc (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
                LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b) +
              (LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a +
                LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b)
            = (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
                LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a) +
              (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b +
                LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b) := by abel
          _ = a + b := by rw [ha, hb]
      | tmul c u =>
        change c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) +
          c ⊗ₜ[ℚ] (surfaceTranscendentalProj toSpecS u) = c ⊗ₜ[ℚ] u
        rw [← TensorProduct.tmul_add, surfaceNSProj_add_transcendentalProj]
    exact hall z
  have hzN_NS : zN ∈ complexifySubmodule
      ((smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
        1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) := by
    have hall : ∀ z' : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecS)) 2),
        LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z' ∈ complexifySubmodule
          ((smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
            1).hodgeClasses :
            Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) :=
        fun z' ↦ by
      induction z' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul c u => exact tmul_mem_complexifySubmodule c (surfaceNSProj_mem toSpecS u)
    exact hall z
  have hzT_T : zT ∈ complexifySubmodule (surfaceTranscendentalSubspace toSpecS) := by
    have hall : ∀ z' : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecS)) 2),
        LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z' ∈
          complexifySubmodule (surfaceTranscendentalSubspace toSpecS) := fun z' ↦ by
      induction z' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul c u => exact tmul_mem_complexifySubmodule c (surfaceTranscendentalProj_mem toSpecS u)
    exact hall z
  have hzN_h1 : zN ∈ V.hodgePiece 1 := by
    have hall : ∀ z' : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecS)) 2),
        LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z' ∈ V.hodgePiece 1 := fun z' ↦ by
      induction z' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul c u =>
        change c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) ∈ V.hodgePiece 1
        have h1 : complexificationMap _ (surfaceNSProj toSpecS u) ∈ V.hodgePiece 1 :=
          surfaceNSProj_mem toSpecS u
        have hcv : c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) =
            c • complexificationMap _ (surfaceNSProj toSpecS u) := by
          change c ⊗ₜ[ℚ] _ = c • ((1 : ℂ) ⊗ₜ[ℚ] _)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hcv]; exact Submodule.smul_mem _ c h1
    exact hall z
  let dzT := DirectSum.decompose V.hodgePiece zT
  have hdecomp : DirectSum.of (fun q ↦ V.hodgePiece q) 1 ⟨zN, hzN_h1⟩ + dzT =
      DirectSum.of (fun q ↦ V.hodgePiece q) r ⟨z, hz⟩ := by
    apply (DirectSum.decomposeLinearEquiv V.hodgePiece).symm.injective
    rw [map_add]
    have hdz : (DirectSum.decomposeLinearEquiv V.hodgePiece).symm dzT = zT :=
      (DirectSum.decomposeLinearEquiv V.hodgePiece).symm_apply_apply zT
    have hof : ∀ (q : ℤ) (x : Complexification V.carrier) (hx : x ∈ V.hodgePiece q),
        (DirectSum.decomposeLinearEquiv V.hodgePiece).symm
          (DirectSum.of (fun j ↦ V.hodgePiece j) q ⟨x, hx⟩) = x := fun q x hx ↦ by
      rw [DirectSum.decomposeLinearEquiv_symm_apply, ← DirectSum.decompose_of_mem V.hodgePiece hx,
        Equiv.symm_apply_apply]
    rw [hdz, hof 1 zN hzN_h1, hof r z hz]
    exact hsum
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨hzN_h1, ?_⟩
    change zT ∈ V.hodgePiece 1
    have hsub : zT = z - zN := eq_sub_of_add_eq' hsum
    rw [hsub]; exact Submodule.sub_mem _ hz hzN_h1
  · have h1 := congrArg (fun f ↦ (f 1).val) hdecomp
    dsimp only [DirectSum.add_apply] at h1
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne r 1 _ (Ne.symm hr1)] at h1
    have hzN_neg : zN = -(dzT 1).val := eq_neg_of_add_eq_zero_left h1
    have hzN_in_T : zN ∈ complexifySubmodule (surfaceTranscendentalSubspace toSpecS) := by
      rw [hzN_neg]
      exact Submodule.neg_mem _ (surfaceTranscendental_hodge_stable toSpecS 1 zT hzT_T)
    have hzN_zero : zN = 0 := by
      have hdisj : Disjoint (complexifySubmodule
          ((smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
            1).hodgeClasses :
            Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)))
          (complexifySubmodule (surfaceTranscendentalSubspace toSpecS)) :=
        complexifySubmodule_disjoint hc.disjoint
      exact Submodule.disjoint_def.mp hdisj zN hzN_NS hzN_in_T
    have hzT_eq : zT = z := by rw [hzN_zero, zero_add] at hsum; exact hsum
    change zN ∈ V.hodgePiece r ∧ zT ∈ V.hodgePiece r
    exact ⟨by rw [hzN_zero]; exact Submodule.zero_mem _, by rw [hzT_eq]; exact hz⟩

/-- **SURFACE PRODUCT TRANSCENDENTAL PROJECTION MAP (`surfaceProdTranscendentalProj`)**:
`α ↦ κ₂((pT₁ ⊗ pT₂)(kunneth⁻¹(α) 2)) : H⁴(S₁ × S₂) →ₗ[ℚ] H⁴(S₁ × S₂)`. -/
def surfaceProdTranscendentalProj {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4 →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4 :=
  (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)).comp
    ((TensorProduct.map
      (surfaceTranscendentalProj toSpecS₁) (surfaceTranscendentalProj toSpecS₂)).comp
      ((LinearMap.proj (2 : Fin 5)).comp
        (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).symm.toLinearMap))

/-- Helper: the image of `surfaceProdTranscendentalProj` always lies in `T(S₁) ⊠ T(S₂)`. -/
lemma surfaceProdTranscendentalProj_mem_subspace {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) :
    surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α ∈
      surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂ := by
  dsimp only [surfaceProdTranscendentalProj, LinearMap.comp_apply, LinearMap.proj_apply]
  generalize (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).symm α (2 : Fin 5) = u
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    exact Submodule.subset_span ⟨_, surfaceTranscendentalProj_mem toSpecS₁ x,
      _, surfaceTranscendentalProj_mem toSpecS₂ y, rfl⟩

/-- Helper: `surfaceProdTranscendentalProj` is the identity on `T(S₁) ⊠ T(S₂)`. -/
lemma surfaceProdTranscendentalProj_of_mem_subspace {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂) :
    surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α = α := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂])
    (fun q _ _ h ↦ by rw [map_smul, h]) hα
  rintro _ ⟨x, hx, y, hy, rfl⟩
  let e4 := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4
  have heq_single : e4.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) =
      Pi.single (2 : Fin 5) (x ⊗ₜ[ℚ] y) := by
    apply e4.injective
    rw [e4.apply_symm_apply]
    change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4
      (Pi.single (2 : Fin 5) (x ⊗ₜ[ℚ] y))
    rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
    · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  dsimp only [surfaceProdTranscendentalProj, LinearMap.comp_apply, LinearMap.proj_apply]
  change kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
    (TensorProduct.map _ _ (e4.symm _ (2 : Fin 5))) = _
  rw [heq_single]
  simp only [Pi.single_eq_same, TensorProduct.map_tmul]
  rw [surfaceTranscendentalProj_of_mem toSpecS₁ hx,
    surfaceTranscendentalProj_of_mem toSpecS₂ hy]
  rfl

/-- Helper: `ℂ`-external tensor product `V₁_ℂ × V₂_ℂ → (V₁ ⊗ V₂)_ℂ` for abstract `ℚ`-vector spaces. -/
private def complexificationExternalTensor {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂] :
    Complexification V₁ →ₗ[ℚ] Complexification V₂ →ₗ[ℚ] Complexification (V₁ ⊗[ℚ] V₂) :=
  let extAux (c₂ : ℂ) (v₂ : V₂) : Complexification V₁ →ₗ[ℚ] Complexification (V₁ ⊗[ℚ] V₂) :=
    TensorProduct.lift
      { toFun := fun (c₁ : ℂ) ↦
          { toFun := fun (v₁ : V₁) ↦ (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂)
            map_add' := fun a b ↦ by rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
            map_smul' := fun q a ↦ by
              rw [RingHom.id_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
        map_add' := fun a b ↦ by
          apply LinearMap.ext; intro v₁
          change ((a + b) * c₂) ⊗ₜ[ℚ] _ = _
          rw [add_mul, TensorProduct.add_tmul]; rfl
        map_smul' := fun q a ↦ by
          apply LinearMap.ext; intro v₁
          change ((q • a) * c₂) ⊗ₜ[ℚ] _ = q • ((a * c₂) ⊗ₜ[ℚ] _)
          rw [smul_mul_assoc, TensorProduct.smul_tmul'] }
  { toFun := fun x ↦
      TensorProduct.lift
        { toFun := fun (c₂ : ℂ) ↦
            { toFun := fun (v₂ : V₂) ↦ extAux c₂ v₂ x
              map_add' := fun a b ↦ by
                induction x using TensorProduct.inductionOn with
                | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
                | tmul c₁ v₁ =>
                  change (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] (a + b)) =
                    (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] a) + (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] b)
                  rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
              map_smul' := fun q a ↦ by
                induction x using TensorProduct.inductionOn with
                | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
                | tmul c₁ v₁ =>
                  change (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] (q • a)) =
                    q • ((c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] a))
                  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul] }
          map_add' := fun a b ↦ by
            apply LinearMap.ext; intro v₂
            change extAux (a + b) v₂ x = extAux a v₂ x + extAux b v₂ x
            induction x using TensorProduct.inductionOn with
            | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
            | tmul c₁ v₁ =>
              change (c₁ * (a + b)) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) =
                (c₁ * a) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) + (c₁ * b) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂)
              rw [mul_add, TensorProduct.add_tmul]
          map_smul' := fun q a ↦ by
            apply LinearMap.ext; intro v₂
            change extAux (q • a) v₂ x = q • extAux a v₂ x
            induction x using TensorProduct.inductionOn with
            | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
            | tmul c₁ v₁ =>
              change (c₁ * (q • a)) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) =
                q • ((c₁ * a) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂))
              rw [mul_smul_comm, TensorProduct.smul_tmul'] }
    map_add' := fun x₁ x₂ ↦ by
      apply LinearMap.ext; intro y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul c₂ v₂ =>
        change extAux c₂ v₂ (x₁ + x₂) = extAux c₂ v₂ x₁ + extAux c₂ v₂ x₂
        rw [map_add]
    map_smul' := fun q x ↦ by
      apply LinearMap.ext; intro y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ =>
        simp only [LinearMap.smul_apply, map_add, RingHom.id_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul c₂ v₂ =>
        change extAux c₂ v₂ (q • x) = q • extAux c₂ v₂ x
        rw [map_smul] }

private lemma complexificationExternalTensor_tmul {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (c₁ c₂ : ℂ) (v₁ : V₁) (v₂ : V₂) :
    complexificationExternalTensor (c₁ ⊗ₜ[ℚ] v₁) (c₂ ⊗ₜ[ℚ] v₂) =
      (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) := rfl

private lemma baseChange_map_complexificationExternalTensor {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (f₁ : V₁ →ₗ[ℚ] V₁) (f₂ : V₂ →ₗ[ℚ] V₂)
    (x : Complexification V₁) (y : Complexification V₂) :
    LinearMap.baseChange ℂ (TensorProduct.map f₁ f₂) (complexificationExternalTensor x y) =
      complexificationExternalTensor
        (LinearMap.baseChange ℂ f₁ x) (LinearMap.baseChange ℂ f₂ y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  | tmul c₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul c₂ v₂ =>
      rw [complexificationExternalTensor_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
        complexificationExternalTensor_tmul]

/-- Helper: a pair `(f₁, f₂)` preserving Hodge pieces preserves the property `κ2(u) ∈ Hdg²` and
membership in `surfaceProdKunneth2HodgePieceC`. -/
private lemma surface_prod_kunneth2_map_preserves_hodge {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5) u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses)
    (f₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
    (f₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    (hf₁ : ∀ r z, z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := toSpecS₁) 2).hodgePiece r →
      LinearMap.baseChange ℂ f₁ z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := toSpecS₁) 2).hodgePiece r)
    (hf₂ : ∀ r z, z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := toSpecS₂) 2).hodgePiece r →
      LinearMap.baseChange ℂ f₂ z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := toSpecS₂) 2).hodgePiece r) :
    complexificationMap _
        (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
          (TensorProduct.map f₁ f₂ u)) ∈
      surfaceProdKunneth2HodgePieceC toSpecS₁ toSpecS₂ := by
  let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
  let V₁ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2
  let V₂ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2
  let pieceC2 := surfaceProdKunneth2HodgePieceC toSpecS₁ toSpecS₂
  let κ2' : V₁ ⊗[ℚ] V₂ →ₗ[ℚ] RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4 :=
    TensorProduct.lift (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2)
  have hκ2'_eq : ∀ v : V₁ ⊗[ℚ] V₂, κ2' v = κ2 v := fun v ↦ by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul x y =>
      dsimp only [κ2', κ2, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply]; rfl
  let F := LinearMap.baseChange ℂ (TensorProduct.map f₁ f₂)
  have hκ2_mem_pieceC2 : complexificationMap _ (κ2 u) ∈ pieceC2 :=
    kunneth_single_mem_pieceC (d₁ := 2) (d₂ := 2) (p := 2) toSpecS₁ toSpecS₂ (2 : Fin 5) u hHdg
  have hκ2'_inj : Function.Injective (LinearMap.baseChange ℂ κ2') := by
    have hq : Function.Injective κ2' := by
      intro x₁ x₂ hx
      rw [hκ2'_eq, hκ2'_eq] at hx
      have hbij := (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).injective
      have heq := hbij (show smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (2 : Fin 5) x₁) =
          smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (2 : Fin 5) x₂) by
        rw [smoothProjective_kunnethMap_apply, smoothProjective_kunnethMap_apply,
          Finset.sum_eq_single (2 : Fin 5), Finset.sum_eq_single (2 : Fin 5)]
        · simpa [κ2, kunnethSummandMap] using hx
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      simpa using congrFun heq (2 : Fin 5)
    exact baseChange_injective_of_injective hq
  have hκ2_extC : ∀ (x : Complexification V₁) (y : Complexification V₂),
      LinearMap.baseChange ℂ κ2' (complexificationExternalTensor x y) =
      LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
        (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
    | tmul c₁ v₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | tmul c₂ v₂ =>
        have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 (c₁ ⊗ₜ[ℚ] v₁) (c₂ ⊗ₜ[ℚ] v₂) =
            (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 v₁ v₂ := by
          dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
            LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
          exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
        rw [hce, LinearMap.baseChange_tmul, complexificationExternalTensor_tmul,
          LinearMap.baseChange_tmul]
        dsimp only [κ2']
        rw [TensorProduct.lift.tmul]
        rfl
  let goodSub : Submodule ℂ (Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4)) :=
    { carrier := {z | ∃ w : Complexification (V₁ ⊗[ℚ] V₂),
        LinearMap.baseChange ℂ κ2' w = z ∧
        LinearMap.baseChange ℂ κ2' (F w) ∈ pieceC2}
      add_mem' := by
        rintro _ _ ⟨w₁, rfl, hw₁⟩ ⟨w₂, rfl, hw₂⟩
        exact ⟨w₁ + w₂, LinearMap.map_add _ _ _, by
          rw [LinearMap.map_add, LinearMap.map_add]; exact Submodule.add_mem _ hw₁ hw₂⟩
      zero_mem' := ⟨0, LinearMap.map_zero _, by
        rw [LinearMap.map_zero, LinearMap.map_zero]; exact Submodule.zero_mem _⟩
      smul_mem' := by
        rintro c _ ⟨w, rfl, hw⟩
        exact ⟨c • w, LinearMap.map_smul _ _ _, by
          rw [LinearMap.map_smul, LinearMap.map_smul]; exact Submodule.smul_mem _ c hw⟩ }
  have hgood : pieceC2 ≤ goodSub := by
    refine iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let x' : Complexification V₁ := x
    let y' : Complexification V₂ := y
    refine ⟨complexificationExternalTensor x' y', hκ2_extC x' y', ?_⟩
    rw [show F (complexificationExternalTensor x' y') =
      complexificationExternalTensor (LinearMap.baseChange ℂ f₁ x') (LinearMap.baseChange ℂ f₂ y')
      from baseChange_map_complexificationExternalTensor f₁ f₂ x' y', hκ2_extC]
    exact Submodule.mem_iSup_of_mem r₁
      (Submodule.subset_span ⟨LinearMap.baseChange ℂ f₁ x', hf₁ r₁ x' hx,
        LinearMap.baseChange ℂ f₂ y', hf₂ (2 - r₁) y' hy, rfl⟩)
  obtain ⟨w', hw', hFw'⟩ := hgood hκ2_mem_pieceC2
  have h1 : LinearMap.baseChange ℂ κ2' (complexificationMap _ u) =
      complexificationMap _ (κ2 u) := by
    change (1 : ℂ) ⊗ₜ[ℚ] (κ2' u) = (1 : ℂ) ⊗ₜ[ℚ] (κ2 u)
    rw [hκ2'_eq]
  have hweq : complexificationMap _ u = w' := hκ2'_inj (h1.trans hw'.symm)
  rw [← hweq] at hFw'
  have h3 : LinearMap.baseChange ℂ κ2' (F (complexificationMap _ u)) =
      complexificationMap _ (κ2 (TensorProduct.map f₁ f₂ u)) := by
    change (1 : ℂ) ⊗ₜ[ℚ] (κ2' (TensorProduct.map f₁ f₂ u)) =
      (1 : ℂ) ⊗ₜ[ℚ] (κ2 (TensorProduct.map f₁ f₂ u))
    rw [hκ2'_eq]
  rwa [h3] at hFw'

/-- Helper: membership in `surfaceProdKunneth2HodgePieceC` implies membership in `Hdg²(S₁ × S₂)`. -/
private lemma surfaceProdKunneth2HodgePieceC_mem_hodgeClasses {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {z : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hz : complexificationMap _ z ∈ surfaceProdKunneth2HodgePieceC toSpecS₁ toSpecS₂) :
    z ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses := by
  change complexificationMap _ z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 2
  rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 2]
  exact Submodule.mem_iSup_of_mem (2 : Fin 5) hz

/-- Helper: the contraction of a Hodge class in `NS(A) ⊗ T(B)` with `x ∈ NS(A)` is `0`. -/
private lemma surface_prod_kunneth2_kill_NS_T_push {A B : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecA] [SmoothOfRelativeDimension 2 toSpecB]
    [IsProjectiveOverSpecC toSpecA] [IsProjectiveOverSpecC toSpecB]
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2)
    (hv_fix : TensorProduct.map (surfaceNSProj toSpecA)
      (surfaceTranscendentalProj toSpecB) v = v)
    (hv_hdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecA toSpecB 4 (2 : Fin 5) v ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecA toSpecB) 2).hodgeClasses)
    {x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecA) 1).hodgeClasses) :
    (TensorProduct.lid ℚ _).toLinearMap
      (TensorProduct.map
        (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA) (k := 2)
          (by omega) x) LinearMap.id v) = 0 := by
  let x' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 := x
  let πA := fiberProdFst toSpecA toSpecB
  let hπA := fiberProdFst_comm toSpecA toSpecB
  let πB := fiberProdSnd toSpecA toSpecB
  let hπB := fiberProdSnd_comm toSpecA toSpecB
  let w := (TensorProduct.lid ℚ _).toLinearMap
    (TensorProduct.map
      (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA) (k := 2)
        (by omega) x') LinearMap.id v)
  have hw_T : w ∈ surfaceTranscendentalSubspace toSpecB := by
    dsimp only [w]; rw [← hv_fix]
    have hall : ∀ v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2,
        (TensorProduct.lid ℚ _).toLinearMap
          (TensorProduct.map
            (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA) (k := 2)
              (by omega) x') LinearMap.id
            (TensorProduct.map (surfaceNSProj toSpecA) (surfaceTranscendentalProj toSpecB) v')) ∈
          surfaceTranscendentalSubspace toSpecB := fun v' ↦ by
      induction v' using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul]
        exact Submodule.smul_mem _ _ (surfaceTranscendentalProj_mem toSpecB b)
    exact hall v
  have hw_eq_push : w = smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2)
      (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecB) πB hπB
      (by omega : 2 * (1 + 2) ≤ 2 * (2 + 2)) (by omega : 2 * 1 ≤ 2 * 2) (by omega)
      (cohomCast (by omega : 2 * 1 + 2 * 2 = 2 * (1 + 2))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB)))
          (2 * 1) (2 * 2) (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 x')
          (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecA toSpecB 4 (2 : Fin 5) v))) := by
    apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecB)
      (k := 2) (by omega)
    ext β
    rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 + 2) (d₂ := 2) πB hπB
      (by omega : 2 * (1 + 2) ≤ 2 * (2 + 2)) (by omega : 2 * 1 ≤ 2 * 2) (by omega)]
    dsimp only [w]
    have hall : ∀ v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2,
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecB) (k := 2)
            (by omega)
            ((TensorProduct.lid ℚ _).toLinearMap
              (TensorProduct.map
                (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA)
                  (k := 2) (by omega) x') LinearMap.id v')) β =
          smoothProjective_rationalPoincarePairing (d := 2 + 2)
            (toSpecC := fiberProdToSpecC toSpecA toSpecB)
            (by omega : 2 * (1 + 2) ≤ 2 * (2 + 2))
            (cohomCast (by omega : 2 * 1 + 2 * 2 = 2 * (1 + 2))
              (rationalSingularCupProduct
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) (2 * 1) (2 * 2)
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 x')
                (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecA toSpecB 4 (2 : Fin 5) v')))
            (cohomCast (by omega : 2 * 2 - 2 * 1 = 2 * (2 + 2) - 2 * (1 + 2))
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB (2 * 2 - 2 * 1) β)) :=
      fun v' ↦ by
        induction v' using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, map_add, map_add,
            map_add, LinearMap.add_apply, h₁, h₂]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
            TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
          dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
            LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply,
            smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← smoothProjective_traceTop_prod_cup (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecA) (toSpecY := toSpecB)]
          congr 1
          rw [smoothProjective_externalProd_apply]
          have hpbA : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA (2 * 2)
              (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
                (rationalSingularCupProduct _ 2 (2 * 2 - 2) x' a)) =
              rationalSingularCupProduct _ 2 2
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 x')
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 a) :=
            smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 2 x' a
          have hpbB : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB (2 * 2)
              (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
                (rationalSingularCupProduct _ 2 (2 * 2 - 2) b β)) =
              rationalSingularCupProduct _ 2 2
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 b)
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 β) :=
            smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 2 b β
          rw [hpbA, hpbB]
          have h1 := smoothProjective_cup_assoc (d := 2 + 2)
            (toSpecC := fiberProdToSpecC toSpecA toSpecB)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 x')
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 a)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 b)
          have h2 := smoothProjective_cup_assoc (d := 2 + 2)
            (toSpecC := fiberProdToSpecC toSpecA toSpecB)
            (rationalSingularCupProduct _ 2 2
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 x')
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πA hπA 2 a))
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 b)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 β)
          have h3 := congrArg (cohomCast (by omega : 4 + 4 = 2 * (2 + 2))) h2
          rw [cohomCast_comp] at h3
          rw [← h3]
          have h4 : ∀ {a b : ℕ} (ha : a = 2 + (2 + 2)) (hb : b = 2)
              (hsum1 : ((2 + 2) + 2) + 2 = 2 * (2 + 2)) (hsum2 : a + b = 2 * (2 + 2))
              (z : RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) ((2 + 2) + 2))
              (u : RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) b),
              cohomCast hsum1 (rationalSingularCupProduct _ ((2 + 2) + 2) 2 z (cohomCast hb u)) =
              cohomCast hsum2 (rationalSingularCupProduct _ a b
                (cohomCast (by omega : (2 + 2) + 2 = a) z) u) := by
            rintro _ _ rfl rfl _ _ z u; rfl
          have hβ_cast : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB 2 β =
              cohomCast (by omega : 2 * 2 - 2 * 1 = 2)
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2) πB hπB (2 * 2 - 2 * 1) β) :=
            rfl
          rw [hβ_cast, h4 (a := 2 * (1 + 2)) (b := 2 * (2 + 2) - 2 * (1 + 2))
            (by omega) (by omega) _ (by omega)]
          have h1' := congrArg (cohomCast (by omega : 2 + (2 + 2) = 2 * (1 + 2))) h1
          rw [cohomCast_comp] at h1'
          exact congrArg
            (cohomCast (by omega : 2 * (1 + 2) + (2 * (2 + 2) - 2 * (1 + 2)) = 2 * (2 + 2)))
            (congrArg (fun t ↦ rationalSingularCupProduct _ (2 * (1 + 2))
              (2 * (2 + 2) - 2 * (1 + 2)) t _) (h1'.trans rfl))
    exact hall v
  have hw_NS : w ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecB) 1).hodgeClasses := by
    rw [hw_eq_push]
    have hx_pb : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecA) πA hπA 2 x' ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecA toSpecB) 1).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 + 2) (d₂ := 2)
        (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecA) πA hπA 1 hx
    have hcup := smoothProjective_hodgeClasses_cup_mem (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecA toSpecB) (p₁ := 1) (p₂ := 2) hx_pb hv_hdg
    exact smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 2 + 2) (d₂ := 2)
      (p₁ := 1 + 2) (p₂ := 1) (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecB)
      πB hπB (by omega) (by omega) (by omega) hcup
  exact (Submodule.disjoint_def.mp
    (surface_H2_isCompl_ns_transcendental toSpecB).disjoint) w hw_NS hw_T

/-- Helper: every Hodge class in `NS(A) ⊗ T(B)` is zero! -/
private lemma surface_prod_kunneth2_kill_NS_T {A B : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecA] [SmoothOfRelativeDimension 2 toSpecB]
    [IsProjectiveOverSpecC toSpecA] [IsProjectiveOverSpecC toSpecB]
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2)
    (hv_fix : TensorProduct.map (surfaceNSProj toSpecA)
      (surfaceTranscendentalProj toSpecB) v = v)
    (hv_hdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecA toSpecB 4 (2 : Fin 5) v ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecA toSpecB) 2).hodgeClasses) :
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecA toSpecB 4 (2 : Fin 5) v = 0 := by
  have hpush_zero : ∀ x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecA) 1).hodgeClasses,
      (TensorProduct.lid ℚ _).toLinearMap
        (TensorProduct.map
          (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA) (k := 2)
            (by omega) x) LinearMap.id v) = 0 :=
    fun _ hx ↦ surface_prod_kunneth2_kill_NS_T_push toSpecA toSpecB v hv_fix hv_hdg hx
  have hv_zero : v = 0 := by
    have : Module.Finite ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecA) 2
    have : Module.Finite ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecB) 2
    have hall_dual : ∀ φ : Module.Dual ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2),
        (TensorProduct.lid ℚ _).toLinearMap (TensorProduct.map φ LinearMap.id v) = 0 := by
      intro φ
      have hpair_bij : Function.Bijective
          (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA) (k := 2)
            (by omega)) := by
        have hinj := smoothProjective_rationalPoincarePairing_nondegenerate (d := 2)
          (toSpecC := toSpecA) (k := 2) (by omega)
        have hfin : Module.finrank ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2) =
            Module.finrank ℚ (Module.Dual ℚ
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2)) :=
          (Subspace.dual_finrank_eq).symm
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
      obtain ⟨z, hz⟩ := hpair_bij.2 φ
      rw [← hz]
      let zNS := surfaceNSProj toSpecA z
      let zT := surfaceTranscendentalProj toSpecA z
      have hz_eq : z = zNS + zT :=
        (surfaceNSProj_add_transcendentalProj toSpecA z).symm
      rw [hz_eq, map_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add,
        hpush_zero zNS (surfaceNSProj_mem toSpecA z),
        zero_add]
      rw [← hv_fix]
      have hall0 : ∀ v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2,
          (TensorProduct.lid ℚ _).toLinearMap
            (TensorProduct.map
              (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA) (k := 2)
                (by omega) zT) LinearMap.id
              (TensorProduct.map (surfaceNSProj toSpecA) (surfaceTranscendentalProj toSpecB) v')) =
            0 := fun v' ↦ by
        induction v' using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_zero]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
            TensorProduct.lid_tmul]
          have h0 : smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecA)
              (k := 2) (by omega) zT (surfaceNSProj toSpecA a) = 0 :=
            (surfaceTranscendentalProj_mem toSpecA z) _ (surfaceNSProj_mem toSpecA a)
          rw [h0, zero_smul]
      exact hall0 v
    let bA := Module.finBasis ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2)
    have hv_exp : v = ∑ i, (bA i) ⊗ₜ[ℚ]
        ((TensorProduct.lid ℚ _).toLinearMap (TensorProduct.map (bA.coord i) LinearMap.id v)) := by
      have hall_exp : ∀ v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2 ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2,
          v' = ∑ i, (bA i) ⊗ₜ[ℚ]
            ((TensorProduct.lid ℚ _).toLinearMap
              (TensorProduct.map (bA.coord i) LinearMap.id v')) := fun v' ↦ by
        induction v' using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          conv_lhs => rw [h₁, h₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_add, map_add, TensorProduct.tmul_add]
        | tmul a b =>
          conv_lhs => rw [← bA.sum_repr a]
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
            TensorProduct.lid_tmul, TensorProduct.smul_tmul]
          rfl
      exact hall_exp v
    rw [hv_exp]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall_dual (bA.coord i), TensorProduct.tmul_zero]
  rw [hv_zero, map_zero]

/-- Helper: the `(2, 2)` Hodge pieces of the `NS(S₁) ⊠ T(S₂)` and `T(S₁) ⊠ NS(S₂)` components
are `0`. -/
private lemma surface_prod_kunneth2_mixed_zero {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5) u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceNSProj toSpecS₁) (surfaceTranscendentalProj toSpecS₂) u) = 0 ∧
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceTranscendentalProj toSpecS₁) (surfaceNSProj toSpecS₂) u) =
      0 := by
  let pNS₁ := surfaceNSProj toSpecS₁
  let pT₁ := surfaceTranscendentalProj toSpecS₁
  let pNS₂ := surfaceNSProj toSpecS₂
  let pT₂ := surfaceTranscendentalProj toSpecS₂
  let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
  have h12_hdg := surfaceProdKunneth2HodgePieceC_mem_hodgeClasses toSpecS₁ toSpecS₂
    (surface_prod_kunneth2_map_preserves_hodge toSpecS₁ toSpecS₂ u hHdg pNS₁ pT₂
      (fun r z hz ↦ (surface_proj_preserves_hodgePiece toSpecS₁ r z hz).1)
      (fun r z hz ↦ (surface_proj_preserves_hodgePiece toSpecS₂ r z hz).2))
  have h21_hdg := surfaceProdKunneth2HodgePieceC_mem_hodgeClasses toSpecS₁ toSpecS₂
    (surface_prod_kunneth2_map_preserves_hodge toSpecS₁ toSpecS₂ u hHdg pT₁ pNS₂
      (fun r z hz ↦ (surface_proj_preserves_hodgePiece toSpecS₁ r z hz).2)
      (fun r z hz ↦ (surface_proj_preserves_hodgePiece toSpecS₂ r z hz).1))
  have hu12_zero : κ2 (TensorProduct.map pNS₁ pT₂ u) = 0 := by
    refine surface_prod_kunneth2_kill_NS_T toSpecS₁ toSpecS₂
      (TensorProduct.map pNS₁ pT₂ u) ?_ h12_hdg
    have hall : ∀ u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2,
        TensorProduct.map pNS₁ pT₂ (TensorProduct.map pNS₁ pT₂ u') =
          TensorProduct.map pNS₁ pT₂ u' := fun u' ↦ by
      induction u' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul x y =>
        simp only [TensorProduct.map_tmul]
        rw [surfaceNSProj_of_mem toSpecS₁ (surfaceNSProj_mem toSpecS₁ x),
          surfaceTranscendentalProj_of_mem toSpecS₂ (surfaceTranscendentalProj_mem toSpecS₂ y)]
    exact hall u
  have hu21_zero : κ2 (TensorProduct.map pT₁ pNS₂ u) = 0 := by
    let sw := TensorProduct.comm ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    let v := sw (TensorProduct.map pT₁ pNS₂ u)
    have hv_fix : TensorProduct.map pNS₂ pT₁ v = v := by
      dsimp only [v]
      have hall : ∀ u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2,
          TensorProduct.map pNS₂ pT₁ (sw (TensorProduct.map pT₁ pNS₂ u')) =
            sw (TensorProduct.map pT₁ pNS₂ u') := fun u' ↦ by
        induction u' using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | tmul a b =>
          dsimp only [sw]
          simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul]
          rw [surfaceNSProj_of_mem toSpecS₂ (surfaceNSProj_mem toSpecS₂ b),
            surfaceTranscendentalProj_of_mem toSpecS₁ (surfaceTranscendentalProj_mem toSpecS₁ a)]
      exact hall u
    let sw12 : fiberProdSpecComplex toSpecS₂ toSpecS₁ ⟶ fiberProdSpecComplex toSpecS₁ toSpecS₂ :=
      pullback.lift (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdFst toSpecS₂ toSpecS₁)
        (by rw [fiberProdSnd_comm, fiberProdFst_comm])
    have hsw12 : sw12 ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ =
        fiberProdToSpecC toSpecS₂ toSpecS₁ := by
      dsimp only [sw12, fiberProdToSpecC]
      rw [pullback.lift_fst_assoc, fiberProdSnd_comm]
    have hpb_sw : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4
        (κ2 (TensorProduct.map pT₁ pNS₂ u)) =
        kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₂ toSpecS₁ 4 (2 : Fin 5) v := by
      dsimp only [v]
      have hall : ∀ u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2,
          smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4
              (κ2 (TensorProduct.map pT₁ pNS₂ u')) =
            kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₂ toSpecS₁ 4 (2 : Fin 5)
              (sw (TensorProduct.map pT₁ pNS₂ u')) := fun u' ↦ by
        induction u' using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, map_add, h₁, h₂]
        | tmul a b =>
          dsimp only [sw, κ2, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.map_tmul,
            TensorProduct.comm_tmul, TensorProduct.lift.tmul, LinearEquiv.coe_toLinearMap]
          rw [cohomCastEquiv_apply, cohomCastEquiv_apply, smoothProjective_externalProd_apply,
            smoothProjective_externalProd_apply]
          have hpb_cast : ∀ (z : RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) (2 + 2)),
              smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 4
                (cohomCast (by omega : 2 + 2 = 4) z) =
              cohomCast (by omega : 2 + 2 = 4)
                (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 (2 + 2) z) :=
            fun _ ↦ rfl
          rw [hpb_cast]
          change cohomCast (by omega : 2 + 2 = 4)
              (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 (2 + 2)
                (rationalSingularCupProduct _ 2 2
                  (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                    (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂) 2
                    (pT₁ a))
                  (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
                    (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂) 2
                    (pNS₂ b)))) = _
          rw [smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) sw12 hsw12 2 2]
          have hf1 : sw12 ≫ fiberProdFst toSpecS₁ toSpecS₂ = fiberProdSnd toSpecS₂ toSpecS₁ := by
            dsimp only [sw12, fiberProdFst]; rw [pullback.lift_fst]
          have hf2 : sw12 ≫ fiberProdSnd toSpecS₁ toSpecS₂ = fiberProdFst toSpecS₂ toSpecS₁ := by
            dsimp only [sw12, fiberProdSnd]; rw [pullback.lift_snd]
          rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2)
            sw12 hsw12 (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂)
            (by rw [Category.assoc, fiberProdFst_comm, hsw12]),
            smoothProjective_pullback_congr hf1 _ (fiberProdSnd_comm toSpecS₂ toSpecS₁) 2,
            ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2)
            sw12 hsw12 (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂)
            (by rw [Category.assoc, fiberProdSnd_comm, hsw12]),
            smoothProjective_pullback_congr hf2 _ (fiberProdFst_comm toSpecS₂ toSpecS₁) 2]
          have hcomm := smoothProjective_cup_comm (d := 2 + 2)
            (toSpecC := fiberProdToSpecC toSpecS₂ toSpecS₁) (p := 2) (q := 2)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdSnd toSpecS₂ toSpecS₁) (fiberProdSnd_comm toSpecS₂ toSpecS₁) 2 (pT₁ a))
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdFst toSpecS₂ toSpecS₁) (fiberProdFst_comm toSpecS₂ toSpecS₁) 2 (pNS₂ b))
          have hsign : ((-1 : ℚ) ^ (2 * 2)) = 1 := by norm_num
          rw [hsign, one_smul] at hcomm
          have h1 := congrArg (cohomCast (by omega : 2 + 2 = 4)) hcomm.symm
          rw [cohomCast_comp] at h1
          exact h1.trans rfl
      exact hall u
    have hv_hdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₂ toSpecS₁ 4 (2 : Fin 5) v ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₂ toSpecS₁) 2).hodgeClasses := by
      rw [← hpb_sw]
      exact smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 + 2) (d₂ := 2 + 2)
        sw12 hsw12 2 h21_hdg
    have hv0 := surface_prod_kunneth2_kill_NS_T toSpecS₂ toSpecS₁ v hv_fix hv_hdg
    let sw21 : fiberProdSpecComplex toSpecS₁ toSpecS₂ ⟶ fiberProdSpecComplex toSpecS₂ toSpecS₁ :=
      pullback.lift (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdFst toSpecS₁ toSpecS₂)
        (by rw [fiberProdSnd_comm, fiberProdFst_comm])
    have hsw21 : sw21 ≫ fiberProdToSpecC toSpecS₂ toSpecS₁ =
        fiberProdToSpecC toSpecS₁ toSpecS₂ := by
      dsimp only [sw21, fiberProdToSpecC]
      rw [pullback.lift_fst_assoc, fiberProdSnd_comm]
    have hcomp_id : sw21 ≫ sw12 = 𝟙 _ := by
      apply pullback.hom_ext
      · dsimp only [sw12, sw21, fiberProdFst, fiberProdSnd]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · dsimp only [sw12, sw21, fiberProdFst, fiberProdSnd]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
    have h0 := congrArg (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) sw21 hsw21 4)
      (hpb_sw.trans hv0)
    rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2 + 2)
      sw21 hsw21 sw12 hsw12 (by rw [Category.assoc, hsw12, hsw21]),
      smoothProjective_pullback_congr hcomp_id _ (Category.id_comp _) 4,
      smoothProjective_pullback_id, map_zero] at h0
    exact h0
  exact ⟨hu12_zero, hu21_zero⟩

/-- Helper: the image of `pT₁ ⊗ pT₂` lies in `surfaceProdTranscendentalHodge`. -/
private lemma surface_prod_kunneth2_pT_mem_transcendentalHodge {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5) u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceTranscendentalProj toSpecS₁)
          (surfaceTranscendentalProj toSpecS₂) u) ∈
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ := by
  have h22_hdg := surface_prod_kunneth2_map_preserves_hodge toSpecS₁ toSpecS₂ u hHdg
    (surfaceTranscendentalProj toSpecS₁) (surfaceTranscendentalProj toSpecS₂)
    (fun r z hz ↦ (surface_proj_preserves_hodgePiece toSpecS₁ r z hz).2)
    (fun r z hz ↦ (surface_proj_preserves_hodgePiece toSpecS₂ r z hz).2)
  have hu22_T : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceTranscendentalProj toSpecS₁)
          (surfaceTranscendentalProj toSpecS₂) u) ∈
      surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂ := by
    have hall : ∀ u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2,
        kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
            (TensorProduct.map (surfaceTranscendentalProj toSpecS₁)
              (surfaceTranscendentalProj toSpecS₂) u') ∈
          surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂ := fun u' ↦ by
      induction u' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      | tmul x y =>
        rw [TensorProduct.map_tmul]
        refine Submodule.subset_span ⟨_, surfaceTranscendentalProj_mem toSpecS₁ x,
          _, surfaceTranscendentalProj_mem toSpecS₂ y, ?_⟩
        dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
          LinearEquiv.coe_toLinearMap]
        rw [cohomCastEquiv_apply]; rfl
    exact hall u
  exact ⟨hu22_T, h22_hdg⟩

/-- Helper: the image of `pNS₁ ⊗ pNS₂` lies in the span of `NS(S₁) ⊠ NS(S₂)`. -/
private lemma surface_prod_kunneth2_pNS_mem_nsSpan {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceNSProj toSpecS₁) (surfaceNSProj toSpecS₂) u) ∈
      Submodule.span ℚ
        {z | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
              (toSpecC := toSpecS₁) 1).hodgeClasses,
             ∃ y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
              (toSpecC := toSpecS₂) 1).hodgeClasses,
          z = smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y} := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    refine Submodule.subset_span ⟨_, surfaceNSProj_mem toSpecS₁ x,
      _, surfaceNSProj_mem toSpecS₂ y, ?_⟩
    dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
      LinearEquiv.coe_toLinearMap]
    rw [cohomCastEquiv_apply]; rfl

/-- Helper: explicit expansion of `surfaceProdTranscendentalProj`. -/
private lemma surfaceProdTranscendentalProj_apply {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) :
    surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α =
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceTranscendentalProj toSpecS₁)
          (surfaceTranscendentalProj toSpecS₂)
          ((smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).symm α (2 : Fin 5))) := rfl

/-- Helper: `NS⊗NS + T⊗T` decomposition of the `a = 2` Künneth Hodge component. -/
private lemma surface_prod_kunneth2_split_transcendental {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    (hHdg : kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5) u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5) u =
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceNSProj toSpecS₁) (surfaceNSProj toSpecS₂) u) +
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
        (TensorProduct.map (surfaceTranscendentalProj toSpecS₁)
          (surfaceTranscendentalProj toSpecS₂) u) := by
  have hall_split : ∀ u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2,
      u' = TensorProduct.map (surfaceNSProj toSpecS₁) (surfaceNSProj toSpecS₂) u' +
        TensorProduct.map (surfaceNSProj toSpecS₁) (surfaceTranscendentalProj toSpecS₂) u' +
        TensorProduct.map (surfaceTranscendentalProj toSpecS₁) (surfaceNSProj toSpecS₂) u' +
        TensorProduct.map (surfaceTranscendentalProj toSpecS₁)
          (surfaceTranscendentalProj toSpecS₂) u' := fun u' ↦ by
    induction u' using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add]
      conv_lhs => rw [ha, hb]
      abel
    | tmul x y =>
      simp only [TensorProduct.map_tmul]
      have hx := surfaceNSProj_add_transcendentalProj toSpecS₁ x
      have hy := surfaceNSProj_add_transcendentalProj toSpecS₂ y
      calc x ⊗ₜ[ℚ] y
          = (surfaceNSProj toSpecS₁ x + surfaceTranscendentalProj toSpecS₁ x) ⊗ₜ[ℚ]
              (surfaceNSProj toSpecS₂ y + surfaceTranscendentalProj toSpecS₂ y) := by rw [hx, hy]
        _ = _ := by
            rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]; abel
  have hmix := surface_prod_kunneth2_mixed_zero toSpecS₁ toSpecS₂ u hHdg
  conv_lhs => rw [hall_split u]
  rw [map_add, map_add, map_add, hmix.1, hmix.2, add_zero, add_zero]

/-- Helper: the `H⁰(S₁) ⊗ H⁴(S₂)` and `H⁴(S₁) ⊗ H⁰(S₂)` Künneth components lie unconditionally
in `Alg²(S₁ × S₂) ∩ N¹_sm H⁴(S₁ × S₂)`. -/
private lemma surface_prod_H0_H4_and_H4_H0_mem {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (t₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 0 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 4)
    (t₄ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 4 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 0) :
    (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (0 : Fin 5) t₀ ∈
        canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (0 : Fin 5) t₀ ∈
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)) ∧
    (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (4 : Fin 5) t₄ ∈
        canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
      kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (4 : Fin 5) t₄ ∈
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)) := by
  constructor
  · induction t₀ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add]; exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
    | tmul x y =>
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply]
      have hx_alg : x ∈ canonicalAlgebraicClasses 2 toSpecS₁ 0 :=
        satisfiesClayHodgeConjectureAt_zero_unconditional 2 toSpecS₁ x
          (by rw [sp_hodgeClasses_zero_top toSpecS₁]; trivial)
      have hy_alg : y ∈ canonicalAlgebraicClasses 2 toSpecS₂ 2 :=
        satisfiesClayHodgeConjectureAt_dim 2 toSpecS₂ y
          (by rw [sp_hodgeClasses_dim_top toSpecS₂]; trivial)
      have hy_con : y ∈ smoothConiveauSubspace 1 2 2 toSpecS₂ := by
        rw [topCohom_eq_smoothConiveauOne_unconditional (d := 2) (by omega) toSpecS₂]; trivial
      have halg := externalProd_mem_canonicalAlgebraicClasses (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) (p := 0) (q := 2) hx_alg hy_alg
      have hcon := externalProd_mem_smoothConiveau_right (c := 1) (d₁ := 2) (d₂ := 2)
        (p := 0) (q := 2) (by omega) x hy_con
      exact ⟨by simpa using halg, by simpa using hcon⟩
  · induction t₄ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add]; exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
    | tmul x y =>
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply]
      have hx_alg : x ∈ canonicalAlgebraicClasses 2 toSpecS₁ 2 :=
        satisfiesClayHodgeConjectureAt_dim 2 toSpecS₁ x
          (by rw [sp_hodgeClasses_dim_top toSpecS₁]; trivial)
      have hy_alg : y ∈ canonicalAlgebraicClasses 2 toSpecS₂ 0 :=
        satisfiesClayHodgeConjectureAt_zero_unconditional 2 toSpecS₂ y
          (by rw [sp_hodgeClasses_zero_top toSpecS₂]; trivial)
      have hx_con : x ∈ smoothConiveauSubspace 1 2 2 toSpecS₁ := by
        rw [topCohom_eq_smoothConiveauOne_unconditional (d := 2) (by omega) toSpecS₁]; trivial
      have halg := externalProd_mem_canonicalAlgebraicClasses (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) (p := 2) (q := 0) hx_alg hy_alg
      have hcon := externalProd_mem_smoothConiveau_left (c := 1) (d₁ := 2) (d₂ := 2)
        (p := 2) (q := 0) (by omega) hx_con y
      exact ⟨by simpa using halg, by simpa using hcon⟩

/-- Helper: `Hdg²(S₁ × S₂)` Künneth component membership separating `k = 4` from the `2 * 2` expansion. -/
private lemma surface_prod_kunneth_component_mem_hodgeClasses {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses)
    (a : Fin 5) :
    kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 a
        ((smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).symm α a) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses := by
  have h : ∀ (k : ℕ) (hk : 2 * 2 = k)
      (α' : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) k)
      (hα' : cohomCast hk.symm α' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses)
      (a' : Fin (k + 1)),
      cohomCast hk.symm (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ k a'
        ((smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) k).symm α' a')) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses := by
    rintro _ rfl α' hα' a'
    exact kunneth_component_mem_hodgeClasses (d₁ := 2) (d₂ := 2) (p := 2)
      toSpecS₁ toSpecS₂ hα' a'
  exact h 4 rfl α hα a

/-- **FULL TRANSCENDENTAL DECOMPOSITION OF `Hdg²(S₁ × S₂)` ON A SURFACE PRODUCT**
(`surface_prod_hodge_decomp_transcendental`):
**WITHOUT THE `b₁ = 0` AND `[IrreducibleSpace]` ASSUMPTIONS**:
For any two smooth projective surfaces `S₁, S₂` and every `α ∈ Hdg²(S₁ × S₂)`:
1. `α_tr := surfaceProdTranscendentalProj α ∈ surfaceProdTranscendentalHodge S₁ S₂`,
2. `α - α_tr ∈ canonicalAlgebraicClasses 4 (S₁ × S₂) 2` (the five non-transcendental Künneth pieces
   `(0,4), (1,3), NS⊗NS, (3,1), (4,0)` are unconditionally algebraic!),
3. Moreover, if `Hdg¹(S₁) ≤ N¹_sm H²(S₁)` holds, then `α - α_tr ∈ N¹_sm H⁴(S₁ × S₂)`! -/
theorem surface_prod_hodge_decomp_transcendental {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses) :
    surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α ∈
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ∧
    α - surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α ∈
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      α - surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α ∈
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)) := by
  let e4 := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4
  let c (a : Fin 5) := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 a (e4.symm α a)
  have hsum : α = c 0 + c 1 + c 2 + c 3 + c 4 := by
    have h := kunneth_decomp_sum (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 α
    rw [Fin.sum_univ_five] at h
    exact h
  have hc_hdg : ∀ a : Fin 5, c a ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses :=
    fun a ↦ surface_prod_kunneth_component_mem_hodgeClasses toSpecS₁ toSpecS₂ hα a
  have hc04 := surface_prod_H0_H4_and_H4_H0_mem toSpecS₁ toSpecS₂
    (e4.symm α (0 : Fin 5)) (e4.symm α (4 : Fin 5))
  have hc0 := hc04.1
  have hc4 := hc04.2
  have hc1 := surface_prod_H1_H3_hodge_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂
    (e4.symm α (1 : Fin 5)) (hc_hdg (1 : Fin 5))
  have hc3 := surface_prod_H3_H1_hodge_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂
    (e4.symm α (3 : Fin 5)) (hc_hdg (3 : Fin 5))
  let pNS₁ := surfaceNSProj toSpecS₁
  let pNS₂ := surfaceNSProj toSpecS₂
  let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS₁ toSpecS₂ 4 (2 : Fin 5)
  let u2 := e4.symm α (2 : Fin 5)
  have hu2_split : c 2 = κ2 (TensorProduct.map pNS₁ pNS₂ u2) +
      surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α := by
    rw [surfaceProdTranscendentalProj_apply]
    exact surface_prod_kunneth2_split_transcendental toSpecS₁ toSpecS₂ u2 (hc_hdg (2 : Fin 5))
  have hNS_mem := surface_prod_kunneth2_pNS_mem_nsSpan toSpecS₁ toSpecS₂ u2
  have hNS_alg : κ2 (TensorProduct.map pNS₁ pNS₂ u2) ∈
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ Submodule.smul_mem _ q h) hNS_mem
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx_alg : x ∈ canonicalAlgebraicClasses 2 toSpecS₁ 1 :=
      clay_lefschetz_one_one_unconditional 2 toSpecS₁ x hx
    have hy_alg : y ∈ canonicalAlgebraicClasses 2 toSpecS₂ 1 :=
      clay_lefschetz_one_one_unconditional 2 toSpecS₂ y hy
    exact externalProd_mem_canonicalAlgebraicClasses (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) (p := 1) (q := 1) hx_alg hy_alg
  have hNS_con : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      κ2 (TensorProduct.map pNS₁ pNS₂ u2) ∈
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
    intro hCon1
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ Submodule.smul_mem _ q h) hNS_mem
    rintro _ ⟨x, hx, y, _, rfl⟩
    exact externalProd_mem_smoothConiveau_left (c := 1) (d₁ := 2) (d₂ := 2)
      (p := 1) (q := 1) (by omega) (hCon1 hx) y
  have hsub_eq : α - surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α =
      c 0 + c 1 + κ2 (TensorProduct.map pNS₁ pNS₂ u2) + c 3 + c 4 := by
    rw [sub_eq_iff_eq_add]
    calc α = c 0 + c 1 + c 2 + c 3 + c 4 := hsum
      _ = c 0 + c 1 + (κ2 (TensorProduct.map pNS₁ pNS₂ u2) +
            surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α) + c 3 + c 4 := by rw [hu2_split]
      _ = c 0 + c 1 + κ2 (TensorProduct.map pNS₁ pNS₂ u2) + c 3 + c 4 +
            surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α := by abel
  refine ⟨by rw [surfaceProdTranscendentalProj_apply]
             exact surface_prod_kunneth2_pT_mem_transcendentalHodge
               toSpecS₁ toSpecS₂ u2 (hc_hdg (2 : Fin 5)),
          ?_, fun hCon1 ↦ ?_⟩
  · rw [hsub_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ hc0.1 hc1.1) hNS_alg) hc3.1) hc4.1
  · rw [hsub_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ hc0.2 hc1.2) (hNS_con hCon1)) hc3.2) hc4.2

/-- **CLAY HODGE ⇔ TRANSCENDENTAL HODGE ALGEBRAICITY ON ALL SURFACE PRODUCTS WITH ARBITRARY `b₁`
(`surface_prod_clayHodge_iff_transcendental_algebraic`)**:
**WITHOUT THE `b₁ = 0` AND `[IrreducibleSpace]` ASSUMPTIONS**:
For any two smooth projective surfaces `S₁², S₂² / Spec ℂ`:
$$\mathrm{HC}(4, S_1 \times S_2) \iff
  \bigl(T(S_1) \boxtimes T(S_2)\bigr) \cap \mathrm{Hdg}^2(S_1 \times S_2)
  \subseteq \mathrm{Alg}^2(S_1 \times S_2)!!$$ -/
theorem surface_prod_clayHodge_iff_transcendental_algebraic {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) ↔
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
        canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 := by
  have h22_iff : SatisfiesClayHodgeConjecture (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) ↔
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
        canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 := by
    constructor
    · intro hHC α hα
      exact sp_clayHodgeAt_two_apply (d := 2 + 2) (toSpecX := fiberProdToSpecC toSpecS₁ toSpecS₂)
        hHC (surfaceProdTranscendentalHodge_mem_hodgeClasses toSpecS₁ toSpecS₂ hα)
    · intro hTr p
      by_cases hp0 : p = 0
      · subst hp0
        exact satisfiesClayHodgeConjectureAt_zero_unconditional (2 + 2)
          (fiberProdToSpecC toSpecS₁ toSpecS₂)
      by_cases hp1 : p = 1
      · subst hp1
        exact clay_lefschetz_one_one_unconditional (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂)
      by_cases hp2 : p = 2
      · subst hp2
        refine sp_clayHodgeAt_two_of fun α hα ↦ ?_
        have hd := surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₂ hα
        have h1 : surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α ∈
            canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 := hTr hd.1
        have hsum : α = (α - surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α) +
            surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α := by abel
        rw [hsum]
        exact Submodule.add_mem _ hd.2.1 h1
      by_cases hp3 : p = 3
      · subst hp3
        exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional (2 + 2)
          (fiberProdToSpecC toSpecS₁ toSpecS₂) (by omega)
      by_cases hp4 : p = 4
      · subst hp4
        exact satisfiesClayHodgeConjectureAt_dim (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂)
      · exact satisfiesClayHodgeConjectureAt_of_gt_dim (2 + 2)
          (fiberProdToSpecC toSpecS₁ toSpecS₂) (by omega)
  let _ : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  constructor
  · intro h4
    exact h22_iff.mp (satisfiesClayHodgeConjecture_cast_dim (by omega : 4 = 2 + 2) h4)
  · intro hTr
    exact satisfiesClayHodgeConjecture_cast_dim (by omega : 2 + 2 = 4) (h22_iff.mpr hTr)

/-- **FULL CLAY HODGE FOR `p_g(S₁) = 0`, ARBITRARY `b₁(S₁)` SURFACE × ANY SURFACE (INCLUDING K3/ABELIAN!)
(`surface_prod_clayHodge_of_pg_zero_arbitrary_b1`)**:
With the `b₁(S₁) = 0` assumption completely removed: for **EVERY** surface `S₁` satisfying `H^{2,0}(S₁) = ⊥`
(bielliptic surfaces, `C_g × ℙ¹` and all ruled surfaces, Enriques, Del Pezzo, Godeaux, rational
surfaces!) and **EVERY** smooth projective surface `S₂` (K3, Abelian, general type!), the product `S₁ × S₂`
**unconditionally satisfies the full 4-fold Clay Hodge Conjecture!**
Moreover, if `Hdg¹(S₁) ≤ N¹_sm H²(S₁)` holds, then `DefectAlgebra(S₁ × S₂) = 0`! -/
theorem surface_prod_clayHodge_of_pg_zero_arbitrary_b1 {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (hpg : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
      2).hodgePiece 2 = ⊥) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)) := by
  have hT1 : surfaceTranscendentalSubspace toSpecS₁ = ⊥ :=
    (surface_transcendental_eq_bot_of_hodgePiece_2_0_eq_bot toSpecS₁ hpg).2
  have hSubBot : surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂ = ⊥ := by
    rw [← le_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, _, rfl⟩
    rw [hT1] at hx
    rw [(Submodule.mem_bot ℚ).mp hx, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have hTrBot : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ = ⊥ := by
    rw [surfaceProdTranscendentalHodge, hSubBot]
    exact bot_inf_eq _
  have hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
    intro hCon1
    refine sp_hodge2_le_coniveau_of fun α hα ↦ ?_
    have hd := surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₂ hα
    have htr0 : surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α = 0 :=
      (Submodule.mem_bot ℚ).mp (hTrBot ▸ hd.1)
    have hcon := hd.2.2 hCon1
    rwa [htr0, sub_zero] at hcon
  exact ⟨(surface_prod_clayHodge_iff_transcendental_algebraic toSpecS₁ toSpecS₂).mpr
    (sp_le_alg2_of_eq_bot (d := 2 + 2) (toSpecX := fiberProdToSpecC toSpecS₁ toSpecS₂) hTrBot),
    hCon⟩

end SurfaceTranscendentalAndArbitraryB1

-- === SECTION 2: Morphism Graph Classes [Γ_f], Transcendental Component Algebraicity & K3 × K3 ===

section MorphismGraphsAndTranscendentalK3Products

/-- **MORPHISM GRAPH (`morphismGraph`)**:
For every `f : S₁ ⟶ S₂`, `(𝟙 S₁, f) : S₁ ⟶ S₁ × S₂`. -/
def morphismGraph {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    S₁ ⟶ fiberProdSpecComplex toSpecS₁ toSpecS₂ :=
  pullback.lift (𝟙 S₁) f (by rw [Category.id_comp, hf])

lemma morphismGraph_comm {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    morphismGraph toSpecS₁ toSpecS₂ f hf ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ = toSpecS₁ := by
  dsimp only [morphismGraph, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, Category.id_comp]

/-- **TRANSPOSE MORPHISM GRAPH (`morphismTransposeGraph`)**:
For every `f : S₁ ⟶ S₂`, `(f, 𝟙 S₁) : S₁ ⟶ S₂ × S₁`. -/
def morphismTransposeGraph {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    S₁ ⟶ fiberProdSpecComplex toSpecS₂ toSpecS₁ :=
  pullback.lift f (𝟙 S₁) (by rw [Category.id_comp, hf])

lemma morphismTransposeGraph_comm {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    morphismTransposeGraph toSpecS₁ toSpecS₂ f hf ≫ fiberProdToSpecC toSpecS₂ toSpecS₁ =
      toSpecS₁ := by
  dsimp only [morphismTransposeGraph, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, hf]

/-- **MORPHISM GRAPH CLASS (`morphismGraphClass`)**:
`[Γ_f] := (morphismGraph f)_*(1_{S₁}) ∈ H^{2 d₂}(S₁ × S₂, ℚ)`. -/
def morphismGraphClass {S₁ S₂ : Scheme.{u}} {d : ℕ}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecS₁] [SmoothOfRelativeDimension d toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
    (morphismGraph toSpecS₁ toSpecS₂ f hf) (morphismGraph_comm toSpecS₁ toSpecS₂ f hf)
    (Nat.zero_le (2 * d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS₁)))

/-- **TRANSPOSE MORPHISM GRAPH CLASS (`morphismTransposeGraphClass`)**:
`[Γ_f^t] := (morphismTransposeGraph f)_*(1_{S₁}) ∈ H^{2 d}(S₂ × S₁, ℚ)`. -/
def morphismTransposeGraphClass {S₁ S₂ : Scheme.{u}} {d : ℕ}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecS₁] [SmoothOfRelativeDimension d toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₂ toSpecS₁))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
    (morphismTransposeGraph toSpecS₁ toSpecS₂ f hf)
    (morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf)
    (Nat.zero_le (2 * d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS₁)))

/-- **ALGEBRAICITY AND CONIVEAU-1 MEMBERSHIP OF THE GRAPH CLASS
(`morphismGraphClass_mem_algebraic_and_coniveauOne`)**:
For every `d ≥ 1` and every `f : S₁^d ⟶ S₂^d`, `[Γ_f] ∈ Alg^d(S₁ × S₂) ∩ N¹_sm H^{2d}(S₁ × S₂)`! -/
theorem morphismGraphClass_mem_algebraic_and_coniveauOne {S₁ S₂ : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d)
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecS₁] [SmoothOfRelativeDimension d toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    morphismGraphClass (d := d) toSpecS₁ toSpecS₂ f hf ∈
      canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecS₁ toSpecS₂) d ∧
    morphismGraphClass (d := d) toSpecS₁ toSpecS₂ f hf ∈
      smoothConiveauSubspace 1 (d + d) d (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  refine ⟨?_, ?_⟩
  · have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
      (d_Y := d) (d_X := d + d) (q := 0)
      (morphismGraph toSpecS₁ toSpecS₂ f hf) (morphismGraph_comm toSpecS₁ toSpecS₂ f hf)
      (by omega) (Nat.zero_le d)
      (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d) (toSpecC := toSpecS₁))
    have haux : ∀ {a : ℕ} (ha : a = d) (ha_le : 2 * a ≤ 2 * (d + d))
        (hdiff : 2 * d - 2 * 0 = 2 * (d + d) - 2 * a),
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
            (morphismGraph toSpecS₁ toSpecS₂ f hf) (morphismGraph_comm toSpecS₁ toSpecS₂ f hf)
            (Nat.zero_le (2 * d)) ha_le hdiff
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS₁))) ∈
          canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecS₁ toSpecS₂) a →
        morphismGraphClass (d := d) toSpecS₁ toSpecS₂ f hf ∈
          canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecS₁ toSpecS₂) d := by
      rintro _ rfl _ _ h; exact h
    exact haux (by omega) _ _ h1
  · have hcast : morphismGraphClass (d := d) toSpecS₁ toSpecS₂ f hf =
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
          (morphismGraph toSpecS₁ toSpecS₂ f hf) (morphismGraph_comm toSpecS₁ toSpecS₂ f hf)
          (by omega : 2 * (d - (d + d - d)) ≤ 2 * d) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
          (cohomCast (by omega : 0 = 2 * (d - (d + d - d)))
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS₁)))) := by
      have haux : ∀ {a : ℕ} (ha : 0 = a) (h1 : a ≤ 2 * d) (h2 : 2 * d ≤ 2 * (d + d))
          (hd1 : 2 * d - a = 2 * (d + d) - 2 * d)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 0),
          smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
              (morphismGraph toSpecS₁ toSpecS₂ f hf) (morphismGraph_comm toSpecS₁ toSpecS₂ f hf)
              (Nat.zero_le (2 * d)) h2 (by omega) u =
            smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
              (morphismGraph toSpecS₁ toSpecS₂ f hf) (morphismGraph_comm toSpecS₁ toSpecS₂ f hf)
              h1 h2 hd1 (cohomCast ha u) := by
        rintro _ rfl _ _ _ u; rfl
      exact haux (by omega) _ _ _ _
    rw [hcast]
    exact Submodule.subset_span ⟨S₁, d, toSpecS₁, inferInstance, inferInstance,
      morphismGraph toSpecS₁ toSpecS₂ f hf, morphismGraph_comm toSpecS₁ toSpecS₂ f hf,
      by omega, by omega, by omega, _, rfl⟩

/-- **ALGEBRAICITY AND CONIVEAU-1 MEMBERSHIP OF THE TRANSPOSE GRAPH CLASS
(`morphismTransposeGraphClass_mem_algebraic_and_coniveauOne`)**:
For every `d ≥ 1` and every `f : S₁^d ⟶ S₂^d`, `[Γ_f^t] ∈ Alg^d(S₂ × S₁) ∩ N¹_sm H^{2d}(S₂ × S₁)`! -/
theorem morphismTransposeGraphClass_mem_algebraic_and_coniveauOne {S₁ S₂ : Scheme.{u}} {d : ℕ}
    (hd : 1 ≤ d)
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecS₁] [SmoothOfRelativeDimension d toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    morphismTransposeGraphClass (d := d) toSpecS₁ toSpecS₂ f hf ∈
      canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecS₂ toSpecS₁) d ∧
    morphismTransposeGraphClass (d := d) toSpecS₁ toSpecS₂ f hf ∈
      smoothConiveauSubspace 1 (d + d) d (fiberProdToSpecC toSpecS₂ toSpecS₁) := by
  refine ⟨?_, ?_⟩
  · have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
      (d_Y := d) (d_X := d + d) (q := 0)
      (morphismTransposeGraph toSpecS₁ toSpecS₂ f hf)
      (morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf)
      (by omega) (Nat.zero_le d)
      (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d) (toSpecC := toSpecS₁))
    have haux : ∀ {a : ℕ} (ha : a = d) (ha_le : 2 * a ≤ 2 * (d + d))
        (hdiff : 2 * d - 2 * 0 = 2 * (d + d) - 2 * a),
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
            (morphismTransposeGraph toSpecS₁ toSpecS₂ f hf)
            (morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf)
            (Nat.zero_le (2 * d)) ha_le hdiff
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS₁))) ∈
          canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecS₂ toSpecS₁) a →
        morphismTransposeGraphClass (d := d) toSpecS₁ toSpecS₂ f hf ∈
          canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecS₂ toSpecS₁) d := by
      rintro _ rfl _ _ h; exact h
    exact haux (by omega) _ _ h1
  · have hcast : morphismTransposeGraphClass (d := d) toSpecS₁ toSpecS₂ f hf =
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
          (morphismTransposeGraph toSpecS₁ toSpecS₂ f hf)
          (morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf)
          (by omega : 2 * (d - (d + d - d)) ≤ 2 * d) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
          (cohomCast (by omega : 0 = 2 * (d - (d + d - d)))
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS₁)))) := by
      have haux : ∀ {a : ℕ} (ha : 0 = a) (h1 : a ≤ 2 * d) (h2 : 2 * d ≤ 2 * (d + d))
          (hd1 : 2 * d - a = 2 * (d + d) - 2 * d)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 0),
          smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
              (morphismTransposeGraph toSpecS₁ toSpecS₂ f hf)
              (morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf)
              (Nat.zero_le (2 * d)) h2 (by omega) u =
            smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
              (morphismTransposeGraph toSpecS₁ toSpecS₂ f hf)
              (morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf)
              h1 h2 hd1 (cohomCast ha u) := by
        rintro _ rfl _ _ _ u; rfl
      exact haux (by omega) _ _ _ _
    rw [hcast]
    exact Submodule.subset_span ⟨S₁, d, toSpecS₁, inferInstance, inferInstance,
      morphismTransposeGraph toSpecS₁ toSpecS₂ f hf,
      morphismTransposeGraph_comm toSpecS₁ toSpecS₂ f hf,
      by omega, by omega, by omega, _, rfl⟩

/-- **TRANSPOSE GRAPH CORRESPONDENCE ACTION = PULLBACK**
(`morphismTransposeGraphClass_correspondenceAction_eq_pullback`):
For every `f : X^d ⟶ X^d`, `([Γ_f^t])_*(α) = f^*(α)`! -/
theorem morphismTransposeGraphClass_correspondenceAction_eq_pullback {X : Scheme.{u}} {d k : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (f : X ⟶ X) (hf : f ≫ toSpecX = toSpecX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk
        (morphismTransposeGraphClass (d := d) toSpecX toSpecX f hf) α =
      smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k α := by
  let g := morphismTransposeGraph toSpecX toSpecX f hf
  have hg := morphismTransposeGraph_comm toSpecX toSpecX f hf
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  dsimp only [correspondenceAction, morphismTransposeGraphClass, LinearMap.comp_apply,
    LinearMap.flip_apply]
  rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d) (d₂ := d + d)
      (m := k) (k₁ := 0) (k₂ := 2 * d) g hg ⟨0, rfl⟩ (even_two_mul d)
      (by omega) (by omega) (by omega)
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))]
  have hg_fst : g ≫ π₁ = f := by
    dsimp only [g, morphismTransposeGraph, π₁, fiberProdFst]; rw [pullback.lift_fst]
  have hg_snd : g ≫ π₂ = 𝟙 X := by
    dsimp only [g, morphismTransposeGraph, π₂, fiberProdSnd]; rw [pullback.lift_snd]
  rw [← smoothProjective_pullback_comp (d₁ := d) (d₂ := d + d) (d₃ := d) g hg π₁ hπ₁
      (by rw [Category.assoc, hπ₁, hg]) k α,
    smoothProjective_pullback_congr hg_fst (by rw [Category.assoc, hπ₁, hg]) hf k,
    rationalSingularCupProduct_one_right,
    ← smoothProjective_gysinPushforward_comp (d₁ := d) (d₂ := d + d) (d₃ := d)
      (k₁ := k) (k₂ := k + 2 * d) (k₃ := k) g hg π₂ hπ₂
      (by rw [Category.assoc, hπ₂, hg]) hk (by omega) hk (by omega) (by omega),
    smoothProjective_gysinPushforward_congr hg_snd (by rw [Category.assoc, hπ₂, hg])
      (Category.id_comp toSpecX) hk hk rfl,
    smoothProjective_gysinPushforward_id]

/-- **ALGEBRAICITY AND CONIVEAU-1 MEMBERSHIP OF THE PURE TRANSCENDENTAL COMPONENT OF ALGEBRAIC CLASSES
(`transcendental_part_mem_algebraic_and_coniveauOne`)**:
For every `α ∈ Alg²(S₁ × S₂)` (in particular `[Δ_S]`, `[Γ_f]`, `[Γ_f^t]`!), its pure transcendental component
`α_tr := surfaceProdTranscendentalProj α`:
1. Lies in `(T(S₁) ⊠ T(S₂)) ∩ Hdg²(S₁ × S₂)`,
2. Lies unconditionally in `Alg²(S₁ × S₂)`,
3. If `α ∈ N¹_sm H⁴(S₁ × S₂)` and `Hdg¹(S₁) ≤ N¹_sm H²(S₁)`, then `α_tr ∈ N¹_sm H⁴(S₁ × S₂)`! -/
theorem transcendental_part_mem_algebraic_and_coniveauOne {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hAlg : α ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2) :
    let αtr := surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α
    αtr ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ∧
    αtr ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 ∧
    (α ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) →
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      αtr ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)) := by
  intro αtr
  have hHdg : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses :=
    canonicalAlgebraicClasses_le_hodgeClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 hAlg
  have hd := surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₂ hHdg
  have heq : αtr = α - (α - αtr) := by abel
  refine ⟨hd.1, ?_, fun hConα hCon1 ↦ ?_⟩
  · rw [heq]; exact Submodule.sub_mem _ hAlg hd.2.1
  · rw [heq]; exact Submodule.sub_mem _ hConα (hd.2.2 hCon1)

/-- Helper: `a ≠ 2` Künneth components have zero correspondence action on `H²(S)`. -/
private lemma surface_selfProd_kunneth_ne2_correspondenceAction_zero {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (a : Fin 5) (ha2 : a.val ≠ 2)
    (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) a.val ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) (4 - a.val))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
      (kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS toSpecS 4 a t) v = 0 := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
    (k := 2) (by omega)
  ext w
  rw [map_zero, LinearMap.zero_apply,
    correspondenceAction_poincare_pairing (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul x y =>
    dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
      LinearEquiv.coe_toLinearMap]
    rw [cohomCastEquiv_apply]
    have hv_ext : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 v =
        smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 2 0 v (rationalSingularCupUnit _) := by
      rw [smoothProjective_externalProd_apply, smoothProjective_pullback_unit,
        rationalSingularCupProduct_one_right]
    have hw_ext : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 w =
        smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 0 2 (rationalSingularCupUnit _) w := by
      rw [smoothProjective_externalProd_apply, smoothProjective_pullback_unit]
      exact (rationalSingularCupProduct_one_left _ 2
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 w)).symm
    have hcup0 : cohomCast (by omega : (2 + 2 * 2) + (2 * 2 - 2) = 2 * (2 + 2))
        (rationalSingularCupProduct _ (2 + 2 * 2) (2 * 2 - 2)
          (rationalSingularCupProduct _ 2 (2 * 2)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 v)
            (cohomCast (by omega : a.val + (4 - a.val) = 4)
              (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) a.val (4 - a.val) x y)))
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) (2 * 2 - 2) w)) =
        0 := by
      rw [hv_ext]
      have hstep1 :
          cohomCast (by omega : 2 + 4 = (2 + a.val) + (0 + (4 - a.val)))
            (rationalSingularCupProduct _ 2 4
              (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) 2 0 v (rationalSingularCupUnit _))
              (cohomCast (by omega : a.val + (4 - a.val) = 4)
                (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) a.val (4 - a.val) x y))) =
          ((-1 : ℚ) ^ (0 * a.val)) •
            smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS) (toSpecY := toSpecS) (2 + a.val) (0 + (4 - a.val))
              (rationalSingularCupProduct _ 2 a.val v x)
              (rationalSingularCupProduct _ 0 (4 - a.val) (rationalSingularCupUnit _) y) := by
        have haux : ∀ {s : ℕ} (hs : a.val + (4 - a.val) = s)
            (h1 : (2 + 0) + s = (2 + a.val) + (0 + (4 - a.val)))
            (u : RationalSingularCohomology _ (a.val + (4 - a.val))),
            cohomCast h1 (rationalSingularCupProduct _ (2 + 0) s
              (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) 2 0 v (rationalSingularCupUnit _))
              (cohomCast hs u)) =
            cohomCast (by omega : (2 + 0) + (a.val + (4 - a.val)) =
              (2 + a.val) + (0 + (4 - a.val)))
              (rationalSingularCupProduct _ (2 + 0) (a.val + (4 - a.val))
                (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) 2 0 v (rationalSingularCupUnit _))
                u) := by
          rintro _ rfl _ u; rfl
        rw [haux (by omega) _]
        exact smoothProjective_externalProd_cup_externalProd (d₁ := 2) (d₂ := 2)
          2 0 a.val (4 - a.val) v (rationalSingularCupUnit _) x y
      have haux2 : ∀ {m₁ m₂ : ℕ} (hm₁ : 2 + 2 * 2 = m₁) (hm₂ : 2 * 2 - 2 = m₂)
          (h1 : (2 + 2 * 2) + (2 * 2 - 2) = 2 * (2 + 2)) (h2 : m₁ + m₂ = 2 * (2 + 2))
          (u₁ : RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) (2 + 2 * 2))
          (u₂ : RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) (2 * 2 - 2)),
          cohomCast h1 (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) (2 + 2 * 2) (2 * 2 - 2)
            u₁ u₂) =
          cohomCast h2 (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) m₁ m₂
            (cohomCast hm₁ u₁) (cohomCast hm₂ u₂)) := by
        rintro _ _ rfl rfl _ _ u₁ u₂; rfl
      have hcast02 : cohomCast (by omega : 2 * 2 - 2 = 0 + 2)
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) (2 * 2 - 2) w) =
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS) (toSpecY := toSpecS) 0 2 (rationalSingularCupUnit _) w :=
        hw_ext
      rw [haux2 (by omega : 2 + 2 * 2 = (2 + a.val) + (0 + (4 - a.val)))
        (by omega : 2 * 2 - 2 = 0 + 2) _ (by omega), hstep1, hcast02, map_smul,
        LinearMap.smul_apply, map_smul]
      have hstep2 := smoothProjective_externalProd_cup_externalProd (d₁ := 2) (d₂ := 2)
        (2 + a.val) (0 + (4 - a.val)) 0 2
        (rationalSingularCupProduct _ 2 a.val v x)
        (rationalSingularCupProduct _ 0 (4 - a.val) (rationalSingularCupUnit _) y)
        (rationalSingularCupUnit _) w
      have haux3 :
          cohomCast (by omega : ((2 + a.val) + (0 + (4 - a.val))) + (0 + 2) = 2 * (2 + 2))
            (rationalSingularCupProduct _ ((2 + a.val) + (0 + (4 - a.val))) (0 + 2)
              (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) (2 + a.val) (0 + (4 - a.val))
                (rationalSingularCupProduct _ 2 a.val v x)
                (rationalSingularCupProduct _ 0 (4 - a.val) (rationalSingularCupUnit _) y))
              (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) 0 2 (rationalSingularCupUnit _) w)) =
          cohomCast (by omega : ((2 + a.val) + 0) + ((0 + (4 - a.val)) + 2) = 2 * (2 + 2))
            (cohomCast (by omega : ((2 + a.val) + (0 + (4 - a.val))) + (0 + 2) =
                ((2 + a.val) + 0) + ((0 + (4 - a.val)) + 2))
              (rationalSingularCupProduct _ ((2 + a.val) + (0 + (4 - a.val))) (0 + 2)
                (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) (2 + a.val) (0 + (4 - a.val))
                  (rationalSingularCupProduct _ 2 a.val v x)
                  (rationalSingularCupProduct _ 0 (4 - a.val) (rationalSingularCupUnit _) y))
                (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) 0 2
                  (rationalSingularCupUnit _) w))) := by
        rw [cohomCast_comp]
      rw [haux3, hstep2]
      rcases lt_or_gt_of_ne ha2 with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2)
          (toSpecC := toSpecS) (m := (0 + (4 - a.val)) + 2) (by omega)
        rw [hsub.elim (rationalSingularCupProduct _ (0 + (4 - a.val)) 2 _ w) 0,
          map_zero, smul_zero, map_zero, smul_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2)
          (toSpecC := toSpecS) (m := (2 + a.val) + 0) (by omega)
        rw [hsub.elim (rationalSingularCupProduct _ (2 + a.val) 0 _ _) 0,
          map_zero, LinearMap.zero_apply, smul_zero, map_zero, smul_zero]
    rw [hcup0, map_zero]

/-- Helper: every class in `NS(S) ⊠ NS(S)` has zero correspondence action on `v ∈ T(S)`. -/
private lemma surface_selfProd_NS_NS_correspondenceAction_zero {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    {z : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4}
    (hz : z ∈ Submodule.span ℚ
      {w | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS) 1).hodgeClasses,
        ∃ y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS) 1).hodgeClasses,
        w = smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 x y})
    {v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2}
    (hv : v ∈ surfaceTranscendentalSubspace toSpecS) :
    correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) z v = 0 := by
  refine Submodule.span_induction
    (p := fun z _ ↦ correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) z v = 0)
    ?_ (by rw [correspondenceAction_zero, LinearMap.zero_apply])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [correspondenceAction_add, LinearMap.add_apply, h₁, h₂, add_zero])
    (fun q _ _ h ↦ by rw [correspondenceAction_smul, LinearMap.smul_apply, h, smul_zero])
    hz
  rintro _ ⟨x, hx, y, _, rfl⟩
  let x' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 := x
  let y' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 := y
  change correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
    (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 x' y') v = 0
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
    (k := 2) (by omega)
  ext w
  rw [map_zero, LinearMap.zero_apply,
    correspondenceAction_poincare_pairing (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)]
  have htr : smoothProjective_canonicalTraceTop (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS)
      (cohomCast (by omega : (2 + 2 * 2) + (2 * 2 - 2) = 2 * (2 + 2))
        (rationalSingularCupProduct _ (2 + 2 * 2) (2 * 2 - 2)
          (rationalSingularCupProduct _ 2 (2 * 2)
            (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
              (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 v)
            (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 x' y'))
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) (2 * 2 - 2) w))) =
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) v x' *
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) y' w := by
    change _ =
      smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
        (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
          (rationalSingularCupProduct _ 2 (2 * 2 - 2) v x')) *
      smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
        (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
          (rationalSingularCupProduct _ 2 (2 * 2 - 2) y' w))
    rw [← smoothProjective_traceTop_prod_cup (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS) (toSpecY := toSpecS)]
    congr 1
    rw [smoothProjective_externalProd_apply]
    have hpb1 : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) (2 * 2)
        (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
          (rationalSingularCupProduct _ 2 (2 * 2 - 2) v x')) =
        rationalSingularCupProduct _ 2 2
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 v)
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 x') :=
      smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 2 v x'
    have hpb2 : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) (2 * 2)
        (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
          (rationalSingularCupProduct _ 2 (2 * 2 - 2) y' w)) =
        rationalSingularCupProduct _ 2 2
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 y')
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
            (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 w) :=
      smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 2 y' w
    rw [hpb1, hpb2]
    have h1 := smoothProjective_cup_assoc (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS)
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 v)
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 x')
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 y')
    have h2 := smoothProjective_cup_assoc (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS)
      (rationalSingularCupProduct _ 2 2
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 v)
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
          (fiberProdFst toSpecS toSpecS) (fiberProdFst_comm toSpecS toSpecS) 2 x'))
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 y')
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2)
        (fiberProdSnd toSpecS toSpecS) (fiberProdSnd_comm toSpecS toSpecS) 2 w)
    have h3 := congrArg (cohomCast (by omega : 4 + 4 = 2 * (2 + 2))) h2
    rw [cohomCast_comp] at h3
    rw [← h3]
    have h4 : ∀ {a b : ℕ} (ha : a = 2 + (2 + 2)) (hb : b = 2)
        (hsum1 : a + b = 2 * (2 + 2)) (hsum2 : ((2 + 2) + 2) + 2 = 2 * (2 + 2))
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) a)
        (u : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) b),
        cohomCast hsum1 (rationalSingularCupProduct _ a b z u) =
        cohomCast hsum2 (rationalSingularCupProduct _ ((2 + 2) + 2) 2
          (cohomCast (by omega : a = (2 + 2) + 2) z) (cohomCast hb u)) := by
      rintro _ _ rfl rfl _ _ z u; rfl
    rw [h4 (by omega : 2 + 2 * 2 = 2 + (2 + 2)) (by omega : 2 * 2 - 2 = 2) _ (by omega)]
    congr 3
    have h1' := congrArg (cohomCast (by omega : 2 + (2 + 2) = (2 + 2) + 2)) h1.symm
    rw [cohomCast_comp] at h1'
    exact h1'.trans rfl
  rw [htr, hv x hx, zero_mul]

/-- Helper: in the self-product `S × S`, for `Γ ∈ Hdg²(S × S)`, `Γ_tr` and `Γ` have the EXACT SAME
correspondence action on the transcendental subspace `T(S)`! -/
theorem surface_selfProd_transcendentalProj_correspondenceAction {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4}
    (hΓ : Γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 2).hodgeClasses)
    {v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2}
    (hv : v ∈ surfaceTranscendentalSubspace toSpecS) :
    correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
        (surfaceProdTranscendentalProj toSpecS toSpecS Γ) v =
      correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) Γ v := by
  let e4 := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS) (toSpecY := toSpecS) 4
  let pNS := surfaceNSProj toSpecS
  let κ (a : Fin 5) := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS toSpecS 4 a
  let c (a : Fin 5) := κ a (e4.symm Γ a)
  have hsum : Γ = c 0 + c 1 + c 2 + c 3 + c 4 := by
    have h := kunneth_decomp_sum (d₁ := 2) (d₂ := 2) toSpecS toSpecS 4 Γ
    rwa [Fin.sum_univ_five] at h
  have hc2_hdg := surface_prod_kunneth_component_mem_hodgeClasses
    toSpecS toSpecS hΓ (2 : Fin 5)
  have hkill_ne2 : ∀ (a : Fin 5), a.val ≠ 2 →
      correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) (c a) v = 0 :=
    fun a ha2 ↦
      surface_selfProd_kunneth_ne2_correspondenceAction_zero toSpecS a ha2 (e4.symm Γ a) v
  have hkill_NS : correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
      (κ (2 : Fin 5) (TensorProduct.map pNS pNS (e4.symm Γ (2 : Fin 5)))) v = 0 :=
    surface_selfProd_NS_NS_correspondenceAction_zero toSpecS
      (surface_prod_kunneth2_pNS_mem_nsSpan toSpecS toSpecS (e4.symm Γ (2 : Fin 5))) hv
  have hc2_split : c 2 = κ (2 : Fin 5) (TensorProduct.map pNS pNS (e4.symm Γ (2 : Fin 5))) +
      surfaceProdTranscendentalProj toSpecS toSpecS Γ := by
    rw [surfaceProdTranscendentalProj_apply]
    exact surface_prod_kunneth2_split_transcendental toSpecS toSpecS
      (e4.symm Γ (2 : Fin 5)) hc2_hdg
  have hadd : ∀ a b : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4,
      correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) (a + b) v =
        correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) a v +
        correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) b v :=
    fun a b ↦ by rw [correspondenceAction_add]; rfl
  conv_rhs => rw [hsum, hc2_split]
  simp only [hadd, hkill_ne2 0 (by decide), hkill_ne2 1 (by decide), hkill_ne2 3 (by decide),
    hkill_ne2 4 (by decide), hkill_NS, zero_add, add_zero]

/-- **NON-VANISHING OF THE TRANSCENDENTAL DIAGONAL (`transcendental_diagonal_ne_zero_of_transcendental_ne_bot`)**:
For every surface `S` satisfying `T(S) ≠ ⊥`, `[Δ_S]_tr ∈ (T(S) ⊠ T(S)) ∩ Alg²(S × S)`
**IS NON-ZERO!** -/
theorem transcendental_diagonal_ne_zero_of_transcendental_ne_bot {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hT : surfaceTranscendentalSubspace toSpecS ≠ ⊥) :
    surfaceProdTranscendentalProj toSpecS toSpecS (diagonalClass (d := 2) toSpecS) ≠ 0 := by
  intro hzero
  obtain ⟨v, hvT, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have hdiag_hdg : diagonalClass (d := 2) toSpecS ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS toSpecS) 2).hodgeClasses :=
    canonicalAlgebraicClasses_le_hodgeClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2
      (diagonalClass_mem_canonicalAlgebraicClasses (d := 2) toSpecS)
  have hact := surface_selfProd_transcendentalProj_correspondenceAction toSpecS hdiag_hdg hvT
  rw [hzero, correspondenceAction_zero, LinearMap.zero_apply,
    diagonalClass_correspondenceAction_eq_id (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)]
    at hact
  exact hv0 hact.symm

/-- **TRANSCENDENTAL HODGE CLASSES SPANNED BY MORPHISM GRAPHS → FULL CLAY HODGE & `DefectAlgebra = 0`
(`surface_prod_clayHodge_of_transcendental_morphism_span`)**:
For any two surfaces `S₁, S₂`, if the subspace `(T(S₁) ⊠ T(S₂)) ∩ Hdg²(S₁ × S₂)` is spanned by the
transcendental components `[Γ_f]_tr` of morphism graphs and `[Γ_g^t]_tr` of transpose graphs:
1. Unconditional full 4-fold `SatisfiesClayHodgeConjecture 4 (S₁ × S₂)`,
2. Under `Hdg¹(S₁) ≤ N¹_sm H²(S₁)`, `Hdg²(S₁ × S₂) ≤ N¹_sm H⁴(S₁ × S₂)` and **for EVERY embedding `e`
   `DefectAlgebra(S₁ × S₂, e) = 0` (`e_Ph = z_Ph = e_br = e_ind = 0, e_alg = 1`)!** -/
theorem surface_prod_clayHodge_of_transcendental_morphism_span {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (hSpan : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
      Submodule.span ℚ
        ({z | ∃ (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁),
            z = surfaceProdTranscendentalProj toSpecS₁ toSpecS₂
              (morphismGraphClass (d := 2) toSpecS₁ toSpecS₂ f hf)} ∪
         {z | ∃ (g : S₂ ⟶ S₁) (hg : g ≫ toSpecS₁ = toSpecS₂),
            z = surfaceProdTranscendentalProj toSpecS₁ toSpecS₂
              (morphismTransposeGraphClass (d := 2) toSpecS₂ toSpecS₁ g hg)})) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS₁ toSpecS₂)),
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
        eAlg = 1) := by
  have hTrAlg : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 := by
    refine le_trans hSpan (Submodule.span_le.mpr ?_)
    rintro _ (⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact (transcendental_part_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂
        (morphismGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
          toSpecS₁ toSpecS₂ f hf).1).2.1
    · exact (transcendental_part_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂
        (morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
          toSpecS₂ toSpecS₁ g hg).1).2.1
  have hConAll : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
    intro hCon1
    have hTrCon : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
      refine le_trans hSpan (Submodule.span_le.mpr ?_)
      rintro _ (⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩)
      · have hgf := morphismGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
          toSpecS₁ toSpecS₂ f hf
        exact (transcendental_part_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂ hgf.1).2.2
          hgf.2 hCon1
      · have hgf := morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
          toSpecS₂ toSpecS₁ g hg
        exact (transcendental_part_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂ hgf.1).2.2
          hgf.2 hCon1
    refine sp_hodge2_le_coniveau_of fun α hα ↦ ?_
    have hd := surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₂ hα
    have hsum : α = (α - surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α) +
        surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α := by abel
    rw [hsum]
    exact Submodule.add_mem _ (hd.2.2 hCon1) (hTrCon hd.1)
  refine ⟨(surface_prod_clayHodge_iff_transcendental_algebraic toSpecS₁ toSpecS₂).mpr hTrAlg, ?_⟩
  intro hCon1 e A I_alg eAlg eInd
  have hCon4 := @sp_hodge_le_coniveau_cast_dim _ (2 + 2) (2 * 2) 1 2 rfl _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ (hConAll hCon1)
  have h0 := @geometric_defectAlgebra_zero_of_hodge_le_coniveauOne _ 2 _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e hCon4
  have h2 := @geometric_twoLayer_fourfold_ind_eq_zero _ _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e
  have heAlg1 : eAlg = 1 := by
    have hsum := h2.2.2.2
    rwa [h0.1, add_zero] at hsum
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, h2.2.1, heAlg1⟩

/-- **GENERIC `K3 × K3` AND GENERIC DEGREE `d ≥ 4` SURFACE SELF-PRODUCT CLAY HODGE & `DefectAlgebra = 0`
(`surface_selfProd_clayHodge_of_endT_dim_le_one`)**:
**FIRST 4-FOLD CLAY HODGE WITH NON-ZERO TRANSCENDENTAL HODGE CLASS (`h^{4,0} > 0`, `[Δ_S]_tr ≠ 0`)**:
For **EVERY** smooth projective surface `S²` satisfying `dim_ℚ ((T(S) ⊠ T(S)) ∩ Hdg²(S × S)) ≤ 1`
(generic K3 surfaces, generic quartics, and all generic hypersurfaces of degree `d ≥ 4`!):
`[Δ_S]_tr` spans the entire transcendental Hodge subspace ⇒ **unconditional full**
**`SatisfiesClayHodgeConjecture 4 (S × S)`**
and under Picard-1 / `Hdg¹(S) ≤ N¹_sm H²(S)`, **`DefectAlgebra(S × S) = 0` in EVERY embedding!** -/
theorem surface_selfProd_clayHodge_of_endT_dim_le_one {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hDim : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 1) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS toSpecS)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS toSpecS) :=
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
        eAlg = 1) := by
  refine surface_prod_clayHodge_of_transcendental_morphism_span toSpecS toSpecS ?_
  by_cases hT : surfaceTranscendentalSubspace toSpecS = ⊥
  · have hBot : surfaceProdTranscendentalHodge toSpecS toSpecS = ⊥ := by
      rw [surfaceProdTranscendentalHodge]
      have hsub : surfaceProdTranscendentalSubspace toSpecS toSpecS = ⊥ := by
        rw [← le_bot_iff]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, y, _, rfl⟩
        rw [hT] at hx; rw [(Submodule.mem_bot ℚ).mp hx, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      rw [hsub]; exact bot_inf_eq _
    rw [hBot]; exact bot_le
  · -- `T(S) ≠ ⊥` ⇒ `[Γ_{𝟙 S}]_tr = [Δ_S]_tr ≠ 0` spans the `≤ 1`-dim subspace!
    have hdiag_eq : morphismGraphClass (d := 2) toSpecS toSpecS (𝟙 S) (Category.id_comp toSpecS) =
        diagonalClass (d := 2) toSpecS := rfl
    let δ := surfaceProdTranscendentalProj toSpecS toSpecS
      (morphismGraphClass (d := 2) toSpecS toSpecS (𝟙 S) (Category.id_comp toSpecS))
    have hδ_ne : δ ≠ 0 := by
      dsimp only [δ]; rw [hdiag_eq]
      exact transcendental_diagonal_ne_zero_of_transcendental_ne_bot toSpecS hT
    have hδ_mem : δ ∈ surfaceProdTranscendentalHodge toSpecS toSpecS :=
      (transcendental_part_mem_algebraic_and_coniveauOne toSpecS toSpecS
        (morphismGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega) toSpecS toSpecS
          (𝟙 S) (Category.id_comp toSpecS)).1).1
    have : Module.Finite ℚ
        (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4
    have hspan_eq : Submodule.span ℚ {δ} = surfaceProdTranscendentalHodge toSpecS toSpecS := by
      have hle : Submodule.span ℚ {δ} ≤ surfaceProdTranscendentalHodge toSpecS toSpecS :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hδ_mem)
      have hfin1 : Module.finrank ℚ (Submodule.span ℚ {δ}) = 1 :=
        finrank_span_singleton hδ_ne
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [← hspan_eq]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr
      (Or.inl ⟨𝟙 S, Category.id_comp toSpecS, rfl⟩))

/-- **SINGULAR / CM `K3 × K3` (`dim_ℚ T(S) = 2, h^{2,0} = 1` + NON-SCALAR ENDOMORPHISM `σ`)
FULL CLAY HODGE & `DefectAlgebra = 0` (`surface_selfProd_clayHodge_of_dimT_two_and_nonscalar_aut`)**:
If `dim_ℚ T(S) = 2`, `dim_ℂ H^{2,0}(S) = 1` (all singular / Picard-number-20 CM K3 surfaces and
Shioda–Inose surfaces!) and there exists any morphism `σ : S ⟶ S` that is non-scalar on `T(S)`
(`¬ ∃ q : ℚ, ∀ v ∈ T(S), σ^* v = q • v`), then `{[Δ_S]_tr, [Γ_σ^t]_tr}` spans the entire 2-dimensional
transcendental Hodge subspace ⇒ **unconditional full `SatisfiesClayHodgeConjecture 4 (S × S)`**
and under `Hdg¹(S) ≤ N¹_sm H²(S)`, **`DefectAlgebra(S × S) = 0`!** -/
theorem surface_selfProd_clayHodge_of_dimT_two_and_nonscalar_aut {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hDimT : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 2)
    (hDim20 : Module.finrank ℂ
      ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece 2) = 1)
    (σ : S ⟶ S) (hσ : σ ≫ toSpecS = toSpecS)
    (hNonScalar : ¬ ∃ q : ℚ, ∀ v ∈ surfaceTranscendentalSubspace toSpecS,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = q • v) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS toSpecS)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS toSpecS) :=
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
        eAlg = 1) := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let T := surfaceTranscendentalSubspace toSpecS
  let T_V : Submodule ℚ V.carrier :=
    { carrier := T.carrier
      add_mem' := T.add_mem'
      zero_mem' := T.zero_mem'
      smul_mem' := T.smul_mem' }
  let TC : Submodule ℂ (Complexification V.carrier) := complexifySubmodule T_V
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have : Module.Finite ℚ
      (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4
  -- Step 1: `V.hodgePiece r ≤ TC` for every `r ≠ 1` (in particular `r = 2` and `r = 0`).
  have hpNS_h1 : ∀ z' : Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints toSpecS)) 2),
      LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z' ∈ V.hodgePiece 1 := by
    intro z'
    induction z' using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul c u =>
      change c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) ∈ V.hodgePiece 1
      have h1 : complexificationMap _ (surfaceNSProj toSpecS u) ∈ V.hodgePiece 1 :=
        surfaceNSProj_mem toSpecS u
      have hcv : c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) =
          c • complexificationMap _ (surfaceNSProj toSpecS u) := by
        change c ⊗ₜ[ℚ] _ = c • ((1 : ℂ) ⊗ₜ[ℚ] _)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hcv]; exact Submodule.smul_mem _ c h1
  have hpT_TC : ∀ z' : Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints toSpecS)) 2),
      (LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z' : Complexification V.carrier) ∈
        TC := by
    intro z'
    induction z' using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul c u =>
      have hu : (surfaceTranscendentalProj toSpecS u : V.carrier) ∈ T_V :=
        surfaceTranscendentalProj_mem toSpecS u
      exact tmul_mem_complexifySubmodule c hu
  have hsum_all : ∀ z' : Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints toSpecS)) 2),
      LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z' +
        LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z' = z' := by
    intro z'
    induction z' using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add]
      conv_rhs => rw [← ha, ← hb]
      abel
    | tmul c u =>
      change c ⊗ₜ[ℚ] _ + c ⊗ₜ[ℚ] _ = c ⊗ₜ[ℚ] u
      rw [← TensorProduct.tmul_add, surfaceNSProj_add_transcendentalProj toSpecS]
  have hne1_le_TC : ∀ r : ℤ, r ≠ 1 → V.hodgePiece r ≤ TC := by
    intro r hr z hz
    have hproj := surface_proj_preserves_hodgePiece toSpecS r z hz
    have hpNS0 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z = 0 :=
      Submodule.disjoint_def.mp
        (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
          V.isInternal).1.pairwiseDisjoint (Ne.symm hr))
        _ (hpNS_h1 z) hproj.1
    have hsum := hsum_all z
    rw [hpNS0, zero_add] at hsum
    rw [← hsum]; exact hpT_TC z
  have h20_le_TC : V.hodgePiece 2 ≤ TC := hne1_le_TC 2 (by decide)
  have h02_le_TC : V.hodgePiece 0 ≤ TC := hne1_le_TC 0 (by decide)
  -- `dim_ℂ V.hodgePiece 0 = 1` via conjugate-linear bijection `complexificationConj`:
  have hDim02 : Module.finrank ℂ (V.hodgePiece 0) = 1 := by
    have hne20 : V.hodgePiece 2 ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hDim20; omega
    obtain ⟨ω, hω20, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne20
    have hspan20 : Submodule.span ℂ {ω} = V.hodgePiece 2 :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hω20))
        (by rw [finrank_span_singleton hω0, hDim20])
    have hωbar_mem : complexificationConj V.carrier ω ∈ V.hodgePiece 0 :=
      V.hodgeSymmetry 2 ω hω20
    have hωbar_ne : complexificationConj V.carrier ω ≠ 0 := by
      intro h0
      have := congrArg (complexificationConj V.carrier) h0
      rw [complexificationConj_involutive, map_zero] at this
      exact hω0 this
    have hspan02 : Submodule.span ℂ {complexificationConj V.carrier ω} = V.hodgePiece 0 := by
      apply le_antisymm
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hωbar_mem)
      · intro z hz0
        have hz2 : complexificationConj V.carrier z ∈ V.hodgePiece 2 := V.hodgeSymmetry 0 z hz0
        rw [← hspan20, Submodule.mem_span_singleton] at hz2
        rcases hz2 with ⟨c, hc⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨starRingEnd ℂ c, ?_⟩
        have h1 := congrArg (complexificationConj V.carrier) hc
        rw [complexificationConj_involutive, complexificationConj_smul] at h1
        exact h1
    rw [← hspan02, finrank_span_singleton hωbar_ne]
  -- Step 2: `TC = V.hodgePiece 2 ⊔ V.hodgePiece 0` ⇒ `TC ⊓ V.hodgePiece 1 = ⊥`!
  have : Module.Finite ℂ
      (Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) :=
    finite_complexification
  have : Module.Finite ℂ (Complexification V.carrier) := finite_complexification
  have : Module.Finite ℂ TC := finite_complexifySubmodule T_V
  have hDimTC : Module.finrank ℂ TC = 2 := by
    rw [finrank_complexifySubmodule]
    exact hDimT
  have hDisj20 : Disjoint (V.hodgePiece 2) (V.hodgePiece 0) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      V.isInternal).1.pairwiseDisjoint (by decide : (2 : ℤ) ≠ 0)
  have hTC_eq_sup : V.hodgePiece 2 ⊔ V.hodgePiece 0 = TC := by
    have hle : V.hodgePiece 2 ⊔ V.hodgePiece 0 ≤ TC := sup_le h20_le_TC h02_le_TC
    have hdim_sup : Module.finrank ℂ (↥(V.hodgePiece 2 ⊔ V.hodgePiece 0)) = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (V.hodgePiece 2) (V.hodgePiece 0)
      rw [hDisj20.eq_bot, finrank_bot, add_zero, hDim20, hDim02] at h
      exact h
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hTC_inf_h1 : TC ⊓ V.hodgePiece 1 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro (z : Complexification V.carrier) ⟨hzTC, hz1⟩
    have hzsup : z ∈ V.hodgePiece 2 ⊔ V.hodgePiece 0 := hTC_eq_sup.symm ▸ hzTC
    rcases Submodule.mem_sup.mp hzsup with ⟨z2, hz2, z0, hz0, rfl⟩
    have hof : ∀ (q : ℤ) (x : Complexification V.carrier) (hx : x ∈ V.hodgePiece q),
        (DirectSum.decomposeLinearEquiv V.hodgePiece).symm
          (DirectSum.of (fun j ↦ V.hodgePiece j) q ⟨x, hx⟩) = x := fun q x hx ↦ by
      rw [DirectSum.decomposeLinearEquiv_symm_apply, ← DirectSum.decompose_of_mem V.hodgePiece hx,
        Equiv.symm_apply_apply]
    have hdec := congrArg (fun f ↦ (f 1).val)
      (show DirectSum.of (fun r ↦ V.hodgePiece r) 2 ⟨z2, hz2⟩ +
          DirectSum.of (fun r ↦ V.hodgePiece r) 0 ⟨z0, hz0⟩ =
          DirectSum.of (fun r ↦ V.hodgePiece r) 1 ⟨z2 + z0, hz1⟩ by
        apply (DirectSum.decomposeLinearEquiv V.hodgePiece).symm.injective
        rw [map_add, hof 2 z2 hz2, hof 0 z0 hz0, hof 1 (z2 + z0) hz1])
    dsimp only [DirectSum.add_apply] at hdec
    rw [DirectSum.of_eq_of_ne 2 1 _ (by decide), DirectSum.of_eq_of_ne 0 1 _ (by decide),
      DirectSum.of_eq_same, add_zero] at hdec
    exact hdec.symm
  -- Step 3: `finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 2`!
  have hFinTrHdg : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 2 := by
    let pT := surfaceTranscendentalProj toSpecS
    let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2) toSpecS toSpecS 4 (2 : Fin 5)
    let ext2 := smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2
    obtain ⟨ω2, hω2_mem, hω2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show V.hodgePiece 2 ≠ ⊥ by intro h; rw [h, finrank_bot] at hDim20; omega)
    have hsp2 : Submodule.span ℂ {ω2} = V.hodgePiece 2 :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hω2_mem))
        (by rw [finrank_span_singleton hω2_ne, hDim20])
    obtain ⟨ω0, hω0_mem, hω0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show V.hodgePiece 0 ≠ ⊥ by intro h; rw [h, finrank_bot] at hDim02; omega)
    have hsp0 : Submodule.span ℂ {ω0} = V.hodgePiece 0 :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hω0_mem))
        (by rw [finrank_span_singleton hω0_ne, hDim02])
    let target2 : Submodule ℂ (Complexification
        (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4)) :=
      Submodule.span ℂ {ext2 ω2 ω0, ext2 ω0 ω2}
    have htarget_dim : Module.finrank ℂ target2 ≤ 2 := by
      refine le_trans (finrank_span_le_card ({ext2 ω2 ω0, ext2 ω0 ω2} : Set _)) ?_
      have hcard : ({ext2 ω2 ω0, ext2 ω0 ω2} : Finset _).card ≤ 2 := Finset.card_le_two
      simpa using hcard
    have hle_target :
        complexifySubmodule (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ target2 := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨α, ⟨hαT, hαH⟩, rfl⟩
      -- Since `α ∈ T ⊠ T`, `α = surfaceProdTranscendentalProj α = κ2 ((pT ⊗ pT) u)`.
      have hfix := surfaceProdTranscendentalProj_of_mem_subspace toSpecS toSpecS hαT
      -- Express `1 ⊗ α` inside `pieceC2` and apply `(pT ⊗ pT)_ℂ`!
      let e4 := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS) (toSpecY := toSpecS) 4
      let u := e4.symm α (2 : Fin 5)
      -- `hαH` is `complexificationMap _ α ∈ surfaceProdKunneth2HodgePieceC toSpecS toSpecS`!
      have hmem_pieceC2 : complexificationMap _ α ∈
          surfaceProdKunneth2HodgePieceC toSpecS toSpecS := hαH
      -- Apply `(surfaceProdTranscendentalProj)_ℂ` to `complexificationMap _ α`:
      have hproj_fix : LinearMap.baseChange ℂ (surfaceProdTranscendentalProj toSpecS toSpecS)
          (complexificationMap _ α) = complexificationMap _ α := by
        change (1 : ℂ) ⊗ₜ[ℚ] (surfaceProdTranscendentalProj toSpecS toSpecS α) =
          (1 : ℂ) ⊗ₜ[ℚ] α
        rw [hfix]
      rw [← hproj_fix]
      -- `LinearMap.baseChange ℂ (surfaceProdTranscendentalProj)` maps `pieceC2` into `target2`!
      have hmap_le :
          surfaceProdKunneth2HodgePieceC toSpecS toSpecS ≤
          Submodule.comap (LinearMap.baseChange ℂ (surfaceProdTranscendentalProj toSpecS toSpecS))
            target2 := by
        refine iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change LinearMap.baseChange ℂ (surfaceProdTranscendentalProj toSpecS toSpecS)
          (LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4)) (ext2 x y)) ∈ target2
        -- Compute `surfaceProdTranscendentalProj_ℂ (ext2 x y) = ext2 (pT_ℂ x) (pT_ℂ y)`:
        have hproj_ext : ∀ a b : Complexification
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
            LinearMap.baseChange ℂ (surfaceProdTranscendentalProj toSpecS toSpecS)
              (LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4)) (ext2 a b)) =
            ext2 (LinearMap.baseChange ℂ pT a) (LinearMap.baseChange ℂ pT b) := by
          intro a b
          induction a using TensorProduct.inductionOn with
          | add a₁ a₂ h₁ h₂ =>
            simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
          | tmul c₁ v₁ =>
            induction b using TensorProduct.inductionOn with
            | add b₁ b₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
            | tmul c₂ v₂ =>
              have hce : ext2 (c₁ ⊗ₜ[ℚ] v₁) (c₂ ⊗ₜ[ℚ] v₂) =
                  (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 v₁ v₂ := by
                dsimp only [ext2, smoothProjective_complexExternalProd,
                  smoothProjective_externalProd, LinearMap.flip_apply, LinearMap.comp_apply,
                  LinearMap.baseChange_tmul]
                exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
              have hce2 : ext2 (c₁ ⊗ₜ[ℚ] pT v₁) (c₂ ⊗ₜ[ℚ] pT v₂) =
                  (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 (pT v₁) (pT v₂) := by
                dsimp only [ext2, smoothProjective_complexExternalProd,
                  smoothProjective_externalProd, LinearMap.flip_apply, LinearMap.comp_apply,
                  LinearMap.baseChange_tmul]
                exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
              rw [hce, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
                LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hce2]
              congr 1
              have heq_single : e4.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 v₁ v₂) =
                  Pi.single (2 : Fin 5) (v₁ ⊗ₜ[ℚ] v₂) := by
                apply e4.injective; rw [e4.apply_symm_apply]
                change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) 4
                  (Pi.single (2 : Fin 5) (v₁ ⊗ₜ[ℚ] v₂))
                rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
                · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
                · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              have hcast_id : cohomCast (by omega : 2 + 2 = 4)
                  (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 v₁ v₂) =
                  smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 v₁ v₂ := rfl
              rw [hcast_id]
              dsimp only [surfaceProdTranscendentalProj, LinearMap.comp_apply, LinearMap.proj_apply]
              change κ2 (TensorProduct.map pT pT (e4.symm _ (2 : Fin 5))) = _
              rw [heq_single, Pi.single_eq_same, TensorProduct.map_tmul]
              dsimp only [κ2, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
                LinearEquiv.coe_toLinearMap]
              rw [cohomCastEquiv_apply]; rfl
        rw [hproj_ext x y]
        let ext2V : Complexification V.carrier →ₗ[ℂ] Complexification V.carrier →ₗ[ℂ]
            Complexification (RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4) := ext2
        let xp : Complexification V.carrier := LinearMap.baseChange ℂ pT x
        let yp : Complexification V.carrier := LinearMap.baseChange ℂ pT y
        have hx_pT_h : xp ∈ V.hodgePiece r₁ :=
          (surface_proj_preserves_hodgePiece toSpecS r₁ x hx).2
        have hy_pT_h : yp ∈ V.hodgePiece (2 - r₁) :=
          (surface_proj_preserves_hodgePiece toSpecS (2 - r₁) y hy).2
        have hx_pT_TC : xp ∈ TC := hpT_TC x
        change ext2V xp yp ∈ target2
        by_cases hr2 : r₁ = 2
        · subst hr2
          rw [← hsp2, Submodule.mem_span_singleton] at hx_pT_h
          rw [show (2 : ℤ) - 2 = 0 by omega, ← hsp0, Submodule.mem_span_singleton] at hy_pT_h
          rcases hx_pT_h with ⟨c₁, hc₁⟩
          rcases hy_pT_h with ⟨c₂, hc₂⟩
          rw [← hc₁, ← hc₂, map_smul, map_smul, LinearMap.smul_apply]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert _ _)))
        · by_cases hr0 : r₁ = 0
          · subst hr0
            rw [← hsp0, Submodule.mem_span_singleton] at hx_pT_h
            rw [show (2 : ℤ) - 0 = 2 by omega, ← hsp2, Submodule.mem_span_singleton] at hy_pT_h
            rcases hx_pT_h with ⟨c₁, hc₁⟩
            rcases hy_pT_h with ⟨c₂, hc₂⟩
            rw [← hc₁, ← hc₂, map_smul, map_smul, LinearMap.smul_apply]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          · by_cases hr1 : r₁ = 1
            · subst hr1
              have hx0 : xp = 0 :=
                (Submodule.mem_bot ℂ).mp (hTC_inf_h1 ▸ ⟨hx_pT_TC, hx_pT_h⟩)
              rw [hx0, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
            · -- `r₁ ∉ {0, 1, 2}` ⇒ `V.hodgePiece r₁ = ⊥`!
              have hx0 : xp = 0 := by
                by_cases hneg : r₁ < 0
                · have hbot : V.hodgePiece r₁ = ⊥ := by
                    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
                      canonicalPureHodgeStructureOfCInfHarmonics,
                      canonicalHodgePieceOfCInfHarmonics]
                    simp only [show ¬(0 : ℤ) ≤ r₁ by omega, ↓reduceIte]; rfl
                  exact (Submodule.mem_bot ℂ).mp (hbot ▸ hx_pT_h)
                · have hsym := V.hodgeSymmetry r₁ _ hx_pT_h
                  have hbot : V.hodgePiece (((2 : ℕ) : ℤ) - r₁) = ⊥ := by
                    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
                      canonicalPureHodgeStructureOfCInfHarmonics,
                      canonicalHodgePieceOfCInfHarmonics]
                    simp only [show ¬(0 : ℤ) ≤ ((2 : ℕ) : ℤ) - r₁ by omega, ↓reduceIte]; rfl
                  have hcx0 : complexificationConj _ xp = 0 :=
                    (Submodule.mem_bot ℂ).mp (hbot ▸ hsym)
                  have := congrArg (complexificationConj _) hcx0
                  rwa [complexificationConj_involutive, map_zero] at this
              rw [hx0, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
      exact hmap_le hmem_pieceC2
    have hfin_le := Submodule.finrank_mono hle_target
    rw [finrank_complexifySubmodule] at hfin_le
    exact le_trans hfin_le htarget_dim
  -- Step 4: `{[Δ_S]_tr, [Γ_σ^t]_tr}` is `ℚ`-linearly independent in `T(S) ⊠ T(S) ∩ Hdg²`:
  refine surface_prod_clayHodge_of_transcendental_morphism_span toSpecS toSpecS ?_
  let δ := surfaceProdTranscendentalProj toSpecS toSpecS
    (morphismGraphClass (d := 2) toSpecS toSpecS (𝟙 S) (Category.id_comp toSpecS))
  let γ := surfaceProdTranscendentalProj toSpecS toSpecS
    (morphismTransposeGraphClass (d := 2) toSpecS toSpecS σ hσ)
  have hδ_mem : δ ∈ surfaceProdTranscendentalHodge toSpecS toSpecS :=
    (transcendental_part_mem_algebraic_and_coniveauOne toSpecS toSpecS
      (morphismGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega) toSpecS toSpecS
        (𝟙 S) (Category.id_comp toSpecS)).1).1
  have hγ_mem : γ ∈ surfaceProdTranscendentalHodge toSpecS toSpecS :=
    (transcendental_part_mem_algebraic_and_coniveauOne toSpecS toSpecS
      (morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega) toSpecS toSpecS
        σ hσ).1).1
  have hlin : LinearIndependent ℚ ![δ, γ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc_act : ∀ v ∈ T,
        c 0 • v + c 1 • smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = 0 := by
      intro v hv
      have h0 := congrArg (fun Γ ↦ correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2)
        (by omega) Γ v) hc
      rw [correspondenceAction_add, correspondenceAction_smul, correspondenceAction_smul,
        correspondenceAction_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.zero_apply] at h0
      have hδ_act :
          correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) δ v = v := by
        have hdiag_hdg : diagonalClass (d := 2) toSpecS ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
              (toSpecC := fiberProdToSpecC toSpecS toSpecS) 2).hodgeClasses :=
          canonicalAlgebraicClasses_le_hodgeClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2
            (diagonalClass_mem_canonicalAlgebraicClasses (d := 2) toSpecS)
        have hδ_eq : δ = surfaceProdTranscendentalProj toSpecS toSpecS
            (diagonalClass (d := 2) toSpecS) := rfl
        rw [hδ_eq, surface_selfProd_transcendentalProj_correspondenceAction toSpecS hdiag_hdg hv,
          diagonalClass_correspondenceAction_eq_id]
      have hγ_act : correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) γ v =
          smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v := by
        have hg_hdg : morphismTransposeGraphClass (d := 2) toSpecS toSpecS σ hσ ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
              (toSpecC := fiberProdToSpecC toSpecS toSpecS) 2).hodgeClasses :=
          canonicalAlgebraicClasses_le_hodgeClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2
            (morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
              toSpecS toSpecS σ hσ).1
        rw [surface_selfProd_transcendentalProj_correspondenceAction toSpecS hg_hdg hv,
          morphismTransposeGraphClass_correspondenceAction_eq_pullback]
      rwa [hδ_act, hγ_act] at h0
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hNonScalar
      refine ⟨-(c 1)⁻¹ * c 0, fun v hv ↦ ?_⟩
      have h := hc_act v hv
      have h2 : c 1 • smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = -(c 0 • v) :=
        eq_neg_of_add_eq_zero_right h
      have h3 := congrArg ((c 1)⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul, ← neg_smul] at h3
      simpa [neg_mul] using h3
    have hc0 : c 0 = 0 := by
      have hT_ne : T ≠ ⊥ := by
        intro h; dsimp only [T] at h; rw [h, finrank_bot] at hDimT; omega
      obtain ⟨v, hvT, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
      have h := hc_act v hvT
      rw [hc1, zero_smul, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv0
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hspan_le : Submodule.span ℚ (Set.range ![δ, γ]) ≤
      surfaceProdTranscendentalHodge toSpecS toSpecS := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hδ_mem
    · exact hγ_mem
  have hfin2 : Module.finrank ℚ (Submodule.span ℚ (Set.range ![δ, γ])) = 2 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hspan_eq : Submodule.span ℚ (Set.range ![δ, γ]) =
      surfaceProdTranscendentalHodge toSpecS toSpecS :=
    Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
  rw [← hspan_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Or.inl ⟨𝟙 S, Category.id_comp toSpecS, rfl⟩
  · exact Or.inr ⟨σ, hσ, rfl⟩

end MorphismGraphsAndTranscendentalK3Products

-- === SECTION 3: Concrete Zero-Assumption X₄² × X₄² (h^{4,0} > 0) & Transcendental Diagonal Witnesses ===

section ConcreteFermatQuarticSelfProductWitnesses

/-- **CONCRETE ZERO-ASSUMPTION `h^{4,0} > 0` 4-FOLD WITNESS
(`fermatQuartic_selfProd_hodgePiece_4_0_ne_bot`)**:
On the self-product `X₄² × X₄²` of the Fermat quartic K3 surface,
`H^{4, 0}(X₄² × X₄²) ≠ ⊥` unconditionally! -/
theorem fermatQuartic_selfProd_hodgePiece_4_0_ne_bot :
    (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u})
      4).hodgePiece 4 ≠ ⊥ := by
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints fermatQuarticToSpecC.{u})) 2
  obtain ⟨ω₀, hω_mem, hω_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot fermatQuartic_hodgePiece_2_0_ne_bot.{u}
  let ω : Complexification H2 := ω₀
  let z : Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints
        (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}))) 4) :=
    smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u}) 2 2 ω ω
  have hz_mem : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u})
      4).hodgePiece 4 := by
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
      (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u}) 4 4]
    refine Submodule.mem_iSup_of_mem (2 : Fin 5)
      (Submodule.mem_iSup_of_mem (2 : ℤ) (Submodule.subset_span ⟨ω, hω_mem, ω, hω_mem, ?_⟩))
    have hid : cohomCast (T := TopCat.of (ComplexPoints
        (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u})))
        (by omega : (2 : Fin 5).val + (4 - (2 : Fin 5).val) = 4) =
        LinearMap.id := rfl
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  have hz_ne : z ≠ 0 := by
    have : Module.Finite ℚ H2 :=
      smoothProjective_rationalSingularCohomology_finite (d := 2)
        (toSpecC := fermatQuarticToSpecC.{u}) 2
    let b := Module.finBasis ℚ H2
    have hex_i : ∃ i, (LinearMap.baseChange ℂ (b.coord i)) ω ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hω_ne
      have hexp : ∀ x : Complexification H2,
          x = ∑ i, (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) x)) ⊗ₜ[ℚ] b i := by
        intro x
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ h₁ h₂ =>
          conv_lhs => rw [h₁, h₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_add, map_add, TensorProduct.add_tmul]
        | tmul c u =>
          conv_lhs => rw [← b.sum_repr u]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change c ⊗ₜ[ℚ] ((b.coord i u) • b i) =
            (TensorProduct.rid ℚ ℂ (c ⊗ₜ[ℚ] b.coord i u)) ⊗ₜ[ℚ] b i
          rw [TensorProduct.tmul_smul, TensorProduct.rid_tmul, TensorProduct.smul_tmul']
      have hω0 : ω = 0 := by
        rw [hexp ω]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, map_zero, TensorProduct.zero_tmul]
      exact hω0
    obtain ⟨i₀, hi₀⟩ := hex_i
    let proj2 : RationalSingularCohomology
        (TopCat.of (ComplexPoints
          (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}))) 4 →ₗ[ℚ]
        (H2 ⊗[ℚ] H2) :=
      (LinearMap.proj (2 : Fin 5)).comp
        (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
          (toSpecX := fermatQuarticToSpecC.{u})
          (toSpecY := fermatQuarticToSpecC.{u}) 4).symm.toLinearMap
    let φ : Complexification (H2 ⊗[ℚ] H2) →ₗ[ℚ] ℂ :=
      (TensorProduct.rid ℚ ℂ).toLinearMap.comp
        ((LinearMap.baseChange ℂ (TensorProduct.lift
          ((LinearMap.mul ℚ ℚ).comp (b.coord i₀) |>.compl₂ (b.coord i₀)))).restrictScalars ℚ)
    let ψ : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints
          (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}))) 4) →ₗ[ℚ] ℂ :=
      φ.comp ((LinearMap.baseChange ℂ proj2).restrictScalars ℚ)
    have hψ_ext : ∀ x y : Complexification H2,
        ψ (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u}) 2 2 x y) =
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i₀) x)) *
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i₀) y)) := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂, add_mul]
      | tmul c₁ u₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ =>
          simp only [map_add]; rw [h₁, h₂, mul_add]
        | tmul c₂ u₂ =>
          have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u})
              2 2 (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] u₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u})
                2 2 u₁ u₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          let e4 := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
            (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u}) 4
          have heq_single : e4.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u})
              2 2 u₁ u₂) =
              Pi.single (2 : Fin 5) (u₁ ⊗ₜ[ℚ] u₂) := by
            apply e4.injective; rw [e4.apply_symm_apply]
            change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
              (toSpecX := fermatQuarticToSpecC.{u}) (toSpecY := fermatQuarticToSpecC.{u}) 4
              (Pi.single (2 : Fin 5) (u₁ ⊗ₜ[ℚ] u₂))
            rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
            · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
            · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hce]
          dsimp only [ψ, φ, proj2, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul, LinearMap.proj_apply]
          change TensorProduct.rid ℚ ℂ
            (LinearMap.baseChange ℂ _
              ((c₁ * c₂) ⊗ₜ[ℚ] (e4.symm _ (2 : Fin 5)))) = _
          rw [heq_single, Pi.single_eq_same]
          change ((b.coord i₀ u₁ * b.coord i₀ u₂ : ℚ) • (c₁ * c₂)) =
            ((b.coord i₀ u₁) • c₁) * ((b.coord i₀ u₂) • c₂)
          rw [Rat.smul_def, Rat.smul_def, Rat.smul_def, Rat.cast_mul]; ring
    intro h0
    have h1 := congrArg ψ h0
    dsimp only [z] at h1
    rw [map_zero, hψ_ext] at h1
    have h2 : TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i₀) ω) = 0 :=
      mul_self_eq_zero.mp h1
    exact hi₀ ((TensorProduct.rid ℚ ℂ).injective (by rwa [map_zero]))
  intro hbot
  have hmem_bot : z ∈ (⊥ : Submodule ℂ (Complexification
      (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
        (toSpecC := fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u})
        4).carrier)) := hbot ▸ hz_mem
  exact hz_ne ((Submodule.mem_bot ℂ).mp hmem_bot)

/-- Helper: transport `¬ HasCohomologicalDiagonalDecomposition` along dimension equality `a = b`. -/
private lemma not_diagDecomp_cast_dim {X : Scheme.{u}} {a b : ℕ} (hab : a = b)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension a toSpecX] [SmoothOfRelativeDimension b toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (h : ¬ HasCohomologicalDiagonalDecomposition (d := a) toSpecX) :
    ¬ HasCohomologicalDiagonalDecomposition (d := b) toSpecX := by
  subst hab; exact h

/-- **CONCRETE ZERO-ASSUMPTION 4-FOLD REFUTATION OF DIAGONAL DECOMPOSITION
(`fermatQuartic_selfProd_not_cohomologicalDiagonalDecomposition`)**:
On `X₄² × X₄²`, `HasCohomologicalDiagonalDecomposition` is **PROVABLY FALSE!** -/
theorem fermatQuartic_selfProd_not_cohomologicalDiagonalDecomposition :
    letI : SmoothOfRelativeDimension 4
        (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    ¬ HasCohomologicalDiagonalDecomposition (d := 4)
      (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}) :=
  @not_diagDecomp_cast_dim _ (2 + 2) 4 rfl _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _
    (not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := 2 + 2)
      (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u})
      fermatQuartic_selfProd_hodgePiece_4_0_ne_bot.{u})

/-- **CONCRETE ZERO-ASSUMPTION NON-ZERO ALGEBRAIC TRANSCENDENTAL HODGE CLASS WITNESS
(`fermatQuartic_selfProd_transcendental_diagonal_algebraic_ne_zero`)**:
On the self-product `X₄² × X₄²` of the Fermat quartic K3 surface:
1. `T(X₄²) ≠ ⊥` (non-zero transcendental K3 cohomology),
2. `[Δ_{X₄²}]_tr ≠ 0`,
3. `[Δ_{X₄²}]_tr ∈ (T(X₄²) ⊠ T(X₄²)) ∩ Hdg²(X₄² × X₄²)`,
4. `[Δ_{X₄²}]_tr ∈ Alg²(X₄² × X₄²)`! -/
theorem fermatQuartic_selfProd_transcendental_diagonal_algebraic_ne_zero :
    let S := fermatQuarticToSpecC.{u}
    let δtr := surfaceProdTranscendentalProj S S (diagonalClass (d := 2) S)
    surfaceTranscendentalSubspace S ≠ ⊥ ∧
    δtr ≠ 0 ∧
    δtr ∈ surfaceProdTranscendentalHodge S S ∧
    δtr ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC S S) 2 := by
  have hT : surfaceTranscendentalSubspace fermatQuarticToSpecC.{u} ≠ ⊥ :=
    surface_transcendental_ne_bot_of_hodgePiece_2_0_ne_bot fermatQuarticToSpecC.{u}
      fermatQuartic_hodgePiece_2_0_ne_bot.{u}
  have hne : surfaceProdTranscendentalProj fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}
      (diagonalClass (d := 2) fermatQuarticToSpecC.{u}) ≠ 0 :=
    transcendental_diagonal_ne_zero_of_transcendental_ne_bot fermatQuarticToSpecC.{u} hT
  have hdiag_alg : cohomCast (rfl : 2 * 2 = 4)
      (diagonalClass (d := 2) fermatQuarticToSpecC.{u}) ∈
      canonicalAlgebraicClasses (2 + 2)
        (fiberProdToSpecC fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u}) 2 :=
    sp_alg2_cast_4 (diagonalClass_mem_canonicalAlgebraicClasses (d := 2) fermatQuarticToSpecC.{u})
  have hpart := transcendental_part_mem_algebraic_and_coniveauOne
    fermatQuarticToSpecC.{u} fermatQuarticToSpecC.{u} hdiag_alg
  exact ⟨hT, hne, hpart.1, hpart.2.1⟩

end ConcreteFermatQuarticSelfProductWitnesses

end HodgeConjecture.Research
