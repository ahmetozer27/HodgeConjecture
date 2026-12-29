/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.ProjProductAllDimClayHodge

/-!
# Phase 44B-2: Dominant Transfer, Manin Blowup Formula, and Birational 4-Fold Closure

This module, **without defining any new `structure`** (`0 structure`, `0 sorry`, `0 axiom`,
`0 opaque`), proves directly on the official zero-free-field `SatisfiesClayHodgeConjecture` target
dominant morphism transfer, general coniveau-`c` preservation, the Manin blowup cohomology law, and
birational 4-fold closure via finite chains of smooth blowups/blowdowns:

1. **Section 1 — Clay Hodge and General Coniveau Transfer Under Dominant Morphisms**:
   - `gysinPushforward_pullback_eq_smul_of_dominant`: For every `f : X^d ⟶ Y^d` satisfying
     `f_*(1_X) = deg • 1_Y`, we have `f_*(f^* α) = deg • α` (`∀ p ≤ d`).
   - `satisfiesClayHodgeConjectureAt_of_dominated` and `satisfiesClayHodgeConjecture_of_dominated`:
     For ALL dimensions `d`, ALL codimensions `p`, and `deg ≠ 0`, Clay HC on `X` → Clay HC on `Y`!
   - `smoothConiveauSubspace_pushforward_le`, `smoothConiveauSubspace_le_of_dominated`, and
     `smoothConiveauSubspace_eq_top_of_dominated`: For ALL `c, d, p`, `N^c_sm H^{2p}` is preserved
     under dominant morphisms!
2. **Section 2 — Manin Blowup Cohomology and 4-Fold Bidirectional Blowup Invariance**:
   - `HasManinBlowupCohomology` (`Prop`): `π_*(1_X̃) = 1_X` and for every `p ≤ d`,
     `α - π^*(π_* α) ∈ smoothConiveauSubspace 1 d p toSpecXt` (exceptional divisor support).
   - `clayHodge_blowup_forward`: In ALL dimensions `d`, the direction `X̃ → X` transfers **100% unconditionally**.
   - `fourfold_clayHodge_blowup_backward` and `fourfold_clayHodge_blowup_iff`: For `d = 4`, via Phase
     43B's `hodgeClasses_mem_algebraic_of_mem_smoothConiveau` engine, under the pullback condition,
     bidirectional `SatisfiesClayHodgeConjecture 4 X̃ ↔ SatisfiesClayHodgeConjecture 4 X`!
3. **Section 3 — Finite Smooth Blowup Chain (`SmoothBlowupChain4`) and Birational Closure**:
   - `SmoothBlowupChain4` (`Prop`): Finite zigzag chain of blowups/blowdowns between smooth 4-folds.
   - `fourfold_clayHodge_of_smoothBlowupChain4` and
     `fourfold_clayHodge_of_birational_chain_to_uniruled`: **EVERY** smooth projective 4-fold
     connected by a finite blowup/blowdown chain to any 4-fold dominated by `B^{d_B} × ℙ^{4 - d_B}` (`d_B ≤ 3`)
     satisfies the full official `SatisfiesClayHodgeConjecture 4`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Statement HodgeConjecture.Cohomology HodgeConjecture.Cycles
open CategoryTheory AlgebraicGeometry

universe u

-- === SECTION 1: Clay Hodge and General Coniveau Transfer Under Dominant Morphisms ===

section DominantTransferAndConiveau

/-- **DOMINANT PUSH–PULL IDENTITY (`gysinPushforward_pullback_eq_smul_of_dominant`)**:
If a morphism `f : X^d ⟶ Y^d` satisfies `f_*(1_X) = deg • 1_Y`, then for all `p ≤ d` and all
`α ∈ H^{2p}(Y, ℚ)`, the identity `f_*(f^* α) = deg • α` holds. -/
theorem gysinPushforward_pullback_eq_smul_of_dominant {X Y : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (deg : ℚ)
    (hdom : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    {p : ℕ} (hp : p ≤ d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p)) :
    smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α) =
      deg • α := by
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := d) (d₂ := d)
    (k₁ := 0) (k₂ := 0) (m := 2 * p) f hf (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) α
  rw [hdom, map_smul, LinearMap.smul_apply] at hproj
  have h1 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecY)) (2 * p) α
  have h2 := congrArg (cohomCast (by omega : 0 + 2 * p = 2 * p)) hproj
  rw [map_smul, h1] at h2
  have hpush_eq : cohomCast (by omega : 0 + 2 * p = 2 * p)
      (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (by omega) (by omega) rfl
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 0 (2 * p)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
          (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α))) =
      smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α) := by
    have hu := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecX)) (2 * p)
      (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α)
    have hback : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 0 (2 * p)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α) =
        cohomCast (by omega : 2 * p = 0 + 2 * p)
          (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α) := by
      have h3 := congrArg (cohomCast (by omega : 2 * p = 0 + 2 * p)) hu
      rw [cohomCast_comp] at h3
      exact h3
    rw [hback]
    have hcast_g : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * d) (hb : b ≤ 2 * d)
        (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        cohomCast hab.symm (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d)
          f hf hb hb rfl (cohomCast hab x)) =
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf ha ha rfl x := by
      rintro a _ rfl ha hb x; rfl
    exact hcast_g (by omega : 2 * p = 0 + 2 * p) _ _ _
  rwa [hpush_eq] at h2

/-- **SINGLE-CODIMENSION CLAY HODGE TRANSFER UNDER DOMINANT MORPHISMS
(`satisfiesClayHodgeConjectureAt_of_dominated`)**:
For all `d, p : ℕ` and every `f : X^d ⟶ Y^d` satisfying `f_*(1_X) = deg • 1_Y` (`deg ≠ 0`),
if Clay HC holds on `X` in codimension `p`, then it also holds on `Y`. -/
theorem satisfiesClayHodgeConjectureAt_of_dominated {X Y : Scheme.{u}} {d p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    (hX : SatisfiesClayHodgeConjectureAt d toSpecX p) :
    SatisfiesClayHodgeConjectureAt d toSpecY p := by
  intro α hα
  let α0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p) := α
  by_cases hp : p ≤ d
  · have hpb_alg : smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α0 ∈
        canonicalAlgebraicClasses d toSpecX p :=
      hX _ (smoothProjective_pullback_mem_hodgeClasses (d₁ := d) (d₂ := d) f hf p hα)
    have hpush_alg := smoothProjective_blowup_preserves_canonicalAlgebraicClasses
      (d := d) (q := p) f hf hp hpb_alg
    have heq := gysinPushforward_pullback_eq_smul_of_dominant f hf deg hdom hp α0
    rw [heq] at hpush_alg
    have hinv := Submodule.smul_mem _ deg⁻¹ hpush_alg
    have hinv_eq : deg⁻¹ • (deg • α0) = α0 := inv_smul_smul₀ hdeg α0
    rwa [hinv_eq] at hinv
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecY (by omega) α0 hα

/-- **FULL CLAY HODGE TRANSFER UNDER DOMINANT MORPHISMS
(`satisfiesClayHodgeConjecture_of_dominated`)**:
For all `d : ℕ` and `f_*(1_X) = deg • 1_Y` (`deg ≠ 0`),
`SatisfiesClayHodgeConjecture d toSpecX → SatisfiesClayHodgeConjecture d toSpecY`. -/
theorem satisfiesClayHodgeConjecture_of_dominated {X Y : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    (hX : SatisfiesClayHodgeConjecture d toSpecX) :
    SatisfiesClayHodgeConjecture d toSpecY :=
  fun p ↦ satisfiesClayHodgeConjectureAt_of_dominated f hf deg hdeg hdom (hX p)

/-- **CONIVEAU PRESERVATION UNDER GYSIN PUSHFORWARD (`smoothConiveauSubspace_pushforward_le`)**:
For every equidimensional morphism `f : X^d ⟶ Y^d` and all `c, p : ℕ` (`p ≤ d`),
`f_*(N^c_sm H^{2p}(X)) ≤ N^c_sm H^{2p}(Y)`. -/
theorem smoothConiveauSubspace_pushforward_le {X Y : Scheme.{u}} {c d p : ℕ} (hp : p ≤ d)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hβ : β ∈ smoothConiveauSubspace c d p toSpecX) :
    smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl β ∈
      smoothConiveauSubspace c d p toSpecY := by
  have hmap := Submodule.apply_mem_span_image_of_mem_span
    (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
      (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl) hβ
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨_, ⟨Z, d_Z, toSpecZ, _, _, g, hg, hdrop, hcod, hpd, γ, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨Z, d_Z, toSpecZ, inferInstance, inferInstance,
    g ≫ f, by rw [Category.assoc, hf, hg], hdrop, hcod, hpd, γ, ?_⟩
  exact smoothProjective_gysinPushforward_comp (d₁ := d_Z) (d₂ := d) (d₃ := d)
    (k₁ := 2 * (p - (d - d_Z))) (k₂ := 2 * p) (k₃ := 2 * p)
    g hg f hf (by rw [Category.assoc, hf, hg])
    (by omega) (by omega) (by omega) (by omega) rfl γ

/-- **HODGE CONIVEAU TRANSFER UNDER DOMINANT MORPHISMS
(`smoothConiveauSubspace_le_of_dominated`)**:
For all `c, d, p : ℕ` and `f_*(1_X) = deg • 1_Y` (`deg ≠ 0`):
`Hdg^p(X) ≤ N^c_sm H^{2p}(X) → Hdg^p(Y) ≤ N^c_sm H^{2p}(Y)`! -/
theorem smoothConiveauSubspace_le_of_dominated {X Y : Scheme.{u}} {c d p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    (hX : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c d p toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecY) p).hodgeClasses ≤ smoothConiveauSubspace c d p toSpecY := by
  intro α hα
  let α0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p) := α
  by_cases hp : p ≤ d
  · have hpb_con : smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α0 ∈
        smoothConiveauSubspace c d p toSpecX :=
      hX (smoothProjective_pullback_mem_hodgeClasses (d₁ := d) (d₂ := d) f hf p hα)
    have hpush := smoothConiveauSubspace_pushforward_le hp f hf hpb_con
    rw [gysinPushforward_pullback_eq_smul_of_dominant f hf deg hdom hp α0] at hpush
    have hinv := Submodule.smul_mem _ deg⁻¹ hpush
    have hinv_eq : deg⁻¹ • (deg • α0) = α0 := inv_smul_smul₀ hdeg α0
    rwa [hinv_eq] at hinv
  · have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p)) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d)
        (toSpecC := toSpecY) (by omega)
    change α0 ∈ smoothConiveauSubspace c d p toSpecY
    rw [Subsingleton.elim α0 0]
    exact Submodule.zero_mem _

/-- **FULL CONIVEAU TRANSFER UNDER A DOMINANT MORPHISM
(`smoothConiveauSubspace_eq_top_of_dominated`)**:
For all `c, d, p : ℕ`, `N^c_sm H^{2p}(X) = ⊤ → N^c_sm H^{2p}(Y) = ⊤`! -/
theorem smoothConiveauSubspace_eq_top_of_dominated {X Y : Scheme.{u}} {c d p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    (hX : smoothConiveauSubspace c d p toSpecX = ⊤) :
    smoothConiveauSubspace c d p toSpecY = ⊤ := by
  rw [eq_top_iff]; intro α _
  by_cases hp : p ≤ d
  · have hpb : smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α ∈
        smoothConiveauSubspace c d p toSpecX := by rw [hX]; trivial
    have hpush := smoothConiveauSubspace_pushforward_le hp f hf hpb
    rw [gysinPushforward_pullback_eq_smul_of_dominant f hf deg hdom hp α] at hpush
    have hinv := Submodule.smul_mem _ deg⁻¹ hpush
    have hinv_eq : deg⁻¹ • (deg • α) = α := inv_smul_smul₀ hdeg α
    rwa [hinv_eq] at hinv
  · have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p)) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d)
        (toSpecC := toSpecY) (by omega)
    rw [Subsingleton.elim α 0]
    exact Submodule.zero_mem _

end DominantTransferAndConiveau

-- === SECTION 2: Manin Blowup Cohomology and 4-Fold Two-Way Invariance ===

section ManinBlowupInvariance

/-- **MANIN BLOWUP COHOMOLOGY CONDITION (`HasManinBlowupCohomology`)**:
For a morphism `π : X̃ ⟶ X` between smooth projective `d`-folds:
1. Degree-1 birationality: `π_*(1_X̃) = 1_X`,
2. Exceptional divisor coniveau-1 support: For all `p ≤ d` and all `α ∈ H^{2p}(X̃, ℚ)`,
   `α - π^*(π_* α) ∈ N^1_sm H^{2p}(X̃, ℚ)`. -/
def HasManinBlowupCohomology {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt) : Prop :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXt))) =
    rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) ∧
  ∀ (p : ℕ) (hp : p ≤ d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p)),
    α - smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p)
        (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
          (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl α) ∈
      smoothConiveauSubspace 1 d p toSpecXt

/-- **FORWARD BLOWUP TRANSFER IN ALL DIMENSIONS (`clayHodge_blowup_forward`)**:
If `π : X̃^d ⟶ X^d` satisfies the Manin blowup condition for any dimension `d : ℕ`,
then `SatisfiesClayHodgeConjecture d toSpecXt → SatisfiesClayHodgeConjecture d toSpecX` holds unconditionally! -/
theorem clayHodge_blowup_forward {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := d) π hπ)
    (hXt : SatisfiesClayHodgeConjecture d toSpecXt) :
    SatisfiesClayHodgeConjecture d toSpecX :=
  satisfiesClayHodgeConjecture_of_dominated π hπ 1 one_ne_zero (by simpa using hManin.1) hXt

/-- Helper lemma: for `d = 4, p = 2`, every `γ ∈ Hdg²(X⁴) ∩ N¹_sm H⁴(X⁴)` is unconditionally algebraic. -/
private lemma fourfold_hodge_mem_algebraic_of_coniveauOne {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses)
    (hγ_con : γ ∈ smoothConiveauSubspace 1 4 2 toSpecX) :
    γ ∈ canonicalAlgebraicClasses 4 toSpecX 2 :=
  hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := 1) (d := 4) (p := 2) toSpecX
    (fun Y d_Y toSpecY _ _ hdrop hcod hpd ↦ by
      have hq : 2 - (4 - d_Y) = 0 ∨ 2 - (4 - d_Y) = 1 := by omega
      rcases hq with h0 | h1
      · rw [h0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
      · rw [h1]; exact clay_lefschetz_one_one_unconditional d_Y toSpecY)
    hγ_hdg hγ_con

/-- **4-FOLD BACKWARD BLOWUP INVARIANCE (`fourfold_clayHodge_blowup_backward`)**:
Under a 4-fold blowup `π : X̃⁴ ⟶ X⁴` satisfying the Manin blowup condition, if the pullbacks
of algebraic classes on the base lie in `Alg²(X̃) ⊔ N¹_sm H⁴(X̃)` (special case:
`π^*(Alg²(X)) ≤ Alg²(X̃)` or `π^*(Alg²(X)) ≤ N¹_sm H⁴(X̃)`):
`SatisfiesClayHodgeConjecture 4 toSpecX → SatisfiesClayHodgeConjecture 4 toSpecXt`! -/
theorem fourfold_clayHodge_blowup_backward {Xt X : Scheme.{u}}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := 4) π hπ)
    (hPull : ∀ β ∈ canonicalAlgebraicClasses 4 toSpecX 2,
      smoothProjective_pullback (d₁ := 4) (d₂ := 4) π hπ 4 β ∈
        canonicalAlgebraicClasses 4 toSpecXt 2 ⊔ smoothConiveauSubspace 1 4 2 toSpecXt)
    (hX : SatisfiesClayHodgeConjecture 4 toSpecX) :
    SatisfiesClayHodgeConjecture 4 toSpecXt := by
  intro p
  by_cases hp0 : p = 0
  · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional 4 toSpecXt
  by_cases hp1 : p = 1
  · subst hp1; exact clay_lefschetz_one_one_unconditional 4 toSpecXt
  by_cases hp2 : p = 2
  · subst hp2
    intro α hα
    let α0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) 4 := α
    let β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4 :=
      smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) π hπ
        (by omega : 4 ≤ 2 * 4) (by omega : 4 ≤ 2 * 4) rfl α0
    have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecX) 2).hodgeClasses :=
      smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 4) (d₂ := 4)
        (p₁ := 2) (p₂ := 2) π hπ (by omega) (by omega) rfl hα
    have hβ_alg : β ∈ canonicalAlgebraicClasses 4 toSpecX 2 := hX 2 β hβ_hdg
    let pbβ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) 4 :=
      smoothProjective_pullback (d₁ := 4) (d₂ := 4) π hπ 4 β
    have hpbβ_hdg : pbβ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecXt) 2).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := 4) (d₂ := 4) π hπ 2 hβ_hdg
    have hpbβ_alg : pbβ ∈ canonicalAlgebraicClasses 4 toSpecXt 2 := by
      rcases Submodule.mem_sup.mp (hPull β hβ_alg) with ⟨γ_alg, hγ_alg, γ_con, hγ_con, hsum⟩
      have hγ_alg_hdg : γ_alg ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := toSpecXt) 2).hodgeClasses :=
        canonicalAlgebraicClasses_le_hodgeClasses 4 toSpecXt 2 hγ_alg
      have hγ_con_eq : γ_con = pbβ - γ_alg := by
        have h1 : γ_alg + γ_con = pbβ := hsum
        exact eq_sub_of_add_eq' h1
      have hγ_con_hdg : γ_con ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := toSpecXt) 2).hodgeClasses := by
        rw [hγ_con_eq]
        exact Submodule.sub_mem _ hpbβ_hdg hγ_alg_hdg
      have hγ_con_alg : γ_con ∈ canonicalAlgebraicClasses 4 toSpecXt 2 :=
        fourfold_hodge_mem_algebraic_of_coniveauOne hγ_con_hdg hγ_con
      dsimp only [pbβ]
      rw [← hsum]
      exact Submodule.add_mem _ hγ_alg hγ_con_alg
    have hexc_con : α0 - pbβ ∈ smoothConiveauSubspace 1 4 2 toSpecXt :=
      hManin.2 2 (by omega) α0
    have hexc_hdg : α0 - pbβ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecXt) 2).hodgeClasses :=
      Submodule.sub_mem _ hα hpbβ_hdg
    have hexc_alg : α0 - pbβ ∈ canonicalAlgebraicClasses 4 toSpecXt 2 :=
      fourfold_hodge_mem_algebraic_of_coniveauOne hexc_hdg hexc_con
    have hα_eq : α0 = (α0 - pbβ) + pbβ := (sub_add_cancel α0 pbβ).symm
    change α0 ∈ canonicalAlgebraicClasses 4 toSpecXt 2
    rw [hα_eq]
    exact Submodule.add_mem _ hexc_alg hpbβ_alg
  by_cases hp3 : p = 3
  · subst hp3; exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 4 toSpecXt (by omega)
  by_cases hp4 : p = 4
  · subst hp4; exact satisfiesClayHodgeConjectureAt_dim 4 toSpecXt
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim 4 toSpecXt (by omega)

/-- **4-FOLD TWO-WAY BLOWUP EQUIVALENCE (`fourfold_clayHodge_blowup_iff`)**:
`SatisfiesClayHodgeConjecture 4 toSpecXt ↔ SatisfiesClayHodgeConjecture 4 toSpecX`! -/
theorem fourfold_clayHodge_blowup_iff {Xt X : Scheme.{u}}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := 4) π hπ)
    (hPull : ∀ β ∈ canonicalAlgebraicClasses 4 toSpecX 2,
      smoothProjective_pullback (d₁ := 4) (d₂ := 4) π hπ 4 β ∈
        canonicalAlgebraicClasses 4 toSpecXt 2 ⊔ smoothConiveauSubspace 1 4 2 toSpecXt) :
    SatisfiesClayHodgeConjecture 4 toSpecXt ↔ SatisfiesClayHodgeConjecture 4 toSpecX :=
  ⟨clayHodge_blowup_forward π hπ hManin,
   fourfold_clayHodge_blowup_backward π hπ hManin hPull⟩

end ManinBlowupInvariance

-- === SECTION 3: Finite Smooth Blowup Chain and Birational 4-Fold Closure ===

section BirationalFourfoldChain

/-- **FINITE SMOOTH 4-FOLD BLOWUP/BLOWDOWN CHAIN (`SmoothBlowupChain4`)**:
Inductive birational zigzag relation (`Prop`) connecting two smooth projective 4-folds via finitely many
Manin blowups (`blowup`) and blowdowns (`blowdown`). -/
inductive SmoothBlowupChain4 :
    ∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
      (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY], Prop
  | refl (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
      SmoothBlowupChain4 X toSpecX X toSpecX
  | blowdown {Xt X Y : Scheme.{u}}
      {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
      {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
      [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY]
      (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
      (hManin : HasManinBlowupCohomology (d := 4) π hπ)
      (hPull : ∀ β ∈ canonicalAlgebraicClasses 4 toSpecX 2,
        smoothProjective_pullback (d₁ := 4) (d₂ := 4) π hπ 4 β ∈
          canonicalAlgebraicClasses 4 toSpecXt 2 ⊔ smoothConiveauSubspace 1 4 2 toSpecXt) :
      SmoothBlowupChain4 X toSpecX Y toSpecY →
      SmoothBlowupChain4 Xt toSpecXt Y toSpecY
  | blowup {Xt X Y : Scheme.{u}}
      {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
      {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
      [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY]
      (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
      (hManin : HasManinBlowupCohomology (d := 4) π hπ) :
      SmoothBlowupChain4 Xt toSpecXt Y toSpecY →
      SmoothBlowupChain4 X toSpecX Y toSpecY

/-- **4-FOLD CLAY HODGE TRANSFER ALONG A FINITE CHAIN
(`fourfold_clayHodge_of_smoothBlowupChain4`)**:
If `SmoothBlowupChain4 X Y` holds and the target `Y` satisfies the full `SatisfiesClayHodgeConjecture 4`,
then the initial 4-fold `X` also satisfies the full `SatisfiesClayHodgeConjecture 4`! -/
theorem fourfold_clayHodge_of_smoothBlowupChain4 {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY]
    (hChain : SmoothBlowupChain4 X toSpecX Y toSpecY)
    (hY : SatisfiesClayHodgeConjecture 4 toSpecY) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  induction hChain with
  | refl _ _ => exact hY
  | blowdown π hπ hManin hPull _ ih =>
    exact fourfold_clayHodge_blowup_backward π hπ hManin hPull (ih hY)
  | blowup π hπ hManin _ ih =>
    exact clayHodge_blowup_forward π hπ hManin (ih hY)

/-- **BIRATIONAL UNIRULED 4-FOLD CLAY HODGE CLOSURE
(`fourfold_clayHodge_of_birational_chain_to_uniruled`)**:
**EVERY** smooth projective 4-fold `X` connected by a finite smooth blowup/blowdown zigzag chain
(`SmoothBlowupChain4 X Y`) to any 4-fold `Y` dominated by `B^{d_B} × ℙ^r` (`d_B ≤ 3`, `d_B + r = 4`)
satisfies the full formal `SatisfiesClayHodgeConjecture 4 toSpecX`! -/
theorem fourfold_clayHodge_of_birational_chain_to_uniruled
    {X Y B : Scheme.{u}} {d_B r : ℕ} (hd : d_B ≤ 3) (hdim : d_B + r = 4)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension d_B toSpecB] [IsProjectiveOverSpecC toSpecB]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} r) ⟶ Y)
    (hh : h ≫ toSpecY = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension (d_B + r) toSpecY := hdim.symm ▸ inferInstance
      smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B + r) h hh
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r))))) =
        deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    (hChain : SmoothBlowupChain4 X toSpecX Y toSpecY) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  have hY : SatisfiesClayHodgeConjecture 4 toSpecY := by
    let _ : SmoothOfRelativeDimension (d_B + r) toSpecY := hdim.symm ▸ inferInstance
    have hY' : SatisfiesClayHodgeConjecture (d_B + r) toSpecY :=
      dominated_by_prod_projSpace_clayHodge_of_dim_le_three hd h hh deg hdeg hdom
    have hcast : ∀ {a b : ℕ} (hab : a = b)
        [SmoothOfRelativeDimension a toSpecY] [SmoothOfRelativeDimension b toSpecY],
        SatisfiesClayHodgeConjecture a toSpecY → SatisfiesClayHodgeConjecture b toSpecY := by
      rintro a _ rfl _ _ h; exact h
    exact hcast hdim hY'
  exact fourfold_clayHodge_of_smoothBlowupChain4 hChain hY

end BirationalFourfoldChain

end HodgeConjecture.Research
