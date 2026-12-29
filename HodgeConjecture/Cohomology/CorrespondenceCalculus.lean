/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.PrimitiveIndexAndBertiniReduction
public import HodgeConjecture.Cohomology.ProductFubiniTrace

/-!
# Phase 27B-2: Master Even-Dimensional Middle-Codimension Equivalence & Correspondence Calculus

This module delivers two foundational, zero-free-field pillars of the general Hodge Conjecture
highway on smooth complex projective varieties over `Spec ℂ`:

1. **Master General Equivalence (`SECTION 1`)**:
   - Defines `EvenDimMiddleHodgeConjecture.{u}`: the Clay Hodge Conjecture restricted solely to
     **even-dimensional** smooth complex projective varieties `X^{2m}` in **middle codimension `m`**
     with `m ≥ 2` (`d = 4, p = 2`, `d = 6, p = 3`, `d = 8, p = 4`, ...).
   - Proves **`satisfiesClayHodgeConjectureAt_of_le_half_dim_of_evenMiddle`** (lower-half `2p ≤ d`
     reduction via `X × ℙ^{d - 2p}`, `projSpace_exists_unitTrace_algebraicPointClass`,
     `smoothProjective_prodFst_gysinPushforward_cup_snd`, and
     `smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses`).
   - Combines with Phase 27A (`satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle`) and
     unconditional `d ≤ 3` Hodge to establish the **EXACT MASTER EQUIVALENCE**:
     **`clayMillennium_iff_evenDim_middleCodim`**:
     `ClayMillenniumHodgeConjecture.{u} ↔ EvenDimMiddleHodgeConjecture.{u}`!
2. **Pullback & Gysin Pushforward Functoriality (`SECTION 2`)**:
   - Proves `smoothProjective_pullback_id`, `smoothProjective_pullback_comp`,
     `smoothProjective_gysinPushforward_id`, and `smoothProjective_gysinPushforward_comp`
     (`(f ≫ g)_* = g_* ∘ f_*`).
3. **Canonical Correspondence Calculus on `X ×_{Spec ℂ} X` (`SECTION 3`)**:
   - Defines `correspondenceAction Γ α := (π₂)_*(π₁^* α ⌣ Γ)` and
     `diagonalClass X := (Δ_X)_*(1_X) ∈ Alg^d(X × X)`.
   - Proves **`diagonalClass_correspondenceAction_eq_id`** (`[Δ_X]_* = id`),
     `correspondenceAction_poincare_pairing`, `correspondenceAction_mem_hodgeClasses`, and
     the Künneth-free **Rank-1 External Product Action**
     **`externalProdClass_correspondenceAction`**: `(u ⊠ v)_*(α) = ⟨α, u⟩_X • v`!
4. **Left- & Right-Supported Gysin Correspondences (`SECTION 4`)**:
   - Defines `leftGysinCorr (f : Z ⟶ X) Γ̃ := (f × id_X)_*(Γ̃)` and
     `rightGysinCorr (g : W ⟶ X) Γ̃ := (id_X × g)_*(Γ̃)`.
   - Proves both the rational and complexified vanishing/factoring laws:
     - `leftGysinCorr_action_eq_zero_of_pullback_eq_zero` (`f^* α = 0 → ((f × id)_* Γ̃)_* α = 0`),
     - `rightGysinCorr_action_eq_gysin_pushforward`
       (`((id × g)_* Γ̃)_* α = g_*((π_W)_*(π_X^* α ⌣ Γ̃))`),
     - `rightGysinCorr_action_ortho_of_pullback_eq_zero`
       (`g^* β = 0 → ⟨((id × g)_* Γ̃)_* α, β⟩_X = 0`),
     - Complexified counterparts `leftGysinCorr_baseChange_pairing_eq_zero` and
       `rightGysinCorr_baseChange_pairing_eq_zero` for the `H^{d, 0}` obstruction theorem!
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: General Master Equivalence (Clay Millennium ↔ Even-Dimensional Middle Codimension) ===

section MasterEvenDimMiddleEquivalence

/-- **Even-Dimensional Middle-Codimension Clay Hodge Conjecture**:
the restriction of the full Clay Millennium Hodge Conjecture to smooth complex projective varieties
of **even dimension `2m ≥ 4`** (`m ≥ 2`) and **middle codimension `p = m`**. -/
def EvenDimMiddleHodgeConjecture : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX],
      SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m

/-- **LOWER-HALF REDUCTION VIA `X × ℙ^{d - 2p}`**:
For ANY smooth complex projective variety `X^d / Spec ℂ` and ANY `p` with `2 * p ≤ d`, if the
even-dimensional middle-codimension Hodge Conjecture holds in dimension `2 * (d - p)` (with
codimension `d - p`), then `SatisfiesClayHodgeConjectureAt d toSpecX p` holds unconditionally! -/
theorem satisfiesClayHodgeConjectureAt_of_le_half_dim_of_evenMiddle {X : Scheme.{u}} {d p : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hle : 2 * p ≤ d)
    (hMid : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * (d - p)) toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt (2 * (d - p)) toSpecW (d - p)) :
    SatisfiesClayHodgeConjectureAt d toSpecX p := by
  let r : ℕ := d - 2 * p
  let m : ℕ := d - p
  have hdim_eq : d + r = 2 * m := by omega
  have hcodim_eq : p + r = m := by omega
  let toSpecP := projSpaceToSpecC.{u} r
  let Z := fiberProdSpecComplex toSpecX toSpecP
  let toSpecZ := fiberProdToSpecC toSpecX toSpecP
  have hsmZ_2m : SmoothOfRelativeDimension (2 * m) toSpecZ := by
    have hsmZ : SmoothOfRelativeDimension (d + r) toSpecZ := inferInstance
    exact hdim_eq ▸ hsmZ
  have hMidZ : SatisfiesClayHodgeConjectureAt (d + r) toSpecZ m := by
    have haux : ∀ {a : ℕ} (ha : a = 2 * m) [SmoothOfRelativeDimension a toSpecZ],
        SatisfiesClayHodgeConjectureAt a toSpecZ m := by
      rintro _ rfl _; exact hMid Z toSpecZ
    exact haux hdim_eq
  obtain ⟨τ, hτ_alg, hτ_tr⟩ := projSpace_exists_unitTrace_algebraicPointClass.{u} r
  have hτ_hdg : τ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := r)
      (toSpecC := toSpecP) r).hodgeClasses :=
    canonicalAlgebraicClasses_le_hodgeClasses r toSpecP r hτ_alg
  rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  apply le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecX p)
  intro α hα
  let π₁ := fiberProdFst toSpecX toSpecP
  let π₂ := fiberProdSnd toSpecX toSpecP
  have hπ₁ := fiberProdFst_comm toSpecX toSpecP
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecP
  have hα_pb : smoothProjective_pullback (d₁ := d + r) (d₂ := d) π₁ hπ₁ (2 * p) α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d + r)
        (toSpecC := toSpecZ) p).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := d + r) (d₂ := d) π₁ hπ₁ p hα
  have hτ_pb : smoothProjective_pullback (d₁ := d + r) (d₂ := r) π₂ hπ₂ (2 * r) τ ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d + r)
        (toSpecC := toSpecZ) r).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := d + r) (d₂ := r) π₂ hπ₂ r hτ_hdg
  let β_raw : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * p + 2 * r) :=
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * p) (2 * r)
      (smoothProjective_pullback (d₁ := d + r) (d₂ := d) π₁ hπ₁ (2 * p) α)
      (smoothProjective_pullback (d₁ := d + r) (d₂ := r) π₂ hπ₂ (2 * r) τ)
  let β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * m) :=
    cohomCast (by omega : 2 * p + 2 * r = 2 * m) β_raw
  have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d + r)
      (toSpecC := toSpecZ) m).hodgeClasses := by
    have hcup := smoothProjective_hodgeClasses_cup_mem (d := d + r) (toSpecC := toSpecZ)
      hα_pb hτ_pb
    have haux : ∀ {a : ℕ} (ha : a = m)
        (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * a)),
        v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d + r)
          (toSpecC := toSpecZ) a).hodgeClasses →
        cohomCast (by omega : 2 * a = 2 * m) v ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := d + r)
            (toSpecC := toSpecZ) m).hodgeClasses := by
      rintro _ rfl v hv; exact hv
    have hcast_eq : cohomCast (by omega : 2 * (p + r) = 2 * m)
        (cohomCast (by omega : 2 * p + 2 * r = 2 * (p + r)) β_raw) = β := by
      rw [cohomCast_comp]
    rw [← hcast_eq]
    exact haux hcodim_eq _ hcup
  have hβ_alg : β ∈ canonicalAlgebraicClasses (d + r) toSpecZ m := by
    rw [(satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq (d + r) toSpecZ m).mp hMidZ]
    exact hβ_hdg
  have hpush_alg := smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses
    (d_Y := d + r) (d_X := d) (q := m) π₁ hπ₁ (by omega) (by omega) (by omega) hβ_alg
  have hsub_eq : m - (d + r - d) = p := by omega
  have hpush_alg' : smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁
      (by omega : 2 * m ≤ 2 * (d + r)) (by omega : 2 * p ≤ 2 * d) (by omega) β ∈
      canonicalAlgebraicClasses d toSpecX p := by
    have haux : ∀ {a : ℕ} (ha : a = p) (ha_le : 2 * a ≤ 2 * d)
        (hd : 2 * (d + r) - 2 * m = 2 * d - 2 * a),
        smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁
            (by omega : 2 * m ≤ 2 * (d + r)) ha_le hd β ∈
          canonicalAlgebraicClasses d toSpecX a →
        smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁
            (by omega : 2 * m ≤ 2 * (d + r)) (by omega : 2 * p ≤ 2 * d) (by omega) β ∈
          canonicalAlgebraicClasses d toSpecX p := by
      rintro _ rfl ha_le hd h; exact h
    exact haux hsub_eq _ _ hpush_alg
  have hpush_eq : smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁
      (by omega : 2 * m ≤ 2 * (d + r)) (by omega : 2 * p ≤ 2 * d) (by omega) β = α := by
    have hcast_in : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d + r)) (hb : b ≤ 2 * (d + r))
        (hda : 2 * (d + r) - a = 2 * d - 2 * p) (hdb : 2 * (d + r) - b = 2 * d - 2 * p)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a),
        smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁ hb
            (by omega : 2 * p ≤ 2 * d) hdb (cohomCast hab u) =
          smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁ ha
            (by omega : 2 * p ≤ 2 * d) hda u := by
      rintro a _ rfl ha hb hda hdb u; rfl
    change smoothProjective_gysinPushforward (d₁ := d + r) (d₂ := d) π₁ hπ₁
        (by omega : 2 * m ≤ 2 * (d + r)) (by omega : 2 * p ≤ 2 * d) (by omega)
        (cohomCast (by omega : 2 * p + 2 * r = 2 * m) β_raw) = α
    rw [hcast_in (by omega : 2 * p + 2 * r = 2 * m) (by omega) (by omega) (by omega) (by omega)]
    rw [smoothProjective_prodFst_gysinPushforward_cup_snd (d₁ := d) (d₂ := r) (k := 2 * p)
      (by omega) α τ, hτ_tr, one_smul]
  rwa [hpush_eq] at hpush_alg'

/-- **MASTER GENERAL EQUIVALENCE (`clayMillennium_iff_evenDim_middleCodim`)**:
The FULL Clay Millennium Hodge Conjecture across ALL dimensions `d` and ALL codimensions `p` holds
**IF AND ONLY IF** it holds solely on **even-dimensional smooth complex projective varieties
`X^{2m}` (`m ≥ 2`) in middle codimension `p = m`** (`d = 4, p = 2`; `d = 6, p = 3`; ...)!
Every odd-dimensional variety and every off-middle codimension reduces unconditionally:
- `d ≤ 3`: unconditional (`clayHodgeConjecture_of_dim_le_three_unconditional`),
- `p > d`: trivial (`satisfiesClayHodgeConjectureAt_of_gt_dim`),
- `d < 2 * p ≤ 2 * d`: Bertini hyperplane reduction (Phase 27A) to `X^{2(d - p)}`, `q = d - p`,
- `2 * p ≤ d`: projective-space product `X × ℙ^{d - 2p}` + Fubini trace splitting (Phase 27B) to
  `(X × ℙ^{d - 2p})^{2(d - p)}`, `m = d - p`! -/
theorem clayMillennium_iff_evenDim_middleCodim :
    ClayMillenniumHodgeConjecture.{u} ↔ EvenDimMiddleHodgeConjecture.{u} := by
  constructor
  · intro hClay m _ X toSpecX _ _
    exact hClay X (2 * m) toSpecX m
  · intro hEven X d toSpecX _ _ p
    by_cases hp_gt : d < p
    · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecX hp_gt
    · by_cases hd3 : d ≤ 3
      · exact clayHodgeConjecture_of_dim_le_three_unconditional d toSpecX hd3 p
      · by_cases hp_half : 2 * p ≤ d
        · refine satisfiesClayHodgeConjectureAt_of_le_half_dim_of_evenMiddle toSpecX hp_half ?_
          intro W toSpecW _ _
          by_cases hm2 : 2 ≤ d - p
          · exact hEven (d - p) hm2 W toSpecW
          · exact clayHodgeConjecture_of_dim_le_three_unconditional (2 * (d - p)) toSpecW
              (by omega) (d - p)
        · refine satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle toSpecX
            (by omega) (by omega) ?_
          intro W toSpecW _ _
          by_cases hm2 : 2 ≤ d - p
          · exact hEven (d - p) hm2 W toSpecW
          · exact clayHodgeConjecture_of_dim_le_three_unconditional (2 * (d - p)) toSpecW
              (by omega) (d - p)

/-- **Codimension-2 Lower-Half Specialization**:
Every codimension-2 Hodge class on ANY smooth complex projective `d`-fold (`d ≥ 4`) reduces to the
middle-codimension Hodge Conjecture on the `2(d - 2)`-fold `X × ℙ^{d - 4}`! -/
theorem codimTwo_allDims_of_evenMiddle {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hd : 4 ≤ d)
    (hMid : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * (d - 2)) toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt (2 * (d - 2)) toSpecW (d - 2)) :
    SatisfiesClayHodgeConjectureAt d toSpecX 2 :=
  satisfiesClayHodgeConjectureAt_of_le_half_dim_of_evenMiddle toSpecX (by omega) hMid

end MasterEvenDimMiddleEquivalence

-- === SECTION 2: Functoriality of Pullback and Gysin Pushforward (`id`, `comp`) ===

section PullbackAndGysinFunctoriality

/-- Identity pullback on `RationalSingularCohomology` is the identity map. -/
theorem singularCohomologyPullback_id (T : TopCat.{u}) (k : ℕ)
    (α : RationalSingularCohomology T k) :
    singularCohomologyPullback (𝟙 T) k α = α := by
  obtain ⟨x, rfl⟩ := (singularCohomologyEquivRational T k).surjective α
  rw [← singularCohomologyEquivRational_pullback]
  congr 1
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T k) x
  rw [singularCohomologyGroupPullback_mk]
  congr 1

/-- Composition law for topological singular cohomology pullback: `(f ≫ g)^* = f^* ∘ g^*`. -/
theorem singularCohomologyPullback_comp {T₁ T₂ T₃ : TopCat.{u}}
    (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (k : ℕ) (α : RationalSingularCohomology T₃ k) :
    singularCohomologyPullback (f ≫ g) k α =
      singularCohomologyPullback f k (singularCohomologyPullback g k α) := by
  obtain ⟨x, rfl⟩ := (singularCohomologyEquivRational T₃ k).surjective α
  rw [← singularCohomologyEquivRational_pullback, ← singularCohomologyEquivRational_pullback,
    ← singularCohomologyEquivRational_pullback]
  congr 1
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T₃ k) x
  rw [singularCohomologyGroupPullback_mk, singularCohomologyGroupPullback_mk,
    singularCohomologyGroupPullback_mk]
  congr 1

/-- Scheme-level identity pullback `(𝟙 X)^* = id` on `RationalSingularCohomology`. -/
theorem smoothProjective_pullback_id {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (k : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k) :
    smoothProjective_pullback (d₁ := d) (d₂ := d) (𝟙 X) (Category.id_comp toSpecX) k α = α := by
  have htop : smoothProjective_pullbackTopMap (d₁ := d) (d₂ := d)
      (𝟙 X) (Category.id_comp toSpecX) = 𝟙 (TopCat.of (ComplexPoints toSpecX)) := by
    ext x; exact Category.comp_id x.val
  dsimp only [smoothProjective_pullback]
  rw [htop]
  exact singularCohomologyPullback_id _ k α

/-- Scheme-level composition law `(f ≫ g)^* = f^* ∘ g^*` on `RationalSingularCohomology`. -/
theorem smoothProjective_pullback_comp {X Y Z : Scheme.{u}} {d₁ d₂ d₃ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [SmoothOfRelativeDimension d₃ toSpecZ]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecZ]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (g : Y ⟶ Z) (hg : g ≫ toSpecZ = toSpecY)
    (hfg : (f ≫ g) ≫ toSpecZ = toSpecX) (k : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) k) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₃) (f ≫ g) hfg k α =
      smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k
        (smoothProjective_pullback (d₁ := d₂) (d₂ := d₃) g hg k α) := by
  have htop : smoothProjective_pullbackTopMap (d₁ := d₁) (d₂ := d₃) (f ≫ g) hfg =
      smoothProjective_pullbackTopMap (d₁ := d₁) (d₂ := d₂) f hf ≫
        smoothProjective_pullbackTopMap (d₁ := d₂) (d₂ := d₃) g hg := by
    ext x; exact (Category.assoc x.val f g).symm
  dsimp only [smoothProjective_pullback]
  rw [htop]
  exact singularCohomologyPullback_comp _ _ k α

/-- **Identity Law for Gysin Pushforward**: `(𝟙 X)_* = id`. -/
theorem smoothProjective_gysinPushforward_id {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k) :
    smoothProjective_gysinPushforward (d₁ := d) (d₂ := d)
        (𝟙 X) (Category.id_comp toSpecX) hk hk rfl α = α := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d) (toSpecC := toSpecX) hk
  apply LinearMap.ext; intro β
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d) (d₂ := d)
      (𝟙 X) (Category.id_comp toSpecX) hk hk rfl,
    smoothProjective_pullback_id]
  rfl

/-- **Functoriality of Gysin Pushforward**: `(f ≫ g)_* = g_* ∘ f_*`! -/
theorem smoothProjective_gysinPushforward_comp {X Y Z : Scheme.{u}} {d₁ d₂ d₃ k₁ k₂ k₃ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [SmoothOfRelativeDimension d₃ toSpecZ]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecZ]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (g : Y ⟶ Z) (hg : g ≫ toSpecZ = toSpecY)
    (hfg : (f ≫ g) ≫ toSpecZ = toSpecX)
    (hk₁ : k₁ ≤ 2 * d₁) (hk₂ : k₂ ≤ 2 * d₂) (hk₃ : k₃ ≤ 2 * d₃)
    (h12 : 2 * d₁ - k₁ = 2 * d₂ - k₂) (h23 : 2 * d₂ - k₂ = 2 * d₃ - k₃)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁) :
    smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₃) (f ≫ g) hfg hk₁ hk₃
        (h12.trans h23) α =
      smoothProjective_gysinPushforward (d₁ := d₂) (d₂ := d₃) g hg hk₂ hk₃ h23
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ h12 α) := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₃) (toSpecC := toSpecZ) hk₃
  apply LinearMap.ext; intro γ
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d₁) (d₂ := d₃) (f ≫ g) hfg hk₁ hk₃
      (h12.trans h23),
    smoothProjective_gysinPushforward_pairing (d₁ := d₂) (d₂ := d₃) g hg hk₂ hk₃ h23,
    smoothProjective_gysinPushforward_pairing (d₁ := d₁) (d₂ := d₂) f hf hk₁ hk₂ h12,
    smoothProjective_pullback_comp (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) f hf g hg hfg]
  congr 1
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b) (hb : b = 2 * d₁ - k₁)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
      cohomCast (hab.trans hb)
          (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf a u) =
        cohomCast hb
          (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf b (cohomCast hab u)) := by
    rintro a _ rfl hb u; rfl
  exact hpb_cast h23.symm h12.symm _

/-- **Left Projection Formula for Even-Degree Pullbacks (`f_*(f^* β ⌣ α) = β ⌣ f_* α`)**
when `k₁` and `k₂` are even (so Koszul signs are `+1`). -/
theorem smoothProjective_gysinPushforward_projection_evenLeft {X Y : Scheme.{u}}
    {d₁ d₂ m k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hk₁_even : Even k₁) (hk₂_even : Even k₂)
    (hm₁ : m + k₁ ≤ 2 * d₁) (hm₂ : m + k₂ ≤ 2 * d₂) (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁) :
    smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hm₁ hm₂ (by omega)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) m k₁
          (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf m β) α) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) m k₂ β
        (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf
          (by omega) (by omega) hdeg α) := by
  have hcommX := smoothProjective_cup_comm (d := d₁) (toSpecC := toSpecX)
    (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf m β) α
  have hcommY := smoothProjective_cup_comm (d := d₂) (toSpecC := toSpecY) β
    (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf (by omega) (by omega) hdeg α)
  rcases hk₁_even with ⟨r₁, rfl⟩
  rcases hk₂_even with ⟨r₂, rfl⟩
  have hsign1 : (-1 : ℚ) ^ (m * (r₁ + r₁)) = 1 := by
    have h2 : m * (r₁ + r₁) = 2 * (m * r₁) := by ring
    rw [h2, pow_mul]; norm_num
  have hsign2 : (-1 : ℚ) ^ (m * (r₂ + r₂)) = 1 := by
    have h2 : m * (r₂ + r₂) = 2 * (m * r₂) := by ring
    rw [h2, pow_mul]; norm_num
  rw [hsign1, one_smul] at hcommX
  rw [hsign2, one_smul] at hcommY
  rw [← hcommX, ← hcommY]
  have hcast_comm : ∀ {a b c d' : ℕ} (hab : a = b) (hcd : c = d')
      (ha : a ≤ 2 * d₁) (hb : b ≤ 2 * d₁) (hc : c ≤ 2 * d₂) (hd' : d' ≤ 2 * d₂)
      (h1 : 2 * d₁ - a = 2 * d₂ - c) (h2 : 2 * d₁ - b = 2 * d₂ - d')
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hb hd' h2 (cohomCast hab u) =
        cohomCast hcd
          (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf ha hc h1 u) := by
    rintro a _ c _ rfl rfl ha hb hc hd' h1 h2 u; rfl
  rw [hcast_comm (Nat.add_comm (r₁ + r₁) m) (Nat.add_comm (r₂ + r₂) m)
    (by omega) hm₁ (by omega) hm₂ (by omega) (by omega)]
  congr 1
  exact smoothProjective_gysinPushforward_projection (d₁ := d₁) (d₂ := d₂) f hf
    (by omega) (by omega) hdeg α β

/-- Pullback along equal morphisms `f₁ = f₂` is identical. -/
lemma smoothProjective_pullback_congr {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {f₁ f₂ : X ⟶ Y} (hEq : f₁ = f₂) (hf₁ : f₁ ≫ toSpecY = toSpecX)
    (hf₂ : f₂ ≫ toSpecY = toSpecX) (k : ℕ) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f₁ hf₁ k =
      smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f₂ hf₂ k := by
  subst hEq; rfl

/-- Gysin pushforward along equal morphisms `f₁ = f₂` is identical. -/
lemma smoothProjective_gysinPushforward_congr {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {f₁ f₂ : X ⟶ Y} (hEq : f₁ = f₂) (hf₁ : f₁ ≫ toSpecY = toSpecX)
    (hf₂ : f₂ ≫ toSpecY = toSpecX) (hk₁ : k₁ ≤ 2 * d₁) (hk₂ : k₂ ≤ 2 * d₂)
    (hdeg : 2 * d₁ - k₁ = 2 * d₂ - k₂) :
    smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f₁ hf₁ hk₁ hk₂ hdeg =
      smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f₂ hf₂ hk₁ hk₂ hdeg := by
  subst hEq; rfl

end PullbackAndGysinFunctoriality

-- === SECTION 3: Canonical Correspondence Calculus (`Γ_*`, `[Δ_X]_* = id`, External Product Action) ===

section CanonicalCorrespondenceCalculus

/-- **CANONICAL COHOMOLOGICAL CORRESPONDENCE ACTION** (`correspondenceAction`):
For any smooth projective `X^d / Spec ℂ`, any degree `k ≤ 2 * d`, and any correspondence class
`Γ ∈ H^{2d}(X × X, ℚ)`, defines the `ℚ`-linear endomorphism
$$\Gamma_* : H^k(X(\mathbb{C}), \mathbb{Q}) \longrightarrow H^k(X(\mathbb{C}), \mathbb{Q}), \qquad
  \Gamma_*(\alpha) := (\pi_2)_*(\pi_1^* \alpha \smile \Gamma).$$ -/
def correspondenceAction {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k :=
  (smoothProjective_gysinPushforward (d₁ := d + d) (d₂ := d)
      (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
      (by omega : k + 2 * d ≤ 2 * (d + d)) hk (by omega)).comp
    (((rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) k (2 * d)).flip Γ).comp
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d)
        (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) k))

/-- Bilinear packaging of `correspondenceAction`: linear in both `Γ ∈ H^{2d}(X × X, ℚ)` and
`α ∈ H^k(X, ℚ)`. -/
def correspondenceActionBilin {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d) :
    RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k →ₗ[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k where
  toFun Γ := correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ
  map_add' Γ₁ Γ₂ := by
    ext α; simp [correspondenceAction, map_add]
  map_smul' c Γ := by
    ext α; simp [correspondenceAction, map_smul]

@[simp]
lemma correspondenceAction_zero {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk 0 = 0 :=
  map_zero (correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk)

lemma correspondenceAction_add {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (Γ₁ Γ₂ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk (Γ₁ + Γ₂) =
      correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ₁ +
        correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ₂ :=
  map_add (correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk) Γ₁ Γ₂

lemma correspondenceAction_smul {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d) (c : ℚ)
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk (c • Γ) =
      c • correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ :=
  map_smul (correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk) c Γ

/-- **CANONICAL COHOMOLOGICAL DIAGONAL CLASS `[Δ_X] := (Δ_X)_*(1_X) ∈ H^{2d}(X × X, ℚ)`**. -/
def diagonalClass {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
    (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX)
    (Nat.zero_le (2 * d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))

/-- `[Δ_X]` is unconditionally a codimension-`d` algebraic cycle class on `X × X`! -/
theorem diagonalClass_mem_canonicalAlgebraicClasses {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    diagonalClass toSpecX ∈
      canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) d := by
  have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    (d_Y := d) (d_X := d + d) (q := 0)
    (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX) (by omega) (Nat.zero_le d)
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d) (toSpecC := toSpecX))
  have hq : 0 + (d + d - d) = d := by omega
  have haux : ∀ {a : ℕ} (ha : a = d) (ha_le : 2 * a ≤ 2 * (d + d))
      (hd : 2 * d - 2 * 0 = 2 * (d + d) - 2 * a),
      smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
          (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX)
          (Nat.zero_le (2 * d)) ha_le hd
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) ∈
        canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) a →
      diagonalClass toSpecX ∈
        canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) d := by
    rintro _ rfl ha_le hd h; exact h
  exact haux hq _ _ h1

/-- **DIAGONAL IDENTITY LAW (`[Δ_X]_* = id`)**:
For EVERY smooth complex projective `X^d / Spec ℂ`, EVERY `k ≤ 2 * d`, and EVERY
`α ∈ H^k(X(ℂ), ℚ)`:
$$[\Delta_X]_*(\alpha) = \alpha!!$$ -/
theorem diagonalClass_correspondenceAction_eq_id {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk (diagonalClass toSpecX) α = α := by
  let Δ := fiberProdDiag toSpecX
  have hΔ := fiberProdDiag_comm toSpecX
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  dsimp only [correspondenceAction, diagonalClass, LinearMap.comp_apply, LinearMap.flip_apply]
  -- Step 1: By left projection formula (`0` and `2 * d` are even!), pull `π₁^* α` inside `Δ_*`:
  rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d) (d₂ := d + d)
      (m := k) (k₁ := 0) (k₂ := 2 * d) Δ hΔ ⟨0, rfl⟩ (even_two_mul d)
      (by omega) (by omega) (by omega)
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))]
  -- Step 2: `Δ^*(π₁^* α) = (Δ ≫ π₁)^* α = (𝟙 X)^* α = α` and `α ⌣ 1_X = α`:
  rw [← smoothProjective_pullback_comp (d₁ := d) (d₂ := d + d) (d₃ := d) Δ hΔ π₁ hπ₁
      (by rw [Category.assoc, hπ₁, hΔ]) k α,
    smoothProjective_pullback_congr (fiberProdDiag_fst toSpecX)
      (by rw [Category.assoc, hπ₁, hΔ]) (Category.id_comp toSpecX) k,
    smoothProjective_pullback_id, rationalSingularCupProduct_one_right]
  -- Step 3: `(π₂)_*(Δ_* α) = (Δ ≫ π₂)_* α = (𝟙 X)_* α = α`!
  rw [← smoothProjective_gysinPushforward_comp (d₁ := d) (d₂ := d + d) (d₃ := d)
      (k₁ := k) (k₂ := k + 2 * d) (k₃ := k) Δ hΔ π₂ hπ₂
      (by rw [Category.assoc, hπ₂, hΔ]) hk (by omega) hk (by omega) (by omega) α,
    smoothProjective_gysinPushforward_congr (fiberProdDiag_snd toSpecX)
      (by rw [Category.assoc, hπ₂, hΔ]) (Category.id_comp toSpecX) hk hk rfl,
    smoothProjective_gysinPushforward_id]

/-- **Poincaré Pairing Formula for Correspondence Action**:
`⟨Γ_* α, β⟩_X = Tr_{X × X}((π₁^* α ⌣ Γ) ⌣ π₂^* β)`. -/
theorem correspondenceAction_poincare_pairing {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d - k)) :
    smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecX) hk
        (correspondenceAction (d := d) (toSpecX := toSpecX) hk Γ α) β =
      smoothProjective_canonicalTraceTop (d := d + d)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX)
        (cohomCast (by omega : (k + 2 * d) + (2 * d - k) = 2 * (d + d))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (k + 2 * d) (2 * d - k)
            (rationalSingularCupProduct
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) k (2 * d)
              (smoothProjective_pullback (d₁ := d + d) (d₂ := d)
                (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) k α)
              Γ)
            (smoothProjective_pullback (d₁ := d + d) (d₂ := d)
              (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
              (2 * d - k) β))) := by
  dsimp only [correspondenceAction, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d + d) (d₂ := d)
      (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
      (by omega : k + 2 * d ≤ 2 * (d + d)) hk (by omega)]
  change smoothProjective_canonicalTraceTop (d := d + d)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) _ = _
  congr 1
  have haux : ∀ {b : ℕ} (hb : 2 * d - k = b) (hsum : (k + 2 * d) + b = 2 * (d + d))
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (k + 2 * d))
      (v : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d - k)),
      cohomCast hsum (rationalSingularCupProduct _ (k + 2 * d) b u (cohomCast hb v)) =
        cohomCast (by omega : (k + 2 * d) + (2 * d - k) = 2 * (d + d))
          (rationalSingularCupProduct _ (k + 2 * d) (2 * d - k) u v) := by
    rintro _ rfl hsum u v; rfl
  exact haux (by omega : 2 * d - k = 2 * (d + d) - (k + 2 * d)) _ _ _

/-- **Hodge-Class Preservation by Hodge Correspondences**:
if `Γ ∈ Hdg^d(X × X)` and `α ∈ Hdg^p(X)` (`p ≤ d`), then `Γ_* α ∈ Hdg^p(X)`! -/
theorem correspondenceAction_mem_hodgeClasses {X : Scheme.{u}} {d p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hp : p ≤ d)
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)}
    (hΓ : Γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d + d)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) d).hodgeClasses)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) p).hodgeClasses) :
    correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : 2 * p ≤ 2 * d) Γ α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) p).hodgeClasses := by
  let toSpecXX := fiberProdToSpecC toSpecX toSpecX
  have hα_pb : smoothProjective_pullback (d₁ := d + d) (d₂ := d)
      (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) (2 * p) α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d + d)
        (toSpecC := toSpecXX) p).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := d + d) (d₂ := d)
      (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) p hα
  have hcup := smoothProjective_hodgeClasses_cup_mem (d := d + d) (toSpecC := toSpecXX) hα_pb hΓ
  have hpush := smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := d + d) (d₂ := d)
    (p₁ := p + d) (p₂ := p)
    (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
    (by omega) hp (by omega) hcup
  have hcast_eq :
      smoothProjective_gysinPushforward (d₁ := d + d) (d₂ := d)
          (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
          (by omega : 2 * (p + d) ≤ 2 * (d + d)) (by omega : 2 * p ≤ 2 * d) (by omega)
          (cohomCast (by omega : 2 * p + 2 * d = 2 * (p + d))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * p) (2 * d)
              (smoothProjective_pullback (d₁ := d + d) (d₂ := d)
                (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) (2 * p) α) Γ)) =
        correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : 2 * p ≤ 2 * d) Γ α := by
    have haux : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d + d)) (hb : b ≤ 2 * (d + d))
        (hda : 2 * (d + d) - a = 2 * d - 2 * p) (hdb : 2 * (d + d) - b = 2 * d - 2 * p)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) a),
        smoothProjective_gysinPushforward (d₁ := d + d) (d₂ := d)
            (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
            hb (by omega : 2 * p ≤ 2 * d) hdb (cohomCast hab u) =
          smoothProjective_gysinPushforward (d₁ := d + d) (d₂ := d)
            (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX)
            ha (by omega : 2 * p ≤ 2 * d) hda u := by
      rintro a _ rfl ha hb hda hdb u; rfl
    exact haux (by omega : 2 * p + 2 * d = 2 * (p + d))
      (by omega) (by omega) (by omega) (by omega) _
  rwa [hcast_eq] at hpush

/-- **Rank-1 External Product Correspondence `u ⊠ v := π₁^* u ⌣ π₂^* v ∈ H^{4m}(X × X, ℚ)`**
on an even-dimensional smooth complex projective `2m`-fold `X`. -/
def externalProdClass {X : Scheme.{u}} {m : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
    (rationalSingularCupProduct
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * m) (2 * m)
      (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) (2 * m) u)
      (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) (2 * m) v))

/-- If `u, v ∈ Hdg^m(X)` on a `2m`-fold `X`, then `u ⊠ v ∈ Hdg^{2m}(X × X)`! -/
theorem externalProdClass_mem_hodgeClasses {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    {u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hu : u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hv : v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    externalProdClass toSpecX u v ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses := by
  let toSpecXX := fiberProdToSpecC toSpecX toSpecX
  have hu_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) m hu
  have hv_pb := smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) m hv
  have hcup := smoothProjective_hodgeClasses_cup_mem (d := 2 * m + 2 * m) (toSpecC := toSpecXX)
    hu_pb hv_pb
  have haux : ∀ {a : ℕ} (ha : a = 2 * m)
      (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * a)),
      w ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m + 2 * m)
        (toSpecC := toSpecXX) a).hodgeClasses →
      cohomCast (by omega : 2 * a = 2 * (2 * m)) w ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m + 2 * m)
          (toSpecC := toSpecXX) (2 * m)).hodgeClasses := by
    rintro _ rfl w hw; exact hw
  have hcast : cohomCast (by omega : 2 * (m + m) = 2 * (2 * m))
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (m + m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) (2 * m)
          (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
            (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) (2 * m) u)
          (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
            (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) (2 * m) v))) =
      externalProdClass toSpecX u v := by
    dsimp only [externalProdClass]; rw [cohomCast_comp]
  rw [← hcast]
  exact haux (by omega : m + m = 2 * m) _ hcup

/-- **KÜNNETH-FREE RANK-1 CORRESPONDENCE ACTION (`externalProdClass_correspondenceAction`)**:
On EVERY smooth projective `2m`-fold `X`, for EVERY `u, v, α ∈ H^{2m}(X(ℂ), ℚ)`:
$$(u \boxtimes v)_*(\alpha) = \langle \alpha, u \rangle_X \cdot v!!$$
Proved directly from `smoothProjective_traceTop_prod_cup` + Poincaré nondegeneracy! -/
theorem externalProdClass_correspondenceAction {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u v α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (externalProdClass toSpecX u v) α =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α u • v := by
  let toSpecXX := fiberProdToSpecC toSpecX toSpecX
  let π₁ := fiberProdFst toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 * m) (toSpecC := toSpecX)
    (by omega : 2 * m ≤ 2 * (2 * m))
  apply LinearMap.ext; intro β
  let β' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    cohomCast (by omega : 2 * (2 * m) - 2 * m = 2 * m) β
  have hβ_eq : β = cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) β' := by
    dsimp only [β']; rw [cohomCast_comp]; rfl
  rw [correspondenceAction_poincare_pairing, map_smul, LinearMap.smul_apply, hβ_eq]
  -- Simplify RHS to `Tr_X(α ⌣ u) * Tr_X(v ⌣ β')`:
  have hRHS :
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α u *
          smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
            (by omega : 2 * m ≤ 2 * (2 * m)) v
            (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) β') =
        smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                α u)) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                v β')) := by
    congr 1
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ = _
    congr 1
    have haux : ∀ {b : ℕ} (hb : 2 * m = b) (hsum : 2 * m + b = 2 * (2 * m)),
        cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * m) b v (cohomCast hb β')) =
          cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
              v β') := by
      rintro _ rfl hsum; rfl
    exact haux (by omega : 2 * m = 2 * (2 * m) - 2 * m)
      (Nat.add_sub_of_le (by omega : 2 * m ≤ 2 * (2 * m)))
  rw [smul_eq_mul, hRHS, ← smoothProjective_traceTop_prod_cup (d₁ := 2 * m) (d₂ := 2 * m)
    (toSpecX := toSpecX) (toSpecY := toSpecX)]
  congr 1
  -- Pure cup-product associativity + pullback cup compatibility on `X × X`:
  let a₁ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₁ hπ₁ (2 * m) α
  let u₁ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₁ hπ₁ (2 * m) u
  let v₂ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₂ hπ₂ (2 * m) v
  let b₂ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₂ hπ₂ (2 * m) β'
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (f : fiberProdSpecComplex toSpecX toSpecX ⟶ X) (hf : f ≫ toSpecX = toSpecXX)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) f hf b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) f hf a z) := by
    rintro a _ rfl f hf z; rfl
  rw [hpb_cast (by omega : 2 * m = 2 * (2 * m) - 2 * m) π₂ hπ₂ β',
    hpb_cast (by omega : 2 * m + 2 * m = 2 * (2 * m)) π₁ hπ₁ _,
    hpb_cast (by omega : 2 * m + 2 * m = 2 * (2 * m)) π₂ hπ₂ _,
    smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₁ hπ₁ (2 * m) (2 * m) α u,
    smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₂ hπ₂ (2 * m) (2 * m) v β']
  have hcast_lr : ∀ {s₁ s₂ : ℕ} (hs₁ : 2 * m + 2 * m = s₁) (hs₂ : 2 * m = s₂)
      (hL : (2 * m + s₁) + s₂ = 2 * (2 * m + 2 * m))
      (hR : s₁ + s₁ = 2 * (2 * m + 2 * m)),
      cohomCast hL
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m + s₁) s₂
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) s₁
              a₁ (cohomCast hs₁ (rationalSingularCupProduct _ (2 * m) (2 * m) u₁ v₂)))
            (cohomCast hs₂ b₂)) =
        cohomCast hR
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) s₁ s₁
            (cohomCast hs₁ (rationalSingularCupProduct _ (2 * m) (2 * m) a₁ u₁))
            (cohomCast hs₁ (rationalSingularCupProduct _ (2 * m) (2 * m) v₂ b₂))) := by
    rintro _ _ rfl rfl hL hR
    have h1 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := toSpecXX) a₁ u₁ v₂
    have h2 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := toSpecXX)
      (rationalSingularCupProduct _ (2 * m) (2 * m) a₁ u₁) v₂ b₂
    have hstep1 :
        cohomCast (by omega : (2 * m + (2 * m + 2 * m)) + 2 * m = ((2 * m + 2 * m) + 2 * m) + 2 * m)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
            (2 * m + (2 * m + 2 * m)) (2 * m)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
              (2 * m) (2 * m + 2 * m) a₁ (rationalSingularCupProduct _ (2 * m) (2 * m) u₁ v₂))
            b₂) =
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
          ((2 * m + 2 * m) + 2 * m) (2 * m)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
            (2 * m + 2 * m) (2 * m)
            (rationalSingularCupProduct _ (2 * m) (2 * m) a₁ u₁) v₂) b₂ := by
      have hsub : ∀ {t : ℕ} (ht : 2 * m + (2 * m + 2 * m) = t)
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX))
            (2 * m + (2 * m + 2 * m))),
          cohomCast (by omega : (2 * m + (2 * m + 2 * m)) + 2 * m = t + 2 * m)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
              (2 * m + (2 * m + 2 * m)) (2 * m) x b₂) =
            rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) t (2 * m)
              (cohomCast ht x) b₂ := by
        rintro _ rfl x; rfl
      rw [hsub (Nat.add_assoc (2 * m) (2 * m) (2 * m)).symm, ← h1, cohomCast_comp]; rfl
    have h3 := congrArg
      (cohomCast (by omega : ((2 * m + 2 * m) + 2 * m) + 2 * m = 2 * (2 * m + 2 * m))) hstep1
    rw [cohomCast_comp] at h3
    have h4 := congrArg
      (cohomCast (by omega : (2 * m + 2 * m) + (2 * m + 2 * m) = 2 * (2 * m + 2 * m))) h2
    rw [cohomCast_comp] at h4
    exact h3.trans h4
  exact hcast_lr (by omega : 2 * m + 2 * m = 2 * (2 * m))
    (by omega : 2 * m = 2 * (2 * m) - 2 * m) _ _

end CanonicalCorrespondenceCalculus

-- === SECTION 4: Left- and Right-Gysin-Supported Correspondences and Orthogonality / Factoring ===

section LeftAndRightGysinCorrespondences

/-- **Left-Supported Gysin Correspondence** `(f × id_X)_*(Γ̃) ∈ H^{2d}(X × X, ℚ)`
pushed forward from `Z × X` along `f × id_X : Z × X ⟶ X × X` (`d_Z ≤ d`). -/
def leftGysinCorr {Z X : Scheme.{u}} {d_Z d : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Z toSpecZ] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecZ] [IsProjectiveOverSpecC toSpecX]
    (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ) (hd : d_Z ≤ d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecZ toSpecX))) (2 * d_Z)) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d_Z + d) (d₂ := d + d)
    (fiberProdMap f (𝟙 X) hf (Category.id_comp toSpecX))
    (fiberProdMap_comm f (𝟙 X) hf (Category.id_comp toSpecX))
    (by omega : 2 * d_Z ≤ 2 * (d_Z + d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega) Γtilde

/-- **Right-Supported Gysin Correspondence** `(id_X × g)_*(Γ̃) ∈ H^{2d}(X × X, ℚ)`
pushed forward from `X × W` along `id_X × g : X × W ⟶ X × X` (`d_W ≤ d`). -/
def rightGysinCorr {W X : Scheme.{u}} {d_W d : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW) (hd : d_W ≤ d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) (2 * d_W)) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d + d_W) (d₂ := d + d)
    (fiberProdMap (𝟙 X) g (Category.id_comp toSpecX) hg)
    (fiberProdMap_comm (𝟙 X) g (Category.id_comp toSpecX) hg)
    (by omega : 2 * d_W ≤ 2 * (d + d_W)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega) Γtilde

/-- **LEFT-SUPPORTED ANNIHILATION LAW (`leftGysinCorr_action_eq_zero_of_pullback_eq_zero`)**:
If `f : Z ⟶ X` (`d_Z ≤ d`) kills `α` under pullback (`f^* α = 0`), then EVERY left-supported
correspondence `(f × id_X)_* Γ̃` annihilates `α`: `((f × id_X)_* Γ̃)_*(α) = 0`! -/
theorem leftGysinCorr_action_eq_zero_of_pullback_eq_zero {Z X : Scheme.{u}} {d_Z d k : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Z toSpecZ] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecZ] [IsProjectiveOverSpecC toSpecX]
    (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ) (hd : d_Z ≤ d) (hk : k ≤ 2 * d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecZ toSpecX))) (2 * d_Z))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)
    (hkill : smoothProjective_pullback (d₁ := d_Z) (d₂ := d) f hf k α = 0) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk
        (leftGysinCorr f hf hd Γtilde) α = 0 := by
  let fxid := fiberProdMap f (𝟙 X) hf (Category.id_comp toSpecX)
  have hfxid := fiberProdMap_comm f (𝟙 X) hf (Category.id_comp toSpecX)
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π_Z := fiberProdFst toSpecZ toSpecX
  have hπ_Z := fiberProdFst_comm toSpecZ toSpecX
  have hcomm_fst : fxid ≫ π₁ = π_Z ≫ f := pullback.lift_fst _ _ _
  dsimp only [correspondenceAction, leftGysinCorr, LinearMap.comp_apply, LinearMap.flip_apply]
  have hcup0 :
      rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) k (2 * d)
          (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α)
          (smoothProjective_gysinPushforward (d₁ := d_Z + d) (d₂ := d + d) fxid hfxid
            (by omega : 2 * d_Z ≤ 2 * (d_Z + d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
            Γtilde) = 0 := by
    rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d_Z + d) (d₂ := d + d)
        (m := k) (k₁ := 2 * d_Z) (k₂ := 2 * d) fxid hfxid (even_two_mul d_Z) (even_two_mul d)
        (by omega) (by omega) (by omega)
        (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α) Γtilde]
    rw [← smoothProjective_pullback_comp (d₁ := d_Z + d) (d₂ := d + d) (d₃ := d)
        fxid hfxid π₁ hπ₁ (by rw [Category.assoc, hπ₁, hfxid]) k α,
      smoothProjective_pullback_congr hcomm_fst
        (by rw [Category.assoc, hπ₁, hfxid]) (by rw [Category.assoc, hf, hπ_Z]) k,
      smoothProjective_pullback_comp (d₁ := d_Z + d) (d₂ := d_Z) (d₃ := d)
        π_Z hπ_Z f hf (by rw [Category.assoc, hf, hπ_Z]) k α,
      hkill, map_zero, map_zero, LinearMap.zero_apply, map_zero]
  rw [hcup0, map_zero]

/-- **RIGHT-SUPPORTED GYSIN FACTORING LAW (`rightGysinCorr_action_eq_gysin_pushforward`)**:
For any `g : W ⟶ X` (`d_W ≤ d`), any `k` with `2 * (d - d_W) ≤ k ≤ 2 * d`, and any
`Γ̃ ∈ H^{2 d_W}(X × W, ℚ)`, the correspondence action of `(id_X × g)_* Γ̃` factors strictly through
`g_*`:
$$((id_X \times g)_* \tilde{\Gamma})_*(\alpha)
  = g_*\!\left((\pi_W)_*(\pi_X^* \alpha \smile \tilde{\Gamma})\right)!!$$ -/
theorem rightGysinCorr_action_eq_gysin_pushforward {W X : Scheme.{u}} {d_W d k : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW) (hd : d_W ≤ d)
    (hk_lo : 2 * (d - d_W) ≤ k) (hk_hi : k ≤ 2 * d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) (2 * d_W))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk_hi
        (rightGysinCorr g hg hd Γtilde) α =
      smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := d) g hg
        (by omega : k - 2 * (d - d_W) ≤ 2 * d_W) hk_hi (by omega)
        (smoothProjective_gysinPushforward (d₁ := d + d_W) (d₂ := d_W)
          (fiberProdSnd toSpecX toSpecW) (fiberProdSnd_comm toSpecX toSpecW)
          (by omega : k + 2 * d_W ≤ 2 * (d + d_W)) (by omega : k - 2 * (d - d_W) ≤ 2 * d_W)
          (by omega)
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) k (2 * d_W)
            (smoothProjective_pullback (d₁ := d + d_W) (d₂ := d)
              (fiberProdFst toSpecX toSpecW) (fiberProdFst_comm toSpecX toSpecW) k α)
            Γtilde)) := by
  let idxg := fiberProdMap (𝟙 X) g (Category.id_comp toSpecX) hg
  have hidxg := fiberProdMap_comm (𝟙 X) g (Category.id_comp toSpecX) hg
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  let π_X := fiberProdFst toSpecX toSpecW
  have hπ_X := fiberProdFst_comm toSpecX toSpecW
  let π_W := fiberProdSnd toSpecX toSpecW
  have hπ_W := fiberProdSnd_comm toSpecX toSpecW
  have hcomm_fst : idxg ≫ π₁ = π_X := by
    have h1 : idxg ≫ π₁ = π_X ≫ 𝟙 X := pullback.lift_fst _ _ _
    rwa [Category.comp_id] at h1
  have hcomm_snd : idxg ≫ π₂ = π_W ≫ g := pullback.lift_snd _ _ _
  dsimp only [correspondenceAction, rightGysinCorr, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d + d_W) (d₂ := d + d)
      (m := k) (k₁ := 2 * d_W) (k₂ := 2 * d) idxg hidxg (even_two_mul d_W) (even_two_mul d)
      (by omega) (by omega) (by omega)
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α) Γtilde]
  rw [← smoothProjective_pullback_comp (d₁ := d + d_W) (d₂ := d + d) (d₃ := d)
      idxg hidxg π₁ hπ₁ (by rw [Category.assoc, hπ₁, hidxg]) k α,
    smoothProjective_pullback_congr hcomm_fst
      (by rw [Category.assoc, hπ₁, hidxg]) hπ_X k]
  rw [← smoothProjective_gysinPushforward_comp (d₁ := d + d_W) (d₂ := d + d) (d₃ := d)
      (k₁ := k + 2 * d_W) (k₂ := k + 2 * d) (k₃ := k) idxg hidxg π₂ hπ₂
      (by rw [Category.assoc, hπ₂, hidxg]) (by omega) (by omega) hk_hi (by omega) (by omega),
    smoothProjective_gysinPushforward_congr hcomm_snd
      (by rw [Category.assoc, hπ₂, hidxg]) (by rw [Category.assoc, hg, hπ_W])
      (by omega) hk_hi (by omega),
    smoothProjective_gysinPushforward_comp (d₁ := d + d_W) (d₂ := d_W) (d₃ := d)
      (k₁ := k + 2 * d_W) (k₂ := k - 2 * (d - d_W)) (k₃ := k) π_W hπ_W g hg
      (by rw [Category.assoc, hg, hπ_W]) (by omega) (by omega) hk_hi (by omega) (by omega)]

/-- **RIGHT-SUPPORTED ORTHOGONALITY LAW (`rightGysinCorr_action_ortho_of_pullback_eq_zero`)**:
For EVERY `g : W ⟶ X` (`d_W ≤ d`), EVERY `k ≤ 2 * d` (NO lower bound on `k` needed!), and EVERY
`β ∈ H^{2d - k}(X, ℚ)` with `g^* β = 0`:
$$\langle ((id_X \times g)_* \tilde{\Gamma})_*(\alpha), \beta \rangle_X = 0!!$$ -/
theorem rightGysinCorr_action_ortho_of_pullback_eq_zero {W X : Scheme.{u}} {d_W d k : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW) (hd : d_W ≤ d) (hk : k ≤ 2 * d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) (2 * d_W))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d - k))
    (hkill : smoothProjective_pullback (d₁ := d_W) (d₂ := d) g hg (2 * d - k) β = 0) :
    smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecX) hk
        (correspondenceAction (d := d) (toSpecX := toSpecX) hk
          (rightGysinCorr g hg hd Γtilde) α) β = 0 := by
  let idxg := fiberProdMap (𝟙 X) g (Category.id_comp toSpecX) hg
  have hidxg := fiberProdMap_comm (𝟙 X) g (Category.id_comp toSpecX) hg
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  let π_X := fiberProdFst toSpecX toSpecW
  have hπ_X := fiberProdFst_comm toSpecX toSpecW
  let π_W := fiberProdSnd toSpecX toSpecW
  have hπ_W := fiberProdSnd_comm toSpecX toSpecW
  have hcomm_snd : idxg ≫ π₂ = π_W ≫ g := pullback.lift_snd _ _ _
  dsimp only [correspondenceAction, rightGysinCorr, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d + d_W) (d₂ := d + d)
      (m := k) (k₁ := 2 * d_W) (k₂ := 2 * d) idxg hidxg (even_two_mul d_W) (even_two_mul d)
      (by omega) (by omega) (by omega)
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α) Γtilde]
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d + d) (d₂ := d) π₂ hπ₂
      (by omega : k + 2 * d ≤ 2 * (d + d)) hk (by omega),
    smoothProjective_gysinPushforward_pairing (d₁ := d + d_W) (d₂ := d + d) idxg hidxg
      (by omega : k + 2 * d_W ≤ 2 * (d + d_W)) (by omega : k + 2 * d ≤ 2 * (d + d)) (by omega)]
  have hpb_zero :
      smoothProjective_pullback (d₁ := d + d_W) (d₂ := d + d) idxg hidxg
        (2 * (d + d) - (k + 2 * d))
        (cohomCast (by omega : 2 * d - k = 2 * (d + d) - (k + 2 * d))
          (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₂ hπ₂ (2 * d - k) β)) = 0 := by
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) a),
        smoothProjective_pullback (d₁ := d + d_W) (d₂ := d + d) idxg hidxg b (cohomCast hab u) =
          cohomCast hab
            (smoothProjective_pullback (d₁ := d + d_W) (d₂ := d + d) idxg hidxg a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast (by omega : 2 * d - k = 2 * (d + d) - (k + 2 * d)),
      ← smoothProjective_pullback_comp (d₁ := d + d_W) (d₂ := d + d) (d₃ := d)
        idxg hidxg π₂ hπ₂ (by rw [Category.assoc, hπ₂, hidxg]) (2 * d - k) β,
      smoothProjective_pullback_congr hcomm_snd
        (by rw [Category.assoc, hπ₂, hidxg]) (by rw [Category.assoc, hg, hπ_W]) (2 * d - k),
      smoothProjective_pullback_comp (d₁ := d + d_W) (d₂ := d_W) (d₃ := d)
        π_W hπ_W g hg (by rw [Category.assoc, hg, hπ_W]) (2 * d - k) β,
      hkill, map_zero, map_zero]
  rw [hpb_zero, map_zero, map_zero]

/-- **Complexified Left-Supported Annihilation** (for `H^{d, 0}` obstructions!):
if `f^*_{\mathbb{C}}(x) = 0`, then `((f × id_X)_* Γ̃)_{*, ℂ}(x) = 0`! -/
theorem leftGysinCorr_baseChange_action_eq_zero {Z X : Scheme.{u}} {d_Z d k : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Z toSpecZ] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecZ] [IsProjectiveOverSpecC toSpecX]
    (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ) (hd : d_Z ≤ d) (hk : k ≤ 2 * d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecZ toSpecX))) (2 * d_Z))
    (x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k))
    (hkill : LinearMap.baseChange ℂ
      (smoothProjective_pullback (d₁ := d_Z) (d₂ := d) f hf k) x = 0) :
    LinearMap.baseChange ℂ
        (correspondenceAction (d := d) (toSpecX := toSpecX) hk
          (leftGysinCorr f hf hd Γtilde)) x = 0 := by
  let fxid := fiberProdMap f (𝟙 X) hf (Category.id_comp toSpecX)
  have hfxid := fiberProdMap_comm f (𝟙 X) hf (Category.id_comp toSpecX)
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  let π_Z := fiberProdFst toSpecZ toSpecX
  have hπ_Z := fiberProdFst_comm toSpecZ toSpecX
  have hcomm_fst : fxid ≫ π₁ = π_Z ≫ f := pullback.lift_fst _ _ _
  -- Factor `correspondenceAction (leftGysinCorr f Γtilde)` directly through `f^*` as a linear map!
  let L : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k :=
    (smoothProjective_gysinPushforward (d₁ := d + d) (d₂ := d) π₂ hπ₂
        (by omega : k + 2 * d ≤ 2 * (d + d)) hk (by omega)).comp
      ((smoothProjective_gysinPushforward (d₁ := d_Z + d) (d₂ := d + d) fxid hfxid
          (by omega : k + 2 * d_Z ≤ 2 * (d_Z + d)) (by omega : k + 2 * d ≤ 2 * (d + d))
          (by omega)).comp
        (((rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecZ toSpecX))) k (2 * d_Z)).flip
            Γtilde).comp
          (smoothProjective_pullback (d₁ := d_Z + d) (d₂ := d_Z) π_Z hπ_Z k)))
  have hfactor : correspondenceAction (d := d) (toSpecX := toSpecX) hk
      (leftGysinCorr f hf hd Γtilde) =
      L.comp (smoothProjective_pullback (d₁ := d_Z) (d₂ := d) f hf k) := by
    ext α
    dsimp only [correspondenceAction, leftGysinCorr, L, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d_Z + d) (d₂ := d + d)
        (m := k) (k₁ := 2 * d_Z) (k₂ := 2 * d) fxid hfxid (even_two_mul d_Z) (even_two_mul d)
        (by omega) (by omega) (by omega)
        (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α) Γtilde,
      ← smoothProjective_pullback_comp (d₁ := d_Z + d) (d₂ := d + d) (d₃ := d)
        fxid hfxid π₁ hπ₁ (by rw [Category.assoc, hπ₁, hfxid]) k α,
      smoothProjective_pullback_congr hcomm_fst
        (by rw [Category.assoc, hπ₁, hfxid]) (by rw [Category.assoc, hf, hπ_Z]) k,
      smoothProjective_pullback_comp (d₁ := d_Z + d) (d₂ := d_Z) (d₃ := d)
        π_Z hπ_Z f hf (by rw [Category.assoc, hf, hπ_Z]) k α]
  rw [hfactor, LinearMap.baseChange_comp, LinearMap.comp_apply, hkill, map_zero]

/-- **Canonical Middle-Degree Bilinear Poincaré Pairing on `H^d(X(ℂ), ℚ)`**
(for ANY dimension `d : ℕ`, even or odd!). -/
def smoothProjective_middleDegreePairing {X : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    LinearMap.BilinForm ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d) :=
  (smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecX)
      (by omega : d ≤ 2 * d)).compl₂
    (cohomCast (by omega : d = 2 * d - d))

/-- **Complexified Right-Supported Orthogonality on `H^d(X(ℂ), ℂ)`** (for `H^{d, 0}` obstructions!):
if `g^*_{\mathbb{C}}(y) = 0`, then the complexified middle-degree Poincaré pairing satisfies
`⟨((id_X × g)_* Γ̃)_{*, ℂ}(x), y⟩_X = 0`! -/
theorem rightGysinCorr_baseChange_pairing_eq_zero {W X : Scheme.{u}} {d_W d : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_W toSpecW] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW) (hd : d_W ≤ d)
    (Γtilde : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) (2 * d_W))
    (x y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d))
    (hkill : LinearMap.baseChange ℂ
      (smoothProjective_pullback (d₁ := d_W) (d₂ := d) g hg d) y = 0) :
    complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX)
        (LinearMap.baseChange ℂ
          (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
            (rightGysinCorr g hg hd Γtilde)) x) y = 0 := by
  let idxg := fiberProdMap (𝟙 X) g (Category.id_comp toSpecX) hg
  have hidxg := fiberProdMap_comm (𝟙 X) g (Category.id_comp toSpecX) hg
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  let π_X := fiberProdFst toSpecX toSpecW
  have hπ_X := fiberProdFst_comm toSpecX toSpecW
  let π_W := fiberProdSnd toSpecX toSpecW
  have hπ_W := fiberProdSnd_comm toSpecX toSpecW
  have hcomm_fst : idxg ≫ π₁ = π_X := by
    have h1 : idxg ≫ π₁ = π_X ≫ 𝟙 X := pullback.lift_fst _ _ _
    rwa [Category.comp_id] at h1
  have hcomm_snd : idxg ≫ π₂ = π_W ≫ g := pullback.lift_snd _ _ _
  -- Build a rational bilinear map `B_W : H^d(X) × H^d(W) → ℚ` and factor through `id × g^*`!
  let T_X : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) (d + 2 * d_W) :=
    ((rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW))) d (2 * d_W)).flip
        Γtilde).comp
      (smoothProjective_pullback (d₁ := d + d_W) (d₂ := d) π_X hπ_X d)
  let T_W : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) d →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecW)))
        (2 * (d + d_W) - (d + 2 * d_W)) :=
    (cohomCast (by omega : d = 2 * (d + d_W) - (d + 2 * d_W))).comp
      (smoothProjective_pullback (d₁ := d + d_W) (d₂ := d_W) π_W hπ_W d)
  let B_W : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) d →ₗ[ℚ] ℚ :=
    ((smoothProjective_rationalPoincarePairing (d := d + d_W)
        (toSpecC := fiberProdToSpecC toSpecX toSpecW)
        (by omega : d + 2 * d_W ≤ 2 * (d + d_W))).compl₂ T_W).comp T_X
  have hbilin : ∀ (α β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d),
      smoothProjective_middleDegreePairing (d := d) toSpecX
          (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
            (rightGysinCorr g hg hd Γtilde) α) β =
        B_W α (smoothProjective_pullback (d₁ := d_W) (d₂ := d) g hg d β) := by
    intro α β
    dsimp only [smoothProjective_middleDegreePairing, correspondenceAction, rightGysinCorr,
      B_W, T_X, T_W, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.flip_apply]
    rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d + d_W) (d₂ := d + d)
        (m := d) (k₁ := 2 * d_W) (k₂ := 2 * d) idxg hidxg (even_two_mul d_W) (even_two_mul d)
        (by omega) (by omega) (by omega)
        (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ d α) Γtilde,
      ← smoothProjective_pullback_comp (d₁ := d + d_W) (d₂ := d + d) (d₃ := d)
        idxg hidxg π₁ hπ₁ (by rw [Category.assoc, hπ₁, hidxg]) d α,
      smoothProjective_pullback_congr hcomm_fst
        (by rw [Category.assoc, hπ₁, hidxg]) hπ_X d,
      smoothProjective_gysinPushforward_pairing (d₁ := d + d) (d₂ := d) π₂ hπ₂
        (by omega : d + 2 * d ≤ 2 * (d + d)) (by omega : d ≤ 2 * d) (by omega),
      smoothProjective_gysinPushforward_pairing (d₁ := d + d_W) (d₂ := d + d) idxg hidxg
        (by omega : d + 2 * d_W ≤ 2 * (d + d_W)) (by omega : d + 2 * d ≤ 2 * (d + d)) (by omega)]
    congr 1
    have hpb_cast₁ : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₂ hπ₂ b (cohomCast hab u) =
          cohomCast hab (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₂ hπ₂ a u) := by
      rintro a _ rfl u; rfl
    have hpb_cast₂ : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) a),
        smoothProjective_pullback (d₁ := d + d_W) (d₂ := d + d) idxg hidxg b (cohomCast hab u) =
          cohomCast hab
            (smoothProjective_pullback (d₁ := d + d_W) (d₂ := d + d) idxg hidxg a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast₁ (by omega : d = 2 * d - d), cohomCast_comp,
      hpb_cast₂ (by omega : d = 2 * (d + d) - (d + 2 * d)), cohomCast_comp,
      ← smoothProjective_pullback_comp (d₁ := d + d_W) (d₂ := d + d) (d₃ := d)
        idxg hidxg π₂ hπ₂ (by rw [Category.assoc, hπ₂, hidxg]) d β,
      smoothProjective_pullback_congr hcomm_snd
        (by rw [Category.assoc, hπ₂, hidxg]) (by rw [Category.assoc, hg, hπ_W]) d,
      smoothProjective_pullback_comp (d₁ := d + d_W) (d₂ := d_W) (d₃ := d)
        π_W hπ_W g hg (by rw [Category.assoc, hg, hπ_W]) d β]
  -- For every rational `α`, `⟨Γ_* α, ·⟩ = (B_W α) ∘ g^*`, so base-changing along `y` kills it!
  have hsingle : ∀ (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d)
      (c₁ : ℂ),
      complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX)
        (c₁ ⊗ₜ[ℚ] correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
          (rightGysinCorr g hg hd Γtilde) α) y = 0 := by
    intro α c₁
    have hcomp_eq :
        smoothProjective_middleDegreePairing (d := d) toSpecX
            (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
              (rightGysinCorr g hg hd Γtilde) α) =
          (B_W α).comp (smoothProjective_pullback (d₁ := d_W) (d₂ := d) g hg d) := by
      ext β; exact hbilin α β
    have hbc_zero :
        LinearMap.baseChange ℂ
            (smoothProjective_middleDegreePairing (d := d) toSpecX
              (correspondenceAction (d := d) (toSpecX := toSpecX) (by omega : d ≤ 2 * d)
                (rightGysinCorr g hg hd Γtilde) α)) y = 0 := by
      rw [hcomp_eq, LinearMap.baseChange_comp, LinearMap.comp_apply, hkill, map_zero]
    let ridC : (ℂ ⊗[ℚ] ℚ) →ₗ[ℂ] ℂ :=
      (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap
    have hrelate : ∀ (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d)
        (y' : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d)),
        complexifyBilinForm (smoothProjective_middleDegreePairing (d := d) toSpecX)
            (c₁ ⊗ₜ[ℚ] u) y' =
          c₁ * ridC (LinearMap.baseChange ℂ
            (smoothProjective_middleDegreePairing (d := d) toSpecX u) y') := by
      intro u y'
      induction y' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, mul_add, ha, hb]
      | tmul c₂ β =>
        rw [complexifyBilinForm_tmul, LinearMap.baseChange_tmul]
        dsimp only [ridC]
        rw [LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
        simp only [eq_ratCast]; ring
    rw [hrelate _ y, hbc_zero, map_zero, mul_zero]
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul c₁ α =>
    rw [LinearMap.baseChange_tmul]
    exact hsingle α c₁

end LeftAndRightGysinCorrespondences

end HodgeConjecture.Cohomology
