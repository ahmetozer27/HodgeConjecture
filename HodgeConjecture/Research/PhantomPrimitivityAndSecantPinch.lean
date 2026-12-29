/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AtiyahDefectAndSemiregularityTest
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Phase 42A: Automatic Primitivity (§3.2) and G1 `ch₂ ≠ 0` Exact Pinch / Cayley–Hamilton Truncation

Without defining even a single new `structure` (`0 structure`, `0 sorry`, `0 admit`, `0 axiom`,
`0 opaque`), this standalone research module proves two fundamental structural results
unconditionally from first principles:

1. **Section 1 — Automatic Primitivity and Unpolarized `Phantom` Characterization (§3.2)**:
   - `coniveauOneOrthoSubspace` (`(N¹_sm H^{2m}(X))⊥`) and `unpolarizedPhantomSubspace`
     (`Hdg^m(X) ∩ (N¹_sm H^{2m}(X))⊥`) are defined without choosing any projective embedding/polarization.
   - `coniveauOneOrtho_le_primitive`: On any irreducible `2m`-fold (`m ≥ 2`) and for any projective
     embedding `e`, every class Poincaré-orthogonal to `N¹_sm H^{2m}` is **automatically primitive**
     (`(N¹_sm)⊥ ≤ P^{2m}(X, e)`).
   - `primitivePhantomSubspace_map_subtype_eq_unpolarized` &
     `primitivePhantomSubspace_image_embedding_independent`: Proves that the subspace `Phantom_{2m}(X, e)`
     is completely independent of the embedding/polarization `e`.
   - `fourfold_clayHodge_of_unpolarizedPhantom_eq_bot`: On 4-folds, without any primitivity precondition,
     lower-dimensional HC, or Lefschetz B assumption, `Hdg²(X) ∩ (N¹_sm H⁴)⊥ = ⊥ → Clay HC`.

2. **Section 2 — G1 `ch₂ ≠ 0` Exact Pinch (`r ≥ 6 ↔ r ≤ 5`) and Cayley–Hamilton Truncation**:
   - `intB_kahlerB_pow_six`, `weilFormB_re_sq_eq_im_sq`, `weilFormB_re_mul_im_eq_zero`,
     `weilFormB_im_sq_eq_neg32_vol`, `kahlerB_mul_weilFormB_eq_zero`: Purely algebraic intersection
     identities on `CohB` requiring no monomial expansion.
   - `transferred_secantChEO_selfEulerChar_eq_zero`: For every `δ ≠ 0`, the full HRR self-Euler
     characteristic of the transferred secant character `v₁(δ) = -16 · T(secantChEO 1)` is
     `χ(v₁(δ), v₁(δ)) = 0`.
   - `secantChEO_topChern_ne_zero_of_rank_le_five`: For `r ∈ {1, 2, 3, 4, 5}` and `2c ∈ ℤ \ {0}`,
     `c₆(r cos Ω_B + c · weilFormB.2) ≠ 0` — i.e., no vector bundle of rank `r ≤ 5` can realize
     the full `secantChEO` character (`r ≥ 6` is forced!).
   - `secantSl6Atiyah_exact_full_chernCharacter`: The rank `r = 6` rational matrix
     `secantSl6Atiyah ∈ sl₆(H^{1,1}(B_t, ℚ))` realizes `6 · v₁(1)` verbatim in all 7 degrees
     (`ch₀..ch₆`), yet annihilates the `J₆`-anticommuting 18D×15D = 270D block in all `q ≥ 0`
     (`secantSl6Atiyah_kills_anticommuting`).
   - `cayleyHamilton_semireg_truncation_general`: For any commutative `ℚ`-algebra `R`, any rank
     `r ≥ 1`, any `Δ : M_r(R)`, and any traceless `η ∈ sl_r(R)`,
     `σ₁(η) = … = σ_{r-1}(η) = 0 → ∀ n, tr(η Δⁿ) = 0` (universal Cayley–Hamilton truncation!).
   - `secant_rankSix_pigeonhole_pinch`: `r ≥ 6 → (r² - 1) · 15 ≥ 525 > 480 = ∑_{q=1}^4 h^{q,q+2}`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture
open scoped BigOperators Matrix TensorProduct

universe u

-- === SECTION 1: Automatic Primitivity (§3.2) and Unpolarized Phantom Characterization ===

section AutomaticPrimitivityAndUnpolarizedPhantom

/-- The Poincaré orthogonal complement `(N¹_sm H^{2m}(X))⊥ ⊆ H^{2m}(X, ℚ)` of the smooth coniveau-1
middle cohomology subspace `N¹_sm H^{2m}(X, ℚ)` (involves no choice of polarization or embedding!). -/
def coniveauOneOrthoSubspace {X : Scheme.{u}} (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) where
  carrier := { γ | ∀ u ∈ smoothConiveauOneMiddleSubspace m toSpecX,
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u γ = 0 }
  add_mem' := fun {a b} ha hb u hu ↦ by
    change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u (a + b) = 0
    rw [map_add, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ ↦ by
    change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u 0 = 0
    exact map_zero _
  smul_mem' := fun c {a} ha u hu ↦ by
    change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u (c • a) = 0
    rw [map_smul, ha u hu, smul_zero]

/-- **Unpolarized Phantom Subspace (`unpolarizedPhantomSubspace`)**:
`Hdg^m(X) ∩ (N¹_sm H^{2m}(X))⊥ ⊆ H^{2m}(X, ℚ)` — the definition involves neither primitivity nor choice of embedding. -/
def unpolarizedPhantomSubspace {X : Scheme.{u}} (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
  (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
    (toSpecC := toSpecX) m).hodgeClasses ⊓ coniveauOneOrthoSubspace m toSpecX

private lemma ppsp_middlePairing_eq_poincare {X : Scheme.{u}} {m : ℕ}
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
      cohomCast hsum
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) b x
          (cohomCast hb y)) := by
    rintro _ rfl hsum; rfl
  exact haux (by omega) _

private lemma ppsp_pullback_eq_zero_of_ortho_gysin {Y X : Scheme.{u}} {m d_Y : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (hlo : m ≤ d_Y) (hhi : d_Y < 2 * m)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hortho : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
        (2 * (d_Y - m)),
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) η) γ = 0) :
    smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0 := by
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi b (cohomCast hab u) =
        cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi a u) := by
    rintro a _ rfl u; rfl
  have hpair0 : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
      (2 * (d_Y - m)),
      smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
        (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) η
        (cohomCast (by omega : 2 * m = 2 * d_Y - 2 * (d_Y - m))
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ)) = 0 := by
    intro η
    have h1 := hortho η
    rw [ppsp_middlePairing_eq_poincare (m := m) (toSpecX := toSpecX),
      smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hi
        (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega),
      hpb_cast, cohomCast_comp] at h1
    exact h1
  have hlin0 : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - (d_Y - m)) ≤ 2 * d_Y)
      (cohomCast (by omega : 2 * m = 2 * (d_Y - (d_Y - m)))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ)) = 0 := by
    apply LinearMap.ext; intro u
    have hu := hpair0 (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - (d_Y - m)) =
      2 * (d_Y - m)) u)
    have hs := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY)
      (by omega : d_Y - m ≤ d_Y)
      (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - (d_Y - m)) = 2 * (d_Y - m)) u)
      (cohomCast (by omega : 2 * m = 2 * (d_Y - (d_Y - m)))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ))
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
  have hback := congrArg (cohomCast (by omega : 2 * (d_Y - (d_Y - m)) = 2 * m)) h0c
  rw [cohomCast_comp, map_zero] at hback
  exact hback

/-- **AUTOMATIC PRIMITIVITY THEOREM (`coniveauOneOrtho_le_primitive`)**:
For every irreducible `2m`-fold (`m ≥ 2`) and every projective embedding `e`, every class
Poincaré-orthogonal to the smooth coniveau-1 subspace (`N¹_sm H^{2m}(X)`) is **automatically primitive**! -/
theorem coniveauOneOrtho_le_primitive {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    coniveauOneOrthoSubspace m toSpecX ≤
      smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) := by
  intro γ hγ
  have hkill : ∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [IsProjectiveOverSpecC toSpecY]
      (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ = 0 := by
    intro Y toSpecY _ _ i hi
    exact ppsp_pullback_eq_zero_of_ortho_gysin i hi (by omega) (by omega) fun η ↦
      hγ _ (Submodule.subset_span
        ⟨Y, 2 * m - 1, toSpecY, inferInstance, inferInstance, i, hi, by omega, by omega, η, rfl⟩)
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
  exact hbert (2 * m) (by omega) γ hkill

/-- **EXACT PRIMITIVITY-FREE PHANTOM EQUALITY (`primitivePhantomSubspace_map_subtype_eq_unpolarized`)**:
The image of the subspace `Phantom_{2m}(X, e)` inside `H^{2m}(X, ℚ)` equals the unpolarized
intersection `Hdg^m(X) ∩ (N¹_sm H^{2m}(X))⊥` verbatim (the primitivity condition in the definition is redundant!). -/
theorem primitivePhantomSubspace_map_subtype_eq_unpolarized {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    (primitivePhantomSubspace (m := m) e).map (primitiveMiddleHodgeSubspace (m := m) e).subtype =
      unpolarizedPhantomSubspace m toSpecX := by
  apply le_antisymm
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨γ.prop.2, ?_⟩
    exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e γ).mp hγ
  · intro γ ⟨hγHdg, hγOrtho⟩
    have hγPrim := coniveauOneOrtho_le_primitive hm e hγOrtho
    refine ⟨⟨γ, hγPrim, hγHdg⟩, ?_, rfl⟩
    exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e
      ⟨γ, hγPrim, hγHdg⟩).mpr hγOrtho

/-- **POLARIZATION / EMBEDDING INDEPENDENCE (`primitivePhantomSubspace_image_embedding_independent`)**:
When two different projective embeddings `e₁, e₂` are chosen, even though the orthogonal projection
operator `Π_{Phantom}` depends on the polarization, the image of `Phantom_{2m}(X)` inside `H^{2m}(X, ℚ)` is identical. -/
theorem primitivePhantomSubspace_image_embedding_independent {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (e₁ e₂ : ProjectiveEmbedding toSpecX) :
    (primitivePhantomSubspace (m := m) e₁).map
        (primitiveMiddleHodgeSubspace (m := m) e₁).subtype =
      (primitivePhantomSubspace (m := m) e₂).map
        (primitiveMiddleHodgeSubspace (m := m) e₂).subtype := by
  rw [primitivePhantomSubspace_map_subtype_eq_unpolarized hm e₁,
    primitivePhantomSubspace_map_subtype_eq_unpolarized hm e₂]

/-- Unpolarized phantom vanishing is equivalent to `primitivePhantomSubspace e = ⊥`. -/
theorem unpolarizedPhantomSubspace_eq_bot_iff {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    unpolarizedPhantomSubspace m toSpecX = ⊥ ↔ primitivePhantomSubspace (m := m) e = ⊥ := by
  rw [← primitivePhantomSubspace_map_subtype_eq_unpolarized hm e]
  constructor
  · intro hbot
    rw [Submodule.eq_bot_iff]
    intro γ hγ
    have hmem : γ.val ∈ (⊥ : Submodule ℚ _) := hbot ▸ ⟨γ, hγ, rfl⟩
    exact Subtype.ext ((Submodule.mem_bot ℚ).mp hmem)
  · intro hbot
    rw [hbot, Submodule.map_bot]

/-- **PRIMITIVITY-FREE & LEFSCHETZ-B-FREE `N¹` HODGE THEOREM ON 4-FOLDS
(`fourfold_clayHodge_of_unpolarizedPhantom_eq_bot`)**:
On any irreducible smooth projective 4-fold, the condition `Hdg²(X) ∩ (N¹_sm H⁴(X))⊥ = ⊥`
(without any embedding, primitivity, lower-dimensional HC, or Lefschetz B assumption) directly
and unconditionally yields the official Clay Hodge Conjecture (`SatisfiesClayHodgeConjecture 4 toSpecX`)! -/
theorem fourfold_clayHodge_of_unpolarizedPhantom_eq_bot {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [hprojX : IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hZero : unpolarizedPhantomSubspace 2 toSpecX = ⊥) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  obtain ⟨e⟩ := hprojX.exists_closedImmersion
  have hNoPh : NoEvenDimPrimitivePhantom 2 toSpecX := by
    intro e' γ hPrim hHdg hKill
    have hmem : γ ∈ unpolarizedPhantomSubspace 2 toSpecX := by
      rw [← primitivePhantomSubspace_map_subtype_eq_unpolarized (m := 2) le_rfl e']
      exact ⟨⟨γ, hPrim, hHdg⟩, hKill, rfl⟩
    rw [hZero] at hmem
    exact (Submodule.mem_bot ℚ).mp hmem
  have hProj : HasRightConiveauOneHodgeProjector (m := 2) e :=
    (hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom (m := 2) le_rfl
      toSpecX e).mpr hNoPh
  exact satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector toSpecX e hProj

end AutomaticPrimitivityAndUnpolarizedPhantom

-- === SECTION 2: G1 `ch₂ ≠ 0` Exact Pinch (`r ≥ 6 ↔ r ≤ 5`) and Cayley–Hamilton Truncation ===

section SecantCh2PinchAndCayleyHamilton

/-- Fundamental class integral `∫_{B_t} : H•(B_t, ℚ) →ₗ[ℚ] ℚ` on `B_t = A_t × E²`
(coefficient of `e₀∧e₁∧…∧e₁₁`). -/
def intB : CohB →ₗ[ℚ] ℚ where
  toFun β := extCoord 12 β Finset.univ
  map_add' x y := by simp
  map_smul' c x := by simp

/-- 6 temel `(1, 1)` blok 2-formu `wB k = e_{2k} ∧ e_{2k+1}` (`k : Fin 6`). -/
def wB (k : Fin 6) : CohB :=
  eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val + 1, by omega⟩

/-- `B_t` üzerindeki temel 12-form `volB = wB 0 * wB 1 * wB 2 * wB 3 * wB 4 * wB 5`. -/
def volB : CohB :=
  wB 0 * wB 1 * wB 2 * wB 3 * wB 4 * wB 5

private lemma wB_mem_even (k : Fin 6) : wB k ∈ evenSubalgebra 12 :=
  Algebra.subset_adjoin ⟨⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩, rfl⟩

private lemma wB_comm (k : Fin 6) (y : CohB) : wB k * y = y * wB k :=
  evenSubalgebra_central 12 (wB_mem_even k) y

private lemma wB_sq (k : Fin 6) : wB k * wB k = 0 := by
  dsimp only [wB]
  set a := eB ⟨2 * k.val, by omega⟩
  set b := eB ⟨2 * k.val + 1, by omega⟩
  have ha2 : a * a = 0 := ExteriorAlgebra.ι_sq_zero _
  have hab : b * a = -(a * b) := ι_anticomm _ _
  calc a * b * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = a * (-(a * b)) * b := by rw [hab]
    _ = -((a * a) * b * b) := by noncomm_ring
    _ = 0 := by rw [ha2]; noncomm_ring

private lemma wB_mul_eB_even (k : Fin 6) : wB k * eB ⟨2 * k.val, by omega⟩ = 0 := by
  dsimp only [wB]
  have ha2 : eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val, by omega⟩ = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  have hab : eB ⟨2 * k.val + 1, by omega⟩ * eB ⟨2 * k.val, by omega⟩ =
      -(eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val + 1, by omega⟩) := ι_anticomm _ _
  calc eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val + 1, by omega⟩ * eB ⟨2 * k.val, by omega⟩
      = eB ⟨2 * k.val, by omega⟩ *
          (eB ⟨2 * k.val + 1, by omega⟩ * eB ⟨2 * k.val, by omega⟩) := by rw [mul_assoc]
    _ = -(eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val, by omega⟩ *
          eB ⟨2 * k.val + 1, by omega⟩) := by rw [hab]; noncomm_ring
    _ = 0 := by rw [ha2]; noncomm_ring

private lemma wB_mul_eB_odd (k : Fin 6) : wB k * eB ⟨2 * k.val + 1, by omega⟩ = 0 := by
  dsimp only [wB]
  have hb2 : eB ⟨2 * k.val + 1, by omega⟩ * eB ⟨2 * k.val + 1, by omega⟩ = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  rw [mul_assoc, hb2, mul_zero]

private lemma kahlerB_eq_wB (δ : ℚ) :
    kahlerB δ = wB 0 + wB 1 + wB 2 + δ⁻¹ • wB 3 + wB 4 + δ⁻¹ • wB 5 := by
  dsimp only [kahlerB, kahlerA, kahlerE, wB]
  simp only [map_add, map_smul, map_mul, pullA, pullE, eA, eE, eB, ExteriorAlgebra.map_apply_ι]
  have hA : ∀ k : Fin 8,
      ExteriorAlgebra.ι ℚ (inclA (Pi.single k (1 : ℚ))) =
        ExteriorAlgebra.ι ℚ (Pi.single (⟨k.val, by omega⟩ : Fin 12) (1 : ℚ)) := fun k ↦ by
    congr 1; funext j
    dsimp only [inclA, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : j.val < 8
    · simp only [hj, ↓reduceDIte, Pi.single_apply]
      by_cases h1 : (⟨j.val, hj⟩ : Fin 8) = k
      · have h2 : j = ⟨k.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
        simp [h2]
      · have h2 : j ≠ ⟨k.val, by omega⟩ := fun hh ↦
          h1 (Fin.ext (by simpa using congrArg Fin.val hh))
        simp [h1, h2]
    · have h2 : j ≠ ⟨k.val, by omega⟩ := fun hh ↦ hj (by rw [hh]; exact k.isLt)
      simp [hj, h2]
  have hE : ∀ k : Fin 4,
      ExteriorAlgebra.ι ℚ (inclE (Pi.single k (1 : ℚ))) =
        ExteriorAlgebra.ι ℚ (Pi.single (⟨k.val + 8, by omega⟩ : Fin 12) (1 : ℚ)) := fun k ↦ by
    congr 1; funext j
    dsimp only [inclE, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : 8 ≤ j.val
    · simp only [hj, ↓reduceDIte, Pi.single_apply]
      by_cases h1 : (⟨j.val - 8, by omega⟩ : Fin 4) = k
      · have h2 : j = ⟨k.val + 8, by omega⟩ := by
          ext; have := congrArg Fin.val h1; dsimp at this ⊢; omega
        simp [h2]
      · have h2 : j ≠ ⟨k.val + 8, by omega⟩ := fun hh ↦ h1 (by
          ext; have := congrArg Fin.val hh; dsimp at this ⊢; omega)
        simp [h1, h2]
    · have h2 : j ≠ ⟨k.val + 8, by omega⟩ := fun hh ↦ hj (by rw [hh]; dsimp; omega)
      simp [hj, h2]
  simp only [hA, hE]
  abel

private lemma ppsp_kahlerB_mem_even (δ : ℚ) : kahlerB δ ∈ evenSubalgebra 12 := by
  rw [kahlerB_eq_wB]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (wB_mem_even 0) (wB_mem_even 1))
    (wB_mem_even 2)) (Subalgebra.smul_mem _ (wB_mem_even 3) _)) (wB_mem_even 4))
    (Subalgebra.smul_mem _ (wB_mem_even 5) _)

private lemma kahlerB_pow_six_eq (δ : ℚ) :
    (kahlerB δ) ^ 6 = (720 * δ⁻¹ ^ 2) • volB := by
  let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
  let x : Fin 6 → EvenCohB := fun k ↦ ⟨wB k, wB_mem_even k⟩
  have hsq : ∀ k : Fin 6, x k ^ 2 = 0 := fun k ↦ Subtype.ext (by rw [pow_two]; exact wB_sq k)
  let d : EvenCohB := algebraMap ℚ EvenCohB δ⁻¹
  let S : EvenCohB := x 0 + x 1 + x 2 + d * x 3 + x 4 + d * x 5
  have hS_val : S.val = kahlerB δ := by
    rw [kahlerB_eq_wB]
    simp only [S, x, d, Subalgebra.coe_add, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
      smul_mul_assoc, one_mul]
  have h6 : S ^ 6 = (algebraMap ℚ EvenCohB (720 * δ⁻¹ ^ 2)) *
      (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) := by
    have hbin : ∀ u v : EvenCohB, u ^ 2 = 0 →
        (u + v) ^ 6 = v ^ 6 + 6 * u * v ^ 5 ∧
        (u + v) ^ 5 = v ^ 5 + 5 * u * v ^ 4 ∧
        (u + v) ^ 4 = v ^ 4 + 4 * u * v ^ 3 ∧
        (u + v) ^ 3 = v ^ 3 + 3 * u * v ^ 2 ∧
        (u + v) ^ 2 = v ^ 2 + 2 * u * v := fun u v hu ↦ by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · linear_combination (u ^ 4 + 6 * u ^ 3 * v + 15 * u ^ 2 * v ^ 2 + 20 * u * v ^ 3 +
          15 * v ^ 4) * hu
      · linear_combination (u ^ 3 + 5 * u ^ 2 * v + 10 * u * v ^ 2 + 10 * v ^ 3) * hu
      · linear_combination (u ^ 2 + 4 * u * v + 6 * v ^ 2) * hu
      · linear_combination (u + 3 * v) * hu
      · linear_combination hu
    have hdx3 : (d * x 3) ^ 2 = 0 := by rw [mul_pow, hsq 3, mul_zero]
    have hdx5 : (d * x 5) ^ 2 = 0 := by rw [mul_pow, hsq 5, mul_zero]
    have hs5 : (x 4 + d * x 5) ^ 2 = 2 * x 4 * (d * x 5) := by
      have := (hbin (x 4) (d * x 5) (hsq 4)).2.2.2.2; rw [hdx5, zero_add] at this; exact this
    have hs5_3 : (x 4 + d * x 5) ^ 3 = 0 := by
      rw [pow_succ, hs5]; linear_combination 2 * (d * x 5) * hsq 4 + 2 * x 4 * hdx5
    have hs4 : (d * x 3 + (x 4 + d * x 5)) ^ 3 = 6 * (d * x 3) * x 4 * (d * x 5) := by
      have := (hbin (d * x 3) (x 4 + d * x 5) hdx3).2.2.2.1
      rw [hs5_3, zero_add, hs5] at this; rw [this]; ring
    have hs4_4 : (d * x 3 + (x 4 + d * x 5)) ^ 4 = 0 := by
      rw [pow_succ, hs4]
      linear_combination 6 * x 4 * (d * x 5) * hdx3 + 6 * (d * x 3) * (d * x 5) * hsq 4 +
        6 * (d * x 3) * x 4 * hdx5
    have hs3 : (x 2 + (d * x 3 + (x 4 + d * x 5))) ^ 4 =
        24 * x 2 * (d * x 3) * x 4 * (d * x 5) := by
      have := (hbin (x 2) (d * x 3 + (x 4 + d * x 5)) (hsq 2)).2.2.1
      rw [hs4_4, zero_add, hs4] at this; rw [this]; ring
    have hs3_5 : (x 2 + (d * x 3 + (x 4 + d * x 5))) ^ 5 = 0 := by
      rw [pow_succ, hs3]
      linear_combination 24 * (d * x 3) * x 4 * (d * x 5) * hsq 2 +
        24 * x 2 * x 4 * (d * x 5) * hdx3 + 24 * x 2 * (d * x 3) * (d * x 5) * hsq 4 +
        24 * x 2 * (d * x 3) * x 4 * hdx5
    have hs2 : (x 1 + (x 2 + (d * x 3 + (x 4 + d * x 5)))) ^ 5 =
        120 * x 1 * x 2 * (d * x 3) * x 4 * (d * x 5) := by
      have := (hbin (x 1) (x 2 + (d * x 3 + (x 4 + d * x 5))) (hsq 1)).2.1
      rw [hs3_5, zero_add, hs3] at this; rw [this]; ring
    have hs2_6 : (x 1 + (x 2 + (d * x 3 + (x 4 + d * x 5)))) ^ 6 = 0 := by
      rw [pow_succ, hs2]
      linear_combination 120 * x 2 * (d * x 3) * x 4 * (d * x 5) * hsq 1 +
        120 * x 1 * (d * x 3) * x 4 * (d * x 5) * hsq 2 +
        120 * x 1 * x 2 * x 4 * (d * x 5) * hdx3 +
        120 * x 1 * x 2 * (d * x 3) * (d * x 5) * hsq 4 +
        120 * x 1 * x 2 * (d * x 3) * x 4 * hdx5
    have hS_re : S = x 0 + (x 1 + (x 2 + (d * x 3 + (x 4 + d * x 5)))) := by dsimp [S]; ring
    rw [hS_re, (hbin (x 0) _ (hsq 0)).1, hs2_6, zero_add, hs2]
    have hmap : algebraMap ℚ EvenCohB (720 * δ⁻¹ ^ 2) = 720 * d ^ 2 := by
      dsimp only [d]; rw [map_mul, map_pow, map_ofNat]
    rw [hmap]; ring
  have hval := congrArg Subtype.val h6
  rw [Subalgebra.coe_pow, hS_val] at hval
  simpa only [volB, x, Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
    OneMemClass.coe_one, smul_mul_assoc, one_mul] using hval

private lemma intB_volB : intB volB = 1 := by
  have hrep : ∀ k : Fin 12, extRep 12 (eB k) = extMulOp 12 k := fun k ↦ by
    dsimp only [extRep, eB]
    rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  let tail : ℕ → Finset (Fin 12) := fun k ↦ Finset.univ.filter (fun i : Fin 12 ↦ k ≤ i.val)
  have hstep : ∀ (k : Fin 12) (F : Finset (Fin 12) → ℚ),
      extMulOp 12 k F (tail k.val) = F (tail (k.val + 1)) := fun k F ↦ by
    dsimp only [extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hmem : k ∈ tail k.val := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    have hflt : (tail k.val).filter (· < k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx; simp only [tail, Finset.mem_filter] at hx
      exact not_lt.mpr hx.2
    have herase : (tail k.val).erase k = tail (k.val + 1) := by
      ext x; simp only [tail, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩; have : x.val ≠ k.val := fun h ↦ hne (Fin.ext h); omega
      · intro hge; exact ⟨fun h ↦ by subst h; omega, by omega⟩
    simp only [hmem, ↓reduceIte, hflt, Finset.card_empty, pow_zero, one_mul, herase]
  have hstep' : ∀ (n : ℕ) (hn : n < 12) (F : Finset (Fin 12) → ℚ),
      extMulOp 12 ⟨n, hn⟩ F (tail n) = F (tail (n + 1)) := fun n hn F ↦ hstep ⟨n, hn⟩ F
  have ht0 : tail 0 = Finset.univ := by ext x; simp [tail]
  have ht12 : tail 12 = ∅ := by
    ext x; simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; exact not_le.mpr x.isLt
  change extRep 12 volB (fun s ↦ if s = ∅ then 1 else 0) Finset.univ = 1
  dsimp only [volB, wB]
  simp only [map_mul, hrep]
  change extMulOp 12 ⟨0, by decide⟩ (extMulOp 12 ⟨1, by decide⟩ (extMulOp 12 ⟨2, by decide⟩
    (extMulOp 12 ⟨3, by decide⟩ (extMulOp 12 ⟨4, by decide⟩ (extMulOp 12 ⟨5, by decide⟩
    (extMulOp 12 ⟨6, by decide⟩ (extMulOp 12 ⟨7, by decide⟩ (extMulOp 12 ⟨8, by decide⟩
    (extMulOp 12 ⟨9, by decide⟩ (extMulOp 12 ⟨10, by decide⟩ (extMulOp 12 ⟨11, by decide⟩
      (fun s ↦ if s = ∅ then 1 else 0)))))))))))) Finset.univ = 1
  rw [← ht0, hstep' 0 (by decide), hstep' 1 (by decide), hstep' 2 (by decide),
    hstep' 3 (by decide), hstep' 4 (by decide), hstep' 5 (by decide), hstep' 6 (by decide),
    hstep' 7 (by decide), hstep' 8 (by decide), hstep' 9 (by decide), hstep' 10 (by decide),
    hstep' 11 (by decide), ht12]
  simp

/-- **`∫_{B_t} Ω_B(δ)⁶ = 720 / δ²` (`intB_kahlerB_pow_six`)**:
For every `δ ≠ 0`, the 6-fold Kähler volume is exactly `720 / δ²` (in particular, `720` for `δ = 1`,
`80` for non-norm `δ = 3`). -/
theorem intB_kahlerB_pow_six (δ : ℚ) :
    intB ((kahlerB δ) ^ 6) = 720 / δ ^ 2 := by
  rw [kahlerB_pow_six_eq, map_smul, intB_volB, smul_eq_mul, mul_one, div_eq_mul_inv, inv_pow]

/-- Complex conjugation `(u, v) ↦ (u, -v)` on `CohB × CohB`. -/
private def ppspCconjB (x : CohB × CohB) : CohB × CohB := (x.1, -x.2)

private lemma cmulB_assoc' (x y z : CohB × CohB) :
    cmulB (cmulB x y) z = cmulB x (cmulB y z) := by
  ext <;> dsimp only [cmulB] <;> noncomm_ring

private lemma ppspCconjB_cmulB (x y : CohB × CohB) :
    ppspCconjB (cmulB x y) = cmulB (ppspCconjB x) (ppspCconjB y) := by
  ext <;> dsimp only [ppspCconjB, cmulB] <;> noncomm_ring

private lemma isDeg1_eB_anticomm :
    ∀ a : Fin 6, ∃ v1 v2 : Fin 12 → ℚ,
      (gVec a).1 = ExteriorAlgebra.ι ℚ v1 ∧ (gVec a).2 = ExteriorAlgebra.ι ℚ v2 := fun a ↦ by
  fin_cases a
  · exact ⟨Pi.single 0 1, Pi.single 1 1, rfl, rfl⟩
  · exact ⟨Pi.single 2 1, Pi.single 3 1, rfl, rfl⟩
  · exact ⟨Pi.single 8 1, Pi.single 9 1, rfl, rfl⟩
  · exact ⟨Pi.single 4 1, -Pi.single 5 1, rfl, by simp [gVec, eB]⟩
  · exact ⟨Pi.single 6 1, -Pi.single 7 1, rfl, by simp [gVec, eB]⟩
  · exact ⟨Pi.single 10 1, -Pi.single 11 1, rfl, by simp [gVec, eB]⟩

private lemma cmulB_deg1_anticomm (a b : Fin 6) :
    cmulB (gVec a) (gVec b) = -(cmulB (gVec b) (gVec a)) := by
  rcases isDeg1_eB_anticomm a with ⟨u1, u2, ha1, ha2⟩
  rcases isDeg1_eB_anticomm b with ⟨v1, v2, hb1, hb2⟩
  have h11 : ExteriorAlgebra.ι ℚ u1 * ExteriorAlgebra.ι ℚ v1 =
      -(ExteriorAlgebra.ι ℚ v1 * ExteriorAlgebra.ι ℚ u1) := ι_anticomm u1 v1
  have h12 : ExteriorAlgebra.ι ℚ u1 * ExteriorAlgebra.ι ℚ v2 =
      -(ExteriorAlgebra.ι ℚ v2 * ExteriorAlgebra.ι ℚ u1) := ι_anticomm u1 v2
  have h21 : ExteriorAlgebra.ι ℚ u2 * ExteriorAlgebra.ι ℚ v1 =
      -(ExteriorAlgebra.ι ℚ v1 * ExteriorAlgebra.ι ℚ u2) := ι_anticomm u2 v1
  have h22 : ExteriorAlgebra.ι ℚ u2 * ExteriorAlgebra.ι ℚ v2 =
      -(ExteriorAlgebra.ι ℚ v2 * ExteriorAlgebra.ι ℚ u2) := ι_anticomm u2 v2
  ext
  · dsimp only [cmulB, Prod.fst_neg]; rw [ha1, ha2, hb1, hb2, h11, h22]; abel
  · dsimp only [cmulB, Prod.snd_neg]; rw [ha1, ha2, hb1, hb2, h12, h21]; abel

private lemma cmulB_gVec_self (a : Fin 6) : cmulB (gVec a) (gVec a) = 0 := by
  rcases isDeg1_eB_anticomm a with ⟨u1, u2, ha1, ha2⟩
  have h1 : ExteriorAlgebra.ι ℚ u1 * ExteriorAlgebra.ι ℚ u1 = 0 := ExteriorAlgebra.ι_sq_zero u1
  have h2 : ExteriorAlgebra.ι ℚ u2 * ExteriorAlgebra.ι ℚ u2 = 0 := ExteriorAlgebra.ι_sq_zero u2
  have h12 : ExteriorAlgebra.ι ℚ u1 * ExteriorAlgebra.ι ℚ u2 =
      -(ExteriorAlgebra.ι ℚ u2 * ExteriorAlgebra.ι ℚ u1) := ι_anticomm u1 u2
  ext <;> dsimp only [cmulB, Prod.fst_zero, Prod.snd_zero] <;>
    rw [ha1, ha2]
  · rw [h1, h2, sub_self]
  · rw [h12]; abel

private lemma cmulB_gVec_conj (a : Fin 6) :
    cmulB (gVec a) (ppspCconjB (gVec a)) =
      (0, (-2 * sixfoldGSign a) • wB (slotOfG a)) := by
  have h0 : ∀ i : Fin 12, eB i * eB i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have hswap : ∀ i j : Fin 12, eB j * eB i = -(eB i * eB j) := fun i j ↦ ι_anticomm _ _
  have hpos : ∀ k : Fin 6,
      cmulB (eB ⟨2 * k.val, by omega⟩, eB ⟨2 * k.val + 1, by omega⟩)
        (ppspCconjB (eB ⟨2 * k.val, by omega⟩, eB ⟨2 * k.val + 1, by omega⟩)) =
        (0, (-2 : ℚ) • wB k) := fun k ↦ by
    ext <;> dsimp only [cmulB, ppspCconjB, wB]
    · rw [mul_neg, sub_neg_eq_add, h0, h0, add_zero]
    · rw [mul_neg, hswap]; module
  have hneg : ∀ k : Fin 6,
      cmulB (eB ⟨2 * k.val, by omega⟩, -eB ⟨2 * k.val + 1, by omega⟩)
        (ppspCconjB (eB ⟨2 * k.val, by omega⟩, -eB ⟨2 * k.val + 1, by omega⟩)) =
        (0, (2 : ℚ) • wB k) := fun k ↦ by
    ext <;> dsimp only [cmulB, ppspCconjB, wB]
    · rw [neg_neg, neg_mul, sub_neg_eq_add, h0, h0, add_zero]
    · rw [neg_neg, neg_mul, hswap]; module
  fin_cases a
  · simpa [gVec, sixfoldGSign, slotOfG] using hpos 0
  · simpa [gVec, sixfoldGSign, slotOfG] using hpos 1
  · simpa [gVec, sixfoldGSign, slotOfG] using hpos 4
  · simpa [gVec, sixfoldGSign, slotOfG] using hneg 2
  · simpa [gVec, sixfoldGSign, slotOfG] using hneg 3
  · simpa [gVec, sixfoldGSign, slotOfG] using hneg 5

private lemma cmulB_gVec_conj_anticomm (a b : Fin 6) (_ : a ≠ b) :
    cmulB (gVec a) (ppspCconjB (gVec b)) = -(cmulB (ppspCconjB (gVec b)) (gVec a)) := by
  rcases isDeg1_eB_anticomm a with ⟨u1, u2, ha1, ha2⟩
  rcases isDeg1_eB_anticomm b with ⟨v1, v2, hb1, hb2⟩
  have h11 : ExteriorAlgebra.ι ℚ u1 * ExteriorAlgebra.ι ℚ v1 =
      -(ExteriorAlgebra.ι ℚ v1 * ExteriorAlgebra.ι ℚ u1) := ι_anticomm u1 v1
  have h12 : ExteriorAlgebra.ι ℚ u1 * ExteriorAlgebra.ι ℚ v2 =
      -(ExteriorAlgebra.ι ℚ v2 * ExteriorAlgebra.ι ℚ u1) := ι_anticomm u1 v2
  have h21 : ExteriorAlgebra.ι ℚ u2 * ExteriorAlgebra.ι ℚ v1 =
      -(ExteriorAlgebra.ι ℚ v1 * ExteriorAlgebra.ι ℚ u2) := ι_anticomm u2 v1
  have h22 : ExteriorAlgebra.ι ℚ u2 * ExteriorAlgebra.ι ℚ v2 =
      -(ExteriorAlgebra.ι ℚ v2 * ExteriorAlgebra.ι ℚ u2) := ι_anticomm u2 v2
  ext <;> dsimp only [cmulB, ppspCconjB, Prod.fst_neg, Prod.snd_neg] <;>
    rw [ha1, ha2, hb1, hb2] <;> simp only [mul_neg, neg_mul, h11, h12, h21, h22] <;> abel

private lemma cmulB_neg_left (x y : CohB × CohB) : cmulB (-x) y = -cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring

private lemma cmulB_neg_right (x y : CohB × CohB) : cmulB x (-y) = -cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring

private lemma cmulB_zero_left' (y : CohB × CohB) : cmulB 0 y = 0 := by
  ext <;> dsimp only [cmulB, Prod.fst_zero, Prod.snd_zero] <;> noncomm_ring

private lemma cmulB_zero_right' (x : CohB × CohB) : cmulB x 0 = 0 := by
  ext <;> dsimp only [cmulB, Prod.fst_zero, Prod.snd_zero] <;> noncomm_ring

private lemma gVec_pair_mem_even (a b : Fin 6) :
    (cmulB (gVec a) (gVec b)).1 ∈ evenSubalgebra 12 ∧
    (cmulB (gVec a) (gVec b)).2 ∈ evenSubalgebra 12 := by
  have hι : ∀ u v : Fin 12 → ℚ,
      ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v ∈ evenSubalgebra 12 := fun u v ↦ by
    have hu : u = ∑ i : Fin 12, u i • Pi.single i (1 : ℚ) := by funext k; simp [Pi.single_apply]
    have hv : v = ∑ j : Fin 12, v j • Pi.single j (1 : ℚ) := by funext k; simp [Pi.single_apply]
    rw [hu, hv, map_sum, map_sum, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
    have hgen : ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ) : Fin 12 → ℚ) *
        ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ) : Fin 12 → ℚ) ∈ evenSubalgebra 12 :=
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ hgen _) _
  rcases isDeg1_eB_anticomm a with ⟨u1, u2, ha1, ha2⟩
  rcases isDeg1_eB_anticomm b with ⟨v1, v2, hb1, hb2⟩
  dsimp only [cmulB]; rw [ha1, ha2, hb1, hb2]
  exact ⟨sub_mem (hι u1 v1) (hι u2 v2), add_mem (hι u1 v2) (hι u2 v1)⟩

/-- The elements of `weilFormB` are even-degree (`evenSubalgebra 12`). -/
lemma weilFormB_mem_even :
    weilFormB.1 ∈ evenSubalgebra 12 ∧ weilFormB.2 ∈ evenSubalgebra 12 := by
  have hmul : ∀ x y : CohB × CohB,
      (x.1 ∈ evenSubalgebra 12 ∧ x.2 ∈ evenSubalgebra 12) →
      (y.1 ∈ evenSubalgebra 12 ∧ y.2 ∈ evenSubalgebra 12) →
      ((cmulB x y).1 ∈ evenSubalgebra 12 ∧ (cmulB x y).2 ∈ evenSubalgebra 12) :=
    fun x y hx hy ↦ ⟨sub_mem (mul_mem hx.1 hy.1) (mul_mem hx.2 hy.2),
      add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  have hre : weilFormB =
      cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (cmulB (gVec 2) (gVec 3)))
        (cmulB (gVec 4) (gVec 5)) := by
    dsimp only [weilFormB]; simp only [cmulB_assoc']
  rw [hre]
  exact hmul _ _ (hmul _ _ (gVec_pair_mem_even 0 1) (gVec_pair_mem_even 2 3))
    (gVec_pair_mem_even 4 5)

/-- **KÄHLER PRIMITIVITY OF THE WEIL CLASS (`kahlerB_mul_weilFormB_eq_zero`)**:
For every `δ ∈ ℚ`, `Ω_B(δ) ∧ weilFormB.1 = 0` and `Ω_B(δ) ∧ weilFormB.2 = 0`! -/
theorem kahlerB_mul_weilFormB_eq_zero (δ : ℚ) :
    kahlerB δ * weilFormB.1 = 0 ∧ kahlerB δ * weilFormB.2 = 0 := by
  have hw_kill : ∀ k : Fin 6, wB k * weilFormB.1 = 0 ∧ wB k * weilFormB.2 = 0 := by
    intro k
    have hg : ∀ a : Fin 6,
        wB (slotOfG a) * (gVec a).1 = 0 ∧ wB (slotOfG a) * (gVec a).2 = 0 := fun a ↦ by
      fin_cases a
      · exact ⟨wB_mul_eB_even 0, wB_mul_eB_odd 0⟩
      · exact ⟨wB_mul_eB_even 1, wB_mul_eB_odd 1⟩
      · exact ⟨wB_mul_eB_even 4, wB_mul_eB_odd 4⟩
      · exact ⟨wB_mul_eB_even 2, by
          have h := wB_mul_eB_odd 2; change wB 2 * eB 5 = 0 at h
          change wB 2 * -eB 5 = 0; rw [mul_neg, h, neg_zero]⟩
      · exact ⟨wB_mul_eB_even 3, by
          have h := wB_mul_eB_odd 3; change wB 3 * eB 7 = 0 at h
          change wB 3 * -eB 7 = 0; rw [mul_neg, h, neg_zero]⟩
      · exact ⟨wB_mul_eB_even 5, by
          have h := wB_mul_eB_odd 5; change wB 5 * eB 11 = 0 at h
          change wB 5 * -eB 11 = 0; rw [mul_neg, h, neg_zero]⟩
    have hcmul_l : ∀ (w : CohB) (hw : ∀ y, w * y = y * w) (x y : CohB × CohB),
        (w * x.1 = 0 ∧ w * x.2 = 0) →
        (w * (cmulB x y).1 = 0 ∧ w * (cmulB x y).2 = 0) := fun w _ x y ⟨h1, h2⟩ ↦ by
      dsimp only [cmulB]
      exact ⟨by rw [mul_sub, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, sub_self],
        by rw [mul_add, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, add_zero]⟩
    have hcmul_r : ∀ (w : CohB) (hw : ∀ y, w * y = y * w) (x y : CohB × CohB),
        (w * y.1 = 0 ∧ w * y.2 = 0) →
        (w * (cmulB x y).1 = 0 ∧ w * (cmulB x y).2 = 0) := fun w hw x y ⟨h1, h2⟩ ↦ by
      dsimp only [cmulB]
      refine ⟨?_, ?_⟩
      · rw [mul_sub, ← mul_assoc, hw x.1, mul_assoc, h1, mul_zero, ← mul_assoc, hw x.2,
          mul_assoc, h2, mul_zero, sub_self]
      · rw [mul_add, ← mul_assoc, hw x.1, mul_assoc, h2, mul_zero, ← mul_assoc, hw x.2,
          mul_assoc, h1, mul_zero, add_zero]
    dsimp only [weilFormB]
    fin_cases k
    · exact hcmul_l _ (wB_comm 0) _ _ (hcmul_l _ (wB_comm 0) _ _
        (hcmul_l _ (wB_comm 0) _ _ (hcmul_l _ (wB_comm 0) _ _
          (hcmul_l _ (wB_comm 0) _ _ (hg 0)))))
    · exact hcmul_l _ (wB_comm 1) _ _ (hcmul_l _ (wB_comm 1) _ _
        (hcmul_l _ (wB_comm 1) _ _ (hcmul_l _ (wB_comm 1) _ _
          (hcmul_r _ (wB_comm 1) _ _ (hg 1)))))
    · exact hcmul_l _ (wB_comm 2) _ _ (hcmul_l _ (wB_comm 2) _ _
        (hcmul_r _ (wB_comm 2) _ _ (hg 3)))
    · exact hcmul_l _ (wB_comm 3) _ _ (hcmul_r _ (wB_comm 3) _ _ (hg 4))
    · exact hcmul_l _ (wB_comm 4) _ _ (hcmul_l _ (wB_comm 4) _ _
        (hcmul_l _ (wB_comm 4) _ _ (hcmul_r _ (wB_comm 4) _ _ (hg 2))))
    · exact hcmul_r _ (wB_comm 5) _ _ (hg 5)
  rw [kahlerB_eq_wB]
  constructor
  · simp only [add_mul, smul_mul_assoc, (hw_kill 0).1, (hw_kill 1).1, (hw_kill 2).1,
      (hw_kill 3).1, (hw_kill 4).1, (hw_kill 5).1, smul_zero, add_zero]
  · simp only [add_mul, smul_mul_assoc, (hw_kill 0).2, (hw_kill 1).2, (hw_kill 2).2,
      (hw_kill 3).2, (hw_kill 4).2, (hw_kill 5).2, smul_zero, add_zero]

/-- **WEIL COMPLEX ISOTROPY AND SELF-INTERSECTION THEOREM (`weilFormB_squares_and_pairing`)**:
1. `weilFormB.1 ^ 2 = weilFormB.2 ^ 2`,
2. `weilFormB.1 * weilFormB.2 = 0`,
3. `weilFormB.2 ^ 2 = (-32 : ℚ) • volB` (hence `intB (weilFormB.2 ^ 2) = -32` and
   `weilFormB.2 ^ 2 = (-2 / 45 : ℚ) • (kahlerB 1) ^ 6`)! -/
theorem weilFormB_squares_and_pairing :
    weilFormB.1 * weilFormB.1 = weilFormB.2 * weilFormB.2 ∧
    weilFormB.1 * weilFormB.2 = 0 ∧
    weilFormB.2 * weilFormB.2 = (-32 : ℚ) • volB ∧
    intB (weilFormB.2 * weilFormB.2) = -32 ∧
    weilFormB.2 * weilFormB.2 = (-2 / 45 : ℚ) • (kahlerB 1) ^ 6 := by
  have hsq_zero : cmulB weilFormB weilFormB = 0 := by
    let g := gVec
    have h05 : cmulB (g 5) (g 0) = -cmulB (g 0) (g 5) := cmulB_deg1_anticomm 5 0
    have h04 : cmulB (g 4) (g 0) = -cmulB (g 0) (g 4) := cmulB_deg1_anticomm 4 0
    have h03 : cmulB (g 3) (g 0) = -cmulB (g 0) (g 3) := cmulB_deg1_anticomm 3 0
    have h02 : cmulB (g 2) (g 0) = -cmulB (g 0) (g 2) := cmulB_deg1_anticomm 2 0
    have h01 : cmulB (g 1) (g 0) = -cmulB (g 0) (g 1) := cmulB_deg1_anticomm 1 0
    have hpull : ∀ x y z : CohB × CohB, cmulB x y = -cmulB y x →
        cmulB x (cmulB y z) = -cmulB y (cmulB x z) := fun x y z hxy ↦ by
      rw [← cmulB_assoc', hxy, cmulB_neg_left, cmulB_assoc']
    have hmove : cmulB (g 0) (cmulB (g 1) (cmulB (g 2) (cmulB (g 3) (cmulB (g 4) (cmulB (g 5)
        (cmulB (g 0) (cmulB (g 1) (cmulB (g 2) (cmulB (g 3) (cmulB (g 4) (g 5))))))))))) = 0 := by
      rw [hpull (g 5) (g 0) _ h05]; simp only [cmulB_neg_right]
      rw [hpull (g 4) (g 0) _ h04]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 3) (g 0) _ h03]; simp only [cmulB_neg_right]
      rw [hpull (g 2) (g 0) _ h02]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 1) (g 0) _ h01]; simp only [cmulB_neg_right]
      rw [← cmulB_assoc' (g 0) (g 0), cmulB_gVec_self 0, cmulB_zero_left', neg_zero]
    dsimp only [weilFormB]; simpa only [cmulB_assoc'] using hmove
  have hre_sq : weilFormB.1 * weilFormB.1 = weilFormB.2 * weilFormB.2 := by
    have h1 := congrArg Prod.fst hsq_zero
    dsimp only [cmulB, Prod.fst_zero] at h1
    exact sub_eq_zero.mp h1
  have hre_im : weilFormB.1 * weilFormB.2 = 0 := by
    have h2 := congrArg Prod.snd hsq_zero
    dsimp only [cmulB, Prod.snd_zero] at h2
    rw [evenSubalgebra_central 12 weilFormB_mem_even.2 weilFormB.1] at h2
    have h2' : (2 : ℚ) • (weilFormB.1 * weilFormB.2) = 0 := by
      rw [two_smul]; exact h2
    exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
  have hconj_prod : cmulB weilFormB (ppspCconjB weilFormB) = ((-64 : ℚ) • volB, 0) := by
    have hc : ppspCconjB weilFormB =
        cmulB (ppspCconjB (gVec 0)) (cmulB (ppspCconjB (gVec 1)) (cmulB (ppspCconjB (gVec 2))
          (cmulB (ppspCconjB (gVec 3)) (cmulB (ppspCconjB (gVec 4)) (ppspCconjB (gVec 5)))))) := by
      dsimp only [weilFormB]; simp only [ppspCconjB_cmulB, cmulB_assoc']
    rw [hc]
    let c := fun a : Fin 6 ↦ ppspCconjB (gVec a)
    let g := gVec
    have hpair : ∀ a : Fin 6, cmulB (g a) (c a) = (0, (-2 * sixfoldGSign a) • wB (slotOfG a)) :=
      cmulB_gVec_conj
    have hanti : ∀ a b : Fin 6, a ≠ b → cmulB (g a) (c b) = -cmulB (c b) (g a) :=
      cmulB_gVec_conj_anticomm
    have hstep :
        cmulB weilFormB (cmulB (c 0) (cmulB (c 1) (cmulB (c 2) (cmulB (c 3)
          (cmulB (c 4) (c 5)))))) =
        -cmulB (cmulB (g 0) (c 0)) (cmulB (cmulB (g 1) (c 1)) (cmulB (cmulB (g 2) (c 2))
          (cmulB (cmulB (g 3) (c 3)) (cmulB (cmulB (g 4) (c 4)) (cmulB (g 5) (c 5)))))) := by
      dsimp only [weilFormB, g]
      have ha50 := hanti 5 0 (by decide); have ha40 := hanti 4 0 (by decide)
      have ha30 := hanti 3 0 (by decide); have ha20 := hanti 2 0 (by decide)
      have ha10 := hanti 1 0 (by decide)
      have ha51 := hanti 5 1 (by decide); have ha41 := hanti 4 1 (by decide)
      have ha31 := hanti 3 1 (by decide); have ha21 := hanti 2 1 (by decide)
      have ha52 := hanti 5 2 (by decide); have ha42 := hanti 4 2 (by decide)
      have ha32 := hanti 3 2 (by decide)
      have ha53 := hanti 5 3 (by decide); have ha43 := hanti 4 3 (by decide)
      have ha54 := hanti 5 4 (by decide)
      have hpull : ∀ x y z : CohB × CohB, cmulB x y = -cmulB y x →
          cmulB x (cmulB y z) = -cmulB y (cmulB x z) := fun x y z hxy ↦ by
        rw [← cmulB_assoc', hxy, cmulB_neg_left, cmulB_assoc']
      simp only [cmulB_assoc']
      -- Pull c 0 past g 5..g 1 (5 swaps -> -1)
      rw [hpull (g 5) (c 0) _ ha50]; simp only [cmulB_neg_right]
      rw [hpull (g 4) (c 0) _ ha40]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 3) (c 0) _ ha30]; simp only [cmulB_neg_right]
      rw [hpull (g 2) (c 0) _ ha20]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 1) (c 0) _ ha10]; simp only [cmulB_neg_right]
      -- Pull c 1 past g 5..g 2 (4 swaps -> +1)
      rw [hpull (g 5) (c 1) _ ha51]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 4) (c 1) _ ha41]; simp only [cmulB_neg_right]
      rw [hpull (g 3) (c 1) _ ha31]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 2) (c 1) _ ha21]; simp only [cmulB_neg_right]
      -- Pull c 2 past g 5..g 3 (3 swaps -> -1)
      rw [hpull (g 5) (c 2) _ ha52]; simp only [cmulB_neg_right, neg_neg]
      rw [hpull (g 4) (c 2) _ ha42]; simp only [cmulB_neg_right]
      rw [hpull (g 3) (c 2) _ ha32]; simp only [cmulB_neg_right, neg_neg]
      -- Pull c 3 past g 5..g 4 (2 swaps -> +1)
      rw [hpull (g 5) (c 3) _ ha53]; simp only [cmulB_neg_right]
      rw [hpull (g 4) (c 3) _ ha43]; simp only [cmulB_neg_right, neg_neg]
      -- Pull c 4 past g 5 (1 swap -> -1)
      rw [hpull (g 5) (c 4) _ ha54]; simp only [cmulB_neg_right]
      rfl
    rw [hstep, hpair 0, hpair 1, hpair 2, hpair 3, hpair 4, hpair 5]
    have hs0 : (-2 * sixfoldGSign 0 : ℚ) = -2 := by norm_num [sixfoldGSign]
    have hs1 : (-2 * sixfoldGSign 1 : ℚ) = -2 := by norm_num [sixfoldGSign]
    have hs2 : (-2 * sixfoldGSign 2 : ℚ) = -2 := by norm_num [sixfoldGSign]
    have hs3 : (-2 * sixfoldGSign 3 : ℚ) = 2 := by norm_num [sixfoldGSign]
    have hs4 : (-2 * sixfoldGSign 4 : ℚ) = 2 := by norm_num [sixfoldGSign]
    have hs5 : (-2 * sixfoldGSign 5 : ℚ) = 2 := by norm_num [sixfoldGSign]
    have hl0 : slotOfG 0 = 0 := rfl
    have hl1 : slotOfG 1 = 1 := rfl
    have hl2 : slotOfG 2 = 4 := rfl
    have hl3 : slotOfG 3 = 2 := rfl
    have hl4 : slotOfG 4 = 3 := rfl
    have hl5 : slotOfG 5 = 5 := rfl
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hl0, hl1, hl2, hl3, hl4, hl5]
    have hprod_im : ∀ a b : CohB, cmulB (0, a) (0, b) = (-(a * b), 0) := fun a b ↦ by
      ext <;> dsimp only [cmulB] <;> simp
    have hprod_re_im : ∀ a b : CohB, cmulB (0, a) (b, 0) = (0, a * b) := fun a b ↦ by
      ext <;> dsimp only [cmulB] <;> simp
    rw [hprod_im, hprod_re_im, hprod_im, hprod_re_im, hprod_im]
    ext
    · dsimp only [Prod.fst_neg, volB]
      simp only [neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hord : wB 0 * (wB 1 * (wB 4 * (wB 2 * (wB 3 * wB 5)))) =
          wB 0 * wB 1 * wB 2 * wB 3 * wB 4 * wB 5 := by
        let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
        let x : Fin 6 → EvenCohB := fun k ↦ ⟨wB k, wB_mem_even k⟩
        have hc' : x 0 * (x 1 * (x 4 * (x 2 * (x 3 * x 5)))) =
            x 0 * x 1 * x 2 * x 3 * x 4 * x 5 := by ring
        exact congrArg Subtype.val hc'
      rw [hord]
      change (-(2 * 2 * 2 * 2 * 2 * 2 : ℚ)) • _ = (-64 : ℚ) • _
      congr 1; norm_num
    · simp
  have him_sq : weilFormB.2 * weilFormB.2 = (-32 : ℚ) • volB := by
    have h1 := congrArg Prod.fst hconj_prod
    dsimp only [cmulB, ppspCconjB] at h1
    rw [mul_neg, sub_neg_eq_add, hre_sq] at h1
    have h2 : (2 : ℚ) • (weilFormB.2 * weilFormB.2) = (-64 : ℚ) • volB := by
      rw [two_smul]; exact h1
    have hsc := congrArg (fun z : CohB ↦ (1 / 2 : ℚ) • z) h2
    rw [smul_smul, smul_smul] at hsc
    have h1l : (1 / 2 : ℚ) * 2 = 1 := by norm_num
    have h1r : (1 / 2 : ℚ) * (-64) = -32 := by norm_num
    rw [h1l, h1r, one_smul] at hsc
    exact hsc
  refine ⟨hre_sq, hre_im, him_sq, ?_, ?_⟩
  · rw [him_sq, map_smul, intB_volB, smul_eq_mul, mul_one]
  · rw [him_sq, kahlerB_pow_six_eq 1, smul_smul]
    congr 1; norm_num

/-- Scaled transferred secant character `v₁(δ) = -16 · T(secantChEO 1)`:
`1 - (1/2) Ω_B(δ)² + δ⁻¹ · weilFormB.2 + (1/24) Ω_B(δ)⁴ - (1/720) Ω_B(δ)⁶`. -/
def secantUnitCh (δ : ℚ) : CohB :=
  (1 : CohB) - (1 / 2 : ℚ) • (kahlerB δ) ^ 2 + δ⁻¹ • weilFormB.2 +
    (1 / 24 : ℚ) • (kahlerB δ) ^ 4 - (1 / 720 : ℚ) • (kahlerB δ) ^ 6

/-- Dual Chern character `v₁(δ)^∨` (odd-degree `ch₃` flips sign). -/
def secantUnitChDual (δ : ℚ) : CohB :=
  (1 : CohB) - (1 / 2 : ℚ) • (kahlerB δ) ^ 2 - δ⁻¹ • weilFormB.2 +
    (1 / 24 : ℚ) • (kahlerB δ) ^ 4 - (1 / 720 : ℚ) • (kahlerB δ) ^ 6

/-- **VANISHING OF TRANSFERRED SECANT SELF-EULER CHARACTERISTIC
(`transferred_secantChEO_selfEulerChar_eq_zero`)**:
For every `δ ≠ 0` and `a² + b² + c² + e² = δ`:
1. `secantUnitCh δ = (-16 : ℚ) • sixfoldUnitaryTransfer δ a b c e (secantChEO 1)`,
2. **The HRR self-Euler characteristic is identically `χ(v₁(δ), v₁(δ)) = (-2 - 30 + 32) / δ² = 0`**! -/
theorem transferred_secantChEO_selfEulerChar_eq_zero (δ : ℚ) (hδ : δ ≠ 0)
    (a b c e : ℚ) (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    secantUnitCh δ = (-16 : ℚ) • sixfoldUnitaryTransfer δ a b c e (secantChEO 1) ∧
    intB (secantUnitChDual δ * secantUnitCh δ) = 0 := by
  constructor
  · rw [transfer_secantChEO_full_closed_form δ hδ a b c e hsum]
    dsimp only [secantUnitCh]
    simp only [smul_add, smul_sub, smul_smul]
    have c1 : (-16 : ℚ) * (-1 / 16) = 1 := by norm_num
    have c2 : (-16 : ℚ) * (1 / 32) = -(1 / 2) := by norm_num
    have c3 : (-16 : ℚ) * (1 / 384) = -(1 / 24) := by norm_num
    have c4 : (-16 : ℚ) * (1 / 11520) = -(1 / 720) := by norm_num
    have c5 : (-16 : ℚ) * (1 / (16 * δ)) = -(δ⁻¹) := by field_simp [hδ]
    rw [c1, c2, c3, c4, c5, one_smul]
    module
  · have hdeg_lt : ∀ k : ℕ, k < 6 → intB ((kahlerB δ) ^ k) = 0 := by
      let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
      let wE : Fin 6 → EvenCohB := fun j ↦ ⟨wB j, wB_mem_even j⟩
      intro k hk
      have hvan : ∀ m : ℕ, m < 6 →
          ∀ s : Finset (Fin 6), s.card = m →
            intB (∏ j ∈ s, wE j).val = 0 := by
        intro m hm s hsc
        have hex : ∃ j₀ : Fin 6, j₀ ∉ s := by
          by_contra hall
          push Not at hall
          have hsub : Finset.univ ⊆ s := fun j _ ↦ hall j
          have hle := Finset.card_le_card hsub
          simp [hsc] at hle; omega
        obtain ⟨j₀, hj₀⟩ := hex
        have hzero_coord : ∀ (t : Finset (Fin 6)) (F : Finset (Fin 12) → ℚ),
            (∀ u : Finset (Fin 12), F u ≠ 0 → ⟨2 * j₀.val, by omega⟩ ∉ u) →
            j₀ ∉ t →
            ∀ u : Finset (Fin 12),
              extRep 12 (∏ j ∈ t, wE j).val F u ≠ 0 → ⟨2 * j₀.val, by omega⟩ ∉ u := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro F hF _ u hu
            simp only [Finset.prod_empty, Subalgebra.coe_one, map_one, one_apply_eq_self] at hu
            exact hF u hu
          | @insert a t' ha ih =>
            intro F hF hj0 u hu
            rw [Finset.prod_insert ha, Subalgebra.coe_mul, map_mul, mul_apply_eq_comp] at hu
            have hne : a ≠ j₀ := fun h ↦ hj0 (h ▸ Finset.mem_insert_self a t')
            have hj0' : j₀ ∉ t' := fun h ↦ hj0 (Finset.mem_insert_of_mem h)
            have hrep : ∀ idx : Fin 12, extRep 12 (eB idx) = extMulOp 12 idx := fun idx ↦ by
              dsimp only [extRep, eB]; rw [ExteriorAlgebra.lift_ι_apply]
              dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Finset.sum_eq_single idx]
              · simp
              · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
              · intro h; exact absurd (Finset.mem_univ idx) h
            have hw_a : (wE a).val = eB ⟨2 * a.val, by omega⟩ * eB ⟨2 * a.val + 1, by omega⟩ := rfl
            rw [hw_a, map_mul, hrep, hrep, mul_apply_eq_comp] at hu
            dsimp only [extMulOp, LinearMap.coe_mk, AddHom.coe_mk] at hu
            split_ifs at hu with h1 h2
            · have hne0 : (⟨2 * j₀.val, by omega⟩ : Fin 12) ≠ ⟨2 * a.val, by omega⟩ := by
                intro heq; apply hne; ext; have := congrArg Fin.val heq; dsimp at this; omega
              have hne1 : (⟨2 * j₀.val, by omega⟩ : Fin 12) ≠ ⟨2 * a.val + 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              have hnz : extRep 12 (∏ j ∈ t', wE j).val F
                  ((u.erase ⟨2 * a.val, by omega⟩).erase ⟨2 * a.val + 1, by omega⟩) ≠ 0 := by
                intro hz; rw [hz, mul_zero, mul_zero] at hu; exact hu rfl
              have hnot := ih F hF hj0' _ hnz
              intro hmem
              exact hnot (Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne0, hmem⟩⟩)
            · simp at hu
            · simp at hu
        dsimp only [intB, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
        by_contra hne
        have hnot := hzero_coord s (fun u ↦ if u = ∅ then 1 else 0)
          (fun u hu ↦ by
            split_ifs at hu with hu0
            · subst hu0; simp
            · exact absurd rfl hu)
          hj₀ Finset.univ hne
        exact hnot (Finset.mem_univ _)
      have hspan : (kahlerB δ) ^ k ∈ Submodule.span ℚ
          {z : CohB | ∃ s : Finset (Fin 6), s.card ≤ k ∧ z = (∏ j ∈ s, wE j).val} := by
        induction k with
        | zero =>
          rw [pow_zero]
          exact Submodule.subset_span ⟨∅, by simp, by simp⟩
        | succ k' ih =>
          have hih := ih (by omega)
          rw [pow_succ]
          have hstep : ∀ z ∈ Submodule.span ℚ
              {z : CohB | ∃ s : Finset (Fin 6), s.card ≤ k' ∧ z = (∏ j ∈ s, wE j).val},
              ∀ j : Fin 6, z * wB j ∈ Submodule.span ℚ
                {z : CohB | ∃ s : Finset (Fin 6), s.card ≤ k' + 1 ∧ z = (∏ i ∈ s, wE i).val} := by
            intro z hz j
            induction hz using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨s, hs, rfl⟩
              by_cases hj : j ∈ s
              · have hmul0 : (∏ i ∈ s, wE i).val * wB j = 0 := by
                  rw [← Finset.mul_prod_erase s _ hj, Subalgebra.coe_mul]
                  have hc : (wB j * (∏ i ∈ s.erase j, wE i).val) * wB j =
                      (wB j * wB j) * (∏ i ∈ s.erase j, wE i).val := by
                    rw [mul_assoc, ← wB_comm j (∏ i ∈ s.erase j, wE i).val, ← mul_assoc]
                  change (wB j * (∏ i ∈ s.erase j, wE i).val) * wB j = 0
                  rw [hc, wB_sq j, zero_mul]
                rw [hmul0]; exact Submodule.zero_mem _
              · refine Submodule.subset_span ⟨insert j s, ?_, ?_⟩
                · rw [Finset.card_insert_of_notMem hj]; omega
                · rw [Finset.prod_insert hj, Subalgebra.coe_mul, wB_comm j]
            | zero => rw [zero_mul]; exact Submodule.zero_mem _
            | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
            | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
          rw [show (kahlerB δ) ^ k' * kahlerB δ =
              (kahlerB δ) ^ k' * (wB 0 + wB 1 + wB 2 + δ⁻¹ • wB 3 + wB 4 + δ⁻¹ • wB 5) by
            rw [kahlerB_eq_wB]]
          simp only [mul_add, mul_smul_comm]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.add_mem _ (hstep _ hih 0) (hstep _ hih 1))
              (hstep _ hih 2)) (Submodule.smul_mem _ _ (hstep _ hih 3)))
            (hstep _ hih 4)) (Submodule.smul_mem _ _ (hstep _ hih 5))
      refine Submodule.span_induction ?_ (map_zero _)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hspan
      rintro y ⟨s, hs, rfl⟩; exact hvan s.card (by omega) s rfl
    have hpow_gt : ∀ n : ℕ, 7 ≤ n → (kahlerB δ) ^ n = 0 := by
      intro n hn
      have h7 : (kahlerB δ) ^ 7 = 0 := by
        rw [pow_succ, kahlerB_pow_six_eq, smul_mul_assoc, kahlerB_eq_wB]
        have hvol_kill : ∀ k : Fin 6, volB * wB k = 0 := fun k ↦ by
          let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
          let x : Fin 6 → EvenCohB := fun j ↦ ⟨wB j, wB_mem_even j⟩
          have hsq : ∀ j : Fin 6, x j * x j = 0 := fun j ↦ Subtype.ext (wB_sq j)
          suffices hz : (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x k = 0 from congrArg Subtype.val hz
          fin_cases k
          · change (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x 0 = 0
            linear_combination x 1 * x 2 * x 3 * x 4 * x 5 * hsq 0
          · change (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x 1 = 0
            linear_combination x 0 * x 2 * x 3 * x 4 * x 5 * hsq 1
          · change (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x 2 = 0
            linear_combination x 0 * x 1 * x 3 * x 4 * x 5 * hsq 2
          · change (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x 3 = 0
            linear_combination x 0 * x 1 * x 2 * x 4 * x 5 * hsq 3
          · change (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x 4 = 0
            linear_combination x 0 * x 1 * x 2 * x 3 * x 5 * hsq 4
          · change (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) * x 5 = 0
            linear_combination x 0 * x 1 * x 2 * x 3 * x 4 * hsq 5
        simp only [mul_add, mul_smul_comm, hvol_kill, smul_zero, add_zero]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, h7, zero_mul]
    have hOm_w : kahlerB δ * weilFormB.2 = 0 := (kahlerB_mul_weilFormB_eq_zero δ).2
    have hOmk_w : ∀ k : ℕ, 1 ≤ k → (kahlerB δ) ^ k * weilFormB.2 = 0 := fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_succ, mul_assoc, hOm_w, mul_zero]
    have hw_Omk : ∀ k : ℕ, 1 ≤ k → weilFormB.2 * (kahlerB δ) ^ k = 0 := fun k hk ↦ by
      rw [evenSubalgebra_central 12 weilFormB_mem_even.2, hOmk_w k hk]
    have hprod : secantUnitChDual δ * secantUnitCh δ =
        (1 : CohB) - (kahlerB δ) ^ 2 + (1 / 3 : ℚ) • (kahlerB δ) ^ 4 -
          (2 / 45 : ℚ) • (kahlerB δ) ^ 6 - (δ⁻¹ ^ 2) • (weilFormB.2 * weilFormB.2) := by
      let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
      let om : EvenCohB := ⟨kahlerB δ, kahlerB_mem_even δ⟩
      let wi : EvenCohB := ⟨weilFormB.2, weilFormB_mem_even.2⟩
      have hom_wi : om * wi = 0 := Subtype.ext hOm_w
      have hom7 : om ^ 7 = 0 := Subtype.ext (hpow_gt 7 le_rfl)
      have hom8 : om ^ 8 = 0 := Subtype.ext (hpow_gt 8 (by omega))
      have hom10 : om ^ 10 = 0 := Subtype.ext (hpow_gt 10 (by omega))
      have hom12 : om ^ 12 = 0 := Subtype.ext (hpow_gt 12 (by omega))
      let invd : EvenCohB := algebraMap ℚ EvenCohB δ⁻¹
      let h2 : EvenCohB := algebraMap ℚ EvenCohB (1 / 2)
      let h24 : EvenCohB := algebraMap ℚ EvenCohB (1 / 24)
      let h720 : EvenCohB := algebraMap ℚ EvenCohB (1 / 720)
      let h3 : EvenCohB := algebraMap ℚ EvenCohB (1 / 3)
      let h45 : EvenCohB := algebraMap ℚ EvenCohB (2 / 45)
      have hc : (1 - h2 * om ^ 2 - invd * wi + h24 * om ^ 4 - h720 * om ^ 6) *
          (1 - h2 * om ^ 2 + invd * wi + h24 * om ^ 4 - h720 * om ^ 6) =
          1 - om ^ 2 + h3 * om ^ 4 - h45 * om ^ 6 -
            algebraMap ℚ EvenCohB (δ⁻¹ ^ 2) * (wi * wi) := by
        have h_2 : (2 : EvenCohB) * h2 = 1 := by
          dsimp only [h2]; rw [← map_ofNat (algebraMap ℚ EvenCohB) 2, ← map_mul]; norm_num
        have h_c4 : h2 ^ 2 + 2 * h24 = h3 := by
          dsimp only [h2, h24, h3]
          rw [← map_pow, ← map_ofNat (algebraMap ℚ EvenCohB) 2, ← map_mul, ← map_add]
          congr 1; norm_num
        have h_c6 : 2 * h720 + 2 * h2 * h24 = h45 := by
          dsimp only [h2, h24, h720, h45]
          rw [← map_ofNat (algebraMap ℚ EvenCohB) 2, ← map_mul, ← map_mul, ← map_mul, ← map_add]
          congr 1; norm_num
        have h_invd2 : algebraMap ℚ EvenCohB (δ⁻¹ ^ 2) = invd ^ 2 := by
          dsimp only [invd]; rw [map_pow]
        rw [h_invd2]
        linear_combination
          -(om ^ 2) * h_2 + (om ^ 4) * h_c4 - (om ^ 6) * h_c6 +
          (h24 ^ 2 + 2 * h2 * h720) * hom8 - (2 * h24 * h720) * hom10 + (h720 ^ 2) * hom12
      have hv := congrArg Subtype.val hc
      simpa only [secantUnitChDual, secantUnitCh, om, wi, invd, h2, h24, h720, h3, h45,
        Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
        OneMemClass.coe_one, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
        smul_mul_assoc, one_mul] using hv
    rw [hprod]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    have h0 : intB (1 : CohB) = 0 := by simpa using hdeg_lt 0 (by omega)
    have h2 : intB ((kahlerB δ) ^ 2) = 0 := hdeg_lt 2 (by omega)
    have h4 : intB ((kahlerB δ) ^ 4) = 0 := hdeg_lt 4 (by omega)
    rw [h0, h2, h4, intB_kahlerB_pow_six δ, weilFormB_squares_and_pairing.2.2.2.1]
    field_simp [hδ]; ring

/-- Exact Newton top Chern class `c₆` coefficient of the secant family `r · cos(Ω_B) + c · weilFormB.2`
(`c₆ = secantTopChernCoeff r c • Ω_B⁶`, using `weilFormB.2² = -(2/45) Ω_B⁶`). -/
def secantTopChernCoeff (r : ℕ) (c : ℚ) : ℚ :=
  let a : ℚ := -(r : ℚ) / 2
  let b : ℚ := (r : ℚ) / 24
  let d : ℚ := -(r : ℚ) / 720
  0 - a ^ 3 / 6 + 6 * a * b - (4 / 45 : ℚ) * c ^ 2 - 120 * d

/-- **TOP CHERN CLASS RANK LOWER BOUND THEOREM (`secantChEO_topChern_ne_zero_of_rank_le_five`)**:
For **NO** pair `(r, c)` satisfying `1 ≤ r ≤ 5` and `c₃ = 2c · weilFormB.2 ∈ H⁶(ℤ) \ {0}` (`∃ k : ℤ, k ≠ 0 ∧ c = k / 2`)
can `c₆(r cos Ω_B + c · weilFormB.2) = 0` hold! Hence every vector bundle realizing the full
`secantChEO` Chern character must have rank **`r ≥ 6`**. -/
theorem secantChEO_topChern_ne_zero_of_rank_le_five (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (c : ℚ) (hk : ∃ k : ℤ, k ≠ 0 ∧ c = (k : ℚ) / 2) :
    secantTopChernCoeff r c ≠ 0 := by
  rcases hk with ⟨k, hk_ne, rfl⟩
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
  have hk_sq_pos : (0 : ℚ) < (k : ℚ) ^ 2 := sq_pos_of_ne_zero hkq
  interval_cases r
  · -- r = 1: 1/16 - (1/45) k² = 0 ⇔ 45 = 16 k² (impossible: 16 ∤ 45!)
    intro h0
    dsimp only [secantTopChernCoeff] at h0
    have h45 : (45 : ℚ) = 16 * (k : ℚ) ^ 2 := by linarith
    have h45z : (45 : ℤ) = 16 * k ^ 2 := by exact_mod_cast h45
    omega
  · -- r = 2: -(1/45) k² ≠ 0
    intro h0
    dsimp only [secantTopChernCoeff] at h0
    nlinarith
  · -- r = 3: -1/16 - (1/45) k² < 0
    intro h0
    dsimp only [secantTopChernCoeff] at h0
    nlinarith
  · -- r = 4: -(1/45) k² ≠ 0
    intro h0
    dsimp only [secantTopChernCoeff] at h0
    nlinarith
  · -- r = 5: 5/16 - (1/45) k² = 0 ⇔ 225 = 16 k² (impossible: 16 ∤ 225!)
    intro h0
    dsimp only [secantTopChernCoeff] at h0
    have h225 : (225 : ℚ) = 16 * (k : ℚ) ^ 2 := by linarith
    have h225z : (225 : ℤ) = 16 * k ^ 2 := by exact_mod_cast h225
    omega

/-- The `3 × 3` complex kernel of the rank-6 `sl₆(H^{1,1}(B_t, ℚ))` secant Atiyah matrix:
`i · Ω_B(1) · I₃ + W_C` (`W_C` cyclic Weil block `(6·i·p₀, p₁, p₂)`). -/
def secantC3Atiyah : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (0, kahlerB 1)
    | 1, 1 => (0, kahlerB 1)
    | 2, 2 => (0, kahlerB 1)
    | 0, 1 => ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2)
    | 1, 2 => p1B
    | 2, 0 => p2B
    | _, _ => 0

/-- **RANK-6 `ch₂ ≠ 0` SECANT ATIYAH MATRIX (`secantSl6Atiyah`)**:
`realify3x3 secantC3Atiyah ∈ sl₆(H^{1,1}(B_t, ℚ))`. -/
def secantSl6Atiyah : Matrix (Fin 6) (Fin 6) CohB :=
  realify3x3 secantC3Atiyah

private lemma realify3x3_mul' (A B : Matrix (Fin 3) (Fin 3) (CohB × CohB)) :
    realify3x3 A * realify3x3 B = realify3x3 (cmulMat3 A B) := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum6 : ∀ f : Fin 6 → CohB,
      ∑ k : Fin 6, f k =
        ∑ m : Fin 3, (f ⟨2 * m.val, by omega⟩ + f ⟨2 * m.val + 1, by omega⟩) := fun f ↦ by
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5)
    abel
  rw [hsum6]
  dsimp only [realify3x3, cmulMat3]
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp only [hi, hj, ↓reduceIte]
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]; noncomm_ring
  · rw [Prod.snd_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]; noncomm_ring
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]; abel
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]; noncomm_ring

private lemma realify3x3_trace' (M : Matrix (Fin 3) (Fin 3) (CohB × CohB)) :
    (realify3x3 M).trace = (2 : ℚ) • ∑ m : Fin 3, (M m m).1 := by
  rw [Matrix.trace, Fin.sum_univ_six, Fin.sum_univ_three]
  simp only [Matrix.diag_apply]
  dsimp only [realify3x3]
  change (M 0 0).1 + (M 0 0).1 + (M 1 1).1 + (M 1 1).1 + (M 2 2).1 + (M 2 2).1 =
    (2 : ℚ) • ((M 0 0).1 + (M 1 1).1 + (M 2 2).1)
  module

private lemma realify3x3_add (A B : Matrix (Fin 3) (Fin 3) (CohB × CohB)) :
    realify3x3 (A + B) = realify3x3 A + realify3x3 B := by
  ext i j
  dsimp only [realify3x3, Matrix.add_apply]
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
    simp only [hi, hj, ↓reduceIte, Prod.fst_add, Prod.snd_add, neg_add]

private def secantKC : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
  Matrix.of fun i j ↦ if i = j then (0, kahlerB 1) else 0

private def secantWC : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2)
    | 1, 2 => p1B
    | 2, 0 => p2B
    | _, _ => 0

private def secantK : Matrix (Fin 6) (Fin 6) CohB := realify3x3 secantKC

private def secantW : Matrix (Fin 6) (Fin 6) CohB := realify3x3 secantWC

private lemma secantKW_base_identities :
    secantSl6Atiyah = secantK + secantW ∧
    secantK * secantW = secantW * secantK ∧
    secantK * secantW ^ 3 = 0 ∧
    secantW ^ 6 = 0 ∧
    (∀ a : ℕ, (secantK ^ a * secantW).trace = 0) ∧
    (∀ a : ℕ, (secantK ^ a * secantW ^ 2).trace = 0) ∧
    (secantW ^ 3).trace = (36 : ℚ) • weilFormB.2 ∧
    (secantW ^ 4).trace = 0 ∧
    (secantW ^ 5).trace = 0 ∧
    secantK.trace = 0 ∧
    (secantK ^ 2).trace = (-6 : ℚ) • (kahlerB 1) ^ 2 ∧
    (secantK ^ 3).trace = 0 ∧
    (secantK ^ 4).trace = (6 : ℚ) • (kahlerB 1) ^ 4 ∧
    (secantK ^ 5).trace = 0 ∧
    (secantK ^ 6).trace = (-6 : ℚ) • (kahlerB 1) ^ 6 := by
  have hsplit : secantSl6Atiyah = secantK + secantW := by
    dsimp only [secantSl6Atiyah, secantK, secantW]
    rw [← realify3x3_add]
    congr 1; ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [secantC3Atiyah, secantKC, secantWC]
  have hKW : secantK * secantW = secantW * secantK := by
    dsimp only [secantK, secantW]; rw [realify3x3_mul', realify3x3_mul']
    congr 1; ext i j
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have hcomm := fun y : CohB ↦ evenSubalgebra_central 12 (kahlerB_mem_even 1) y
      fin_cases i <;> fin_cases j <;> simp [secantKC, secantWC, cmulB, hcomm]
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have hcomm := fun y : CohB ↦ evenSubalgebra_central 12 (kahlerB_mem_even 1) y
      fin_cases i <;> fin_cases j <;> simp [secantKC, secantWC, cmulB, hcomm]
  have hWC_cube_entry :
      cmulB (cmulB ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2) p1B) p2B =
        ((6 : ℚ) • weilFormB.2, (-6 : ℚ) • weilFormB.1) := by
    have hrot : cmulB (cmulB ip0B p1B) p2B = (weilFormB.2, -weilFormB.1) := by
      have h03 : cmulB (gVec 3) (gVec 1) = -cmulB (gVec 1) (gVec 3) := cmulB_deg1_anticomm 3 1
      have h02 : cmulB (gVec 3) (gVec 2) = -cmulB (gVec 2) (gVec 3) := cmulB_deg1_anticomm 3 2
      have h42 : cmulB (gVec 4) (gVec 2) = -cmulB (gVec 2) (gVec 4) := cmulB_deg1_anticomm 4 2
      have hp012 : cmulB (cmulB p0B p1B) p2B = -weilFormB := by
        have hpull : ∀ x y z : CohB × CohB, cmulB x y = -cmulB y x →
            cmulB x (cmulB y z) = -cmulB y (cmulB x z) := fun x y z hxy ↦ by
          rw [← cmulB_assoc', hxy, cmulB_neg_left, cmulB_assoc']
        dsimp only [p0B, p1B, p2B, weilFormB]
        simp only [cmulB_assoc']
        rw [hpull (gVec 3) (gVec 1) _ h03]; simp only [cmulB_neg_right]
        rw [hpull (gVec 4) (gVec 2) _ h42]; simp only [cmulB_neg_right, neg_neg]
        rw [hpull (gVec 3) (gVec 2) _ h02]; simp only [cmulB_neg_right]
      have hip : cmulB (cmulB ip0B p1B) p2B =
          (-(cmulB (cmulB p0B p1B) p2B).2, (cmulB (cmulB p0B p1B) p2B).1) := by
        ext <;> dsimp only [ip0B, cmulB] <;> noncomm_ring
      rw [hip, hp012]; ext <;> simp
    have hsc : cmulB (cmulB ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2) p1B) p2B =
        ((6 : ℚ) • (cmulB (cmulB ip0B p1B) p2B).1, (6 : ℚ) • (cmulB (cmulB ip0B p1B) p2B).2) := by
      ext <;> dsimp only [cmulB] <;> simp only [smul_mul_assoc, ← smul_sub, ← smul_add]
    rw [hsc, hrot]; ext <;> simp [smul_neg]
  have hp_ev : (p0B.1 ∈ evenSubalgebra 12 ∧ p0B.2 ∈ evenSubalgebra 12) ∧
      (p1B.1 ∈ evenSubalgebra 12 ∧ p1B.2 ∈ evenSubalgebra 12) ∧
      (p2B.1 ∈ evenSubalgebra 12 ∧ p2B.2 ∈ evenSubalgebra 12) :=
    ⟨gVec_pair_mem_even 0 3, gVec_pair_mem_even 1 4, gVec_pair_mem_even 2 5⟩
  have hcmul_comm : ∀ x y : CohB × CohB,
      (x.1 ∈ evenSubalgebra 12 ∧ x.2 ∈ evenSubalgebra 12) → cmulB x y = cmulB y x :=
    fun x y hx ↦ by
      ext <;> dsimp only [cmulB]
      · rw [evenSubalgebra_central 12 hx.1, evenSubalgebra_central 12 hx.2]
      · rw [evenSubalgebra_central 12 hx.1, evenSubalgebra_central 12 hx.2, add_comm]
  let WC2 : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 2 => cmulB ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2) p1B
      | 1, 0 => cmulB p1B p2B
      | 2, 1 => cmulB p2B ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2)
      | _, _ => 0
  have hWC2 : cmulMat3 secantWC secantWC = WC2 := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      (dsimp only [cmulMat3]; rw [Fin.sum_univ_three];
       simp [secantWC, WC2, cmulB_zero_left', cmulB_zero_right'])
  let diagM : (CohB × CohB) → Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
    fun z ↦ Matrix.of fun i j ↦ if i = j then z else 0
  have hWC3 : cmulMat3 WC2 secantWC =
      diagM ((6 : ℚ) • weilFormB.2, (-6 : ℚ) • weilFormB.1) := by
    have h12e : (cmulB p1B p2B).1 ∈ evenSubalgebra 12 ∧ (cmulB p1B p2B).2 ∈ evenSubalgebra 12 :=
      ⟨sub_mem (mul_mem hp_ev.2.1.1 hp_ev.2.2.1) (mul_mem hp_ev.2.1.2 hp_ev.2.2.2),
       add_mem (mul_mem hp_ev.2.1.1 hp_ev.2.2.2) (mul_mem hp_ev.2.1.2 hp_ev.2.2.1)⟩
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp only [secantWC, WC2, diagM, Matrix.of_apply, cmulB_zero_right', add_zero, zero_add,
        ↓reduceIte]
      exact hWC_cube_entry
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp [secantWC, WC2, diagM, cmulB_zero_left', cmulB_zero_right']
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp [secantWC, WC2, diagM, cmulB_zero_left', cmulB_zero_right']
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp [secantWC, WC2, diagM, cmulB_zero_left', cmulB_zero_right']
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp only [secantWC, WC2, diagM, Matrix.of_apply, cmulB_zero_right', add_zero,
        ↓reduceIte]
      change cmulB (cmulB p1B p2B) ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2) = _
      rw [hcmul_comm _ _ h12e, ← cmulB_assoc', hWC_cube_entry]
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp [secantWC, WC2, diagM, cmulB_zero_left', cmulB_zero_right']
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp [secantWC, WC2, diagM, cmulB_zero_left', cmulB_zero_right']
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp [secantWC, WC2, diagM, cmulB_zero_left', cmulB_zero_right']
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      simp only [secantWC, WC2, diagM, Matrix.of_apply, cmulB_zero_right', add_zero, zero_add,
        ↓reduceIte]
      change cmulB (cmulB p2B ((6 : ℚ) • ip0B.1, (6 : ℚ) • ip0B.2)) p1B = _
      rw [cmulB_assoc', hcmul_comm p2B _ hp_ev.2.2, hWC_cube_entry]
  have hW3 : secantW ^ 3 =
      realify3x3 (diagM ((6 : ℚ) • weilFormB.2, (-6 : ℚ) • weilFormB.1)) := by
    dsimp only [secantW]; rw [pow_succ, pow_two, realify3x3_mul', realify3x3_mul', hWC2, hWC3]
  have hdiag_mul : ∀ z₁ z₂ : CohB × CohB,
      cmulMat3 (diagM z₁) (diagM z₂) = diagM (cmulB z₁ z₂) := fun z₁ z₂ ↦ by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      (dsimp only [cmulMat3]; rw [Fin.sum_univ_three];
       simp [diagM, cmulB_zero_left', cmulB_zero_right'])
  have hdiag_WC_tr : ∀ z : CohB × CohB,
      (realify3x3 (diagM z) * secantW).trace = 0 := fun z ↦ by
    dsimp only [secantW]; rw [realify3x3_mul', realify3x3_trace']
    suffices h0 : ∀ m : Fin 3, (cmulMat3 (diagM z) secantWC m m).1 = 0 by simp [h0]
    intro m; dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
    fin_cases m <;> simp [diagM, secantWC, cmulB_zero_left', cmulB_zero_right']
  have hdiag_WC2_tr : ∀ z : CohB × CohB,
      (realify3x3 (diagM z) * secantW ^ 2).trace = 0 := fun z ↦ by
    dsimp only [secantW]
    rw [pow_two, realify3x3_mul', realify3x3_mul', hWC2, realify3x3_trace']
    suffices h0 : ∀ m : Fin 3, (cmulMat3 (diagM z) WC2 m m).1 = 0 by simp [h0]
    intro m; dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
    fin_cases m <;> simp [diagM, WC2, cmulB_zero_left', cmulB_zero_right']
  have hKW3 : secantK * secantW ^ 3 = 0 := by
    have hK_eq : secantK = realify3x3 (diagM (0, kahlerB 1)) := rfl
    rw [hK_eq, hW3, realify3x3_mul', hdiag_mul]
    have hz : cmulB (0, kahlerB 1) ((6 : ℚ) • weilFormB.2, (-6 : ℚ) • weilFormB.1) = 0 := by
      ext <;> dsimp only [cmulB] <;>
        simp [(kahlerB_mul_weilFormB_eq_zero 1).1, (kahlerB_mul_weilFormB_eq_zero 1).2]
    rw [hz]; ext i j; dsimp only [realify3x3, diagM, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hW6 : secantW ^ 6 = 0 := by
    have h6 : secantW ^ 6 = secantW ^ 3 * secantW ^ 3 := by rw [← pow_add]
    rw [h6, hW3, realify3x3_mul', hdiag_mul]
    have hz : cmulB ((6 : ℚ) • weilFormB.2, (-6 : ℚ) • weilFormB.1)
        ((6 : ℚ) • weilFormB.2, (-6 : ℚ) • weilFormB.1) = 0 := by
      have hsq := weilFormB_squares_and_pairing.1
      have hreim := weilFormB_squares_and_pairing.2.1
      have himre : weilFormB.2 * weilFormB.1 = 0 := by
        rw [evenSubalgebra_central 12 weilFormB_mem_even.2]; exact hreim
      ext <;> dsimp only [cmulB, Prod.fst_zero, Prod.snd_zero]
      · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
        have h1 : ((6 : ℚ) * 6) • (weilFormB.2 * weilFormB.2) -
            ((-6 : ℚ) * -6) • (weilFormB.2 * weilFormB.2) = 0 := by norm_num
        exact h1
      · simp only [smul_mul_assoc, mul_smul_comm, hreim, himre, smul_zero, add_zero]
    rw [hz]; ext i j; dsimp only [realify3x3, diagM, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  let kCoeff : ℕ → CohB × CohB := fun n ↦
    match n % 4 with
    | 0 => ((kahlerB 1) ^ n, 0)
    | 1 => (0, (kahlerB 1) ^ n)
    | 2 => (-((kahlerB 1) ^ n), 0)
    | _ => (0, -((kahlerB 1) ^ n))
  have hK_pow : ∀ n : ℕ, secantK ^ n = realify3x3 (diagM (kCoeff n)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]; ext i j; dsimp only [realify3x3, diagM, kCoeff, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      have hK_eq : secantK = realify3x3 (diagM (0, kahlerB 1)) := rfl
      rw [pow_succ, ih, hK_eq, realify3x3_mul', hdiag_mul]
      congr 2
      have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hm4 with h | h | h | h
      · have h' : (n + 1) % 4 = 1 := by omega
        ext <;> simp [kCoeff, h, h', cmulB, pow_succ]
      · have h' : (n + 1) % 4 = 2 := by omega
        ext <;> simp [kCoeff, h, h', cmulB, pow_succ]
      · have h' : (n + 1) % 4 = 3 := by omega
        ext <;> simp [kCoeff, h, h', cmulB, pow_succ]
      · have h' : (n + 1) % 4 = 0 := by omega
        ext <;> simp [kCoeff, h, h', cmulB, pow_succ]
  refine ⟨hsplit, hKW, hKW3, hW6,
    fun a ↦ by rw [hK_pow a]; exact hdiag_WC_tr (kCoeff a),
    fun a ↦ by rw [hK_pow a]; exact hdiag_WC2_tr (kCoeff a),
    by rw [hW3, realify3x3_trace', Fin.sum_univ_three]; simp [diagM]; module,
    by rw [show secantW ^ 4 = secantW ^ 3 * secantW by rw [pow_succ], hW3]; exact hdiag_WC_tr _,
    by rw [show secantW ^ 5 = secantW ^ 3 * secantW ^ 2 by rw [← pow_add], hW3]
       exact hdiag_WC2_tr _,
    by have := hK_pow 1; rw [pow_one] at this; rw [this, realify3x3_trace', Fin.sum_univ_three]
       simp [diagM, kCoeff],
    by rw [hK_pow 2, realify3x3_trace', Fin.sum_univ_three]; simp [diagM, kCoeff]; module,
    by rw [hK_pow 3, realify3x3_trace', Fin.sum_univ_three]; simp [diagM, kCoeff],
    by rw [hK_pow 4, realify3x3_trace', Fin.sum_univ_three]; simp [diagM, kCoeff]; module,
    by rw [hK_pow 5, realify3x3_trace', Fin.sum_univ_three]; simp [diagM, kCoeff],
    by rw [hK_pow 6, realify3x3_trace', Fin.sum_univ_three]; simp [diagM, kCoeff]; module⟩

/-- **FULL 7-DEGREE `sl₆(H^{1,1})` SECANT CHERN CHARACTER REALIZATION
(`secantSl6Atiyah_exact_full_chernCharacter`)**:
The matrix `secantSl6Atiyah ∈ sl₆(H^{1,1}(B_t, ℚ))` realizes **across all 7 degrees (`ch₀..ch₆`)** the exact
Chern character `6 · v₁(1) = -96 · T(secantChEO 1)`:
`ch₀ = 6`, `ch₁ = 0`, `ch₂ = -3 Ω_B²`, `ch₃ = 6 weilFormB.2`, `ch₄ = (1/4) Ω_B⁴`,
`ch₅ = 0`, `ch₆ = -(1/120) Ω_B⁶`! -/
theorem secantSl6Atiyah_exact_full_chernCharacter :
    let Δ := secantSl6Atiyah
    Δ.trace = 0 ∧
    (1 / 2 : ℚ) • (Δ ^ 2).trace = (-3 : ℚ) • (kahlerB 1) ^ 2 ∧
    (1 / 6 : ℚ) • (Δ ^ 3).trace = (6 : ℚ) • weilFormB.2 ∧
    (1 / 24 : ℚ) • (Δ ^ 4).trace = (1 / 4 : ℚ) • (kahlerB 1) ^ 4 ∧
    (1 / 120 : ℚ) • (Δ ^ 5).trace = 0 ∧
    (1 / 720 : ℚ) • (Δ ^ 6).trace = -(1 / 120 : ℚ) • (kahlerB 1) ^ 6 ∧
    (6 : ℚ) • (1 : CohB) + Δ.trace + (1 / 2 : ℚ) • (Δ ^ 2).trace +
      (1 / 6 : ℚ) • (Δ ^ 3).trace + (1 / 24 : ℚ) • (Δ ^ 4).trace +
      (1 / 120 : ℚ) • (Δ ^ 5).trace + (1 / 720 : ℚ) • (Δ ^ 6).trace =
      (6 : ℚ) • secantUnitCh 1 := by
  obtain ⟨hsplit, hKW, hKW3, hW6, htr_KaW, htr_KaW2, htr_W3, hW4_tr, hW5_tr,
    htr_K, htr_K2, htr_K3, htr_K4, htr_K5, htr_K6⟩ := secantKW_base_identities
  let K := secantK
  let W := secantW
  have hW_comm_Kpow : ∀ a : ℕ, W * K ^ a = K ^ a * W := fun a ↦ by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← hKW, ← mul_assoc]
  have hKW_mul : ∀ a b c d : ℕ, (K ^ a * W ^ b) * (K ^ c * W ^ d) =
      K ^ (a + c) * W ^ (b + d) := fun a b c d ↦ by
    have hWbKc : W ^ b * K ^ c = K ^ c * W ^ b := by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ, mul_assoc, hW_comm_Kpow c, ← mul_assoc, ih, mul_assoc]
    rw [mul_assoc, ← mul_assoc (W ^ b), hWbKc, ← mul_assoc, ← mul_assoc (K ^ a), ← pow_add,
      mul_assoc, ← pow_add]
  have hKW3_all : ∀ a b : ℕ, 1 ≤ a → 3 ≤ b → K ^ a * W ^ b = 0 := fun a b ha hb ↦ by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [add_comm 1 a', pow_succ, pow_add, mul_assoc (K ^ a'), ← mul_assoc K (W ^ 3), hKW3,
      zero_mul, mul_zero]
  have hpow2 : (K + W) ^ 2 = K ^ 2 + (2 : ℚ) • (K ^ 1 * W) + W ^ 2 := by
    rw [pow_two, add_mul, mul_add, mul_add, ← pow_two K, ← pow_two W, ← hKW, pow_one]
    rw [two_smul]; abel
  have hpow3 : (K + W) ^ 3 = K ^ 3 + (3 : ℚ) • (K ^ 2 * W) + (3 : ℚ) • (K ^ 1 * W ^ 2) +
      W ^ 3 := by
    have h1 : (K ^ 1 * W) * K = K ^ 2 * W := by simpa using hKW_mul 1 1 1 0
    have h2 : W ^ 2 * K = K ^ 1 * W ^ 2 := by simpa using hKW_mul 0 2 1 0
    have h3 : (K ^ 1 * W) * W = K ^ 1 * W ^ 2 := by simpa using hKW_mul 1 1 0 1
    rw [pow_succ, hpow2, mul_add, add_mul, add_mul, add_mul, add_mul, smul_mul_assoc,
      smul_mul_assoc, ← pow_succ K 2, ← pow_succ W 2, h1, h2, h3]
    have hm1 : K ^ 2 * W + (2 : ℚ) • (K ^ 2 * W) = (3 : ℚ) • (K ^ 2 * W) := by module
    have hm2 : (2 : ℚ) • (K ^ 1 * W ^ 2) + K ^ 1 * W ^ 2 = (3 : ℚ) • (K ^ 1 * W ^ 2) := by module
    calc K ^ 3 + (2 : ℚ) • (K ^ 2 * W) + K ^ 1 * W ^ 2 +
          (K ^ 2 * W + (2 : ℚ) • (K ^ 1 * W ^ 2) + W ^ 3)
        = K ^ 3 + (K ^ 2 * W + (2 : ℚ) • (K ^ 2 * W)) +
            ((2 : ℚ) • (K ^ 1 * W ^ 2) + K ^ 1 * W ^ 2) + W ^ 3 := by abel
      _ = K ^ 3 + (3 : ℚ) • (K ^ 2 * W) + (3 : ℚ) • (K ^ 1 * W ^ 2) + W ^ 3 := by
          rw [hm1, hm2]
  have hpow4 : (K + W) ^ 4 = K ^ 4 + (4 : ℚ) • (K ^ 3 * W) + (6 : ℚ) • (K ^ 2 * W ^ 2) +
      W ^ 4 := by
    have h1 : (K ^ 2 * W) * K = K ^ 3 * W := by simpa using hKW_mul 2 1 1 0
    have h2 : (K ^ 1 * W ^ 2) * K = K ^ 2 * W ^ 2 := by simpa using hKW_mul 1 2 1 0
    have h3 : W ^ 3 * K = 0 := by
      have hm := hKW_mul 0 3 1 0
      simp only [pow_zero, one_mul, mul_one, zero_add, add_zero] at hm
      rw [pow_one] at hm
      rw [hm, ← pow_one K, hKW3_all 1 3 le_rfl le_rfl]
    have h4 : (K ^ 2 * W) * W = K ^ 2 * W ^ 2 := by simpa using hKW_mul 2 1 0 1
    have h5 : (K ^ 1 * W ^ 2) * W = 0 := by
      have hm := hKW_mul 1 2 0 1
      simp only [pow_zero, one_mul, add_zero] at hm
      rw [pow_one W] at hm
      rw [hm, hKW3_all 1 3 le_rfl le_rfl]
    rw [pow_succ, hpow3, mul_add, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← pow_succ K 3,
      ← pow_succ W 3, h1, h2, h3, h4, h5, smul_zero, add_zero]
    have hm1 : K ^ 3 * W + (3 : ℚ) • (K ^ 3 * W) = (4 : ℚ) • (K ^ 3 * W) := by module
    have hm2 : (3 : ℚ) • (K ^ 2 * W ^ 2) + (3 : ℚ) • (K ^ 2 * W ^ 2) =
        (6 : ℚ) • (K ^ 2 * W ^ 2) := by module
    calc K ^ 4 + (3 : ℚ) • (K ^ 3 * W) + (3 : ℚ) • (K ^ 2 * W ^ 2) +
          (K ^ 3 * W + (3 : ℚ) • (K ^ 2 * W ^ 2) + 0 + W ^ 4)
        = K ^ 4 + (K ^ 3 * W + (3 : ℚ) • (K ^ 3 * W)) +
            ((3 : ℚ) • (K ^ 2 * W ^ 2) + (3 : ℚ) • (K ^ 2 * W ^ 2)) + W ^ 4 := by abel
      _ = K ^ 4 + (4 : ℚ) • (K ^ 3 * W) + (6 : ℚ) • (K ^ 2 * W ^ 2) + W ^ 4 := by
          rw [hm1, hm2]
  have hpow5 : (K + W) ^ 5 = K ^ 5 + (5 : ℚ) • (K ^ 4 * W) + (10 : ℚ) • (K ^ 3 * W ^ 2) +
      W ^ 5 := by
    have h1 : (K ^ 3 * W) * K = K ^ 4 * W := by simpa using hKW_mul 3 1 1 0
    have h2 : (K ^ 2 * W ^ 2) * K = K ^ 3 * W ^ 2 := by simpa using hKW_mul 2 2 1 0
    have h3 : W ^ 4 * K = 0 := by
      have hm := hKW_mul 0 4 1 0
      simp only [pow_zero, one_mul, mul_one, zero_add, add_zero] at hm
      rw [pow_one] at hm
      rw [hm, ← pow_one K, hKW3_all 1 4 le_rfl (by omega)]
    have h4 : (K ^ 3 * W) * W = K ^ 3 * W ^ 2 := by simpa using hKW_mul 3 1 0 1
    have h5 : (K ^ 2 * W ^ 2) * W = 0 := by
      have hm := hKW_mul 2 2 0 1
      simp only [pow_zero, one_mul, add_zero] at hm
      rw [pow_one W] at hm
      rw [hm, hKW3_all 2 3 (by omega) le_rfl]
    rw [pow_succ, hpow4, mul_add, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← pow_succ K 4,
      ← pow_succ W 4, h1, h2, h3, h4, h5, smul_zero, add_zero]
    have hm1 : K ^ 4 * W + (4 : ℚ) • (K ^ 4 * W) = (5 : ℚ) • (K ^ 4 * W) := by module
    have hm2 : (6 : ℚ) • (K ^ 3 * W ^ 2) + (4 : ℚ) • (K ^ 3 * W ^ 2) =
        (10 : ℚ) • (K ^ 3 * W ^ 2) := by module
    calc K ^ 5 + (4 : ℚ) • (K ^ 4 * W) + (6 : ℚ) • (K ^ 3 * W ^ 2) +
          (K ^ 4 * W + (4 : ℚ) • (K ^ 3 * W ^ 2) + 0 + W ^ 5)
        = K ^ 5 + (K ^ 4 * W + (4 : ℚ) • (K ^ 4 * W)) +
            ((6 : ℚ) • (K ^ 3 * W ^ 2) + (4 : ℚ) • (K ^ 3 * W ^ 2)) + W ^ 5 := by abel
      _ = K ^ 5 + (5 : ℚ) • (K ^ 4 * W) + (10 : ℚ) • (K ^ 3 * W ^ 2) + W ^ 5 := by
          rw [hm1, hm2]
  have hpow6 : (K + W) ^ 6 = K ^ 6 + (6 : ℚ) • (K ^ 5 * W) + (15 : ℚ) • (K ^ 4 * W ^ 2) := by
    have h1 : (K ^ 4 * W) * K = K ^ 5 * W := by simpa using hKW_mul 4 1 1 0
    have h2 : (K ^ 3 * W ^ 2) * K = K ^ 4 * W ^ 2 := by simpa using hKW_mul 3 2 1 0
    have h3 : W ^ 5 * K = 0 := by
      have hm := hKW_mul 0 5 1 0
      simp only [pow_zero, one_mul, mul_one, zero_add, add_zero] at hm
      rw [pow_one] at hm
      rw [hm, ← pow_one K, hKW3_all 1 5 le_rfl (by omega)]
    have h4 : (K ^ 4 * W) * W = K ^ 4 * W ^ 2 := by simpa using hKW_mul 4 1 0 1
    have h5 : (K ^ 3 * W ^ 2) * W = 0 := by
      have hm := hKW_mul 3 2 0 1
      simp only [pow_zero, one_mul, add_zero] at hm
      rw [pow_one W] at hm
      rw [hm, hKW3_all 3 3 (by omega) le_rfl]
    rw [pow_succ, hpow5, mul_add, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← pow_succ K 5,
      ← pow_succ W 5, h1, h2, h3, h4, h5, hW6, smul_zero, add_zero]
    have hm1 : K ^ 5 * W + (5 : ℚ) • (K ^ 5 * W) = (6 : ℚ) • (K ^ 5 * W) := by module
    have hm2 : (10 : ℚ) • (K ^ 4 * W ^ 2) + (5 : ℚ) • (K ^ 4 * W ^ 2) =
        (15 : ℚ) • (K ^ 4 * W ^ 2) := by module
    calc K ^ 6 + (5 : ℚ) • (K ^ 5 * W) + (10 : ℚ) • (K ^ 4 * W ^ 2) +
          (K ^ 5 * W + (5 : ℚ) • (K ^ 4 * W ^ 2) + 0 + 0)
        = K ^ 6 + (K ^ 5 * W + (5 : ℚ) • (K ^ 5 * W)) +
            ((10 : ℚ) • (K ^ 4 * W ^ 2) + (5 : ℚ) • (K ^ 4 * W ^ 2)) := by abel
      _ = K ^ 6 + (6 : ℚ) • (K ^ 5 * W) + (15 : ℚ) • (K ^ 4 * W ^ 2) := by
          rw [hm1, hm2]
  have htr1 : secantSl6Atiyah.trace = 0 := by
    rw [hsplit, Matrix.trace_add, htr_K]
    have h0 := htr_KaW 0; rw [pow_zero, one_mul] at h0; rw [h0, add_zero]
  have htr2 : (secantSl6Atiyah ^ 2).trace = (-6 : ℚ) • (kahlerB 1) ^ 2 := by
    rw [hsplit, hpow2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, htr_K2, htr_KaW 1,
      smul_zero, add_zero]
    have h0 := htr_KaW2 0; rw [pow_zero, one_mul] at h0; rw [h0, add_zero]
  have htr3 : (secantSl6Atiyah ^ 3).trace = (36 : ℚ) • weilFormB.2 := by
    rw [hsplit, hpow3]
    dsimp only [K, W]
    simp only [Matrix.trace_add, Matrix.trace_smul, htr_K3, htr_KaW 2, htr_KaW2 1, htr_W3,
      smul_zero, zero_add]
  have htr4 : (secantSl6Atiyah ^ 4).trace = (6 : ℚ) • (kahlerB 1) ^ 4 := by
    rw [hsplit, hpow4]
    dsimp only [K, W]
    simp only [Matrix.trace_add, Matrix.trace_smul, htr_K4, htr_KaW 3, htr_KaW2 2, hW4_tr,
      smul_zero, add_zero]
  have htr5 : (secantSl6Atiyah ^ 5).trace = 0 := by
    rw [hsplit, hpow5]
    dsimp only [K, W]
    simp only [Matrix.trace_add, Matrix.trace_smul, htr_K5, htr_KaW 4, htr_KaW2 3, hW5_tr,
      smul_zero, add_zero]
  have htr6 : (secantSl6Atiyah ^ 6).trace = (-6 : ℚ) • (kahlerB 1) ^ 6 := by
    rw [hsplit, hpow6]
    dsimp only [K, W]
    simp only [Matrix.trace_add, Matrix.trace_smul, htr_K6, htr_KaW 5, htr_KaW2 4,
      smul_zero, add_zero]
  have hc2 : (1 / 2 : ℚ) • (secantSl6Atiyah ^ 2).trace = (-3 : ℚ) • (kahlerB 1) ^ 2 := by
    rw [htr2, smul_smul]; congr 1; norm_num
  have hc3 : (1 / 6 : ℚ) • (secantSl6Atiyah ^ 3).trace = (6 : ℚ) • weilFormB.2 := by
    rw [htr3, smul_smul]; congr 1; norm_num
  have hc4 : (1 / 24 : ℚ) • (secantSl6Atiyah ^ 4).trace = (1 / 4 : ℚ) • (kahlerB 1) ^ 4 := by
    rw [htr4, smul_smul]; congr 1; norm_num
  have hc5 : (1 / 120 : ℚ) • (secantSl6Atiyah ^ 5).trace = 0 := by rw [htr5, smul_zero]
  have hc6 : (1 / 720 : ℚ) • (secantSl6Atiyah ^ 6).trace = -(1 / 120 : ℚ) • (kahlerB 1) ^ 6 := by
    rw [htr6, smul_smul]; congr 1; norm_num
  refine ⟨htr1, hc2, hc3, hc4, hc5, hc6, ?_⟩
  rw [htr1, hc2, hc3, hc4, hc5, hc6]
  dsimp only [secantUnitCh]
  simp only [inv_one, one_smul, smul_add, smul_sub, smul_smul]
  module

/-- Realification complex structure `J₆ = diag([[0, -1], [1, 0]] × 3)`. -/
def J6Mat : Matrix (Fin 6) (Fin 6) CohB :=
  realify3x3 (Matrix.of fun i j ↦ if i = j then (0, (1 : CohB)) else 0)

/-- **`J₆`-ANTICOMMUTING SEMIREGULARITY BLINDNESS (`secantSl6Atiyah_kills_anticommuting`)**:
For every obstruction `η` satisfying `J₆ * η = -η * J₆` (an 18D × 15D = 270D obstruction block!),
`atiyahSemireg secantSl6Atiyah q η = 0` vanishes identically **across all degrees `q : ℕ`**! -/
theorem secantSl6Atiyah_kills_anticommuting (η : Matrix (Fin 6) (Fin 6) CohB)
    (hAnti : J6Mat * η = -(η * J6Mat)) (q : ℕ) :
    atiyahSemireg secantSl6Atiyah q η = 0 := by
  have hJ6_sq : J6Mat * J6Mat = -(1 : Matrix (Fin 6) (Fin 6) CohB) := by
    dsimp only [J6Mat]; rw [realify3x3_mul']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realify3x3, cmulMat3, Fin.sum_univ_three, cmulB]
  have hJ6_comm_sec : J6Mat * secantSl6Atiyah = secantSl6Atiyah * J6Mat := by
    dsimp only [J6Mat, secantSl6Atiyah]; rw [realify3x3_mul', realify3x3_mul']
    congr 1; ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [cmulMat3, Fin.sum_univ_three, secantC3Atiyah, cmulB]
  have hJ6_comm_pow : ∀ n : ℕ, J6Mat * secantSl6Atiyah ^ n = secantSl6Atiyah ^ n * J6Mat := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hJ6_comm_sec, ← mul_assoc]
  have htr_neg : (η * secantSl6Atiyah ^ (q + 1)).trace =
      -((η * secantSl6Atiyah ^ (q + 1)).trace) := by
    calc (η * secantSl6Atiyah ^ (q + 1)).trace
        = -((-(1 : Matrix (Fin 6) (Fin 6) CohB) * (η * secantSl6Atiyah ^ (q + 1))).trace) := by
          rw [neg_mul, one_mul, Matrix.trace_neg, neg_neg]
      _ = -((J6Mat * J6Mat * (η * secantSl6Atiyah ^ (q + 1))).trace) := by rw [hJ6_sq]
      _ = -((J6Mat * (J6Mat * η * secantSl6Atiyah ^ (q + 1))).trace) := by
          simp only [mul_assoc]
      _ = -((J6Mat * (-(η * J6Mat) * secantSl6Atiyah ^ (q + 1))).trace) := by rw [hAnti]
      _ = ((J6Mat * (η * (J6Mat * secantSl6Atiyah ^ (q + 1)))).trace) := by
          simp only [neg_mul, mul_neg, Matrix.trace_neg, neg_neg, mul_assoc]
      _ = ((J6Mat * (η * (secantSl6Atiyah ^ (q + 1) * J6Mat))).trace) := by
          rw [hJ6_comm_pow (q + 1)]
      _ = (((η * secantSl6Atiyah ^ (q + 1)) * (J6Mat * J6Mat)).trace) := by
          have hJ6_entry_comm : ∀ (i k : Fin 6) (y : CohB), J6Mat i k * y = y * J6Mat i k := by
            intro i k y
            dsimp only [J6Mat, realify3x3, Matrix.of_apply]
            split_ifs <;> simp
          have hcyc : ∀ X : Matrix (Fin 6) (Fin 6) CohB, (J6Mat * X).trace = (X * J6Mat).trace := by
            intro X
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            exact hJ6_entry_comm i k (X k i)
          simpa only [mul_assoc] using hcyc (η * secantSl6Atiyah ^ (q + 1) * J6Mat)
      _ = -((η * secantSl6Atiyah ^ (q + 1)).trace) := by
          rw [hJ6_sq, mul_neg, mul_one, Matrix.trace_neg]
  have h2 : (2 : ℚ) • (η * secantSl6Atiyah ^ (q + 1)).trace = 0 := by
    rw [two_smul]
    calc (η * secantSl6Atiyah ^ (q + 1)).trace + (η * secantSl6Atiyah ^ (q + 1)).trace
        = (η * secantSl6Atiyah ^ (q + 1)).trace +
            -((η * secantSl6Atiyah ^ (q + 1)).trace) := by nth_rw 2 [htr_neg]
      _ = 0 := add_neg_cancel _
  have htr0 : (η * secantSl6Atiyah ^ (q + 1)).trace = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  dsimp only [atiyahSemireg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [htr0, smul_zero]

/-- **UNIVERSAL CAYLEY–HAMILTON SEMIREGULARITY TRUNCATION THEOREM
(`cayleyHamilton_semireg_truncation_general`)**:
For any commutative `ℚ`-algebra `R` (e.g., `EvenCohB`), any rank `r ≥ 1`, any
Atiyah matrix `Δ : M_r(R)`, and any traceless obstruction `η ∈ sl_r(R)` (`η.trace = 0`):
if the first `r - 1` semiregularity maps vanish (`∀ k, 1 ≤ k < r → tr(η Δ^k) = 0`),
then `tr(η Δ^n) = 0` for **ALL** higher degrees `n : ℕ` (and `atiyahSemireg Δ q η = 0` for all `q : ℕ`)
vanishes identically! -/
theorem cayleyHamilton_semireg_truncation_general {R : Type*} [CommRing R] [Algebra ℚ R]
    {r : ℕ} (Δ η : Matrix (Fin r) (Fin r) R) (hTr0 : η.trace = 0)
    (hLow : ∀ k : ℕ, 1 ≤ k → k < r → (η * Δ ^ k).trace = 0) :
    ∀ n : ℕ, (η * Δ ^ n).trace = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simpa using hTr0
    · by_cases hlt : n < r
      · exact hLow n (Nat.pos_of_ne_zero hn0) hlt
      · -- `n ≥ r`: Cayley–Hamilton `aeval Δ Δ.charpoly = 0`!
        rcases subsingleton_or_nontrivial R with hsub | hnt
        · exact Subsingleton.elim _ _
        have hch := Matrix.aeval_self_charpoly Δ
        have hdeg : Δ.charpoly.natDegree = r := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hmonic : Δ.charpoly.Monic := Matrix.charpoly_monic Δ
        have hlead : Δ.charpoly.coeff r = 1 :=
          (congrArg Δ.charpoly.coeff hdeg.symm).trans hmonic.leadingCoeff
        have haeval : Polynomial.aeval Δ Δ.charpoly =
            ∑ i ∈ Finset.range (r + 1),
              Polynomial.aeval Δ (Polynomial.C (Δ.charpoly.coeff i) * Polynomial.X ^ i) := by
          conv_lhs => rw [Δ.charpoly.as_sum_range, hdeg]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial]
        rw [Finset.sum_range_succ, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          hlead, map_one, one_mul] at haeval
        rw [hch] at haeval
        have hpow_r : Δ ^ r = -∑ i ∈ Finset.range r,
            (Δ.charpoly.coeff i) • Δ ^ i := by
          have hsub := eq_neg_of_add_eq_zero_right haeval.symm
          rw [hsub]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
        have hnr : n = (n - r) + r := by omega
        rw [hnr, pow_add, ← mul_assoc, hpow_r, mul_neg, Matrix.trace_neg,
          Finset.mul_sum, Matrix.trace_sum]
        have hsum0 : ∑ i ∈ Finset.range r,
            (η * Δ ^ (n - r) * (Δ.charpoly.coeff i • Δ ^ i)).trace = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hir : i < r := Finset.mem_range.mp hi
          rw [Matrix.mul_smul, Matrix.trace_smul, mul_assoc, ← pow_add,
            ih (n - r + i) (by omega), smul_zero]
        rw [hsum0, neg_zero]

/-- `r = 3` Cayley–Hamilton truncation: `σ₀ = 0 ∧ σ₁ = 0` forces `σ_q = 0` for all `q : ℕ`! -/
theorem cayleyHamilton_semireg_truncation_sl3 {R : Type*} [CommRing R] [Algebra ℚ R]
    (Δ η : Matrix (Fin 3) (Fin 3) R) (hTr0 : η.trace = 0)
    (h0 : atiyahSemireg Δ 0 η = 0) (h1 : atiyahSemireg Δ 1 η = 0) (q : ℕ) :
    atiyahSemireg Δ q η = 0 := by
  have h1' : (η * Δ ^ 1).trace = 0 := by
    dsimp only [atiyahSemireg, LinearMap.coe_mk, AddHom.coe_mk] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have h2' : (η * Δ ^ 2).trace = 0 := by
    dsimp only [atiyahSemireg, LinearMap.coe_mk, AddHom.coe_mk] at h1
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hall := cayleyHamilton_semireg_truncation_general Δ η hTr0 fun k hk1 hk3 ↦ by
    interval_cases k
    · exact h1'
    · exact h2'
  dsimp only [atiyahSemireg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hall (q + 1), smul_zero]

/-- **G1 `ch₂ ≠ 0` SHARP `r ≥ 6 ↔ r ≤ 5` PIGEONHOLE PINCH THEOREM (`secant_rankSix_pigeonhole_pinch`)**:
1. The full `secantChEO` character forces `r ≥ 6` for vector bundles (`c₆ ≠ 0` for `r ≤ 5`),
2. Yet for `r ≥ 6`, the constant-endomorphism obstruction space `dim(sl_r ⊗ H^{0,2}(E⁶)) = 15(r² - 1) ≥ 525`
   exceeds the entire trace-zero semiregularity target `∑_{q=1}^4 h^{q,q+2}(E⁶) = 120+225+120+15 = 480`
   (`ker(σ) ≥ 45`)! -/
theorem secant_rankSix_pigeonhole_pinch :
    (∀ r : ℕ, 1 ≤ r → r ≤ 5 → ∀ c : ℚ, (∃ k : ℤ, k ≠ 0 ∧ c = (k : ℚ) / 2) →
      secantTopChernCoeff r c ≠ 0) ∧
    (Nat.choose 6 1 * Nat.choose 6 3 + Nat.choose 6 2 * Nat.choose 6 4 +
      Nat.choose 6 3 * Nat.choose 6 5 + Nat.choose 6 4 * Nat.choose 6 6 = 480) ∧
    (∀ r : ℕ, 6 ≤ r → 480 + 45 ≤ (r ^ 2 - 1) * Nat.choose 6 2) := by
  refine ⟨secantChEO_topChern_ne_zero_of_rank_le_five, by decide, ?_⟩
  intro r hr
  have h15 : Nat.choose 6 2 = 15 := by decide
  rw [h15]
  have hr2 : 36 ≤ r ^ 2 := by nlinarith
  omega

end SecantCh2PinchAndCayleyHamilton

end HodgeConjecture.Research
