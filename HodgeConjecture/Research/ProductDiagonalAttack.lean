/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.NormalFunctionAttack

/-!
# Phase 31: `X × X` Self-Lift (`α ⊠ α`), Diagonal-Centered Defect, and Exotic Correspondence Dichotomy
# (`ProductDiagonalAttack`)

Without touching any of the Phase 27–30 files, this standalone research module formalizes
**Idea 1** (the diagonal `Δ_X`-centered attack on `X × X` via the `α ⊠ α` self-lift) from
start to finish:

1. **Product Primitivity and Unconditional Defect on Diagonal-Containing Hypersurfaces (`SECTION 1`)**:
   - Under the Segre / product polarization (`IsProductPolarization`: `H_{X×X} = pr₁^* H_X + pr₂^* H_X`),
     it is proved unconditionally that `u ⊠ v ∈ P^{4m}(X × X, ℚ)` for every
     `u, v ∈ P^{2m}(X, ℚ)` (`externalProd_mem_primitive_of_primitive`).
   - For every nonzero `α ∈ Phantom_{2m}(X, e_X)`, `α ⊠ α ∈ P^{4m}(X × X) ∩ Hdg^{2m}(X × X)`
     is detected by `Δ_X` and is therefore **never phantom** on `X × X`
     (`phantom_selfExternalProd_not_phantom_on_product`).
   - **EVERY smooth hypersurface containing the diagonal** `i_Z : Z^{4m-1} ⟶ X × X` (`j_Δ ≫ i_Z = Δ_X`)
     detects `α ⊠ α` (`i_Z^*(α ⊠ α) ≠ 0`), has **unconditionally nontrivial global `ℚ`-factoriality
     defect** whenever `(i_Z)_*(1_Z) = k • H_{X×X}`
     (`diagonalContainingHypersurface_detects_selfLift_and_forces_defect`), and
     `p_E^*(α ⌣ α) ≠ 0` also holds on the exceptional divisor `E = ℙ(T_X)` of the blowup
     `Bl_{Δ_X}(X × X)` (`diagonalBlowupExceptional_detects_selfLift`).
2. **Bi-Dominance Rigidity and Hodge–Riemann Cauchy–Schwarz Bound (`SECTION 2`)**:
   - For every smooth projective `2m`-fold correspondence `g : Y^{2m} ⟶ X × X` (with projections
     `p₁, p₂ : Y → X`), an exact pairing identity is proved (`correspondence_pushforward_pairing_externalProd`):
     `⟨g_*(1_Y), u ⊠ v⟩_{X × X} = ⟨p₁^* u, p₂^* v⟩_Y`.
   - **Bi-Dominance Rigidity (`phantom_selfLift_ortho_nonDominant_correspondence`)**:
     If `p₁` or `p₂` is not dominant (`(p₁)_*(1_Y) = 0` or `(p₂)_*(1_Y) = 0`), then
     `⟨g_*(1_Y), α ⊠ α⟩_{X×X} = 0`!
   - **Hodge–Riemann Cauchy–Schwarz and Positive Degree Theorem
     (`phantom_selfLift_correspondence_cauchySchwarz_and_posDegrees`)**:
     For `(p₁)_*(1_Y) = d₁ • 1_X` and `(p₂)_*(1_Y) = d₂ • 1_X`,
     `⟨g_*(1_Y), α ⊠ α⟩_{X×X}^2 ≤ d₁ * d₂ * ⟨α, α⟩_X^2`, and if the pairing is nonzero,
     necessarily `0 < d₁` and `0 < d₂`!
3. **Turning the `H^{2m, 0}(X) ≠ 0` Barrier into an Ally (`SECTION 3`)**:
   - `H^{2m, 0}(X) ≠ ⊥ → T_{tr}(X) ≠ ⊥` (`pureTranscendental_nontrivial_of_topHolomorphic_ne_bot`).
   - **`phantom_eq_zero_of_selfLift_in_diag_add_split`**: On **EVERY** irreducible `2m`-fold
     with `T_{tr}(X) ≠ ⊥` (hence satisfying `H^{2m, 0}(X) ≠ 0`), if the action of `α ⊠ α` on
     middle cohomology lies in `ℚ • [Δ_X] + (Left ⊔ Right)`, then **`α = 0` is unconditional**!
   - **`phantomProjector_eq_zero_of_irreducible_pullbackKernel`**: If `K(X)` is an irreducible Hodge
     substructure and `T_{tr}(X) ≠ ⊥`, then `(Π_{Phantom})_* = 0` is unconditional (and
     `(Π_{Phantom})_* = 0` also descends to every `X^{2m}` dominated by such a `W^{2m}`!).
   - **`phantomProjector_eq_zero_of_scalar_algCorr_on_kernel`**: If every algebraic correspondence
     acts as a scalar modulo `N^1_sm` on `K(X)` and `α ⊠ α ∈ Alg^{2m}(X × X)`, then `α = 0`!
4. **Exact Binary Fork Theorem (`SECTION 4`)**:
   - **`phantom_forces_exotic_correspondence_or_product_counterexample`**: On every `2m`-fold
     satisfying `H^{2m, 0}(X) ≠ 0`, any nonzero `α ∈ Phantom_{2m}(X, e_X)` necessarily forces
     either (A) the **non-phantom** primitive Hodge class `α ⊠ α` on `X × X` to be non-algebraic
     (`¬ SatisfiesClayHodgeConjectureAt (4*m) (X × X) (2*m)`), or (B) the existence of an **exotic
     algebraic self-correspondence** splitting `K(X)`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === LOCAL HELPERS (Symmetry, Product Pairing, and HR Cauchy–Schwarz) ===

section LocalProductHelpers

private lemma pda_middlePairing_symm {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) v u := by
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
  congr 1
  have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) u v
  have hev : Even (2 * m * (2 * m)) := ⟨m * (2 * m), by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  have h1 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) hcomm
  rw [cohomCast_comp] at h1
  exact h1.symm

private lemma pda_middlePairing_eq_rationalPoincarePairing {X : Scheme.{u}} {m : ℕ}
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

/-- Helper: cup product commutes with `cohomCast` in the left argument. -/
private lemma pda_cup_cohomCast_left {T : TopCat.{u}} {a b c : ℕ} (hab : a = b)
    (x : RationalSingularCohomology T a) (y : RationalSingularCohomology T c) :
    rationalSingularCupProduct T b c (cohomCast hab x) y =
      cohomCast (by omega : a + c = b + c) (rationalSingularCupProduct T a c x y) := by
  subst hab; rfl

/-- Helper: cup product commutes with `cohomCast` in the right argument. -/
private lemma pda_cup_cohomCast_right {T : TopCat.{u}} {a b c : ℕ} (hbc : b = c)
    (x : RationalSingularCohomology T a) (y : RationalSingularCohomology T b) :
    rationalSingularCupProduct T a c x (cohomCast hbc y) =
      cohomCast (by omega : a + b = a + c) (rationalSingularCupProduct T a b x y) := by
  subst hbc; rfl

/-- Helper: `SmoothOfRelativeDimension (2 * (2 * m))` on `X × X` obtained from `2 * m + 2 * m`. -/
theorem prodSmoothOfEvenDim {X : Scheme.{u}} (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] :
    SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) := by
  have h : 2 * m + 2 * m = 2 * (2 * m) := by omega
  exact h ▸ inferInstance

/-- Helper: Hodge–Riemann Cauchy–Schwarz inequality on `P^{2m}(Y, ℚ) ∩ Hdg^m(Y)`. -/
private lemma pda_primitive_hodge_cauchySchwarz {Y : Scheme.{u}} {m : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecY]
    [IsProjectiveOverSpecC toSpecY] (eY : ProjectiveEmbedding toSpecY)
    {u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * m)}
    (hu_prim : u ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eY (le_rfl))
    (hu_hdg : u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecY) m).hodgeClasses)
    (hv_prim : v ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eY (le_rfl))
    (hv_hdg : v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecY) m).hodgeClasses) :
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) u v) ^ 2 ≤
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) u u *
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) v v := by
  let sgn : ℚ := (-1 : ℚ) ^ m
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp only [sgn]; rw [← mul_pow]; norm_num
  have hQ_nonneg : ∀ w,
      w ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eY (le_rfl) →
      w ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecY) m).hodgeClasses →
      0 ≤ sgn * smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) w w := by
    intro w hw_prim hw_hdg
    by_cases hw0 : w = 0
    · rw [hw0, map_zero, mul_zero]
    · exact le_of_lt (primitive_hodgeClasses_poincareSelfPairing_pos (m := m) eY hw_prim hw_hdg hw0)
  by_cases hv0 : v = 0
  · rw [hv0, map_zero, map_zero, mul_zero, sq, mul_zero]
  · let a := smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) u u
    let b := smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) u v
    let c := smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) v v
    have hQvv_pos : 0 < sgn * c :=
      primitive_hodgeClasses_poincareSelfPairing_pos (m := m) eY hv_prim hv_hdg hv0
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQvv_pos; exact lt_irrefl 0 hQvv_pos
    let t : ℚ := -b / c
    have hlin_prim : u + t • v ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eY
        (le_rfl) := Submodule.add_mem _ hu_prim (Submodule.smul_mem _ t hv_prim)
    have hlin_hdg : u + t • v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecY) m).hodgeClasses :=
      Submodule.add_mem _ hu_hdg (Submodule.smul_mem _ t hv_hdg)
    have hnn := hQ_nonneg (u + t • v) hlin_prim hlin_hdg
    have hexpand : smoothProjective_middlePairing (m := m) (toSpecX := toSpecY)
        (u + t • v) (u + t • v) = a + 2 * t * b + t ^ 2 * c := by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
        map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, pda_middlePairing_symm v u]
      dsimp only [a, b, c]; ring
    rw [hexpand] at hnn
    have hmul := mul_nonneg hnn (le_of_lt hQvv_pos)
    have halg : (sgn * (a + 2 * t * b + t ^ 2 * c)) * (sgn * c) = a * c - b ^ 2 := by
      have h1 : (sgn * (a + 2 * t * b + t ^ 2 * c)) * (sgn * c) =
          (sgn * sgn) * ((a + 2 * t * b + t ^ 2 * c) * c) := by ring
      rw [h1, hsgn_sq, one_mul]
      dsimp only [t]
      field_simp [hc_ne]
      ring
    rw [halg] at hmul
    change b ^ 2 ≤ a * c
    linarith

end LocalProductHelpers

-- === SECTION 1: Product Primitivity and Unconditional Defect on Diagonal-Containing Hypersurfaces ===

section ProductPrimitivityAndDiagonalDefect

/-- **Segre / Product Polarization Predicate (`IsProductPolarization`)**:
a projective embedding `eXX` of `X × X` whose hyperplane class is the canonical Segre sum
`H_{X × X} = pr₁^* H_X + pr₂^* H_X`. -/
def IsProductPolarization {X : Scheme.{u}} (m : ℕ) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX)) : Prop :=
  eXX.hyperplaneClass =
    smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
      (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) 2 eX.hyperplaneClass +
    smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
      (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) 2 eX.hyperplaneClass

/-- **UNCONDITIONAL PRODUCT PRIMITIVITY (`externalProd_mem_primitive_of_primitive`)**:
If `u, v ∈ P^{2m}(X, ℚ)` are primitive middle classes on `X`, then `u ⊠ v ∈ P^{4m}(X × X, ℚ)` is
**UNCONDITIONALLY PRIMITIVE** on `X × X` with respect to ANY Segre/product polarization `eXX`! -/
theorem externalProd_mem_primitive_of_primitive {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX))
    (hProd : IsProductPolarization m eX eXX)
    {u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hu : u ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eX (le_rfl))
    (hv : v ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eX (le_rfl)) :
    externalProdClass toSpecX u v ∈
      smoothProjective_rationalPrimitiveSubspace (d := 2 * m + 2 * m) eXX
        (by omega : 2 * (2 * m) ≤ 2 * m + 2 * m) := by
  let toSpecXX := fiberProdToSpecC toSpecX toSpecX
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  have huL : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2
      u eX.hyperplaneClass = 0 := by
    have h0 : eX.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m + 1) u = 0 := hu
    have h1 : ∀ {r : ℕ} (hr : r = 1), eX.canonicalLefschetzPowGeneral (2 * m) r u = 0 →
        eX.canonicalLefschetzOpGeneral (2 * m) u = 0 := by
      rintro _ rfl h; exact h
    exact h1 (by omega) h0
  have hvL : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2
      v eX.hyperplaneClass = 0 := by
    have h0 : eX.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m + 1) v = 0 := hv
    have h1 : ∀ {r : ℕ} (hr : r = 1), eX.canonicalLefschetzPowGeneral (2 * m) r v = 0 →
        eX.canonicalLefschetzOpGeneral (2 * m) v = 0 := by
      rintro _ rfl h; exact h
    exact h1 (by omega) h0
  have hL_eq0 : eXX.canonicalLefschetzOpGeneral (2 * (2 * m)) (externalProdClass toSpecX u v) =
      0 := by
    let u₁ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₁ hπ₁ (2 * m) u
    let v₂ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₂ hπ₂ (2 * m) v
    let H₁ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₁ hπ₁ 2
      eX.hyperplaneClass
    let H₂ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₂ hπ₂ 2
      eX.hyperplaneClass
    change rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * (2 * m)) 2
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) (2 * m) u₁ v₂))
      eXX.hyperplaneClass = 0
    rw [hProd, map_add]
    have hterm2 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * (2 * m)) 2
        (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) (2 * m) u₁ v₂))
        H₂ = 0 := by
      rw [pda_cup_cohomCast_left]
      have hassoc := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := toSpecXX) u₁ v₂ H₂
      have hv₂H₂ : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) 2
          v₂ H₂ = 0 := by
        dsimp only [v₂, H₂]
        rw [← smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₂ hπ₂ (2 * m) 2,
          hvL, map_zero]
      rw [hv₂H₂, map_zero] at hassoc
      have hback := congrArg (cohomCast (by omega : 2 * m + (2 * m + 2) = 2 * (2 * m) + 2)) hassoc
      rw [cohomCast_comp, map_zero] at hback
      exact hback
    have hterm1 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * (2 * m)) 2
        (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) (2 * m) u₁ v₂))
        H₁ = 0 := by
      rw [pda_cup_cohomCast_left]
      have hassoc1 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := toSpecXX) u₁ v₂ H₁
      have hcomm : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) 2 v₂ H₁ =
          cohomCast (by omega : 2 + 2 * m = 2 * m + 2)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) 2 (2 * m) H₁ v₂) := by
        have hc := smoothProjective_cup_comm (d := 2 * m + 2 * m) (toSpecC := toSpecXX) v₂ H₁
        have hev : Even (2 * m * 2) := ⟨2 * m, by ring⟩
        rw [hev.neg_one_pow, one_smul] at hc
        exact hc.symm
      rw [hcomm, pda_cup_cohomCast_right] at hassoc1
      have hassoc2 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := toSpecXX) u₁ H₁ v₂
      have hu₁H₁ : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * m) 2
          u₁ H₁ = 0 := by
        dsimp only [u₁, H₁]
        rw [← smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) π₁ hπ₁ (2 * m) 2,
          huL, map_zero]
      rw [hu₁H₁, map_zero, LinearMap.zero_apply, map_zero] at hassoc2
      rw [← hassoc2, map_zero] at hassoc1
      have hback := congrArg (cohomCast (by omega : 2 * m + (2 * m + 2) = 2 * (2 * m) + 2))
        hassoc1
      rw [cohomCast_comp, map_zero] at hback
      exact hback
    rw [hterm1, hterm2, add_zero]
  have hfin : ∀ {r : ℕ} (hr : r = 1),
      eXX.canonicalLefschetzOpGeneral (2 * (2 * m)) (externalProdClass toSpecX u v) = 0 →
      eXX.canonicalLefschetzPowGeneral (2 * (2 * m)) r (externalProdClass toSpecX u v) = 0 := by
    rintro _ rfl h; exact h
  exact hfin (by omega) hL_eq0

/-- **NON-PHANTOMNESS OF `α ⊠ α` ON `X × X` (`phantom_selfExternalProd_not_phantom_on_product`)**:
For EVERY nonzero `α ∈ Phantom_{2m}(X, eX)` (`m ≥ 1`), its self-lift `α ⊠ α` is a primitive middle
Hodge class on `X × X` (under `prodSmoothOfEvenDim m toSpecX`) that is **NEVER** a phantom class
on `X × X` (explicitly detected by the smooth `2m`-fold `Δ_X : X ↪ X × X`)! -/
theorem phantom_selfExternalProd_not_phantom_on_product {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX))
    (hProd : IsProductPolarization m eX eXX)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα_ne : α ≠ 0) :
    letI := prodSmoothOfEvenDim m toSpecX
    ∃ hmem : externalProdClass toSpecX α.val α.val ∈
        primitiveMiddleHodgeSubspace (m := 2 * m) eXX,
      (⟨externalProdClass toSpecX α.val α.val, hmem⟩ :
        primitiveMiddleHodgeSubspace (m := 2 * m) eXX) ∉
        primitivePhantomSubspace (m := 2 * m) eXX := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) :=
    prodSmoothOfEvenDim m toSpecX
  have hprim_sum := externalProd_mem_primitive_of_primitive eX eXX hProd α.prop.1 α.prop.1
  have hprim : externalProdClass toSpecX α.val α.val ∈
      smoothProjective_rationalPrimitiveSubspace (d := 2 * (2 * m)) eXX (le_rfl) := by
    have haux : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂)
        [SmoothOfRelativeDimension d₁ (fiberProdToSpecC toSpecX toSpecX)]
        [SmoothOfRelativeDimension d₂ (fiberProdToSpecC toSpecX toSpecX)]
        (hk₁ : 2 * (2 * m) ≤ d₁) (hk₂ : 2 * (2 * m) ≤ d₂)
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))),
        z ∈ smoothProjective_rationalPrimitiveSubspace (d := d₁) eXX hk₁ →
        z ∈ smoothProjective_rationalPrimitiveSubspace (d := d₂) eXX hk₂ := by
      rintro _ _ rfl _ _ hk₁ hk₂ z hz; exact hz
    exact haux (by omega : 2 * m + 2 * m = 2 * (2 * m)) _ _ _ hprim_sum
  have hhdg_sum := externalProdClass_mem_hodgeClasses α.prop.2 α.prop.2
  have hhdg : externalProdClass toSpecX α.val α.val ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * (2 * m))
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses := by
    have haux : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂)
        [SmoothOfRelativeDimension d₁ (fiberProdToSpecC toSpecX toSpecX)]
        [SmoothOfRelativeDimension d₂ (fiberProdToSpecC toSpecX toSpecX)]
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))),
        z ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
          (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses →
        z ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
          (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses := by
      rintro _ _ rfl _ _ z hz; exact hz
    exact haux (by omega : 2 * m + 2 * m = 2 * (2 * m)) _ hhdg_sum
  refine ⟨⟨hprim, hhdg⟩, fun hph ↦ ?_⟩
  have hkill := hph X (2 * m) toSpecX (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX)
    le_rfl (by omega)
  have hdet := (phantom_selfExternalProd_detected_by_diagonal_and_pos eX hα_ne).1
  have hpb_eq : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂)
      [SmoothOfRelativeDimension d₁ (fiberProdToSpecC toSpecX toSpecX)]
      [SmoothOfRelativeDimension d₂ (fiberProdToSpecC toSpecX toSpecX)]
      (z : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))),
      smoothProjective_pullback (d₁ := 2 * m) (d₂ := d₁) (fiberProdDiag toSpecX)
          (fiberProdDiag_comm toSpecX) (2 * (2 * m)) z =
        smoothProjective_pullback (d₁ := 2 * m) (d₂ := d₂) (fiberProdDiag toSpecX)
          (fiberProdDiag_comm toSpecX) (2 * (2 * m)) z := by
    rintro _ _ rfl _ _ z; rfl
  rw [hpb_eq (by omega : 2 * m + 2 * m = 2 * (2 * m))] at hdet
  exact hdet hkill

/-- **UNCONDITIONAL DETECTION & NONTRIVIAL DEFECT ON EVERY DIAGONAL-CONTAINING HYPERSURFACE
(`diagonalContainingHypersurface_detects_selfLift_and_forces_defect`)**:
For **EVERY** nonzero primitive middle Hodge class `α ∈ P^{2m}(X) ∩ Hdg^m(X)` (`m ≥ 1`), and
**EVERY** smooth projective `(4m - 1)`-fold `i_Z : Z^{4m-1} ⟶ X × X` through which the diagonal
factors (`j_Δ ≫ i_Z = Δ_X`):
1. `i_Z^*(α ⊠ α) ≠ 0` (EVERY smooth hypersurface `Z ⊃ Δ_X` detects `α ⊠ α`!),
2. If `(i_Z)_*(1_Z) = k • H_{X × X}` for a product polarization `eXX`, then `Z` **UNCONDITIONALLY
   HAS NONTRIVIAL GLOBAL `ℚ`-FACTORIALITY DEFECT** `Nontrivial (GlobalQFactorialDefectAt (2*m) i_Z)`
   — unlike hypersurfaces on `X`, where finding a single defective hypersurface is open! -/
theorem diagonalContainingHypersurface_detects_selfLift_and_forces_defect {X Z : Scheme.{u}}
    {m : ℕ} (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX))
    (hProd : IsProductPolarization m eX eXX)
    (i_Z : Z ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hi_Z : i_Z ≫ fiberProdToSpecC toSpecX toSpecX = toSpecZ)
    (j_Δ : X ⟶ Z) (hj_Δ : j_Δ ≫ i_Z = fiberProdDiag toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) eX} (hα_ne : α ≠ 0) :
    letI := prodSmoothOfEvenDim m toSpecX
    smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) i_Z hi_Z
        (2 * (2 * m)) (externalProdClass toSpecX α.val α.val) ≠ 0 ∧
    (∀ k : ℚ,
      smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) i_Z hi_Z
          (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * (2 * m))) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ))) =
        k • eXX.hyperplaneClass →
      Nontrivial (GlobalQFactorialDefectAt (2 * m) i_Z hi_Z)) := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) :=
    prodSmoothOfEvenDim m toSpecX
  have hj_comm : j_Δ ≫ toSpecZ = toSpecX := by
    rw [← hi_Z, ← Category.assoc, hj_Δ, fiberProdDiag_comm]
  have hdet_diag : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * (2 * m))
      (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX) (2 * (2 * m))
      (externalProdClass toSpecX α.val α.val) ≠ 0 := by
    have hdet := (phantom_selfExternalProd_detected_by_diagonal_and_pos eX hα_ne).1
    have hpb_eq : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂)
        [SmoothOfRelativeDimension d₁ (fiberProdToSpecC toSpecX toSpecX)]
        [SmoothOfRelativeDimension d₂ (fiberProdToSpecC toSpecX toSpecX)]
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))),
        smoothProjective_pullback (d₁ := 2 * m) (d₂ := d₁) (fiberProdDiag toSpecX)
            (fiberProdDiag_comm toSpecX) (2 * (2 * m)) z =
          smoothProjective_pullback (d₁ := 2 * m) (d₂ := d₂) (fiberProdDiag toSpecX)
            (fiberProdDiag_comm toSpecX) (2 * (2 * m)) z := by
      rintro _ _ rfl _ _ z; rfl
    rwa [hpb_eq (by omega : 2 * m + 2 * m = 2 * (2 * m))] at hdet
  have hZ_ne : smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) i_Z hi_Z
      (2 * (2 * m)) (externalProdClass toSpecX α.val α.val) ≠ 0 := by
    intro h0
    apply hdet_diag
    rw [smoothProjective_pullback_congr hj_Δ.symm (fiberProdDiag_comm toSpecX)
      (by rw [Category.assoc, hi_Z, hj_comm]) (2 * (2 * m)),
      smoothProjective_pullback_comp (d₁ := 2 * m) (d₂ := 2 * (2 * m) - 1) (d₃ := 2 * (2 * m))
        j_Δ hj_comm i_Z hi_Z (by rw [Category.assoc, hi_Z, hj_comm]) (2 * (2 * m)),
      h0, map_zero]
  refine ⟨hZ_ne, fun k hk ↦ ?_⟩
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  obtain ⟨hmem, _⟩ := phantom_selfExternalProd_not_phantom_on_product hm eX eXX hProd hα_ne
  exact hZ_ne (evenDim_primitive_blind_of_subsingleton_defect (m := 2 * m) (by omega) eXX i_Z hi_Z
    k hk hsub hmem.1 hmem.2)

/-- **EXCEPTIONAL DIVISOR DETECTION ON `Bl_{Δ_X}(X × X)`
(`diagonalBlowupExceptional_detects_selfLift`)**:
For the exceptional divisor `p_E : E^{4m-1} = ℙ(T_X) ⟶ Δ_X ≅ X` of `Bl_{Δ_X}(X × X)` (modeled by
any smooth projective `(4m - 1)`-fold morphism `p_E : E ⟶ X` carrying a fiber class
`ξ ∈ H^{2(2m - 1)}(E, ℚ)` with `(p_E)_*(ξ) = 1_X`, e.g. `ξ = c_1(𝒪_E(1))^{2m - 1}`), the pullback
`(p_E ≫ Δ_X)^*(α ⊠ α) = p_E^*(α ⌣ α)` is **STRICTLY NONZERO** in `H^{4m}(E, ℚ)`! -/
theorem diagonalBlowupExceptional_detects_selfLift {X E : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecE : E ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecE] [IsProjectiveOverSpecC toSpecE]
    (eX : ProjectiveEmbedding toSpecX)
    (p_E : E ⟶ X) (hp_E : p_E ≫ toSpecX = toSpecE)
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (2 * (2 * (2 * m) - 1) - 2 * (2 * m)))
    (hfib : smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) p_E hp_E
        (by omega : 2 * (2 * (2 * m) - 1) - 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1))
        (Nat.zero_le (2 * (2 * m))) (by omega) ξ =
      rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    {α : primitiveMiddleHodgeSubspace (m := m) eX} (hα_ne : α ≠ 0) :
    smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m)
      (toSpecX := toSpecE) (p_E ≫ fiberProdDiag toSpecX)
      (by rw [Category.assoc, fiberProdDiag_comm, hp_E]) (2 * (2 * m))
      (externalProdClass toSpecX α.val α.val) ≠ 0 := by
  intro hpb0
  have hval_ne : α.val ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext h0)
  have hself_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val ≠ 0 :=
    fun h0 ↦ hval_ne ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eX α.prop.1
      α.prop.2).mpr h0)
  have hpb_comp : smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) p_E hp_E
      (2 * (2 * m))
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
          α.val α.val)) = 0 := by
    rw [← fiberProdDiag_pullback_externalProd α.val α.val,
      ← smoothProjective_pullback_comp (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) (d₃ := 2 * m + 2 * m)
        p_E hp_E (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX)
        (by rw [Category.assoc, fiberProdDiag_comm, hp_E]) (2 * (2 * m))]
    exact hpb0
  have hadj := smoothProjective_gysinPushforward_pairing (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m)
    p_E hp_E
    (by omega : 2 * (2 * (2 * m) - 1) - 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1))
    (Nat.zero_le (2 * (2 * m))) (by omega) ξ
    (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m) - 0)
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
          α.val α.val)))
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) p_E hp_E b
          (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) p_E hp_E a
          z) := by
    rintro a _ rfl z; rfl
  rw [hpb_cast, hpb_comp, map_zero, map_zero, map_zero, hfib] at hadj
  have htr : smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
      (Nat.zero_le (2 * (2 * m)))
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m) - 0)
        (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
            α.val α.val))) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val := by
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
    congr 1
    rw [cohomCast_comp, pda_cup_cohomCast_right (by omega : 2 * m + 2 * m = 2 * (2 * m) - 0),
      cohomCast_comp]
    have h1 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecX))
      (2 * m + 2 * m)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) α.val α.val)
    have h2 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) h1
    rw [cohomCast_comp] at h2
    exact h2
  rw [htr] at hadj
  exact hself_ne hadj

end ProductPrimitivityAndDiagonalDefect

-- === SECTION 2: Bi-Dominance Rigidity and Hodge–Riemann Cauchy–Schwarz Bound ===

section DoubleDominanceAndCauchySchwarz

/-- **EXACT CORRESPONDENCE-PUSHFORWARD PAIRING FORMULA
(`correspondence_pushforward_pairing_externalProd`)**:
For **EVERY** smooth projective `2m`-fold correspondence `g : Y^{2m} ⟶ X × X` (with factor
projections `p₁ = g ≫ pr₁`, `p₂ = g ≫ pr₂`) and **EVERY** `u, v ∈ H^{2m}(X, ℚ)`:
`⟨g_*(1_Y), u ⊠ v⟩_{X × X} = ⟨p₁^* u, p₂^* v⟩_Y`! -/
theorem correspondence_pushforward_pairing_externalProd {X Y : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * m) toSpecY] [IsProjectiveOverSpecC toSpecY]
    (g : Y ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hg : g ≫ fiberProdToSpecC toSpecX toSpecX = toSpecY)
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg
          (Nat.zero_le (2 * (2 * m))) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
          (externalProdClass toSpecX u v)) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecY)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) (g ≫ fiberProdFst toSpecX toSpecX)
          (by rw [Category.assoc, fiberProdFst_comm, hg]) (2 * m) u)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) (g ≫ fiberProdSnd toSpecX toSpecX)
          (by rw [Category.assoc, fiberProdSnd_comm, hg]) (2 * m) v) := by
  let toSpecXX := fiberProdToSpecC toSpecX toSpecX
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg
    (Nat.zero_le (2 * (2 * m))) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)]
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) a),
      smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg a z) := by
    rintro a _ rfl z; rfl
  have hg_ext : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg (2 * (2 * m))
      (externalProdClass toSpecX u v) =
      cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * m) (2 * m)
          (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) (g ≫ π₁)
            (by rw [Category.assoc, hπ₁, hg]) (2 * m) u)
          (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) (g ≫ π₂)
            (by rw [Category.assoc, hπ₂, hg]) (2 * m) v)) := by
    dsimp only [externalProdClass]
    rw [hpb_cast, smoothProjective_pullback_cup (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg (2 * m)
      (2 * m),
      ← smoothProjective_pullback_comp (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (d₃ := 2 * m)
        g hg π₁ hπ₁ (by rw [Category.assoc, hπ₁, hg]) (2 * m) u,
      ← smoothProjective_pullback_comp (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (d₃ := 2 * m)
        g hg π₂ hπ₂ (by rw [Category.assoc, hπ₂, hg]) (2 * m) v]
  rw [hpb_cast, hg_ext]
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecY) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecY) _
  congr 1
  rw [cohomCast_comp, pda_cup_cohomCast_right (by omega : 2 * (2 * m) = 2 * (2 * m) - 0),
    cohomCast_comp, rationalSingularCupProduct_one_left]

/-- **DOUBLE-DOMINANCE RIGIDITY (`phantom_selfLift_ortho_nonDominant_correspondence`)**:
For **EVERY** irreducible smooth projective `2m`-fold correspondence `g : Y^{2m} ⟶ X × X` (`m ≥ 2`)
and **EVERY** phantom class `α ∈ Phantom_{2m}(X, eX)`: if EITHER factor projection `p₁ = g ≫ pr₁`
OR `p₂ = g ≫ pr₂` is non-dominant (`(p₁)_*(1_Y) = 0` or `(p₂)_*(1_Y) = 0`), then
$$\langle g_*(1_Y),\; \alpha \boxtimes \alpha \rangle_{X \times X} \;=\; 0!$$ -/
theorem phantom_selfLift_ortho_nonDominant_correspondence {X Y : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * m) toSpecY] [IsProjectiveOverSpecC toSpecY]
    [IrreducibleSpace Y] (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY)
    (g : Y ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hg : g ≫ fiberProdToSpecC toSpecX toSpecX = toSpecY)
    (hNonDom :
      smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) (toSpecY := toSpecX)
        (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg])
        (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) = 0 ∨
      smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) (toSpecY := toSpecX)
        (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg])
        (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) = 0)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) :
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg
          (Nat.zero_le (2 * (2 * m))) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
          (externalProdClass toSpecX α.val α.val)) = 0 := by
  rw [correspondence_pushforward_pairing_externalProd g hg α.val α.val]
  rcases hNonDom with h1 | h2
  · obtain ⟨hmem1, _⟩ := pullback_mem_phantom_of_eq_dim hm eY eX
      (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg]) hα
    have hself1 := pullback_middleSelfPairing_eq_mul_of_pushforward_unit
      (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg]) 0
      (by rw [zero_smul]; exact h1) α.val
    rw [zero_mul] at hself1
    have hp1_0 := (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eY hmem1.1 hmem1.2).mpr
      hself1
    rw [hp1_0, map_zero, LinearMap.zero_apply]
  · obtain ⟨hmem2, _⟩ := pullback_mem_phantom_of_eq_dim hm eY eX
      (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg]) hα
    have hself2 := pullback_middleSelfPairing_eq_mul_of_pushforward_unit
      (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg]) 0
      (by rw [zero_smul]; exact h2) α.val
    rw [zero_mul] at hself2
    have hp2_0 := (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eY hmem2.1 hmem2.2).mpr
      hself2
    rw [hp2_0, map_zero]

/-- **HODGE–RIEMANN CAUCHY–SCHWARZ BOUND & STRICT DEGREE POSITIVITY
(`phantom_selfLift_correspondence_cauchySchwarz_and_posDegrees`)**:
For **EVERY** irreducible smooth projective `2m`-fold correspondence `g : Y^{2m} ⟶ X × X` (`m ≥ 2`)
with projection degrees `(p₁)_*(1_Y) = d₁ • 1_X`, `(p₂)_*(1_Y) = d₂ • 1_X`, and **EVERY**
`α ∈ Phantom_{2m}(X, eX)`:
1. `⟨g_*(1_Y), α ⊠ α⟩_{X × X} ^ 2 ≤ d₁ * d₂ * ⟨α, α⟩_X ^ 2`,
2. If `⟨g_*(1_Y), α ⊠ α⟩_{X × X} ≠ 0`, then **BOTH degrees are positive**: `0 < d₁ ∧ 0 < d₂`! -/
theorem phantom_selfLift_correspondence_cauchySchwarz_and_posDegrees {X Y : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * m) toSpecY] [IsProjectiveOverSpecC toSpecY]
    [IrreducibleSpace Y] (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY)
    (g : Y ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hg : g ≫ fiberProdToSpecC toSpecX toSpecX = toSpecY) (d₁ d₂ : ℚ)
    (hd₁ : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
        (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg])
        (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      d₁ • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (hd₂ : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
        (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg])
        (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      d₂ • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) :
    let pairVal := smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg
        (Nat.zero_le (2 * (2 * m))) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecX α.val α.val))
    pairVal ^ 2 ≤
      d₁ * d₂ * (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) ^ 2 ∧
    (pairVal ≠ 0 → 0 < d₁ ∧ 0 < d₂) := by
  intro pairVal
  have hpair_eq : pairVal = smoothProjective_middlePairing (m := m) (toSpecX := toSpecY)
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) (g ≫ fiberProdFst toSpecX toSpecX)
        (by rw [Category.assoc, fiberProdFst_comm, hg]) (2 * m) α.val)
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) (g ≫ fiberProdSnd toSpecX toSpecX)
        (by rw [Category.assoc, fiberProdSnd_comm, hg]) (2 * m) α.val) :=
    correspondence_pushforward_pairing_externalProd g hg α.val α.val
  obtain ⟨hmem1, _⟩ := pullback_mem_phantom_of_eq_dim hm eY eX
    (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg]) hα
  obtain ⟨hmem2, _⟩ := pullback_mem_phantom_of_eq_dim hm eY eX
    (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg]) hα
  have hself1 := pullback_middleSelfPairing_eq_mul_of_pushforward_unit
    (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg]) d₁ hd₁ α.val
  have hself2 := pullback_middleSelfPairing_eq_mul_of_pushforward_unit
    (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg]) d₂ hd₂ α.val
  refine ⟨?_, fun hne ↦ ?_⟩
  · rw [hpair_eq]
    have hcs := pda_primitive_hodge_cauchySchwarz eY hmem1.1 hmem1.2 hmem2.1 hmem2.2
    rw [hself1, hself2] at hcs
    calc
      (smoothProjective_middlePairing (m := m) (toSpecX := toSpecY) _ _) ^ 2
        ≤ (d₁ * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) *
          (d₂ * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) := hcs
      _ = d₁ * d₂ * (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) ^ 2
          := by ring
  · have hα_ne : α.val ≠ 0 := by
      intro h0
      apply hne
      rw [hpair_eq, h0, map_zero, map_zero, LinearMap.zero_apply]
    have hp1_ne : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m)
        (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg])
        (2 * m) α.val ≠ 0 := by
      intro h0; apply hne; rw [hpair_eq, h0, map_zero, LinearMap.zero_apply]
    have hp2_ne : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m)
        (g ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg])
        (2 * m) α.val ≠ 0 := by
      intro h0; apply hne; rw [hpair_eq, h0, map_zero]
    have hposX := primitive_hodgeClasses_poincareSelfPairing_pos (m := m) eX α.prop.1 α.prop.2 hα_ne
    have hpos1 := primitive_hodgeClasses_poincareSelfPairing_pos (m := m) eY hmem1.1 hmem1.2 hp1_ne
    have hpos2 := primitive_hodgeClasses_poincareSelfPairing_pos (m := m) eY hmem2.1 hmem2.2 hp2_ne
    rw [hself1] at hpos1
    rw [hself2] at hpos2
    have hmul1 : 0 < d₁ * ((-1 : ℚ) ^ m *
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) := by
      linarith [show d₁ * ((-1 : ℚ) ^ m *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) =
        (-1 : ℚ) ^ m * (d₁ *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) by ring]
    have hmul2 : 0 < d₂ * ((-1 : ℚ) ^ m *
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) := by
      linarith [show d₂ * ((-1 : ℚ) ^ m *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) =
        (-1 : ℚ) ^ m * (d₂ *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) by ring]
    exact ⟨pos_of_mul_pos_left hmul1 (le_of_lt hposX), pos_of_mul_pos_left hmul2 (le_of_lt hposX)⟩

end DoubleDominanceAndCauchySchwarz

-- === SECTION 3: Turning the H^{2m, 0}(X) ≠ 0 Barrier into an Ally ===

section TurningTopHolomorphicIntoAnAlly

/-- **`H^{2m, 0}(X) ≠ ⊥` FORCES `T_{tr}(X) ≠ ⊥`
(`pureTranscendental_nontrivial_of_topHolomorphic_ne_bot`)**:
On EVERY irreducible `2m`-fold (`m ≥ 2`), if `H^{2m, 0}(X) ≠ ⊥`, then the purely transcendental
pullback-kernel subspace `T_{tr}(X)` is strictly nontrivial (`∃ t ∈ T_{tr}(X), t ≠ 0`)! -/
theorem pureTranscendental_nontrivial_of_topHolomorphic_ne_bot {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hTop : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥) :
    ∃ t ∈ pureTranscendentalKernelSubspace (m := m) e, t ≠ 0 := by
  by_contra hno
  push Not at hno
  apply hTop
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxT := topHolomorphic_mem_complexify_pureTranscendentalKernel hm e hx
  have hmap_bot : (pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e) =
      ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨t, ht, rfl⟩
    rw [hno t ht, map_zero]
  rw [hmap_bot] at hxT
  have hbot : complexifySubmodule
      (⊥ : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
        (2 * m))) = ⊥ := by
    apply le_antisymm
    · rw [complexifySubmodule, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hv; subst hv; simp
    · exact bot_le
  rw [hbot] at hxT
  exact (Submodule.mem_bot ℂ).mp hxT

/-- **TURNING `H^{2m, 0}(X) ≠ 0` INTO AN ALLY — DIAGONAL-PLUS-SPLIT SELF-LIFT VANISHING
(`phantom_eq_zero_of_selfLift_in_diag_add_split`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`) with `T_{tr}(X) ≠ ⊥`
(which holds **AUTOMATICALLY** whenever `H^{2m, 0}(X) ≠ 0`!), if a phantom class
`α ∈ Phantom_{2m}(X, e)` has its self-lift `α ⊠ α` acting on `H^{2m}(X, ℚ)` as a combination of
`[Δ_X]` and `Left ⊔ Right`:
$$(\alpha \boxtimes \alpha)_* \;=\; c \cdot [\Delta_X]_* + \Gamma_* \qquad
  (\Gamma \in \mathrm{Left}_{< 2m} \sqcup \mathrm{Right}_{< 2m}),$$
then **`c = 0` AND `α = 0` UNCONDITIONALLY**! -/
theorem phantom_eq_zero_of_selfLift_in_diag_add_split {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hT_ne : ∃ t ∈ pureTranscendentalKernelSubspace (m := m) e, t ≠ 0)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (c : ℚ) {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))}
    (hΓ : Γ ∈ leftLowerDimCorrSubmodule (d := 2 * m) toSpecX ⊔
      rightLowerDimCorrSubmodule (d := 2 * m) toSpecX)
    (hact : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (externalProdClass toSpecX α.val α.val) =
      c • correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (diagonalClass toSpecX) +
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ) :
    c = 0 ∧ α = 0 := by
  rcases Submodule.mem_sup.mp hΓ with ⟨Γ_L, hΓ_L, Γ_R, hΓ_R, rfl⟩
  -- Step 1: Use a nonzero `t ∈ T_{tr}(X)` to force `c = 0`!
  have hkill_all_of_K : ∀ {w : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl)).toPureHodgeStructure.carrier}, w ∈ pullbackKernelSubspace (m := m) e →
      ∀ (W : Scheme.{u}) (d_W : ℕ) (toSpecW : W ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
        (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW), d_W < 2 * m →
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg (2 * m) (primToCohom e w) = 0 := by
    intro w hw W d_W toSpecW _ _ g hg hd_lt
    by_cases hlo : m ≤ d_W
    · exact hw W d_W toSpecW g hg hlo hd_lt
    · have _ : Subsingleton (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecW)) (2 * m)) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_W)
          (toSpecC := toSpecW) (by omega)
      exact Subsingleton.elim _ _
  obtain ⟨t, htT, ht_ne⟩ := hT_ne
  have ht_val_ne : primToCohom e t ≠ 0 := fun h0 ↦ ht_ne (Subtype.ext h0)
  have hL_t : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) Γ_L (primToCohom e t) = 0 :=
    leftLowerDimCorr_action_eq_zero (d := 2 * m) (k := 2 * m) (by omega) hΓ_L
      (hkill_all_of_K htT.1)
  have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht_ortho_α : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (primToCohom e t) α.val = 0 := by
    let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl)).toPureHodgeStructure.carrier := ⟨α.val, α.prop.1⟩
    have hα_ph : α_p ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule :=
      ⟨α.prop.2, hα⟩
    have h0 := htT.2 α_p hα_ph
    have hform : (smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl)).form α_p t =
        (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val (primToCohom e t) := by
      change (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
        (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
      congr 2
      have haux : ∀ {s : ℕ} (hs : s = 0) (h1 : 2 * m + (2 * m + 2 * s) = 2 * (2 * m)),
          cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m)
              (2 * m + 2 * s) α.val (e.canonicalLefschetzPowGeneral (2 * m) s (primToCohom e t))) =
            cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                α.val (primToCohom e t)) := by
        rintro _ rfl h1; rfl
      exact haux (Nat.sub_self (2 * m)) _
    rw [hform] at h0
    rw [pda_middlePairing_symm]
    exact (mul_eq_zero.mp h0).resolve_left hsign_ne
  have heval_t := LinearMap.congr_fun hact (primToCohom e t)
  rw [externalProdClass_correspondenceAction, ht_ortho_α, zero_smul, LinearMap.add_apply,
    LinearMap.smul_apply, diagonalClass_correspondenceAction_eq_id (d := 2 * m) (by omega),
    correspondenceAction_add, LinearMap.add_apply, hL_t, zero_add] at heval_t
  have hc0 : c = 0 := by
    by_contra hc_ne
    apply ht_val_ne
    refine pureTranscendental_nondeg hm e (primToCohom e t) ⟨t, htT, rfl⟩ ?_
    rintro _ ⟨t', ht'T, rfl⟩
    have hR_ortho : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ_R (primToCohom e t)) (primToCohom e t') = 0 := by
      rw [pda_middlePairing_eq_rationalPoincarePairing]
      refine rightLowerDimCorr_action_ortho (d := 2 * m) (k := 2 * m) (by omega) hΓ_R
        (primToCohom e t) fun W d_W toSpecW _ _ g hg hd_lt ↦ ?_
      have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg b (cohomCast hab z) =
            cohomCast hab (smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg a z) := by
        rintro a _ rfl z; rfl
      rw [hpb_cast, hkill_all_of_K ht'T.1 W d_W toSpecW g hg hd_lt, map_zero]
    have hpair0 := congrArg (fun z ↦ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      z (primToCohom e t')) heval_t
    rw [map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hR_ortho, add_zero] at hpair0
    exact (mul_eq_zero.mp hpair0.symm).resolve_left hc_ne
  -- Step 2: With `c = 0`, `⟨(α ⊠ α)_* α, α⟩ = ⟨(Γ_L + Γ_R)_* α, α⟩ = 0`, forcing `α = 0`!
  refine ⟨hc0, ?_⟩
  rw [hc0, zero_smul, zero_add] at hact
  have hself_sq : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val *
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val = 0 := by
    have h1 := LinearMap.congr_fun hact α.val
    rw [externalProdClass_correspondenceAction] at h1
    have h2 := congrArg (fun z ↦ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      z α.val) h1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    have hortho := phantom_selfExternalProd_ortho_left_sup_right e hα hΓ
    rw [correspondence_pairing_externalProd_eq] at hortho
    exact h2.trans hortho
  have hself0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val = 0 :=
    mul_self_eq_zero.mp hself_sq
  exact Subtype.ext
    ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e α.prop.1 α.prop.2).mpr hself0)

/-- **UNCONDITIONAL VANISHING FOR HODGE-IRREDUCIBLE PULLBACK KERNELS
(`phantomProjector_eq_zero_of_irreducible_pullbackKernel`)**:
On **EVERY** irreducible `2m`-fold (`m ≥ 2`) with `T_{tr}(X) ≠ ⊥` (in particular, whenever
`H^{2m, 0}(X) ≠ 0`!), if `K(X)` is an **irreducible** rational Hodge substructure of `P^{2m}(X)`
(every rational Hodge substructure `M ≤ K(X)` is either `⊥` or `K(X)`), then
`Phantom_{2m}(X, e) = 0` and **`(Π_{Phantom}(e))_* = 0` UNCONDITIONALLY**! -/
theorem phantomProjector_eq_zero_of_irreducible_pullbackKernel {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hT_ne : ∃ t ∈ pureTranscendentalKernelSubspace (m := m) e, t ≠ 0)
    (hIrred : ∀ M : HodgeSubstructure
        (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
          (le_rfl)).toPureHodgeStructure,
      M.toSubmodule ≤ pullbackKernelSubspace (m := m) e →
      M.toSubmodule = ⊥ ∨ M.toSubmodule = pullbackKernelSubspace (m := m) e) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 := by
  obtain ⟨T_sub, hT_eq, hDisj, hSup⟩ := pureTranscendentalKernel_isHodgeSubstructure_and_compl hm e
  have hT_le : T_sub.toSubmodule ≤ pullbackKernelSubspace (m := m) e := by
    rw [hT_eq]; intro u hu; exact hu.1
  have hT_ne_bot : T_sub.toSubmodule ≠ ⊥ := by
    obtain ⟨t, htT, ht_ne⟩ := hT_ne
    intro hbot
    rw [hT_eq, Submodule.eq_bot_iff] at hbot
    exact ht_ne (hbot t htT)
  have hT_eq_K : T_sub.toSubmodule = pullbackKernelSubspace (m := m) e :=
    (hIrred T_sub hT_le).resolve_left hT_ne_bot
  rw [phantom_eq_zero_iff_no_pure_mm_substructure_in_pullbackKernel hm e]
  intro M hM_K hM_mm
  rw [Submodule.eq_bot_iff]
  intro v hvM
  have hvT : v ∈ pureTranscendentalKernelSubspace (m := m) e := by
    rw [← hT_eq, hT_eq_K]; exact hM_K hvM
  have hv_hdg : v.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses := by
    let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e (le_rfl)
    let Vp := P_sub.toPureHodgeStructure
    let subP : Vp.carrier →ₗ[ℚ]
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
          (2 * m)).carrier := P_sub.toSubmodule.subtype
    let ι : Complexification Vp.carrier →ₗ[ℂ]
        Complexification (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
          (toSpecC := toSpecX) (2 * m)).carrier := LinearMap.baseChange ℂ subP
    have h1 : complexificationMap Vp.carrier v ∈ Vp.hodgePiece (m : ℤ) :=
      hM_mm (complexificationMap_mem_complexifySubmodule hvM)
    change ι ((1 : ℂ) ⊗ₜ[ℚ] v) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
        (2 * m)).hodgePiece (m : ℤ) at h1
    dsimp only [ι] at h1
    rw [LinearMap.baseChange_tmul] at h1
    exact h1
  exact pureTranscendentalKernel_inf_hodgeClasses_eq_bot e hvT hv_hdg

/-- **SCALAR-ACTION RIGIDITY ON `K(X)` (`phantom_eq_zero_of_scalar_action_on_kernel`)**:
On **EVERY** irreducible `2m`-fold (`m ≥ 2`) with `T_{tr}(X) ≠ ⊥` (e.g., `H^{2m, 0}(X) ≠ 0`), if
`α ∈ Phantom_{2m}(X, e)` has its self-lift `α ⊠ α` acting as a scalar on `K(X)` modulo `N^1_sm`:
`∃ c : ℚ, ∀ u ∈ K(X), (α ⊠ α)_* u - c • u ∈ N^1_sm`, then **`α = 0` UNCONDITIONALLY**! -/
theorem phantom_eq_zero_of_scalar_action_on_kernel {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hT_ne : ∃ t ∈ pureTranscendentalKernelSubspace (m := m) e, t ≠ 0)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (hScalar : ∃ c : ℚ, ∀ u ∈ pullbackKernelSubspace (m := m) e,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (externalProdClass toSpecX α.val α.val) (primToCohom e u) -
        c • primToCohom e u ∈ smoothConiveauOneMiddleSubspace m toSpecX) :
    α = 0 := by
  obtain ⟨c, hc⟩ := hScalar
  obtain ⟨t, htT, ht_ne⟩ := hT_ne
  have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht_ortho_α : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (primToCohom e t) α.val = 0 := by
    let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl)).toPureHodgeStructure.carrier := ⟨α.val, α.prop.1⟩
    have hα_ph : α_p ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule :=
      ⟨α.prop.2, hα⟩
    have h0 := htT.2 α_p hα_ph
    have hform : (smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl)).form α_p t =
        (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val (primToCohom e t) := by
      change (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
        (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
      congr 2
      have haux : ∀ {s : ℕ} (hs : s = 0) (h1 : 2 * m + (2 * m + 2 * s) = 2 * (2 * m)),
          cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m)
              (2 * m + 2 * s) α.val (e.canonicalLefschetzPowGeneral (2 * m) s (primToCohom e t))) =
            cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                α.val (primToCohom e t)) := by
        rintro _ rfl h1; rfl
      exact haux (Nat.sub_self (2 * m)) _
    rw [hform] at h0
    rw [pda_middlePairing_symm]
    exact (mul_eq_zero.mp h0).resolve_left hsign_ne
  have hct_N1 : -(c • primToCohom e t) ∈ smoothConiveauOneMiddleSubspace m toSpecX := by
    have h1 := hc t htT.1
    rw [externalProdClass_correspondenceAction, ht_ortho_α, zero_smul, zero_sub] at h1
    exact h1
  have hc0 : c = 0 := by
    by_contra hc_ne
    have ht_val_ne : primToCohom e t ≠ 0 := fun h0 ↦ ht_ne (Subtype.ext h0)
    apply ht_val_ne
    refine pureTranscendental_nondeg hm e (primToCohom e t) ⟨t, htT, rfl⟩ ?_
    rintro _ ⟨t', ht'T, rfl⟩
    have hortho := (mem_pullbackKernel_iff_ortho_smoothConiveauOne e t').mp ht'T.1 _ hct_N1
    rw [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      neg_eq_zero] at hortho
    exact (mul_eq_zero.mp hortho).resolve_left hc_ne
  let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl)).toPureHodgeStructure.carrier := ⟨α.val, α.prop.1⟩
  have hα_K : α_p ∈ pullbackKernelSubspace (m := m) e := hα
  have hα_N1 := hc α_p hα_K
  rw [hc0, zero_smul, sub_zero, externalProdClass_correspondenceAction] at hα_N1
  have hself_sq : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val *
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val = 0 := by
    have hortho := (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e α).mp hα _ hα_N1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hortho
    exact hortho
  have hself0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val = 0 :=
    mul_self_eq_zero.mp hself_sq
  exact Subtype.ext
    ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e α.prop.1 α.prop.2).mpr hself0)

end TurningTopHolomorphicIntoAnAlly

-- === SECTION 4: Exact Binary Fork Theorem (Product Counterexample vs. Exotic Self-Correspondence) ===

section ProductCounterexampleOrExoticCorrespondenceDichotomy

/-- **NO EXOTIC ALGEBRAIC SELF-CORRESPONDENCES ON `K(X)` (`AlgebraicCorrActsAsScalarOnKernel`)**:
holds when every algebraic middle correspondence `Γ ∈ Alg^{2m}(X × X)` acts on `K(X)` as a scalar
multiple of the identity modulo `N^1_sm` (as holds for very general varieties with big monodromy /
no nontrivial algebraic endomorphisms splitting `K(X)`). -/
def AlgebraicCorrActsAsScalarOnKernel {X : Scheme.{u}} {m : ℕ} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) : Prop :=
  ∀ Γ ∈ canonicalAlgebraicClasses (2 * m + 2 * m) (fiberProdToSpecC toSpecX toSpecX) (2 * m),
    ∃ c : ℚ, ∀ u ∈ pullbackKernelSubspace (m := m) e,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ (primToCohom e u) -
        c • primToCohom e u ∈ smoothConiveauOneMiddleSubspace m toSpecX

/-- **MASTER PHASE 31 DICHOTOMY**
(`phantom_forces_exotic_correspondence_or_product_counterexample`):
On **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`) with **`H^{2m, 0}(X) ≠ 0`**
(including Calabi–Yau 4-folds `X_6 ⊂ ℙ⁵`, Calabi–Yau 6-folds `X_8 ⊂ ℙ⁷`, general-type `2m`-folds):
if there exists ANY nonzero phantom class `α ∈ Phantom_{2m}(X, e)`, then **STRICTLY ONE OF TWO
SHARP GEOMETRIC PHENOMENA MUST OCCUR**:
- **(A — Non-Phantom Product Counterexample)**: `α ⊠ α` fails to be algebraic on `X × X` — so the
  official Clay Hodge Conjecture **ALREADY FAILS ON `X × X`** at the **NON-PHANTOM** primitive class
  `α ⊠ α` (which IS detected by `Δ_X` and by every hypersurface `Z ⊃ Δ_X`!), **OR**
- **(B — Exotic Self-Correspondence Splitting `K(X)`)**: `α ⊠ α ∈ Alg^{2m}(X × X)`, AND there
  MUST exist an exotic algebraic correspondence on `X × X` violating
  `AlgebraicCorrActsAsScalarOnKernel toSpecX e` (i.e., `¬ AlgebraicCorrActsAsScalarOnKernel`)!

Equivalently (`phantomProjector_eq_zero_of_productHodge_and_noExoticCorr`): if `X × X` satisfies
middle Hodge AND `X` has no exotic algebraic endomorphisms splitting `K(X)`, then
**`(Π_{Phantom}(e))_* = 0` UNCONDITIONALLY**! -/
theorem phantom_forces_exotic_correspondence_or_product_counterexample {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hTop : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e) (hα_ne : α ≠ 0) :
    (¬ SatisfiesClayHodgeConjectureAt (2 * m + 2 * m) (fiberProdToSpecC toSpecX toSpecX) (2 * m)) ∨
    (¬ AlgebraicCorrActsAsScalarOnKernel (m := m) toSpecX e) := by
  by_cases hHC : SatisfiesClayHodgeConjectureAt (2 * m + 2 * m)
      (fiberProdToSpecC toSpecX toSpecX) (2 * m)
  · right
    intro hScalar
    have hT_ne := pureTranscendental_nontrivial_of_topHolomorphic_ne_bot hm e hTop
    have hAlg : externalProdClass toSpecX α.val α.val ∈
        canonicalAlgebraicClasses (2 * m + 2 * m) (fiberProdToSpecC toSpecX toSpecX) (2 * m) :=
      hHC (externalProdClass toSpecX α.val α.val)
        (externalProdClass_mem_hodgeClasses α.prop.2 α.prop.2)
    exact hα_ne (phantom_eq_zero_of_scalar_action_on_kernel hm e hT_ne hα (hScalar _ hAlg))
  · left; exact hHC

theorem phantomProjector_eq_zero_of_productHodge_and_noExoticCorr {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hTop : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥)
    (hProdHC : SatisfiesClayHodgeConjectureAt (2 * m + 2 * m)
      (fiberProdToSpecC toSpecX toSpecX) (2 * m))
    (hNoExotic : AlgebraicCorrActsAsScalarOnKernel (m := m) toSpecX e) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 := by
  rw [(hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).2]
  have hkill : ∀ α : primitiveMiddleHodgeSubspace (m := m) e,
      α ∈ primitivePhantomSubspace (m := m) e → α = 0 := by
    intro α hα
    by_contra hne
    rcases phantom_forces_exotic_correspondence_or_product_counterexample hm e hTop hα hne with
      h1 | h2
    · exact h1 hProdHC
    · exact h2 hNoExotic
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (show a = b by rw [hkill a ha, hkill b hb])⟩

end ProductCounterexampleOrExoticCorrespondenceDichotomy

end HodgeConjecture.Research
