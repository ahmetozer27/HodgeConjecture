/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Phase 26C: Gysin-Kernel Detection, Global `ℚ`-Factoriality Defect Duality, and
# Singular Tangent Cone Obstruction (`QFactorialDefectAndHypersurfaceBlindness`)

This module combines the engines of Phase 25C (Poincaré pairing nondegeneracy), Phase 26A (Gysin
pushforward for arbitrary proper morphisms & dimension-drop vanishing), and Phase 26B (unconditional Lefschetz `(1, 1)` & `d ≤ 3`)
directly on the official zero-free-field `ClayMillenniumHodgeConjecture` target to prove
the exact geometric detection laws of the open fourfold boundary (`d = 4, p = 2`):

1. **Gysin-Kernel Detection & Universal Scaled Ample Hypersurface Blindness (`S2`)**:
   - For every smooth projective `2m`-fold `X` (`m ≥ 1`), every `(2m - 1)`-fold morphism
     `f : Y ⟶ X` satisfying `f_*(1_Y) = k • H` (`k : ℚ`), and every primitive class `γ ∈ P^{2m}(X, ℚ)`:
     `f_*(f^* γ) = 0` (`primitive_pullback_mem_ker_gysinPushforward`) and for every `β ∈ H^{2m-2}(X, ℚ)`
     we have `⟨f^* γ, f^* β⟩_Y = 0` (`primitive_pullback_pairing_pullback_eq_zero`).
   - Whenever Weak Lefschetz injectivity holds (all smooth ample hypersurfaces of degree `k ≥ 1`!),
     `f^* γ = 0` identically (`primitive_mem_ker_scaledAmpleHypersurface_pullback`).
   - When `b_2(X) = 1` (e.g., all smooth hypersurfaces `X_D ⊂ ℙ^{2m+1}`), this law holds automatically
     for **every** `(2m - 1)`-fold morphism `f : Y ⟶ X`.
2. **Global `ℚ`-Factoriality Defect Blindness and Surface Detection Duality on 4-Folds**:
   - For a 4-fold `X` (`d = 4`) and any 3-fold morphism `f : Y³ ⟶ X⁴` satisfying `f_*(1_Y) = k • H`
     (e.g., a resolution of a singular hypersurface section `Y_s ∈ |𝒪_X(k)|`), contracted
     exceptional divisors (`dim f(E) ≤ 1`) satisfy `f_*([E]) = 0` by Phase 26A dimension-drop vanishing
     and are therefore orthogonal to `f^* γ`.
   - Defining `qFactorialTrivialDivisors f hi := im(f^*|_{Hdg¹(X)}) ⊔ span(Exc(f))` and
     `GlobalQFactorialDefect f hi := Hdg¹(Y) ⧸ qFactorialTrivialDivisors f hi`:
     - **Global `ℚ`-Factoriality Blindness**: If `Subsingleton (GlobalQFactorialDefect f hi)`
       (including smooth ample hypersurfaces or generic `A₁`-nodal Lefschetz pencils!),
       then `f^* γ = 0` identically (`primitive_pullback_eq_zero_of_subsingleton_qFactorialDefect`).
     - **Exact Surface Detection Duality**: `f^* γ ≠ 0` holds **if and only if** a non-contracted
       irreducible divisor `η ∈ Y` (`coheight η = 1`, `coheight (f η) = 2`) represents a nonzero class
       in `GlobalQFactorialDefect` and produces a genuine algebraic surface `S = closure {f η} ⊂ X`
       satisfying `⟨cl_2([f(η)]), γ⟩_X ≠ 0`!
3. **Singular Tangent Cone Obstruction (`Probe 1B`)**:
   - For the explicit polynomial map `f(u, v) = (u(u - 1), u²(u - 1), v(u - 1), u v) : ℂ² → ℂ⁴`:
     (i) injectivity away from `(0, 0)` and `(1, 0)`, (ii) unramifiedness at every point (`rank 2`)
     with a full Bézout minor certificate, (iii) the two tangent planes at the origin spanning
     all of `ℂ⁴` with determinant `-1 ≠ 0`, and (iv) **every** polynomial vanishing on `f(ℂ²)`
     having zero gradient at the origin (`nodalSurfaceMap_vanishingPoly_grad_zero`) are proved,
     formally establishing the separation between closed immersions and smooth morphisms.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators Matrix

universe u

-- === SECTION 1: Gysin-Kernel Detection and Universal Scaled Ample Hypersurface Blindness ===

section GysinKernelCaptureAndAmpleBlindness

/-- **GYSIN-KERNEL CAPTURE LAW (`primitive_pullback_mem_ker_gysinPushforward`)**:
For EVERY smooth projective `2m`-fold `X` (`m ≥ 1`), EVERY smooth projective `(2m - 1)`-fold `Y`,
EVERY `Spec ℂ`-morphism `f : Y ⟶ X` whose fundamental class pushforward is a rational multiple of
the hyperplane class (`f_*(1_Y) = k • e.hyperplaneClass`, `k : ℚ` — e.g. ANY smooth or singular
hypersurface resolution `Y → Y_s ∈ |𝒪_X(k)|`), and EVERY primitive middle class
`γ ∈ P^{2m}(X, ℚ)`, the pullback `f^* γ ∈ H^{2m}(Y, ℚ)` ALWAYS lands in the Gysin pushforward
kernel: `f_*(f^* γ) = 0` in `H^{2m+2}(X, ℚ)`! -/
theorem primitive_pullback_mem_ker_gysinPushforward {Y X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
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
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)) :
    smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (by omega : 2 * m ≤ 2 * (2 * m - 1)) (by omega : 2 + 2 * m ≤ 2 * (2 * m)) (by omega)
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) = 0 := by
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * m - 1) (d₂ := 2 * m)
    (k₁ := 0) (k₂ := 2) (m := 2 * m) f hi (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) γ
  rw [hfund] at hproj
  have hunit : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * m)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) =
      cohomCast (by omega : 2 * m = 0 + 2 * m)
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) := by
    have hcomm := smoothProjective_cup_comm (d := 2 * m - 1) (toSpecC := toSpecY)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)
    simp only [zero_mul, pow_zero, one_smul, rationalSingularCupProduct_one_right] at hcomm
    exact hcomm.symm
  have hprim0 : e.canonicalLefschetzOpGeneral (2 * m) γ = 0 := by
    change e.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m + 1) γ = 0 at hγ
    have h1 : 2 * m - 2 * m + 1 = 1 := by omega
    rw [h1] at hγ
    simpa [ProjectiveEmbedding.canonicalLefschetzPowGeneral] using hγ
  have hcup0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 (2 * m)
      e.hyperplaneClass γ = 0 := by
    have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) e.hyperplaneClass γ
    have hev : Even (2 * (2 * m)) := ⟨2 * m, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have hL0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2 γ
        e.hyperplaneClass = 0 := hprim0
    rw [hL0, map_zero] at hcomm
    exact hcomm.symm
  rw [map_smul, LinearMap.smul_apply, hcup0, smul_zero, hunit] at hproj
  have hcast_eq : ∀ {a b : ℕ} (hab : a = b)
      (ha : a ≤ 2 * (2 * m - 1)) (hb : b ≤ 2 * (2 * m - 1))
      (hda : 2 * (2 * m - 1) - a = 2 * (2 * m) - (2 + 2 * m))
      (hdb : 2 * (2 * m - 1) - b = 2 * (2 * m) - (2 + 2 * m))
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi hb
        (by omega : 2 + 2 * m ≤ 2 * (2 * m)) hdb (cohomCast hab u) =
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi ha
        (by omega : 2 + 2 * m ≤ 2 * (2 * m)) hda u := by
    rintro a _ rfl ha hb hda hdb u; rfl
  rwa [hcast_eq (by omega : 2 * m = 0 + 2 * m) (by omega) (by omega) (by omega) (by omega)] at hproj

/-- **UNIVERSAL SCALED-AMPLE HYPERSURFACE BLINDNESS (`S2`)**:
Generalizes Phase 25C's `primitive_mem_ker_ampleHypersurface_pullback` from degree `1` to
**arbitrary rational multiples** `f_*(1_Y) = k • e.hyperplaneClass` (`k : ℚ`, covering EVERY
smooth ample hypersurface `Y_k ∈ |𝒪_X(k)|` for ALL degrees `k ≥ 1`): whenever Weak Lefschetz
injectivity `f_* : H^{2m}(Y, ℚ) ↪ H^{2m+2}(X, ℚ)` holds, EVERY primitive middle class
`γ ∈ P^{2m}(X, ℚ)` satisfies **`f^* γ = 0` identically**! -/
theorem primitive_mem_ker_scaledAmpleHypersurface_pullback {Y X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hWeakLef : Function.Injective
      (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (by omega : 2 * m ≤ 2 * (2 * m - 1)) (by omega : 2 + 2 * m ≤ 2 * (2 * m)) (by omega)))
    (hfund : smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)) :
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ = 0 :=
  hWeakLef ((primitive_pullback_mem_ker_gysinPushforward hm e f hi k hfund hγ).trans
    (map_zero _).symm)

/-- **PULLBACK ORTHOGONALITY CONSERVATION LAW**:
Under `f_*(1_Y) = k • e.hyperplaneClass`, for EVERY primitive middle class `γ ∈ P^{2m}(X, ℚ)`
(`m ≥ 1`) and EVERY ambient class `β ∈ H^{2(m-1)}(X, ℚ)`, the pulled-back classes `f^* β` and
`f^* γ` are **strictly Poincaré-orthogonal on `Y`**: `⟨f^* β, f^* γ⟩_Y = 0`! -/
theorem primitive_pullback_pairing_pullback_eq_zero {Y X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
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
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1))) :
    smoothProjective_poincareFunctional (d := 2 * m - 1) (toSpecC := toSpecY)
      (by omega : m - 1 ≤ 2 * m - 1)
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * (m - 1)) β)
      (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)) = 0 := by
  have hker := primitive_pullback_mem_ker_gysinPushforward hm e f hi k hfund hγ
  have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
    (by omega : 2 * m ≤ 2 * (2 * m - 1)) (by omega : 2 + 2 * m ≤ 2 * (2 * m)) (by omega)
    (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ)
    (cohomCast (by omega : 2 * (m - 1) = 2 * (2 * m) - (2 + 2 * m)) β)
  rw [hker, map_zero, LinearMap.zero_apply] at hpair
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi b (cohomCast hab u) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi a u) := by
    rintro a _ rfl u; rfl
  rw [hpb_cast, cohomCast_comp] at hpair
  have hsymm := smoothProjective_poincareFunctional_symm (d := 2 * m - 1) (toSpecC := toSpecY)
    (by omega : m - 1 ≤ 2 * m - 1)
    (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * (m - 1)) β)
    (cohomCast (by omega : 2 * m = 2 * (2 * m - 1 - (m - 1)))
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ))
  rw [hsymm, smoothProjective_poincareFunctional_apply]
  have hcast_pair : ∀ {a : ℕ} (ha : a = 2 * m)
      (h1 : a ≤ 2 * (2 * m - 1)) (h2 : 2 * (2 * m - 1) - a = 2 * (2 * m - 1) - 2 * m)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (2 * m - 1) - a)),
      smoothProjective_rationalPoincarePairing (d := 2 * m - 1) (toSpecC := toSpecY) h1 u v =
        smoothProjective_rationalPoincarePairing (d := 2 * m - 1) (toSpecC := toSpecY)
          (by omega : 2 * m ≤ 2 * (2 * m - 1)) (cohomCast ha u) (cohomCast h2 v) := by
    rintro _ rfl _ _ u v; simp [cohomCast]
  rw [hcast_pair (by omega : 2 * (2 * m - 1 - (m - 1)) = 2 * m) _ (by omega),
    cohomCast_comp, cohomCast_comp, cohomCast_comp]
  have hself : cohomCast (rfl : 2 * m = 2 * m)
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) =
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ := rfl
  rw [hself]
  exact hpair.symm

/-- Whenever `b_2(X) = 1` (e.g. EVERY smooth hypersurface `X_D ⊂ ℙ^{2m+1}` for `m ≥ 2` by the
Lefschetz Hyperplane Theorem) and `e.hyperplaneClass ≠ 0`, EVERY class in `H²(X, ℚ)` is a rational
scalar multiple of `e.hyperplaneClass`, so EVERY `(2m - 1)`-fold morphism `f : Y ⟶ X`
automatically obeys Gysin-Kernel Capture and Pullback Orthogonality! -/
theorem exists_smul_hyperplaneClass_of_finrank_H2_eq_one {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1)
    (hHne : e.hyperplaneClass ≠ 0)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) :
    ∃ k : ℚ, α = k • e.hyperplaneClass := by
  have h1 := (finrank_eq_one_iff_of_ne_zero' e.hyperplaneClass hHne).mp hb2 α
  obtain ⟨k, hk⟩ := h1
  exact ⟨k, hk.symm⟩

/-- On any smooth projective `2m`-fold with `b_2(X) = 1` and `e.hyperplaneClass ≠ 0`, EVERY
smooth projective `(2m - 1)`-fold morphism `f : Y ⟶ X` automatically maps every primitive middle
class `γ ∈ P^{2m}(X, ℚ)` into `ker(f_*)`! -/
theorem primitive_pullback_mem_ker_gysinPushforward_of_finrank_H2_eq_one {Y X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1)
    (hHne : e.hyperplaneClass ≠ 0)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)) :
    smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
        (by omega : 2 * m ≤ 2 * (2 * m - 1)) (by omega : 2 + 2 * m ≤ 2 * (2 * m)) (by omega)
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ) = 0 := by
  obtain ⟨k, hk⟩ := exists_smul_hyperplaneClass_of_finrank_H2_eq_one (d := 2 * m) e hb2 hHne
    (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi
      (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))
  exact primitive_pullback_mem_ker_gysinPushforward hm e f hi k hk hγ

end GysinKernelCaptureAndAmpleBlindness

-- === SECTION 2: Global ℚ-Factoriality Defect and Singular Hypersurface Detection Duality on 4-Folds ===

section FourfoldQFactorialDefectDuality

/-- Helper: for ANY `Spec ℂ`-morphism `f : Y ⟶ X` between smooth projective varieties and ANY
point `η_Y : Y` whose image `f.base η_Y : X` preserves subvariety dimension (`d_X - p_X = d_Y - p`),
the residue field extension degree `f.residueDegree η_Y` is strictly positive (`0 < f.residueDegree
η_Y`)! -/
theorem residueDegree_pos_of_eq_dim {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞))
    (hdim : d_X - p_X = d_Y - p) :
    0 < f.residueDegree η_Y := by
  classical
  have _ : IsProper f := isProper_of_hom_specC f hi
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let f_Z := subvarietyMap f η_Y
  have hg := subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y
  obtain ⟨U_X, hUX_aff, hgX_UX, hUX_reg, hsm_UX⟩ := exists_standardSmooth_affineOpen_at
    (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y) hη_X
    ⟨genericPoint Z_X, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y)⟩
  obtain ⟨U_Y', hUY'_aff, hgY_UY', _, hsm_UY'⟩ := exists_standardSmooth_affineOpen_at
    (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y
    ⟨genericPoint Z_Y, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecY) η_Y⟩
  have hgY_pre : genericPoint Z_Y ∈ f_Z ⁻¹ᵁ U_X := by
    change f_Z.base (genericPoint Z_Y) ∈ U_X; rw [hg]; exact hgX_UX
  obtain ⟨s₁, hs₁_le, hgY_s₁⟩ := hUY'_aff.exists_basicOpen_le (V := U_Y' ⊓ f_Z ⁻¹ᵁ U_X)
    ⟨genericPoint Z_Y, ⟨hgY_UY', hgY_pre⟩⟩ hgY_UY'
  let U_Y : Z_Y.Opens := Z_Y.basicOpen s₁
  have hUY_aff : IsAffineOpen U_Y := hUY'_aff.basicOpen s₁
  have hUY_le_pre : U_Y ≤ f_Z ⁻¹ᵁ U_X := hs₁_le.trans inf_le_right
  have hsm_UY : @Algebra.IsStandardSmoothOfRelativeDimension (d_Y - p) (ULift.{u} ℂ) Γ(Z_Y, U_Y)
      _ _ (sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) U_Y) :=
    isStandardSmooth_basicOpen (subvarietyToSpecC toSpecY η_Y) hUY'_aff s₁ hsm_UY'
  have _ : IsDomain Γ(Z_X, U_X) := isDomain_sections_of_isIntegral_open U_X ⟨_, hgX_UX⟩
  have _ : IsDomain Γ(Z_Y, U_Y) := isDomain_sections_of_isIntegral_open U_Y ⟨_, hgY_s₁⟩
  have hres_pair := residueDegree_eq_finrank_fractionRing f_Z hg U_X hUX_aff hgX_UX
    U_Y hUY_aff hgY_s₁ hUY_le_pre
  have hfd_KL := finiteDimensional_fractionRing_of_eq_dim f hi η_Y hη_Y hη_X hdim
    U_X hUX_aff hgX_UX hUX_reg hsm_UX U_Y hUY_aff hgY_s₁ hUY_le_pre hsm_UY
  let _ : Algebra (FractionRing Γ(Z_X, U_X)) (FractionRing Γ(Z_Y, U_Y)) :=
    (IsFractionRing.lift (K := FractionRing Γ(Z_X, U_X))
      (g := (algebraMap Γ(Z_Y, U_Y) (FractionRing Γ(Z_Y, U_Y))).comp
        (f_Z.appLE U_X U_Y hUY_le_pre).hom)
      ((IsFractionRing.injective _ _).comp hres_pair.1)).toAlgebra
  have hdeg_eq : f.residueDegree η_Y =
      Module.finrank (FractionRing Γ(Z_X, U_X)) (FractionRing Γ(Z_Y, U_Y)) := by
    rw [← subvarietyMap_residueDegree (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y]
    exact hres_pair.2 hres_pair.1
  rw [hdeg_eq]
  exact Module.finrank_pos

/-- Ambient divisor Hodge classes on a smooth projective threefold `Y` pulled back from a smooth
projective fourfold `X` along `f : Y ⟶ X`: `im(f^* : Hdg¹(X) → Hdg¹(Y))`. -/
def ambientPullbackDivisors {Y X : Scheme.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 3 toSpecY]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecX] (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) :
    Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        1).hodgeClasses :=
  let φ : (smoothProjective_canonicalPureHodgeStructureEven (d := 4) (toSpecC := toSpecX)
        1).hodgeClasses →ₗ[ℚ]
      (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        1).hodgeClasses :=
    { toFun := fun D ↦
        ⟨smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 2 D.val,
          smoothProjective_pullback_mem_hodgeClasses (d₁ := 3) (d₂ := 4) f hi 1 D.prop⟩
      map_add' := fun D₁ D₂ ↦ Subtype.ext (map_add _ D₁.val D₂.val)
      map_smul' := fun q D ↦ Subtype.ext (map_smul _ q D.val) }
  LinearMap.range φ

/-- Contracted / exceptional divisor Hodge classes on a smooth projective threefold `Y` over a
smooth projective fourfold `X`: generated by all irreducible divisors `η ∈ Y` (`coheight η = 1`,
i.e. `dim Z_Y = 2`) whose image `f(Z_Y) ⊆ X` drops dimension to a curve or point (`coheight (f η) ≥
3`, i.e. `dim f(Z_Y) ≤ 1`). -/
def contractedDivisors {Y X : Scheme.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 3 toSpecY]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecX] (f : Y ⟶ X) (_hi : f ≫ toSpecX = toSpecY) :
    Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        1).hodgeClasses :=
  Submodule.span ℚ
    { D : (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
            1).hodgeClasses |
      ∃ (η : Y) (hη : Order.coheight η = ((1 : ℕ) : ℕ∞)) (p_X : ℕ),
        3 ≤ p_X ∧ Order.coheight (f.base η) = (p_X : ℕ∞) ∧
        D.val = irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη }

/-- Trivial (ambient + contracted-exceptional) divisor subspace inside `Hdg¹(Y)` for a threefold
morphism `f : Y³ ⟶ X⁴`:
`TrivDiv(f) := im(f^*|_{Hdg¹(X)}) ⊔ Exc(f)`. -/
def qFactorialTrivialDivisors {Y X : Scheme.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 3 toSpecY]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecX] (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) :
    Submodule ℚ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        1).hodgeClasses :=
  ambientPullbackDivisors f hi ⊔ contractedDivisors f hi

/-- **Global `ℚ`-Factoriality Defect Module (`GlobalQFactorialDefect f hi`)** of a smooth
projective threefold morphism `f : Y³ ⟶ X⁴`:
`Def_{ℚ-fact}(f) := Hdg¹(Y) ⧸ (im(f^*|_{Hdg¹(X)}) ⊔ Exc(f))`.
When `f : Y → Y_s ⊂ X` is a resolution of a singular hypersurface `Y_s ∈ |𝒪_X(k)|`, this quotient
measures the exact global `ℚ`-factoriality defect `Cl(Y_s)_ℚ / Pic(X)_ℚ|_{Y_s}` (the space of
non-`ℚ`-Cartier algebraic surfaces lying inside `Y_s`)! -/
abbrev GlobalQFactorialDefect {Y X : Scheme.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 3 toSpecY]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecX] (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) : Type u :=
  (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY) 1).hodgeClasses ⧸
    qFactorialTrivialDivisors f hi

/-- Every divisor `η ∈ Y³` contracted by `f : Y³ ⟶ X⁴` to dimension `≤ 1` (`coheight (f η) ≥ 3`,
covering ALL exceptional divisors over isolated points AND over 1-dimensional singular curves!)
pushes forward to `0` in `H⁴(X, ℚ)` by Phase 26A's dimension-drop vanishing theorem! -/
theorem contractedDivisor_gysinPushforward_eq_zero {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 3 toSpecY] [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η : Y) (hη : Order.coheight η = ((1 : ℕ) : ℕ∞))
    {p_X : ℕ} (hpX : 3 ≤ p_X) (hηX : Order.coheight (f.base η) = (p_X : ℕ∞)) :
    smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
        (by omega : 2 * 1 ≤ 2 * 3) (by omega : 2 * 2 ≤ 2 * 4) (by omega)
        (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη) = 0 :=
  smoothProjective_gysinPushforward_irreducibleCycleClass_of_dim_drop
    (d_Y := 3) (d_X := 4) (p := 1) (p_X := p_X) f hi η hη hηX (by omega) (by omega)

/-- **Orthogonality to All Ambient and Contracted-Exceptional Divisors**:
For EVERY primitive fourfold Hodge class `γ ∈ P⁴(X) ∩ Hdg²(X)` and EVERY smooth projective
threefold morphism `f : Y³ ⟶ X⁴` with `f_*(1_Y) = k • H`, the pullback `f^* γ ∈ Hdg²(Y)` is
strictly Poincaré-orthogonal to the ENTIRE trivial divisor subspace
`qFactorialTrivialDivisors f hi = im(f^*|_{Hdg¹(X)}) ⊔ Exc(f)`! -/
theorem primitive_pullback_ortho_qFactorialTrivialDivisors {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 3 toSpecY] [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4))
    {D : (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
      1).hodgeClasses}
    (hD : D ∈ qFactorialTrivialDivisors f hi) :
    smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
      D.val (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ) = 0 := by
  let ℓ : (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        1).hodgeClasses →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦ smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY)
        (by omega : 1 ≤ 3) u.val (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ)
      map_add' := fun u v ↦ by
        let u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 2 := u.val
        let v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 2 := v.val
        change smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
          (u' + v') _ = _
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun q u ↦ by
        let u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 2 := u.val
        change smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
          (q • u') _ = _
        rw [map_smul, LinearMap.smul_apply]; rfl }
  change D ∈ LinearMap.ker ℓ
  have hle : qFactorialTrivialDivisors f hi ≤ LinearMap.ker ℓ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨β, rfl⟩
      exact primitive_pullback_pairing_pullback_eq_zero (m := 2) (by omega) e f hi k hfund hγ β.val
    · rw [contractedDivisors, Submodule.span_le]
      rintro u ⟨η, hη, p_X, hpX, hηX, hu_eq⟩
      change smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
        u.val (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ) = 0
      rw [hu_eq, smoothProjective_poincareFunctional_apply]
      have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 3) (d₂ := 4) f hi
        (by omega : 2 ≤ 2 * 3) (by omega : 4 ≤ 2 * 4) (by omega)
        (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη) γ
      have hpush0 := contractedDivisor_gysinPushforward_eq_zero f hi η hη hpX hηX
      rw [hpush0, map_zero, LinearMap.zero_apply] at hpair
      have hcast_id : cohomCast (rfl : 4 = 4) γ = γ := rfl
      simpa [cohomCast] using hpair.symm
  exact hle hD

/-- **GLOBAL `ℚ`-FACTORIALITY BLINDNESS THEOREM
(`primitive_pullback_eq_zero_of_subsingleton_qFactorialDefect`)**:
Let `X` be ANY smooth complex projective fourfold (`d = 4`) and `f : Y³ ⟶ X⁴` ANY smooth
projective threefold morphism with `f_*(1_Y) = k • e.hyperplaneClass` (`k : ℚ`).
If `f` has **zero global `ℚ`-factoriality defect** (`Subsingleton (GlobalQFactorialDefect f hi)`,
covering ALL smooth ample hypersurfaces `Y_k ∈ |𝒪_X(k)|` of ALL degrees `k ≥ 1` AND ALL globally
`ℚ`-factorial singular hypersurface resolutions — including generic `A₁`-nodal Lefschetz pencils!),
then **EVERY primitive rational Hodge class `γ ∈ P⁴(X) ∩ Hdg²(X)` vanishes identically upon
pullback to `Y`: `f^* γ = 0`**! -/
theorem primitive_pullback_eq_zero_of_subsingleton_qFactorialDefect {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 3 toSpecY] [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    (hdef0 : Subsingleton (GlobalQFactorialDefect f hi))
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses) :
    smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ = 0 := by
  have hpb_hdg : smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        2).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := 3) (d₂ := 4) f hi 2 hγ_hdg
  rw [hodgeClasses_poincarePairing_nondegenerate (d := 3) (toSpecC := toSpecY) (by omega : 2 ≤ 3)
    hpb_hdg]
  intro D hD_hdg
  have hD_triv : (⟨D, hD_hdg⟩ : (smoothProjective_canonicalPureHodgeStructureEven (d := 3)
      (toSpecC := toSpecY) 1).hodgeClasses) ∈ qFactorialTrivialDivisors f hi := by
    have hq0 : (Submodule.Quotient.mk ⟨D, hD_hdg⟩ : GlobalQFactorialDefect f hi) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hq0
  have hortho := primitive_pullback_ortho_qFactorialTrivialDivisors e f hi k hfund hγ_prim hD_triv
  have hsymm := smoothProjective_poincareFunctional_symm (d := 3) (toSpecC := toSpecY)
    (by omega : 1 ≤ 3) D (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ)
  have hcastD : cohomCast (by omega : 2 * 1 = 2 * (3 - (3 - 1))) D = D := rfl
  rw [hcastD] at hsymm
  rw [← hsymm]
  exact hortho

/-- **GLOBAL `ℚ`-FACTORIALITY DEFECT CAPTURE DICHOTOMY
(`primitive_detected_by_threefold_iff_nonContracted_surface_witness`)**:
For ANY smooth projective fourfold `X` (`d = 4`), ANY primitive rational Hodge class
`γ ∈ P⁴(X) ∩ Hdg²(X)`, and ANY smooth projective threefold morphism `f : Y³ ⟶ X⁴` with
`f_*(1_Y) = k • e.hyperplaneClass`:
`f^* γ ≠ 0` **IF AND ONLY IF** there exists an irreducible non-contracted divisor `η ∈ Y`
(`Order.coheight η = 1`, `Order.coheight (f.base η) = 2`) such that:
1. `cl_1([η]) ∉ qFactorialTrivialDivisors f hi` (so `[η]` represents a **strictly nonzero class in
   `GlobalQFactorialDefect f hi`**!), AND
2. Its image surface `S := closure {f.base η} ⊆ X` pairs non-trivially with `γ` directly on the
   fourfold `X`: `⟨cl_2([S]), γ⟩_X ≠ 0`! -/
theorem primitive_detected_by_threefold_iff_nonContracted_surface_witness {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 3 toSpecY] [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • e.hyperplaneClass)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses) :
    smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ ≠ 0 ↔
      ∃ (η : Y) (hη : Order.coheight η = ((1 : ℕ) : ℕ∞))
        (hηX : Order.coheight (f.base η) = ((2 : ℕ) : ℕ∞)),
        (⟨irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη,
          irreducibleCycleClass_mem_hodgeClasses (d := 3) (p := 1) (toSpecC := toSpecY) η hη⟩ :
          (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
            1).hodgeClasses) ∉ qFactorialTrivialDivisors f hi ∧
        smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX) (by omega : 2 ≤ 4)
          (irreducibleCycleClass (d := 4) (p := 2) (toSpecC := toSpecX) (f.base η) hηX) γ ≠ 0 := by
  classical
  have hpb_hdg : smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
        2).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := 3) (d₂ := 4) f hi 2 hγ_hdg
  have hpair_eq : ∀ (η : Y) (hη : Order.coheight η = ((1 : ℕ) : ℕ∞)),
      smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
        (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη)
        (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ) =
      smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX) (by omega : 2 ≤ 4)
        (smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
          (by omega : 2 * 1 ≤ 2 * 3) (by omega : 2 * 2 ≤ 2 * 4) (by omega)
          (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη)) γ := fun η hη ↦ by
    rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply]
    have h1 := smoothProjective_gysinPushforward_pairing (d₁ := 3) (d₂ := 4) f hi
      (by omega : 2 * 1 ≤ 2 * 3) (by omega : 2 * 2 ≤ 2 * 4) (by omega)
      (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη) γ
    simpa [cohomCast] using h1.symm
  constructor
  · intro hpb_ne
    -- Step 1: Nondegeneracy on `Y` gives a divisor Hodge class `D ∈ Hdg¹(Y)` pairing ≠ 0!
    have hex_D : ∃ D : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 2,
        D ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
          1).hodgeClasses ∧
        smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
          D (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ) ≠ 0 := by
      by_contra hno; push Not at hno
      apply hpb_ne
      rw [hodgeClasses_poincarePairing_nondegenerate (d := 3) (toSpecC := toSpecY)
        (by omega : 2 ≤ 3) hpb_hdg]
      intro D hD
      have hsymm := smoothProjective_poincareFunctional_symm (d := 3) (toSpecC := toSpecY)
        (by omega : 1 ≤ 3) D (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ)
      have hcastD : cohomCast (by omega : 2 * 1 = 2 * (3 - (3 - 1))) D = D := rfl
      rw [hcastD] at hsymm
      rw [← hsymm]
      exact hno D hD
    obtain ⟨D, hD_hdg, hD_pair⟩ := hex_D
    -- Step 2: Phase 26B Lefschetz `(1, 1)` gives a rational Weil divisor `z` with `cl_1 z = D`!
    obtain ⟨z, hz_eq⟩ := clay_lefschetz_one_one_unconditional 3 toSpecY D hD_hdg
    -- Step 3: Extract a single irreducible divisor `η ∈ Y` (`coheight η = 1`) pairing ≠ 0!
    have _ : CompactSpace Y := compactSpace_of_isProperToSpecC toSpecY
    have hfin : (Function.support fun η : Y ↦
        if hη : Order.coheight η = ((1 : ℕ) : ℕ∞) then
          (z.val η) • irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη
        else 0).Finite := by
      refine (algebraicCycle_support_finite_of_compact z.val).subset fun η hηs ↦ ?_
      intro h0
      rw [Function.mem_support] at hηs
      apply hηs
      by_cases hη : Order.coheight η = ((1 : ℕ) : ℕ∞)
      · simp only [hη, ↓reduceDIte, h0, zero_smul]
      · simp only [hη, ↓reduceDIte]
    have hex_η : ∃ (η : Y) (hη : Order.coheight η = ((1 : ℕ) : ℕ∞)),
        smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
          (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη)
          (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ) ≠ 0 := by
      by_contra hno; push Not at hno
      apply hD_pair
      rw [← hz_eq]
      change smoothProjective_poincareFunctional (d := 3) (toSpecC := toSpecY) (by omega : 1 ≤ 3)
        (finsum fun η : Y ↦
          if hη : Order.coheight η = ((1 : ℕ) : ℕ∞) then
            (z.val η) • irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη
          else 0)
        (smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ) = 0
      rw [finsum_eq_sum _ hfin, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      split_ifs with hη
      · rw [map_smul, LinearMap.smul_apply, hno η hη, smul_zero]
      · rw [map_zero, LinearMap.zero_apply]
    obtain ⟨η, hη, hη_pair⟩ := hex_η
    -- Step 4: Dominant dimension inequality + dimension-drop vanishing force `coheight (f η) = 2`!
    obtain ⟨p_X, hpX_le, hηX_pX, hdim_le⟩ :=
      smoothProjective_dominant_dim_le (d_Y := 3) (d_X := 4) (p := 1) f hi η hη
    have hpX_eq2 : p_X = 2 := by
      by_contra hne2
      have hpX_ge3 : 3 ≤ p_X := by omega
      have h0 : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
          (by omega : 2 * 1 ≤ 2 * 3) (by omega : 2 * 2 ≤ 2 * 4) (by omega)
          (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη) = 0 :=
        contractedDivisor_gysinPushforward_eq_zero f hi η hη hpX_ge3 hηX_pX
      rw [hpair_eq η hη, h0, map_zero, LinearMap.zero_apply] at hη_pair
      exact hη_pair rfl
    have hηX : Order.coheight (f.base η) = ((2 : ℕ) : ℕ∞) := hpX_eq2 ▸ hηX_pX
    have hnot_triv : (⟨irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη,
        irreducibleCycleClass_mem_hodgeClasses (d := 3) (p := 1) (toSpecC := toSpecY) η hη⟩ :
        (smoothProjective_canonicalPureHodgeStructureEven (d := 3) (toSpecC := toSpecY)
          1).hodgeClasses) ∉ qFactorialTrivialDivisors f hi := fun hmem ↦ by
      have hortho := primitive_pullback_ortho_qFactorialTrivialDivisors e f hi k hfund hγ_prim hmem
      exact hη_pair hortho
    have hpush_mor : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
        (by omega : 2 * 1 ≤ 2 * 3) (by omega : 2 * 2 ≤ 2 * 4) (by omega)
        (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη) =
        (f.residueDegree η : ℚ) •
          irreducibleCycleClass (d := 4) (p := 2) (toSpecC := toSpecX) (f.base η) hηX :=
      smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism
        (d_Y := 3) (d_X := 4) (p := 1) (p_X := 2) f hi η hη hηX rfl
    rw [hpair_eq η hη, hpush_mor, map_smul, LinearMap.smul_apply, smul_eq_mul] at hη_pair
    exact ⟨η, hη, hηX, hnot_triv, right_ne_zero_of_mul hη_pair⟩
  · rintro ⟨η, hη, hηX, _, hS_pair⟩ hpb0
    have hdeg_pos : 0 < f.residueDegree η :=
      residueDegree_pos_of_eq_dim (d_Y := 3) (d_X := 4) (p := 1) (p_X := 2) f hi η hη hηX rfl
    have hdeg_ne : (f.residueDegree η : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
    have hpush_mor : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
        (by omega : 2 * 1 ≤ 2 * 3) (by omega : 2 * 2 ≤ 2 * 4) (by omega)
        (irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY) η hη) =
        (f.residueDegree η : ℚ) •
          irreducibleCycleClass (d := 4) (p := 2) (toSpecC := toSpecX) (f.base η) hηX :=
      smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism
        (d_Y := 3) (d_X := 4) (p := 1) (p_X := 2) f hi η hη hηX rfl
    have h0 := hpair_eq η hη
    rw [hpb0, map_zero, hpush_mor, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    exact hS_pair ((mul_eq_zero.mp h0.symm).resolve_left hdeg_ne)

/-- **Fourfold Non-`ℚ`-Factoriality Defect Necessity Corollary**:
On ANY smooth projective fourfold `X` (`d = 4`) with `b_2(X) = 1` and `e.hyperplaneClass ≠ 0`
(e.g. EVERY smooth hypersurface `X_D ⊂ ℙ⁵`), if ANY smooth projective threefold morphism
`f : Y³ ⟶ X⁴` detects a primitive rational Hodge class `γ ∈ P⁴(X) ∩ Hdg²(X)` (`f^* γ ≠ 0`), then:
1. `GlobalQFactorialDefect f hi` is **strictly nontrivial** (`Nontrivial`), AND
2. There exists an irreducible algebraic surface `S = closure {f.base η} ⊆ f(Y) ⊆ X`
   (`Order.coheight (f.base η) = 2`) with `⟨cl_2([S]), γ⟩_X ≠ 0`! -/
theorem fourfold_threefold_detection_forces_qFactorialDefect_and_surface {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 3 toSpecY] [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1)
    (hHne : e.hyperplaneClass ≠ 0)
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses)
    (hdet : smoothProjective_pullback (d₁ := 3) (d₂ := 4) f hi 4 γ ≠ 0) :
    Nontrivial (GlobalQFactorialDefect f hi) ∧
      ∃ (η : Y) (_ : Order.coheight η = ((1 : ℕ) : ℕ∞))
        (hηX : Order.coheight (f.base η) = ((2 : ℕ) : ℕ∞)),
        smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX) (by omega : 2 ≤ 4)
          (irreducibleCycleClass (d := 4) (p := 2) (toSpecC := toSpecX) (f.base η) hηX) γ ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_smul_hyperplaneClass_of_finrank_H2_eq_one (d := 4) e hb2 hHne
    (smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) f hi
      (Nat.zero_le _) (by omega : 2 ≤ 2 * 4) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))
  obtain ⟨η, hη, hηX, hnot_triv, hS_pair⟩ :=
    (primitive_detected_by_threefold_iff_nonContracted_surface_witness e f hi k hk hγ_prim
      hγ_hdg).mp hdet
  refine ⟨⟨⟨Submodule.Quotient.mk ⟨irreducibleCycleClass (d := 3) (p := 1) (toSpecC := toSpecY)
      η hη, irreducibleCycleClass_mem_hodgeClasses (d := 3) (p := 1) (toSpecC := toSpecY) η hη⟩,
    0, fun h0 ↦ hnot_triv ((Submodule.Quotient.mk_eq_zero _).mp h0)⟩⟩,
    η, hη, hηX, hS_pair⟩

end FourfoldQFactorialDefectDuality

-- === SECTION 3: Singular Tangent Cone Obstruction — Irreducible Nodal Surface `f : ℂ² → ℂ⁴` ===

section SingularTangentConeObstruction

/-- Explicit polynomial parametrization of an irreducible unramified nodal surface in `ℂ⁴`:
`f(u, v) = (u (u - 1), u² (u - 1), v (u - 1), u v)`.
It has a single transverse double point `f(0, 0) = f(1, 0) = 0` whose two tangent planes span
all of `ℂ⁴`, obstructing containment inside ANY smooth hypersurface / 3-fold through `0` while
its resolution `f : ℂ² → ℂ⁴` is a smooth unramified morphism! -/
def nodalSurfaceMap (u v : ℂ) : Fin 4 → ℂ :=
  ![u * (u - 1), u ^ 2 * (u - 1), v * (u - 1), u * v]

/-- `nodalSurfaceMap` identifies `(0, 0)` and `(1, 0)` to the origin `0 ∈ ℂ⁴`, and is injective
away from the double-point pair `{(0, 0), (1, 0)}`! -/
theorem nodalSurfaceMap_doublePoint_and_injective :
    nodalSurfaceMap 0 0 = 0 ∧
    nodalSurfaceMap 1 0 = 0 ∧
    ∀ u₁ v₁ u₂ v₂ : ℂ, nodalSurfaceMap u₁ v₁ = nodalSurfaceMap u₂ v₂ →
      (u₁ = u₂ ∧ v₁ = v₂) ∨
      ((u₁ = 0 ∧ v₁ = 0 ∧ u₂ = 1 ∧ v₂ = 0) ∨ (u₁ = 1 ∧ v₁ = 0 ∧ u₂ = 0 ∧ v₂ = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [nodalSurfaceMap]
  · ext i; fin_cases i <;> simp [nodalSurfaceMap]
  · intro u₁ v₁ u₂ v₂ hEq
    have h0 : u₁ * (u₁ - 1) = u₂ * (u₂ - 1) := congrFun hEq 0
    have h1 : u₁ ^ 2 * (u₁ - 1) = u₂ ^ 2 * (u₂ - 1) := congrFun hEq 1
    have h2 : v₁ * (u₁ - 1) = v₂ * (u₂ - 1) := congrFun hEq 2
    have h3 : u₁ * v₁ = u₂ * v₂ := congrFun hEq 3
    have hv_eq : v₁ = v₂ := by
      have : v₁ = u₁ * v₁ - v₁ * (u₁ - 1) := by ring
      have : v₂ = u₂ * v₂ - v₂ * (u₂ - 1) := by ring
      linear_combination h3 - h2
    subst hv_eq
    by_cases hx0 : u₁ * (u₁ - 1) = 0
    · have hx2 : u₂ * (u₂ - 1) = 0 := h0.symm.trans hx0
      rcases mul_eq_zero.mp hx0 with hu1 | hu1
      · rcases mul_eq_zero.mp hx2 with hu2 | hu2
        · left; exact ⟨hu1.trans hu2.symm, rfl⟩
        · have hu2' : u₂ = 1 := sub_eq_zero.mp hu2
          subst hu1; subst hu2'
          have hv0 : v₁ = 0 := by linear_combination -h3
          right; left; exact ⟨rfl, hv0, rfl, hv0⟩
      · have hu1' : u₁ = 1 := sub_eq_zero.mp hu1
        rcases mul_eq_zero.mp hx2 with hu2 | hu2
        · subst hu1'; subst hu2
          have hv0 : v₁ = 0 := by linear_combination h3
          right; right; exact ⟨rfl, hv0, rfl, hv0⟩
        · have hu2' : u₂ = 1 := sub_eq_zero.mp hu2
          left; exact ⟨hu1'.trans hu2'.symm, rfl⟩
    · left
      have hu_eq : u₁ = u₂ := by
        have hmul : (u₁ - u₂) * (u₁ * (u₁ - 1)) = 0 := by
          calc (u₁ - u₂) * (u₁ * (u₁ - 1))
              = u₁ ^ 2 * (u₁ - 1) - u₂ * (u₁ * (u₁ - 1)) := by ring
            _ = u₂ ^ 2 * (u₂ - 1) - u₂ * (u₂ * (u₂ - 1)) := by rw [h1, h0]
            _ = 0 := by ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx0)
      exact ⟨hu_eq, rfl⟩

/-- The `4 × 2` Jacobian matrix `df(u, v)` of `nodalSurfaceMap`. -/
def nodalSurfaceJacobian (u v : ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  !![2 * u - 1, 0;
     3 * u ^ 2 - 2 * u, 0;
     v, u - 1;
     v, u]

/-- **Exact Bézout Minor Unramifiedness Certificate**:
The `2 × 2` minors `M₀₂, M₀₃, M₁₂, M₁₃` of `df(u, v)` satisfy the exact polynomial identity
`(-6 u + 1) M₀₂ + (6 u - 1) M₀₃ + 4 M₁₂ - 4 M₁₃ = 1` at EVERY point `(u, v) ∈ ℂ²`, proving that
`df(u, v)` has full rank `2` EVERYWHERE (zero ramification points)! -/
theorem nodalSurfaceMap_unramified_bezout (u v : ℂ) :
    let J := nodalSurfaceJacobian u v
    let M02 : ℂ := J 0 0 * J 2 1 - J 0 1 * J 2 0
    let M03 : ℂ := J 0 0 * J 3 1 - J 0 1 * J 3 0
    let M12 : ℂ := J 1 0 * J 2 1 - J 1 1 * J 2 0
    let M13 : ℂ := J 1 0 * J 3 1 - J 1 1 * J 3 0
    (-6 * u + 1) * M02 + (6 * u - 1) * M03 + 4 * M12 - 4 * M13 = 1 := by
  have h00 : nodalSurfaceJacobian u v 0 0 = 2 * u - 1 := rfl
  have h01 : nodalSurfaceJacobian u v 0 1 = 0 := rfl
  have h10 : nodalSurfaceJacobian u v 1 0 = 3 * u ^ 2 - 2 * u := rfl
  have h11 : nodalSurfaceJacobian u v 1 1 = 0 := rfl
  have h20 : nodalSurfaceJacobian u v 2 0 = v := rfl
  have h21 : nodalSurfaceJacobian u v 2 1 = u - 1 := rfl
  have h30 : nodalSurfaceJacobian u v 3 0 = v := rfl
  have h31 : nodalSurfaceJacobian u v 3 1 = u := rfl
  dsimp only
  rw [h00, h01, h10, h11, h20, h21, h30, h31]
  ring

/-- The `4 × 4` matrix formed by the two tangent planes `df_{(0,0)}(ℂ²)` and `df_{(1,0)}(ℂ²)`
at the double point `0 = f(0, 0) = f(1, 0) ∈ ℂ⁴`. -/
def nodalSurfaceDoublePointTangentMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 1, 0;
      0, 0, 1, 0;
      0, -1, 0, 0;
      0, 0, 0, 1]

/-- **Transverse Tangent-Plane Span Theorem**:
The two tangent 2-planes `df_{(0,0)}(ℂ²)` and `df_{(1,0)}(ℂ²)` at the origin `0 ∈ ℂ⁴` have exact
determinant `-1 ≠ 0`, hence span ALL of `ℂ⁴` (`dim_ℂ T_0(Z) = 4 = dim ℂ⁴`)! -/
theorem nodalSurfaceMap_transverse_tangentPlanes_det :
    nodalSurfaceDoublePointTangentMatrix.det = -1 := by
  rw [nodalSurfaceDoublePointTangentMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove_zero]
  norm_num

/-- Helper: `MvPolynomial.aeval c r` evaluated at `t : ℂ` equals `eval (fun j ↦ (c j).eval t) r`. -/
private lemma mvPoly_eval_aeval_curve (c : Fin 4 → Polynomial ℂ) (t : ℂ)
    (r : MvPolynomial (Fin 4) ℂ) :
    (MvPolynomial.aeval c r).eval t = MvPolynomial.eval (fun j : Fin 4 ↦ (c j).eval t) r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp,
      MvPolynomial.eval_X]

/-- Helper: algebraic directional-derivative chain rule for `MvPolynomial (Fin 4) ℂ` composed with
a polynomial curve `c : Fin 4 → Polynomial ℂ` passing through `0` (`c j |_{t=0} = 0`). -/
private lemma mvPoly_aeval_curve_derivative_zero (g : MvPolynomial (Fin 4) ℂ)
    (c : Fin 4 → Polynomial ℂ) (hc0 : ∀ j : Fin 4, (c j).eval 0 = 0) :
    (Polynomial.derivative (MvPolynomial.aeval c g)).eval 0 =
      ∑ j : Fin 4, MvPolynomial.eval 0 (MvPolynomial.pderiv j g) * (c j).derivative.eval 0 := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [Polynomial.derivative_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hc_eq : (fun j : Fin 4 ↦ (c j).eval 0) = 0 := funext hc0
    have hev0 : (MvPolynomial.aeval c p).eval 0 = MvPolynomial.eval 0 p := by
      rw [mvPoly_eval_aeval_curve c 0 p, hc_eq]
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hc0 i, mul_zero, zero_add, hev0]
    have hpd : ∀ j : Fin 4,
        MvPolynomial.eval 0 (MvPolynomial.pderiv j (p * MvPolynomial.X i)) =
          if j = i then MvPolynomial.eval 0 p else 0 := fun j ↦ by
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Pi.zero_apply, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    simp_rw [hpd]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim

/-- **SINGULAR TANGENT-CONE OBSTRUCTION TO SMOOTH CONTAINMENT
(`nodalSurfaceMap_vanishingPoly_grad_zero`)**:
For **EVERY** polynomial `g ∈ ℂ[x, y, z, w]` vanishing identically on the irreducible unramified
nodal surface `f(ℂ²) ⊂ ℂ⁴` (`∀ u v : ℂ, eval (nodalSurfaceMap u v) g = 0`), **ALL FOUR** first
partial derivatives of `g` vanish at the origin `0 ∈ ℂ⁴` (`∇ g(0) = 0`)!
Consequently, **NO** smooth hypersurface (or smooth proper closed subvariety `Y ↪ ℂ⁴` of dimension
`≤ 3`) can contain `closure (f(ℂ²))`, whereas `f : ℂ² → ℂ⁴` itself is a smooth unramified morphism
— formally certifying why `NoClosedImmersionPhantomHodgeClasses` is strictly too rigid and why
Phase 26A's upgrade to `NoSmoothMorphismPhantomHodgeClasses` is geometrically essential! -/
theorem nodalSurfaceMap_vanishingPoly_grad_zero (g : MvPolynomial (Fin 4) ℂ)
    (hvan : ∀ u v : ℂ, MvPolynomial.eval (nodalSurfaceMap u v) g = 0) :
    ∀ j : Fin 4, MvPolynomial.eval 0 (MvPolynomial.pderiv j g) = 0 := by
  have hcurve_zero : ∀ (c : Fin 4 → Polynomial ℂ),
      (∀ t : ℂ, ∃ u v : ℂ, (fun j : Fin 4 ↦ (c j).eval t) = nodalSurfaceMap u v) →
      (∀ j : Fin 4, (c j).eval 0 = 0) →
      ∑ j : Fin 4, MvPolynomial.eval 0 (MvPolynomial.pderiv j g) * (c j).derivative.eval 0 = 0 := by
    intro c hmem hc0
    have hP0 : MvPolynomial.aeval c g = 0 := by
      apply Polynomial.funext; intro t
      rw [mvPoly_eval_aeval_curve c t g, Polynomial.eval_zero]
      obtain ⟨u, v, huv⟩ := hmem t
      rw [huv]; exact hvan u v
    rw [← mvPoly_aeval_curve_derivative_zero g c hc0, hP0, Polynomial.derivative_zero,
      Polynomial.eval_zero]
  -- Curve 1: `t ↦ f(t, 0) = (t(t-1), t²(t-1), 0, 0)` gives `-∂_0 g(0) = 0`!
  have h0 : MvPolynomial.eval 0 (MvPolynomial.pderiv 0 g) = 0 := by
    let c : Fin 4 → Polynomial ℂ :=
      ![Polynomial.X * (Polynomial.X - 1), Polynomial.X ^ 2 * (Polynomial.X - 1), 0, 0]
    have hsum := hcurve_zero c
      (fun t ↦ ⟨t, 0, by ext j; fin_cases j <;> simp [c, nodalSurfaceMap]⟩)
      (fun j ↦ by fin_cases j <;> simp [c])
    rw [Fin.sum_univ_four] at hsum
    have hd0 : (c 0).derivative.eval 0 = -1 := by
      simp [c, Polynomial.derivative_mul, Polynomial.derivative_sub]
    have hd1 : (c 1).derivative.eval 0 = 0 := by
      simp [c, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub]
    have hd2 : (c 2).derivative.eval 0 = 0 := by simp [c]
    have hd3 : (c 3).derivative.eval 0 = 0 := by simp [c]
    rw [hd0, hd1, hd2, hd3] at hsum
    linear_combination -hsum
  -- Curve 2: `t ↦ f(0, t) = (0, 0, -t, 0)` gives `-∂_2 g(0) = 0`!
  have h2 : MvPolynomial.eval 0 (MvPolynomial.pderiv 2 g) = 0 := by
    let c : Fin 4 → Polynomial ℂ := ![0, 0, -Polynomial.X, 0]
    have hsum := hcurve_zero c
      (fun t ↦ ⟨0, t, by ext j; fin_cases j <;> simp [c, nodalSurfaceMap]⟩)
      (fun j ↦ by fin_cases j <;> simp [c])
    rw [Fin.sum_univ_four] at hsum
    have hd0 : (c 0).derivative.eval 0 = 0 := by simp [c]
    have hd1 : (c 1).derivative.eval 0 = 0 := by simp [c]
    have hd2 : (c 2).derivative.eval 0 = -1 := by simp [c]
    have hd3 : (c 3).derivative.eval 0 = 0 := by simp [c]
    rw [hd0, hd1, hd2, hd3] at hsum
    linear_combination -hsum
  -- Curve 3: `t ↦ f(1, t) = (0, 0, 0, t)` gives `∂_3 g(0) = 0`!
  have h3 : MvPolynomial.eval 0 (MvPolynomial.pderiv 3 g) = 0 := by
    let c : Fin 4 → Polynomial ℂ := ![0, 0, 0, Polynomial.X]
    have hsum := hcurve_zero c
      (fun t ↦ ⟨1, t, by ext j; fin_cases j <;> simp [c, nodalSurfaceMap]⟩)
      (fun j ↦ by fin_cases j <;> simp [c])
    rw [Fin.sum_univ_four] at hsum
    have hd0 : (c 0).derivative.eval 0 = 0 := by simp [c]
    have hd1 : (c 1).derivative.eval 0 = 0 := by simp [c]
    have hd2 : (c 2).derivative.eval 0 = 0 := by simp [c]
    have hd3 : (c 3).derivative.eval 0 = 1 := by simp [c]
    rw [hd0, hd1, hd2, hd3] at hsum
    linear_combination hsum
  -- Curve 4: `t ↦ f(1 + t, 0) = ((1 + t)t, (1 + t)² t, 0, 0)` gives `∂_0 g(0) + ∂_1 g(0) = 0`!
  have h1 : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 g) = 0 := by
    let c : Fin 4 → Polynomial ℂ :=
      ![(1 + Polynomial.X) * Polynomial.X, (1 + Polynomial.X) ^ 2 * Polynomial.X, 0, 0]
    have hsum := hcurve_zero c
      (fun t ↦ ⟨1 + t, 0, by ext j; fin_cases j <;> simp [c, nodalSurfaceMap]⟩)
      (fun j ↦ by fin_cases j <;> simp [c])
    rw [Fin.sum_univ_four] at hsum
    have hd0 : (c 0).derivative.eval 0 = 1 := by
      simp [c, Polynomial.derivative_mul, Polynomial.derivative_add]
    have hd1 : (c 1).derivative.eval 0 = 1 := by
      simp [c, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add]
    have hd2 : (c 2).derivative.eval 0 = 0 := by simp [c]
    have hd3 : (c 3).derivative.eval 0 = 0 := by simp [c]
    rw [hd0, hd1, hd2, hd3, h0] at hsum
    linear_combination hsum
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end SingularTangentConeObstruction

end HodgeConjecture.Research
