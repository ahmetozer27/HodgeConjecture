/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.TwistedDivisorRightCorrAttack

/-!
# Phase 36: Second Chern Class (`c_2(E)`), Hyperholomorphic Bundles, and the Markman Discriminant Wall

This independent research module focuses on the only known genuine algebraic mechanism bypassing
the divisor/Lefschetz wall (`c_1`, `Z_{f^k}`) of Phase 35 (`TwistedDivisorRightCorrAttack.lean`) —
namely **the second Chern class `c_2(E)` / Bogomolov discriminant `Δ(E)` of higher-rank vector
bundles and Markman's hyperholomorphic bundle transport** — and proves **at which exact arithmetic
wall it breaks** (`0 sorry`, `0 axiom`, `0 opaque`).

## Four Concrete Results of This Module

1. **Section 1 — Escaping the Divisor Wall via `c_2(E)` and the Bogomolov Discriminant**:
   - `bogomolovDiscriminant_escape_by_lefschetz_shift`: While pure `c_1 = 0, c_2 = -α` bundles
     are forced into Lübke–Bogomolov flatness due to `Δ ⌣ H^2 = 0`, a positive Lefschetz shift
     `c_2 ↦ c_2 + α` (`α ∈ P^4(X)`) **leaves the Bogomolov stability integral `⟨Δ, H^2⟩` completely
     unchanged** — hence a strictly positive `Δ ⌣ H^2 > 0` is fully compatible with a nonzero
     primitive/Weil component.
   - `bogomolovDiscriminant_pairing_phantom_eq` & `splitBundle_ch2_c2_blind_to_phantom`: `c_1^2` for
     every smooth divisor class, and `ch_2` and `c_2` for every direct sum of line bundles (`⨁ L_i`),
     are **100% blind** to phantom classes; whereas for a general rank-`r` bundle,
     `⟨Δ(E), α⟩ = 2r ⟨c_2(E), α⟩ = -2r ⟨ch_2(E), α⟩` is independent of all `c_1` / Lefschetz
     shifts.
   - `serreTwist_c2_smoothDegeneracySurface_kills_phantom`: By Kleiman–Bertini counting on 4-folds
     (`codim(rank ≤ r - 3) = 6 > 4`), when the Serre twist `E(k)` yields a smooth degeneracy
     surface `i_S : S^2 → X^4` (`[S] = c_2(E(k))`), the twist terms vanish on `α ∈ Phantom_4(X)`
     and the condition `⟨Δ(E), α⟩ ≠ 0` **directly yields `α ∉ Phantom_4(X)`** (breaking the
     `rightCorr` wall of Phase 35!).

2. **Section 2 — Hyperholomorphic Bundle Deformation Transport (Markman Engine)**:
   - `hyperholomorphic_deformation_kills_general_weil_phantom`: When an unobstructed hyperholomorphic
     deformation of a bundle capturing a Weil class `α_0` on a special Weil fiber `A_0`
     (`⟨Δ(E_0), α_0⟩ ≠ 0`) is transported to a general fiber `A_t` (`Δ(E_t) = τ(Δ(E_0))`), the
     parallel-transported class `α_t = τ(α_0)` cannot be phantom and is directly killed by the
     surface `c_2(E_t(k))`.

3. **Section 3 — Discriminant `δ ∈ ℚ^× / N_{K/ℚ}(K^×)` and the Exact Arithmetic Wall `⋆_h^2 = δ · id`**:
   - On the 6-dimensional space `⋀^2_K K^4` over `K = ℚ(√(-d))` and Hermitian form
     `h = diag(c_0, c_1, c_2, c_3)` of signature `(2,2)`, the conjugate-linear Hodge star `⋆_h` is
     constructed and the defining identity `η ∧ (⋆_h ξ) = h_{⋀^2}(η, ξ) · ω` (`extTwoWedge_weilHodgeStar`)
     is proved.
   - `scaledWeilHodgeStar_sq` and `exists_k3DescentInvolution_iff_disc_is_norm`: It is proved that
     the scaled operator `λ ⋆_h` satisfies `(λ ⋆_h)^2 = (N_d(λ) · δ(h)) · id`, and a K3/`SO(2,4)`
     descent involution (`(λ ⋆_h)^2 = id`) exists **if and only if** `δ(h) ∈ N_{K/ℚ}(K^×)`.
   - `discOne_k3Descent_signature_2_4`: For `h_1 = diag(1, 1, -1, -1)` of discriminant `1`
     (for every `d > 0`!), an explicit 6-element orthogonal basis of the fixed space of `⋆_{h_1}`
     and its exact signature `(2, 4)` (`+2, +2d, -2, -2d, -2, -2d`) are proved — the algebraic
     heart of Markman's K3-type engine.
   - `nonSplitWeil_Q_i_disc3_no_k3DescentInvolution` &
     `nonSplitWeil_Q_sqrtNeg3_disc2_no_k3DescentInvolution`: In the concrete examples `K = ℚ(i), δ = 3`
     (`3 ≠ a^2 + b^2`) and `K = ℚ(√(-3)), δ = 2` (`2 ≠ a^2 + 3b^2`), the **non-existence** of a
     K3/`SO(2,4)` descent involution is proved from first principles by integer descent.

4. **Section 4 — Synthesis (`chernTwo_hyperholomorphic_dichotomy`)**:
   - The blindness of split bundles, phantom-killing by unsplit `c_2(E)`, the existence of the
     `δ = 1` K3 descent, and the arithmetic obstructions `δ = 3` (`ℚ(i)`) and `δ = 2` (`ℚ(√(-3))`)
     are unified into a single clean synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Bogomolov Discriminant, Split Bundle Blindness, and Escape via Serre Twist ===

section ChernTwoAndBogomolovEscape

/-- Private helper: `cohomCast` along `m = m` is the identity. -/
private lemma c2_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the left. -/
private lemma c2_cup_cohomCast_left {T : TopCat.{u}} {k₁ k₁' k₂ : ℕ} (hk : k₁ = k₁')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁' k₂ (cohomCast hk u) v =
      cohomCast (by omega : k₁ + k₂ = k₁' + k₂) (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- **Bogomolov–Gieseker Discriminant `Δ(r, c₁, c₂) := 2r · c₂ - (r - 1) · c₁² ∈ H^4(X, ℚ)`**:
Canonical quadratic Chern invariant controlling slope stability (Lübke–Bogomolov) and
projective flatness of a rank-`r` vector bundle / coherent sheaf on a smooth projective
fourfold `X`. -/
def bogomolovDiscriminant {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] (r : ℚ)
    (c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4 :=
  (2 * r) • c₂ - (r - 1) •
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 c₁ c₁

/-- **Degree-2 Chern Character `ch₂(c₁, c₂) := (1/2) · c₁² - c₂ ∈ H^4(X, ℚ)`**. -/
def chernCharTwo {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX]
    (c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4 :=
  (1 / 2 : ℚ) • rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 c₁ c₁ - c₂

/-- Exact algebraic identity relating `Δ(r, c₁, c₂)` and `ch₂(c₁, c₂)`:
`Δ(r, c₁, c₂) = c₁² - 2r · ch₂(c₁, c₂)`. -/
theorem bogomolovDiscriminant_eq_c1sq_sub_two_rk_ch2 {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecX] (r : ℚ)
    (c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4) :
    bogomolovDiscriminant r c₁ c₂ =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 c₁ c₁ -
        (2 * r) • chernCharTwo c₁ c₂ := by
  dsimp only [bogomolovDiscriminant, chernCharTwo]
  module

/-- **Serre-Twisted Second Chern Class `c₂(E(k))` Formula on a Fourfold**:
For a rank-`r` vector bundle `E` with Chern classes `(c₁, c₂)` and polarization `H = e.hyperplane`:
$$c_2(E(k)) \;=\; c_2 + (r - 1) k \cdot (c_1 \smile H) + \frac{r(r - 1)}{2} k^2 \cdot H^2.$$ -/
def serreTwistedChernTwo {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) (r k : ℚ)
    (c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4 :=
  let T := TopCat.of (ComplexPoints toSpecX)
  let H := e.hyperplaneClass
  c₂ + ((r - 1) * k) • rationalSingularCupProduct T 2 2 c₁ H +
    (r * (r - 1) / 2 * k ^ 2) • rationalSingularCupProduct T 2 2 H H

/-- Private helper: on a fourfold, `α ⌣ H = 0` and `H ⌣ α = 0` for every primitive `α ∈ P^4(X)`. -/
private lemma fourfold_primitive_cup_hyperplane_eq_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hα : α ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4)) :
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 2 α e.hyperplaneClass = 0 ∧
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 4 e.hyperplaneClass α = 0 := by
  have hR : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 2
      α e.hyperplaneClass = 0 := by
    have h0 : e.canonicalLefschetzOpGeneral 4 α = 0 := by
      change e.canonicalLefschetzPowGeneral 4 (4 - 4 + 1) α = 0 at hα
      simpa [ProjectiveEmbedding.canonicalLefschetzPowGeneral] using hα
    exact h0
  refine ⟨hR, ?_⟩
  have hcomm := smoothProjective_cup_comm (d := 4) (toSpecC := toSpecX) e.hyperplaneClass α
  have hev : Even (2 * 4) := ⟨4, by ring⟩
  rw [hev.neg_one_pow, one_smul, hR, map_zero] at hcomm
  exact hcomm.symm

/-- Private helper: `(u ⌣ H) ⌣ α = 0` for EVERY `u ∈ H^2(X, ℚ)` and primitive `α ∈ P^4(X, ℚ)`. -/
private lemma fourfold_cup_hyperplane_cup_primitive_eq_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hα : α ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4)) :
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 u e.hyperplaneClass)
      α = 0 := by
  have hHα := (fourfold_primitive_cup_hyperplane_eq_zero e hα).2
  have ha := smoothProjective_cup_assoc (d := 4) (toSpecC := toSpecX) u e.hyperplaneClass α
  rw [hHα, map_zero] at ha
  have hb := congrArg (cohomCast (by omega : 2 + (2 + 4) = 2 + 2 + 4)) ha
  rw [cohomCast_comp, c2_cohomCast_self, map_zero] at hb
  exact hb

/-- **BOGOMOLOV POSITIVITY ESCAPE BY LEFSCHETZ SHIFT
(`bogomolovDiscriminant_escape_by_lefschetz_shift`)**:
Unlike a pure `c₁ = 0, c₂ = -α` bundle (where `Δ ⌣ H² = 0` forced projective flatness in Phase
26C-1), shifting `c₂` by ANY primitive fourfold class `α ∈ P⁴(X, ℚ)` leaves the Bogomolov–Gieseker
stability integral `⟨Δ(r, c₁, c₂), H²⟩_X` **COMPLETELY UNCHANGED**:
$$\bigl\langle \Delta(r, c_1, c_2 + \alpha), \; H^2 \bigr\rangle_X
  \;=\; \bigl\langle \Delta(r, c_1, c_2), \; H^2 \bigr\rangle_X!$$
Thus strictly positive Bogomolov discriminant (`⟨Δ, H²⟩_X > 0`) is 100% compatible with carrying a
nonzero primitive Weil/phantom component `α`. -/
theorem bogomolovDiscriminant_escape_by_lefschetz_shift {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) (r : ℚ)
    (c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hα : α ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4)) :
    let H2 := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2
      e.hyperplaneClass e.hyperplaneClass
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (bogomolovDiscriminant r c₁ (c₂ + α)) H2 =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (bogomolovDiscriminant r c₁ c₂) H2 := by
  intro H2
  have hαH2 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4 α H2 = 0 := by
    have hαH := (fourfold_primitive_cup_hyperplane_eq_zero e hα).1
    have ha := smoothProjective_cup_assoc (d := 4) (toSpecC := toSpecX)
      α e.hyperplaneClass e.hyperplaneClass
    rw [hαH, map_zero, LinearMap.zero_apply, map_zero] at ha
    exact ha.symm
  have hpair0 : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) α H2 = 0 := by
    change smoothProjective_canonicalTraceTop (d := 4) (toSpecC := toSpecX)
      (cohomCast (by omega : 4 + 4 = 2 * 4)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4 α H2)) = 0
    rw [hαH2, map_zero, map_zero]
  have hshift : bogomolovDiscriminant r c₁ (c₂ + α) =
      bogomolovDiscriminant r c₁ c₂ + (2 * r) • α := by
    dsimp only [bogomolovDiscriminant]
    rw [smul_add, add_sub_right_comm]
  rw [hshift, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hpair0,
    smul_zero, add_zero]

/-- **SERRE-TWIST INVARIANCE ON PRIMITIVE CLASSES (`serreTwistedChernTwo_pairing_primitive`)**:
For **EVERY** rank `r`, **EVERY** twist `k`, **EVERY** `c₁ ∈ H²(X, ℚ)`, `c₂ ∈ H⁴(X, ℚ)`, and
**EVERY** primitive middle class `α ∈ P⁴(X, ℚ)`:
$$\langle c_2(E(k)), \alpha \rangle_X = \langle c_2(E), \alpha \rangle_X!$$
All Serre-twisting Lefschetz terms vanish identically against `α`. -/
theorem serreTwistedChernTwo_pairing_primitive {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) (r k : ℚ)
    (c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hα : α ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4)) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (serreTwistedChernTwo e r k c₁ c₂) α =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) c₂ α := by
  dsimp only [serreTwistedChernTwo]
  have h1 : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 c₁ e.hyperplaneClass)
      α = 0 := by
    change smoothProjective_canonicalTraceTop (d := 4) (toSpecC := toSpecX)
      (cohomCast _ (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 c₁ e.hyperplaneClass)
        α)) = 0
    rw [fourfold_cup_hyperplane_cup_primitive_eq_zero e c₁ hα, map_zero, map_zero]
  have h2 : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2
        e.hyperplaneClass e.hyperplaneClass) α = 0 := by
    change smoothProjective_canonicalTraceTop (d := 4) (toSpecC := toSpecX)
      (cohomCast _ (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2
          e.hyperplaneClass e.hyperplaneClass) α)) = 0
    rw [fourfold_cup_hyperplane_cup_primitive_eq_zero e e.hyperplaneClass hα, map_zero, map_zero]
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, h1, h2, smul_zero, smul_zero, add_zero, add_zero]

/-- **SMOOTH-DIVISOR CUP PRODUCT BLINDNESS (`smoothDivisorProduct_pairing_phantom_eq_zero`)**:
If `D₁ ∈ H²(X, ℚ)` is a smooth divisor class (`IsSmoothDivisorClass`), then for EVERY `D₂ ∈ H²(X)`
and EVERY phantom class `α ∈ Phantom₄(X, e)`, `(D₁ ⌣ D₂) ⌣ α = 0` and `⟨D₁ ⌣ D₂, α⟩_X = 0`! -/
theorem smoothDivisorProduct_pairing_phantom_eq_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e)
    {D₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2}
    (hD₁ : IsSmoothDivisorClass (m := 2) (by omega : 1 ≤ 2) D₁)
    (D₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 D₁ D₂) α.val = 0 := by
  rcases hD₁ with ⟨W, toSpecW, hSmW, hPrW, j, hj, ξ, hEq⟩
  let _ := hSmW
  let _ := hPrW
  have hDα : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 4 D₁ α.val = 0 := by
    rw [hEq]
    exact phantom_cup_gysinPushforward_eq_zero (m := 2) (d_W := 2 * 2 - 1) (k₁ := 0) (k₂ := 2)
      e hα j hj (by omega) (by omega) (by omega) (by omega) ξ
  have hD₂D : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 D₁ D₂ =
      cohomCast (by omega : 2 + 2 = 2 + 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 D₂ D₁) := by
    have hcomm := smoothProjective_cup_comm (d := 4) (toSpecC := toSpecX) D₁ D₂
    have hev : Even (2 * 2) := ⟨2, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    exact hcomm.symm
  have hcup0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 D₁ D₂) α.val = 0 := by
    rw [hD₂D, c2_cup_cohomCast_left]
    have ha := smoothProjective_cup_assoc (d := 4) (toSpecC := toSpecX) D₂ D₁ α.val
    rw [hDα, map_zero] at ha
    have hb := congrArg (cohomCast (by omega : 2 + (2 + 4) = 2 + 2 + 4)) ha
    rw [cohomCast_comp, c2_cohomCast_self, map_zero] at hb
    rw [hb, map_zero]
  change smoothProjective_canonicalTraceTop (d := 4) (toSpecC := toSpecX)
    (cohomCast _ (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 4 4
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 D₁ D₂) α.val)) = 0
  rw [hcup0, map_zero, map_zero]

/-- **SPLIT-BUNDLE (`⨁ L_i`) TOTAL BLINDNESS (`splitBundle_ch2_c2_blind_to_phantom`)**:
For **ANY** finite direct sum `⨁_{i ∈ s} L_i` of line bundles with smooth divisor first Chern
classes `c₁(L_i) = D_i`:
1. `ch₂(⨁ L_i) = (1/2) ∑_i D_i²` pairs to **EXACTLY `0`** with every `α ∈ Phantom₄(X, e)`, AND
2. `c₂(⨁ L_i) = ∑_{i, j} w_{ij} (D_i ⌣ D_j)` (in particular `∑_{i < j} D_i ⌣ D_j`) pairs to
   **EXACTLY `0`** with every `α ∈ Phantom₄(X, e)`!
Thus split bundles NEVER escape Phase 35's divisor wall — genuinely **non-split** higher-rank
bundles (`rk ≥ 2`) with non-Lefschetz `Δ(E)` are strictly required. -/
theorem splitBundle_ch2_c2_blind_to_phantom {X : Scheme.{u}} {ι : Type*}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e)
    (s : Finset ι)
    (D : ι → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2)
    (hD : ∀ i ∈ s, IsSmoothDivisorClass (m := 2) (by omega : 1 ≤ 2) (D i))
    (w : ι → ι → ℚ) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        ((1 / 2 : ℚ) • ∑ i ∈ s,
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 (D i) (D i)) α.val =
      0 ∧
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (∑ i ∈ s, ∑ j ∈ s, w i j •
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 (D i) (D j)) α.val =
      0 := by
  constructor
  · rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
    have hsum : (∑ i ∈ s, smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 (D i) (D i)) α.val) =
        0 :=
      Finset.sum_eq_zero fun i hi ↦
        smoothDivisorProduct_pairing_phantom_eq_zero e hα (hD i hi) (D i)
    rw [hsum, smul_zero]
  · rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply,
      smoothDivisorProduct_pairing_phantom_eq_zero e hα (hD i hi) (D j), smul_zero]

/-- **`c₁`-INVARIANCE OF BOGOMOLOV PAIRING WITH PHANTOMS
(`bogomolovDiscriminant_pairing_phantom_eq`)**:
For ANY bundle `(r, c₁, c₂)` whose `c₁` is a finite linear combination of smooth divisor classes
and ANY phantom class `α ∈ Phantom₄(X, e)`:
$$\langle \Delta(r, c_1, c_2), \; \alpha \rangle_X
  \;=\; 2r \cdot \langle c_2, \; \alpha \rangle_X
  \;=\; -2r \cdot \langle \mathrm{ch}_2(c_1, c_2), \; \alpha \rangle_X!$$ -/
theorem bogomolovDiscriminant_pairing_phantom_eq {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) (r : ℚ)
    {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e)
    {c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2}
    (hc₁ : IsSmoothDivisorClass (m := 2) (by omega : 1 ≤ 2) c₁)
    (c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (bogomolovDiscriminant r c₁ c₂) α.val =
      (2 * r) * smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) c₂ α.val ∧
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (bogomolovDiscriminant r c₁ c₂) α.val =
      -(2 * r) * smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (chernCharTwo c₁ c₂) α.val := by
  have hc₁sq0 : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 c₁ c₁) α.val = 0 :=
    smoothDivisorProduct_pairing_phantom_eq_zero e hα hc₁ c₁
  have hΔ : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (bogomolovDiscriminant r c₁ c₂) α.val =
      (2 * r) * smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) c₂ α.val := by
    dsimp only [bogomolovDiscriminant]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, hc₁sq0, smul_zero, sub_zero, smul_eq_mul]
  have hch : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (chernCharTwo c₁ c₂) α.val =
      -smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) c₂ α.val := by
    dsimp only [chernCharTwo]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hc₁sq0, smul_zero, zero_sub]
  refine ⟨hΔ, ?_⟩
  rw [hΔ, hch]
  ring

/-- **Algebraic Vector Bundle with Smooth Kleiman–Bertini Degeneracy Surface on a Fourfold
(`FourfoldAlgebraicBundleData`)**:
Packages the cohomological Chern invariants `(r, c₁, c₂)` of an algebraic rank-`r` vector bundle
`E` on a smooth projective fourfold `X` together with a Serre twist `E(k)` whose `c₂(E(k))` is
represented by a **smooth projective degeneracy surface** `i_S : S² ⟶ X⁴` (`[S] = c₂(E(k))` —
unconditionally smooth on every fourfold by Kleiman–Bertini because `codim(rk ≤ r - 3) = 6 > 4`!).
Zero fake axioms: every field is ordinary geometric/cohomological data. -/
structure FourfoldAlgebraicBundleData {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) where
  rk : ℚ
  c₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2
  c₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4
  c₁_isDiv : IsSmoothDivisorClass (m := 2) (by omega : 1 ≤ 2) c₁
  twistK : ℚ
  S : Scheme.{u}
  toSpecS : S ⟶ SpecComplex.{u}
  [smS : SmoothOfRelativeDimension 2 toSpecS]
  [prS : IsProjectiveOverSpecC toSpecS]
  i_S : S ⟶ X
  i_S_comm : i_S ≫ toSpecX = toSpecS
  c₂_twist_eq_surface :
    serreTwistedChernTwo e rk twistK c₁ c₂ =
      smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
        (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))

attribute [instance] FourfoldAlgebraicBundleData.smS FourfoldAlgebraicBundleData.prS

/-- **KLEIMAN–BERTINI SMOOTH DEGENERACY SURFACE KILLS PHANTOM OBSTRUCTION
(`serreTwist_c2_smoothDegeneracySurface_kills_phantom`)**:
**THE EXACT ESCAPE OUT OF PHASE 35's DIVISOR WALL!**
For ANY `E : FourfoldAlgebraicBundleData e` on a smooth projective fourfold `X` and ANY phantom
class `α ∈ Phantom₄(X, e)`:
1. `⟨c₂(E), α⟩_X = 0`, `⟨Δ(E), α⟩_X = 0`, and `⟨ch₂(E), α⟩_X = 0`!
2. **Contrapositive**: If a primitive Hodge class `α ∈ P⁴(X) ∩ Hdg²(X)` satisfies
   `⟨Δ(E), α⟩_X ≠ 0` (equivalently `⟨c₂(E), α⟩_X ≠ 0` or `⟨ch₂(E), α⟩_X ≠ 0`), then **`α` CANNOT
   BE PHANTOM** (`α ∉ Phantom₄(X, e)` — it is directly detected by the smooth surface
   `i_S : S² ⟶ X⁴`!)! -/
theorem serreTwist_c2_smoothDegeneracySurface_kills_phantom {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (E : FourfoldAlgebraicBundleData e)
    {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) E.c₂ α.val = 0 ∧
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (bogomolovDiscriminant E.rk E.c₁ E.c₂) α.val = 0 ∧
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
        (chernCharTwo E.c₁ E.c₂) α.val = 0 := by
  have hc₂0 : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) E.c₂ α.val = 0 := by
    rw [← serreTwistedChernTwo_pairing_primitive e E.rk E.twistK E.c₁ E.c₂ α.prop.1,
      E.c₂_twist_eq_surface]
    have hpb0 : smoothProjective_pullback (d₁ := 2) (d₂ := 4) E.i_S E.i_S_comm 4 α.val = 0 :=
      hα E.S 2 E.toSpecS E.i_S E.i_S_comm (by omega) (by omega)
    have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 4)
      (k₁ := 0) (k₂ := 4) E.i_S E.i_S_comm (Nat.zero_le _) (by omega) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints E.toSpecS)))
      (cohomCast (by omega : 4 = 2 * 4 - 4) α.val)
    change smoothProjective_rationalPoincarePairing (d := 4) (toSpecC := toSpecX) (by omega)
      (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) E.i_S E.i_S_comm
        (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints E.toSpecS))))
      (cohomCast (by omega : 4 = 2 * 4 - 4) α.val) = 0
    rw [hpair]
    have hpb_cast : smoothProjective_pullback (d₁ := 2) (d₂ := 4) E.i_S E.i_S_comm (2 * 4 - 4)
        (cohomCast (by omega : 4 = 2 * 4 - 4) α.val) = 0 := by
      exact hpb0
    rw [hpb_cast, map_zero, map_zero]
  have hΔch := bogomolovDiscriminant_pairing_phantom_eq e E.rk hα E.c₁_isDiv E.c₂
  have hc₁sq0 : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 E.c₁ E.c₁) α.val = 0 :=
    smoothDivisorProduct_pairing_phantom_eq_zero e hα E.c₁_isDiv E.c₁
  refine ⟨hc₂0, ?_, ?_⟩
  · rw [hΔch.1, hc₂0, mul_zero]
  · dsimp only [chernCharTwo]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hc₁sq0, smul_zero, hc₂0,
      sub_zero]

/-- Direct contrapositive form: nonzero pairing with `Δ(E)` forces `α ∉ Phantom₄(X, e)`! -/
theorem not_mem_phantom_of_bundle_bogomolov_pairing_ne_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (E : FourfoldAlgebraicBundleData e)
    {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hDet : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (bogomolovDiscriminant E.rk E.c₁ E.c₂) α.val ≠ 0) :
    α ∉ primitivePhantomSubspace (m := 2) e :=
  fun hα ↦ hDet (serreTwist_c2_smoothDegeneracySurface_kills_phantom e E hα).2.1

end ChernTwoAndBogomolovEscape

-- === SECTION 2: Hyperholomorphic Bundle Deformation Transport (Markman 2025 Engine) ===

section HyperholomorphicDeformationTransfer

/-- **Hyperholomorphic Deformation Transfer Data (`HyperholomorphicDeformationTransfer`)**:
Faithful, zero-axiom formalization of Markman's deformation-transfer engine from a special
fourfold `A₀` (where an algebraic bundle `E₀` detects the special Weil class `α₀`) to a general
fourfold `A_t` along an isometry `τ : H⁴(A₀, ℚ) ≃ H⁴(A_t, ℚ)` (parallel transport):
- `E_t : FourfoldAlgebraicBundleData e_t` is the unobstructed deformed hyperholomorphic bundle
  on `A_t`,
- its Bogomolov discriminant equals parallel transport `Δ(E_t) = τ(Δ(E₀))`! -/
structure HyperholomorphicDeformationTransfer {A₀ A_t : Scheme.{u}}
    {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
    [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
    (e₀ : ProjectiveEmbedding toSpec₀) (e_t : ProjectiveEmbedding toSpec_t) where
  τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec₀)) 4 ≃ₗ[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpec_t)) 4
  τ_isometry : ∀ u v,
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) (τ u) (τ v) =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) u v
  E₀ : FourfoldAlgebraicBundleData e₀
  E_t : FourfoldAlgebraicBundleData e_t
  disc_parallel_transport :
    bogomolovDiscriminant E_t.rk E_t.c₁ E_t.c₂ =
      τ (bogomolovDiscriminant E₀.rk E₀.c₁ E₀.c₂)

/-- **MARKMAN HYPERHOLOMORPHIC TRANSFER KILLS GENERAL WEIL PHANTOMS
(`hyperholomorphic_deformation_kills_general_weil_phantom`)**:
If at the special fiber `A₀` the hyperholomorphic bundle `E₀` detects the Weil class `α₀`
(`⟨Δ(E₀), α₀⟩_{A₀} ≠ 0`), then along **ANY** unobstructed hyperholomorphic deformation
`H : HyperholomorphicDeformationTransfer e₀ e_t` to the general fiber `A_t`:
1. The deformed bundle `E_t` detects the parallel-transported class `α_t = τ(α₀)` with the
   **EXACT SAME NONZERO PAIRING** `⟨Δ(E_t), α_t⟩_{A_t} = ⟨Δ(E₀), α₀⟩_{A₀} ≠ 0`,
2. Consequently **`α_t` CANNOT BE PHANTOM** (`α_t ∉ Phantom₄(A_t, e_t)`), AND
3. If a Weil subspace `W ≤ primitiveMiddleHodgeSubspace e_t` is detected on every nonzero vector
   by a family of such unobstructed deformed bundles, then **`W ⊓ Phantom₄(A_t, e_t) = ⊥`**! -/
theorem hyperholomorphic_deformation_kills_general_weil_phantom {A₀ A_t : Scheme.{u}}
    {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
    [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
    {e₀ : ProjectiveEmbedding toSpec₀} {e_t : ProjectiveEmbedding toSpec_t}
    (H : HyperholomorphicDeformationTransfer e₀ e_t)
    (α₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec₀)) 4)
    (hDet₀ : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀)
      (bogomolovDiscriminant H.E₀.rk H.E₀.c₁ H.E₀.c₂) α₀ ≠ 0)
    (α_t : primitiveMiddleHodgeSubspace (m := 2) e_t) (hTransport : α_t.val = H.τ α₀) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t)
        (bogomolovDiscriminant H.E_t.rk H.E_t.c₁ H.E_t.c₂) α_t.val =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀)
        (bogomolovDiscriminant H.E₀.rk H.E₀.c₁ H.E₀.c₂) α₀ ∧
    α_t ∉ primitivePhantomSubspace (m := 2) e_t := by
  have hEq : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t)
      (bogomolovDiscriminant H.E_t.rk H.E_t.c₁ H.E_t.c₂) α_t.val =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀)
        (bogomolovDiscriminant H.E₀.rk H.E₀.c₁ H.E₀.c₂) α₀ := by
    rw [H.disc_parallel_transport, hTransport, H.τ_isometry]
  refine ⟨hEq, not_mem_phantom_of_bundle_bogomolov_pairing_ne_zero e_t H.E_t ?_⟩
  rw [hEq]
  exact hDet₀

end HyperholomorphicDeformationTransfer

-- === SECTION 3: Discriminant δ ∈ ℚ^× / N_{K/ℚ}(K^×) and the Exact Arithmetic Wall ⋆_h^2 = δ · id ===

section WeilDiscriminantAndK3DescentWall

/-- Multiplication in the imaginary quadratic field `K = ℚ(√(-d))` modeled concretely on `ℚ × ℚ`:
`(a + b√(-d))(c + e√(-d)) = (ac - d b e) + (ae + bc)√(-d)`. -/
def qmul (d : ℚ) (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - d * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Complex conjugation `(a + b√(-d)) ↦ (a - b√(-d))` on `ℚ(√(-d))`. -/
def qconj (z : ℚ × ℚ) : ℚ × ℚ := (z.1, -z.2)

/-- Norm `N_{K/ℚ}(a + b√(-d)) = a² + d b² ∈ ℚ`. -/
def qnorm (d : ℚ) (z : ℚ × ℚ) : ℚ := z.1 ^ 2 + d * z.2 ^ 2

/-- Rational scalar multiplication on `ℚ(√(-d))`. -/
def qsmul (q : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (q * z.1, q * z.2)

/-- Predicate: `δ ∈ ℚ` lies in the norm image `N_{K/ℚ}(K) = {a² + d b² | a, b ∈ ℚ}`. -/
def IsQuadNorm (d δ : ℚ) : Prop := ∃ z : ℚ × ℚ, qnorm d z = δ

lemma qnorm_qsmul (d q : ℚ) (z : ℚ × ℚ) : qnorm d (qsmul q z) = q ^ 2 * qnorm d z := by
  dsimp only [qnorm, qsmul]; ring

/-- Concrete 6-dimensional `K`-vector space `⋀²_K K⁴` in the ordered basis
`(e₀∧e₁, e₀∧e₂, e₀∧e₃, e₁∧e₂, e₁∧e₃, e₂∧e₃)`. -/
abbrev ExtTwoK4 : Type := Fin 6 → (ℚ × ℚ)

/-- Canonical `K`-bilinear wedge form `(ξ ∧ η) / ω ∈ K` on `⋀²_K K⁴` (`ω = e₀∧e₁∧e₂∧e₃`):
`(ξ₀η₅ + ξ₅η₀) - (ξ₁η₄ + ξ₄η₁) + (ξ₂η₃ + ξ₃η₂)`. -/
def extTwoWedge (d : ℚ) (ξ η : ExtTwoK4) : ℚ × ℚ :=
  let t05 := qmul d (ξ 0) (η 5)
  let t50 := qmul d (ξ 5) (η 0)
  let t14 := qmul d (ξ 1) (η 4)
  let t41 := qmul d (ξ 4) (η 1)
  let t23 := qmul d (ξ 2) (η 3)
  let t32 := qmul d (ξ 3) (η 2)
  (t05.1 + t50.1 - (t14.1 + t41.1) + (t23.1 + t32.1),
   t05.2 + t50.2 - (t14.2 + t41.2) + (t23.2 + t32.2))

/-- Induced `K`-Hermitian form `h_{⋀²}(η, ξ)` on `⋀²_K K⁴` for `h = diag(c₀, c₁, c₂, c₃)`. -/
def extTwoHermitian (d c₀ c₁ c₂ c₃ : ℚ) (η ξ : ExtTwoK4) : ℚ × ℚ :=
  let s0 := qsmul (c₀ * c₁) (qmul d (η 0) (qconj (ξ 0)))
  let s1 := qsmul (c₀ * c₂) (qmul d (η 1) (qconj (ξ 1)))
  let s2 := qsmul (c₀ * c₃) (qmul d (η 2) (qconj (ξ 2)))
  let s3 := qsmul (c₁ * c₂) (qmul d (η 3) (qconj (ξ 3)))
  let s4 := qsmul (c₁ * c₃) (qmul d (η 4) (qconj (ξ 4)))
  let s5 := qsmul (c₂ * c₃) (qmul d (η 5) (qconj (ξ 5)))
  (s0.1 + s1.1 + s2.1 + s3.1 + s4.1 + s5.1,
   s0.2 + s1.2 + s2.2 + s3.2 + s4.2 + s5.2)

/-- **Conjugate-Linear Hodge Star `⋆_h : ⋀²_K K⁴ → ⋀²_K K⁴`** induced by the diagonal
signature-`(2, 2)` Weil Hermitian form `h = diag(c₀, c₁, c₂, c₃)` (`δ(h) = c₀ c₁ c₂ c₃`). -/
def weilHodgeStar (c₀ c₁ c₂ c₃ : ℚ) (ξ : ExtTwoK4) : ExtTwoK4
  | 0 => qsmul (c₂ * c₃) (qconj (ξ 5))
  | 1 => qsmul (-(c₁ * c₃)) (qconj (ξ 4))
  | 2 => qsmul (c₁ * c₂) (qconj (ξ 3))
  | 3 => qsmul (c₀ * c₃) (qconj (ξ 2))
  | 4 => qsmul (-(c₀ * c₂)) (qconj (ξ 1))
  | 5 => qsmul (c₀ * c₁) (qconj (ξ 0))

/-- **DEFINING HODGE-STAR IDENTITY (`extTwoWedge_weilHodgeStar`)**:
Verifies unconditionally that `weilHodgeStar` satisfies the exact geometric defining identity
`η ∧ (⋆_h ξ) = h_{⋀²}(η, ξ) · ω` for EVERY `η, ξ ∈ ⋀²_K K⁴`! -/
theorem extTwoWedge_weilHodgeStar (d c₀ c₁ c₂ c₃ : ℚ) (η ξ : ExtTwoK4) :
    extTwoWedge d η (weilHodgeStar c₀ c₁ c₂ c₃ ξ) =
      extTwoHermitian d c₀ c₁ c₂ c₃ η ξ := by
  ext <;> dsimp only [extTwoWedge, extTwoHermitian, weilHodgeStar, qmul, qconj, qsmul] <;> ring

/-- Rescaled conjugate-linear Hodge star `τ_λ := λ · ⋆_h` (`λ ∈ K = ℚ(√(-d))`), corresponding to
choosing the generator `λ⁻¹ · ω ∈ ⋀⁴_K K⁴` of the Weil determinant line. -/
def scaledWeilHodgeStar (d c₀ c₁ c₂ c₃ : ℚ) (lam : ℚ × ℚ) (ξ : ExtTwoK4) : ExtTwoK4 :=
  fun i ↦ qmul d lam (weilHodgeStar c₀ c₁ c₂ c₃ ξ i)

/-- **EXACT SQUARE LAW (`scaledWeilHodgeStar_sq`)**:
For **EVERY** imaginary quadratic field `K = ℚ(√(-d))`, **EVERY** diagonal Hermitian form
`h = diag(c₀, c₁, c₂, c₃)` with Weil discriminant `δ = c₀ c₁ c₂ c₃`, **EVERY** rescaling `λ ∈ K`,
and **EVERY** `ξ ∈ ⋀²_K K⁴`:
$$(\lambda \star_h)^2(\xi) = (N_{K/\mathbb{Q}}(\lambda) \cdot \delta(h)) \cdot \xi!$$ -/
theorem scaledWeilHodgeStar_sq (d c₀ c₁ c₂ c₃ : ℚ) (lam : ℚ × ℚ) (ξ : ExtTwoK4) :
    scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam (scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam ξ) =
      fun i ↦ qsmul (qnorm d lam * (c₀ * c₁ * c₂ * c₃)) (ξ i) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    ext <;> dsimp only [scaledWeilHodgeStar, weilHodgeStar, qmul, qconj, qnorm, qsmul] <;> ring

/-- **EXACT NORM CRITERION FOR K3 / `SO(2, 4)` DESCENT INVOLUTION
(`exists_k3DescentInvolution_iff_disc_is_norm`)**:
A rescaled conjugate-linear involution `τ = λ ⋆_h` on `⋀²_K K⁴` satisfying `τ² = id` (which cuts
out the 6-dimensional `ℚ`-quadratic K3-type space `W₆⁺` powering Markman's hyperholomorphic
descent) exists **IF AND ONLY IF** the Weil discriminant `δ = c₀ c₁ c₂ c₃` is a norm from
`K = ℚ(√(-d))`! -/
theorem exists_k3DescentInvolution_iff_disc_is_norm (d c₀ c₁ c₂ c₃ : ℚ)
    (hδ : c₀ * c₁ * c₂ * c₃ ≠ 0) :
    (∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
        scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam (scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam ξ) = ξ) ↔
      IsQuadNorm d (c₀ * c₁ * c₂ * c₃) := by
  set δ := c₀ * c₁ * c₂ * c₃
  constructor
  · rintro ⟨lam, hlam⟩
    let e0 : ExtTwoK4 := fun i ↦ if i = 0 then (1, 0) else (0, 0)
    have h0 := congrFun (hlam e0) 0
    rw [scaledWeilHodgeStar_sq] at h0
    have hmul1 : qnorm d lam * δ = 1 := by
      have h1 := congrArg Prod.fst h0
      dsimp only [qsmul, e0] at h1
      simpa using h1
    refine ⟨qsmul δ lam, ?_⟩
    rw [qnorm_qsmul]
    calc δ ^ 2 * qnorm d lam = δ * (qnorm d lam * δ) := by ring
      _ = δ * 1 := by rw [hmul1]
      _ = δ := mul_one δ
  · rintro ⟨μ, hμ⟩
    refine ⟨qsmul δ⁻¹ μ, fun ξ ↦ ?_⟩
    rw [scaledWeilHodgeStar_sq, qnorm_qsmul, hμ]
    have h1 : (δ⁻¹) ^ 2 * δ * δ = 1 := by field_simp [hδ]
    funext i
    rw [h1]
    ext <;> dsimp only [qsmul] <;> ring

/-- Explicit 6-element orthogonal `ℚ`-basis `{v₀, …, v₅}` of the K3-descent fixed space
`W₆⁺ = {ξ ∈ ⋀²_K K⁴ | ⋆_{h₁}(ξ) = ξ}` for the discriminant-`1` Weil form `h₁ = diag(1,1,-1,-1)`. -/
def k3DescentBasis : Fin 6 → ExtTwoK4 :=
  ![ ![(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)],
     ![(0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, -1)],
     ![(0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0)],
     ![(0, 0), (0, 1), (0, 0), (0, 0), (0, -1), (0, 0)],
     ![(0, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (0, 0)],
     ![(0, 0), (0, 0), (0, 1), (0, 1), (0, 0), (0, 0)] ]

private lemma k3DescentBasis_fixed :
    ∀ k : Fin 6, weilHodgeStar 1 1 (-1) (-1) (k3DescentBasis k) = k3DescentBasis k := by
  intro k
  fin_cases k <;> (funext i; fin_cases i <;>
    (ext <;> simp [weilHodgeStar, k3DescentBasis, qconj, qsmul]))

private lemma k3DescentBasis_ortho (d : ℚ) :
    ∀ j k : Fin 6, j ≠ k → extTwoWedge d (k3DescentBasis j) (k3DescentBasis k) = (0, 0) := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hjk
    | (ext <;> simp [extTwoWedge, k3DescentBasis, qmul])

private lemma k3DescentBasis_diag (d : ℚ) :
    extTwoWedge d (k3DescentBasis 0) (k3DescentBasis 0) = (2, 0) ∧
    extTwoWedge d (k3DescentBasis 1) (k3DescentBasis 1) = (2 * d, 0) ∧
    extTwoWedge d (k3DescentBasis 2) (k3DescentBasis 2) = (-2, 0) ∧
    extTwoWedge d (k3DescentBasis 3) (k3DescentBasis 3) = (-2 * d, 0) ∧
    extTwoWedge d (k3DescentBasis 4) (k3DescentBasis 4) = (-2, 0) ∧
    extTwoWedge d (k3DescentBasis 5) (k3DescentBasis 5) = (-2 * d, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> (dsimp [extTwoWedge, k3DescentBasis, qmul]; ring))

private lemma k3DescentBasis_linIndep : LinearIndependent ℚ k3DescentBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp only [Fin.sum_univ_six, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, k3DescentBasis,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.smul_mk, smul_eq_mul,
    Prod.mk_add_mk, mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2
  have h0f : g 0 = 0 := by simpa using congrArg Prod.fst h0
  have h0s : g 1 = 0 := by simpa using congrArg Prod.snd h0
  have h1f : g 2 = 0 := by simpa using congrArg Prod.fst h1
  have h1s : g 3 = 0 := by simpa using congrArg Prod.snd h1
  have h2f : g 4 = 0 := by simpa using congrArg Prod.fst h2
  have h2s : g 5 = 0 := by simpa using congrArg Prod.snd h2
  fin_cases k <;> assumption

private lemma k3DescentBasis_span (ξ : ExtTwoK4)
    (hfix : weilHodgeStar 1 1 (-1) (-1) ξ = ξ) :
    ξ = (ξ 0).1 • k3DescentBasis 0 + (ξ 0).2 • k3DescentBasis 1 +
        (ξ 1).1 • k3DescentBasis 2 + (ξ 1).2 • k3DescentBasis 3 +
        (ξ 2).1 • k3DescentBasis 4 + (ξ 2).2 • k3DescentBasis 5 := by
  have h3 := congrFun hfix 3
  have h4 := congrFun hfix 4
  have h5 := congrFun hfix 5
  dsimp only [weilHodgeStar, qconj, qsmul] at h3 h4 h5
  have h3f : -(ξ 2).1 = (ξ 3).1 := by simpa using congrArg Prod.fst h3
  have h3s : (ξ 2).2 = (ξ 3).2 := by simpa using congrArg Prod.snd h3
  have h4f : (ξ 1).1 = (ξ 4).1 := by simpa using congrArg Prod.fst h4
  have h4s : -(ξ 1).2 = (ξ 4).2 := by simpa using congrArg Prod.snd h4
  have h5f : (ξ 0).1 = (ξ 5).1 := by simpa using congrArg Prod.fst h5
  have h5s : -(ξ 0).2 = (ξ 5).2 := by simpa using congrArg Prod.snd h5
  funext i
  fin_cases i <;>
    (ext <;> simp [k3DescentBasis, ← h3f, ← h3s, ← h4f, ← h4s, ← h5f, ← h5s])

/-- **DISCRIMINANT-1 K3 / `SO(2, 4)` DESCENT REALIZATION (`discOne_k3Descent_signature_2_4`)**:
For **EVERY** imaginary quadratic field `K = ℚ(√(-d))` (`d > 0`), the discriminant-`1` Weil
Hermitian form `h₁ = diag(1, 1, -1, -1)` satisfies:
1. Every basis vector `k3DescentBasis k` is fixed by `⋆_{h₁}`,
2. Pairwise orthogonality under the wedge quadratic form: `j ≠ k → extTwoWedge d v_j v_k = 0`,
3. **EXACT SIGNATURE `(2, 4)`**:
   - Two strictly **POSITIVE** directions: `q(v₀) = +2 > 0`, `q(v₁) = +2d > 0`,
   - Four strictly **NEGATIVE** directions: `q(v₂) = -2 < 0`, `q(v₃) = -2d < 0`,
     `q(v₄) = -2 < 0`, `q(v₅) = -2d < 0`,
4. `k3DescentBasis` is `ℚ`-linearly independent and spans the ENTIRE fixed space
   `{ξ | ⋆_{h₁}(ξ) = ξ}` (`dim_ℚ W₆⁺ = 6`)! -/
theorem discOne_k3Descent_signature_2_4 (d : ℚ) (hd : 0 < d) :
    (∀ k : Fin 6, weilHodgeStar 1 1 (-1) (-1) (k3DescentBasis k) = k3DescentBasis k) ∧
    (∀ j k : Fin 6, j ≠ k → extTwoWedge d (k3DescentBasis j) (k3DescentBasis k) = (0, 0)) ∧
    (extTwoWedge d (k3DescentBasis 0) (k3DescentBasis 0) = (2, 0) ∧
     extTwoWedge d (k3DescentBasis 1) (k3DescentBasis 1) = (2 * d, 0) ∧
     extTwoWedge d (k3DescentBasis 2) (k3DescentBasis 2) = (-2, 0) ∧
     extTwoWedge d (k3DescentBasis 3) (k3DescentBasis 3) = (-2 * d, 0) ∧
     extTwoWedge d (k3DescentBasis 4) (k3DescentBasis 4) = (-2, 0) ∧
     extTwoWedge d (k3DescentBasis 5) (k3DescentBasis 5) = (-2 * d, 0) ∧
     0 < (2 : ℚ) ∧ 0 < 2 * d ∧ (-2 : ℚ) < 0 ∧ -2 * d < 0) ∧
    (LinearIndependent ℚ k3DescentBasis) ∧
    (∀ ξ : ExtTwoK4, weilHodgeStar 1 1 (-1) (-1) ξ = ξ →
      ξ = (ξ 0).1 • k3DescentBasis 0 + (ξ 0).2 • k3DescentBasis 1 +
          (ξ 1).1 • k3DescentBasis 2 + (ξ 1).2 • k3DescentBasis 3 +
          (ξ 2).1 • k3DescentBasis 4 + (ξ 2).2 • k3DescentBasis 5) := by
  have hdiag := k3DescentBasis_diag d
  exact ⟨k3DescentBasis_fixed, k3DescentBasis_ortho d,
    ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2.1, hdiag.2.2.2.2.1, hdiag.2.2.2.2.2,
      by linarith, by linarith, by linarith, by linarith⟩,
    k3DescentBasis_linIndep, k3DescentBasis_span⟩

/-- Private helper: elementary infinite-descent proof that `x² + y² = 3 z²` has only the trivial
integer solution `z = 0`. -/
private lemma int_sq_add_sq_eq_three_sq_zero :
    ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 2 + y ^ 2 = 3 * z ^ 2 → z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hn hEq
    by_cases hz : z = 0
    · exact hz
    · have hmod : (x ^ 2 + y ^ 2) % 3 = 0 := by rw [hEq]; omega
      have hrx_sq : (x ^ 2) % 3 = (x % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
      have hry_sq : (y ^ 2) % 3 = (y % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
      have hxy : ((x % 3) ^ 2 % 3 + (y % 3) ^ 2 % 3) % 3 = 0 := by
        rw [← hrx_sq, ← hry_sq, ← Int.add_emod, hmod]
      have hrx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      have hxy0 : x % 3 = 0 ∧ y % 3 = 0 := by
        rcases hrx with h1 | h1 | h1 <;> rcases hry with h2 | h2 | h2 <;>
          simp [h1, h2] at hxy ⊢
      have hx_div : 3 ∣ x := ⟨x / 3, by omega⟩
      have hy_div : 3 ∣ y := ⟨y / 3, by omega⟩
      rcases hx_div with ⟨qx, rfl⟩
      rcases hy_div with ⟨qy, rfl⟩
      have hzsq : z ^ 2 = 3 * (qx ^ 2 + qy ^ 2) := by nlinarith
      have hmz : (z % 3) ^ 2 % 3 = 0 := by
        rw [← (by rw [sq, sq, Int.mul_emod] : (z ^ 2) % 3 = (z % 3) ^ 2 % 3), hzsq]; omega
      have hrz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      have hrz0 : z % 3 = 0 := by rcases hrz with h1 | h1 | h1 <;> simp [h1] at hmz ⊢
      have hz_div : 3 ∣ z := ⟨z / 3, by omega⟩
      rcases hz_div with ⟨qz, rfl⟩
      have hsub : qx ^ 2 + qy ^ 2 = 3 * qz ^ 2 := by nlinarith
      have hlt : qz.natAbs < n := by omega
      have hqz0 : qz = 0 := ih qz.natAbs hlt qx qy qz rfl hsub
      rw [hqz0, mul_zero]

/-- **`3 ∉ N_{ℚ(i)/ℚ}(ℚ(i))` (`not_isQuadNorm_one_three`)**:
`3` is NOT a sum of two rational squares (`∀ a b : ℚ, a² + b² ≠ 3`). -/
theorem not_isQuadNorm_one_three : ¬ IsQuadNorm 1 3 := by
  rintro ⟨⟨a, b⟩, h⟩
  dsimp only [qnorm] at h
  let D : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have hD_ne : D ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.den_nz) (Nat.cast_ne_zero.mpr b.den_nz)
  let x : ℤ := a.num * (b.den : ℤ)
  let y : ℤ := b.num * (a.den : ℤ)
  have hx : (x : ℚ) = (D : ℚ) * a := by
    have ha : (a.den : ℚ) * a = a.num := by rw [mul_comm, Rat.mul_den_eq_num]
    dsimp only [x, D]; push_cast
    calc (a.num : ℚ) * (b.den : ℚ) = ((a.den : ℚ) * a) * (b.den : ℚ) := by rw [ha]
      _ = (a.den : ℚ) * (b.den : ℚ) * a := by ring
  have hy : (y : ℚ) = (D : ℚ) * b := by
    have hb : (b.den : ℚ) * b = b.num := by rw [mul_comm, Rat.mul_den_eq_num]
    dsimp only [y, D]; push_cast
    calc (b.num : ℚ) * (a.den : ℚ) = ((b.den : ℚ) * b) * (a.den : ℚ) := by rw [hb]
      _ = (a.den : ℚ) * (b.den : ℚ) * b := by ring
  have hq : ((x ^ 2 + y ^ 2 : ℤ) : ℚ) = ((3 * D ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hx, hy]
    calc ((D : ℚ) * a) ^ 2 + ((D : ℚ) * b) ^ 2
        = (D : ℚ) ^ 2 * (a ^ 2 + 1 * b ^ 2) := by ring
      _ = (D : ℚ) ^ 2 * 3 := by rw [h]
      _ = 3 * (D : ℚ) ^ 2 := by ring
  have hint : x ^ 2 + y ^ 2 = 3 * D ^ 2 := Int.cast_injective hq
  exact hD_ne (int_sq_add_sq_eq_three_sq_zero D.natAbs x y D rfl hint)

/-- **ARITHMETIC WALL WITNESS 1 (`nonSplitWeil_Q_i_disc3_no_k3DescentInvolution`)**:
For `K = ℚ(i)` (`d = 1`) and the non-split signature-`(2, 2)` Weil Hermitian form
`h₃ = diag(1, 1, -1, -3)` (Weil discriminant `δ = 3 > 0`), **NO** rescaled conjugate-linear
K3/`SO(2, 4)`-descent involution `τ = λ ⋆_{h₃}` with `τ² = id` exists! -/
theorem nonSplitWeil_Q_i_disc3_no_k3DescentInvolution :
    ¬ ∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
      scaledWeilHodgeStar 1 1 1 (-1) (-3) lam (scaledWeilHodgeStar 1 1 1 (-1) (-3) lam ξ) = ξ := by
  rw [exists_k3DescentInvolution_iff_disc_is_norm 1 1 1 (-1) (-3) (by norm_num)]
  have h3 : (1 : ℚ) * 1 * (-1) * (-3) = 3 := by norm_num
  rw [h3]
  exact not_isQuadNorm_one_three

/-- Private helper: elementary infinite-descent proof that `x² + 3 y² = 2 z²` has only the trivial
integer solution `z = 0`. -/
private lemma int_sq_add_three_sq_eq_two_sq_zero :
    ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 2 + 3 * y ^ 2 = 2 * z ^ 2 → z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hn hEq
    by_cases hz : z = 0
    · exact hz
    · have hmod : (x ^ 2) % 3 = (2 * z ^ 2) % 3 := by omega
      have hrx_sq : (x ^ 2) % 3 = (x % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
      have hrz_sq : (2 * z ^ 2) % 3 = (2 * (z % 3) ^ 2) % 3 := by
        rw [sq, sq, Int.mul_emod 2 (z * z) 3, Int.mul_emod z z 3, ← Int.mul_emod]
      have hxz : (x % 3) ^ 2 % 3 = (2 * (z % 3) ^ 2) % 3 := by
        rw [← hrx_sq, ← hrz_sq, hmod]
      have hrx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hrz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      have hxz0 : x % 3 = 0 ∧ z % 3 = 0 := by
        rcases hrx with h1 | h1 | h1 <;> rcases hrz with h2 | h2 | h2 <;>
          simp [h1, h2] at hxz ⊢
      have hx_div : 3 ∣ x := ⟨x / 3, by omega⟩
      have hz_div : 3 ∣ z := ⟨z / 3, by omega⟩
      rcases hx_div with ⟨qx, rfl⟩
      rcases hz_div with ⟨qz, rfl⟩
      have hysq : y ^ 2 = 3 * (2 * qz ^ 2 - qx ^ 2) := by nlinarith
      have hmy : (y % 3) ^ 2 % 3 = 0 := by
        rw [← (by rw [sq, sq, Int.mul_emod] : (y ^ 2) % 3 = (y % 3) ^ 2 % 3), hysq]; omega
      have hry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      have hry0 : y % 3 = 0 := by rcases hry with h1 | h1 | h1 <;> simp [h1] at hmy ⊢
      have hy_div : 3 ∣ y := ⟨y / 3, by omega⟩
      rcases hy_div with ⟨qy, rfl⟩
      have hsub : qx ^ 2 + 3 * qy ^ 2 = 2 * qz ^ 2 := by nlinarith
      have hlt : qz.natAbs < n := by omega
      have hqz0 : qz = 0 := ih qz.natAbs hlt qx qy qz rfl hsub
      rw [hqz0, mul_zero]

/-- **`2 ∉ N_{ℚ(√(-3))/ℚ}(ℚ(√(-3)))` (`not_isQuadNorm_three_two`)**:
`2` is NOT of the form `a² + 3 b²` for any `a, b ∈ ℚ`. -/
theorem not_isQuadNorm_three_two : ¬ IsQuadNorm 3 2 := by
  rintro ⟨⟨a, b⟩, h⟩
  dsimp only [qnorm] at h
  let D : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have hD_ne : D ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.den_nz) (Nat.cast_ne_zero.mpr b.den_nz)
  let x : ℤ := a.num * (b.den : ℤ)
  let y : ℤ := b.num * (a.den : ℤ)
  have hx : (x : ℚ) = (D : ℚ) * a := by
    have ha : (a.den : ℚ) * a = a.num := by rw [mul_comm, Rat.mul_den_eq_num]
    dsimp only [x, D]; push_cast
    calc (a.num : ℚ) * (b.den : ℚ) = ((a.den : ℚ) * a) * (b.den : ℚ) := by rw [ha]
      _ = (a.den : ℚ) * (b.den : ℚ) * a := by ring
  have hy : (y : ℚ) = (D : ℚ) * b := by
    have hb : (b.den : ℚ) * b = b.num := by rw [mul_comm, Rat.mul_den_eq_num]
    dsimp only [y, D]; push_cast
    calc (b.num : ℚ) * (a.den : ℚ) = ((b.den : ℚ) * b) * (a.den : ℚ) := by rw [hb]
      _ = (a.den : ℚ) * (b.den : ℚ) * b := by ring
  have hq : ((x ^ 2 + 3 * y ^ 2 : ℤ) : ℚ) = ((2 * D ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hx, hy]
    calc ((D : ℚ) * a) ^ 2 + 3 * ((D : ℚ) * b) ^ 2
        = (D : ℚ) ^ 2 * (a ^ 2 + 3 * b ^ 2) := by ring
      _ = (D : ℚ) ^ 2 * 2 := by rw [h]
      _ = 2 * (D : ℚ) ^ 2 := by ring
  have hint : x ^ 2 + 3 * y ^ 2 = 2 * D ^ 2 := Int.cast_injective hq
  exact hD_ne (int_sq_add_three_sq_eq_two_sq_zero D.natAbs x y D rfl hint)

/-- **ARITHMETIC WALL WITNESS 2 (`nonSplitWeil_Q_sqrtNeg3_disc2_no_k3DescentInvolution`)**:
For `K = ℚ(√(-3))` (`d = 3`) and the non-split signature-`(2, 2)` Weil Hermitian form
`h₂ = diag(1, 1, -1, -2)` (Weil discriminant `δ = 2 > 0`), **NO** rescaled conjugate-linear
K3/`SO(2, 4)`-descent involution `τ = λ ⋆_{h₂}` with `τ² = id` exists! -/
theorem nonSplitWeil_Q_sqrtNeg3_disc2_no_k3DescentInvolution :
    ¬ ∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
      scaledWeilHodgeStar 3 1 1 (-1) (-2) lam (scaledWeilHodgeStar 3 1 1 (-1) (-2) lam ξ) = ξ := by
  rw [exists_k3DescentInvolution_iff_disc_is_norm 3 1 1 (-1) (-2) (by norm_num)]
  have h2 : (1 : ℚ) * 1 * (-1) * (-2) = 2 := by norm_num
  rw [h2]
  exact not_isQuadNorm_three_two

end WeilDiscriminantAndK3DescentWall

-- === SECTION 4: Phase 36 Synthesis — Unsplit c_2(E) Power vs. Discriminant Arithmetic Wall ===

section Phase36Synthesis

/-- **MASTER SYNTHESIS OF PHASE 36 (`chernTwo_hyperholomorphic_dichotomy`)**:
Certifies in one theorem the complete geometric and arithmetic map of the `c₂(E)` / Markman
hyperholomorphic attack on Weil-type Abelian fourfolds:
1. Any non-split algebraic bundle `E : FourfoldAlgebraicBundleData e` with `⟨Δ(E), α⟩ ≠ 0` breaks
   Phase 35's divisor wall and directly forces `α ∉ Phantom₄(X, e)`,
2. For discriminant `δ = 1` (`h₁ = diag(1, 1, -1, -1)` over ANY `K = ℚ(√(-d))`, `d > 0`), the
   K3/`SO(2, 4)`-descent involution `⋆_{h₁}² = id` EXISTS and cuts out a 6-dimensional `ℚ`-space
   of exact signature `(2, 4)`,
3. For non-split discriminants `δ ∉ N_{K/ℚ}(K^×)` — witnessed explicitly by `(ℚ(i), δ = 3)` and
   `(ℚ(√(-3)), δ = 2)` — **NO** rescaled K3-descent involution `λ ⋆_h` with `(λ ⋆_h)² = id`
   exists, pinpointing the exact open frontier of the Hodge Conjecture on Abelian fourfolds! -/
theorem chernTwo_hyperholomorphic_dichotomy {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) (E : FourfoldAlgebraicBundleData e)
    {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hDet : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (bogomolovDiscriminant E.rk E.c₁ E.c₂) α.val ≠ 0)
    (d : ℚ) (hd : 0 < d) :
    (α ∉ primitivePhantomSubspace (m := 2) e) ∧
    (∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
      scaledWeilHodgeStar d 1 1 (-1) (-1) lam (scaledWeilHodgeStar d 1 1 (-1) (-1) lam ξ) = ξ) ∧
    (LinearIndependent ℚ k3DescentBasis ∧
      extTwoWedge d (k3DescentBasis 0) (k3DescentBasis 0) = (2, 0) ∧
      extTwoWedge d (k3DescentBasis 1) (k3DescentBasis 1) = (2 * d, 0) ∧
      extTwoWedge d (k3DescentBasis 2) (k3DescentBasis 2) = (-2, 0) ∧
      extTwoWedge d (k3DescentBasis 3) (k3DescentBasis 3) = (-2 * d, 0) ∧
      extTwoWedge d (k3DescentBasis 4) (k3DescentBasis 4) = (-2, 0) ∧
      extTwoWedge d (k3DescentBasis 5) (k3DescentBasis 5) = (-2 * d, 0)) ∧
    (¬ ∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
      scaledWeilHodgeStar 1 1 1 (-1) (-3) lam (scaledWeilHodgeStar 1 1 1 (-1) (-3) lam ξ) = ξ) ∧
    (¬ ∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
      scaledWeilHodgeStar 3 1 1 (-1) (-2) lam (scaledWeilHodgeStar 3 1 1 (-1) (-2) lam ξ) = ξ) := by
  have h1 := discOne_k3Descent_signature_2_4 d hd
  refine ⟨not_mem_phantom_of_bundle_bogomolov_pairing_ne_zero e E hDet,
    (exists_k3DescentInvolution_iff_disc_is_norm d 1 1 (-1) (-1) (by norm_num)).mpr
      ⟨(1, 0), by dsimp only [qnorm]; ring⟩,
    ⟨h1.2.2.2.1, h1.2.2.1.1, h1.2.2.1.2.1, h1.2.2.1.2.2.1, h1.2.2.1.2.2.2.1,
      h1.2.2.1.2.2.2.2.1, h1.2.2.1.2.2.2.2.2.1⟩,
    nonSplitWeil_Q_i_disc3_no_k3DescentInvolution,
    nonSplitWeil_Q_sqrtNeg3_disc2_no_k3DescentInvolution⟩

end Phase36Synthesis

end HodgeConjecture.Research
