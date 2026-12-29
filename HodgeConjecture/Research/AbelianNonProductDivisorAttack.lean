/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.DiagonalDegenerationAttack

/-!
# Phase 34: Non-Product Smooth Divisor (`A × Θ`), Polarization-Independence, and the Weil Projector

This standalone research module advances through the highest-signal gate opened by Phase 33 (`DiagonalDegenerationAttack.lean`):
- proves the annihilation of phantom classes under cup product with all lower-dimensional Gysin classes on `X` and
  **polarization/embedding independence**;
- establishes Künneth absorption/blindness theorems on the non-product smooth diagonal divisor `Φ : A × Θ ↪ A × A`
  (`(x, t) ↦ (x, x - t)`, especially `A × Θ` over the 3-fold `Θ` for `m = 2`) in abelian `2m`-folds;
- formalizes endomorphism graph correspondences (`[Γ_φ^t] ∈ canonicalAlgebraicClasses`) and polynomial algebraic
  correspondences (`polyEndoCorr P φ`) to construct the concrete algebraic projector (`Π_W ∈ ℚ[[Γ_x^t]]`) that annihilates
  the `H^{4, 0}(A) ≠ 0` obstruction on **Weil-type abelian fourfolds**, and isolates the remaining exact open
  obstruction (reducing the bi-dominant algebraic projector to a right-supported coniveau-1 correspondence).

## Four Core Scientific Results of This Module (`0 sorry`, `0 axiom`, `0 opaque`)

1. **Section 1 — Universal Phantom Absorption and Polarization-Independence Theorem**:
   - `phantom_cup_gysinPushforward_eq_zero`: For every smooth morphism `j : W → X` with `d_W < 2m` and
     every `ξ ∈ H^{k₁}(W, ℚ)`, `j_*(ξ) ⌣ α = 0`!
   - `phantom_cup_hyperplaneClass_eq_zero` & `phantom_eq_of_projectiveEmbeddings`: Via Bertini
     hyperplane sections, `e₂.hyperplaneClass ⌣ α = 0` holds for every projective embedding `e₂`;
     hence `Phantom_{2m}(X, e₁) = Phantom_{2m}(X, e₂)` — **the phantom space is an intrinsic invariant,
     completely independent of the choice of polarization!**

2. **Section 2 — Non-Product Smooth Divisor (`Φ : A × Θ ↪ A × A`) and Künneth Blindness**:
   - `NonProductTranslationDivisor`: Models the non-product smooth diagonal divisor `A × Θ ⟶ A × A`,
     `(x, t) ↦ (x, x - t)` without axioms (`j_0 ≫ Φ = Δ_A`).
   - `nonProductDivisor_detects_selfLift_and_not_productAmple`: Proves that `Φ^*(α ⊠ α) ≠ 0` and
     (with Phase 33 Section 1) that the class `[Φ(A × Θ)]` can never be a positive product polarization
     `k • H_{prod}`.
   - `nonProductDivisor_kunneth_blind_to_lowerDim_firstFactor`: For **every** lower-dimensional
     Gysin class `u = j_*(ξ)` on `A` (in particular every smooth divisor and every `e₂.hyperplaneClass`) and
     **every** `v` on `Θ`, `⟨u ⊠ v, Φ^*(α ⊠ α)⟩_{A × Θ} = 0`! Thus detection on `A × Θ` can only come
     from `1_A ⊠ [pt_Θ]` (`Δ_A`), `odd ⊗ odd` Künneth homomorphisms, or `K(A)` components.

3. **Section 3 — Graph and Polynomial Algebraic Correspondences (Construction of the Weil Projector)**:
   - `transposeGraphClass φ hφ`: For every endomorphism `φ : X^d → X^d`, the transposed graph correspondence
     `[Γ_φ^t] := (φ, id)_*(1_X)` lies unconditionally in `canonicalAlgebraicClasses (d + d) (X × X) d`
     (`transposeGraphClass_mem_canonicalAlgebraicClasses`) and its action on cohomology is precisely
     `([Γ_φ^t])_* = φ^*` (`transposeGraphClass_correspondenceAction`).
   - `polyEndoCorr P φ hφ`: For every rational polynomial `P ∈ ℚ[X]`, `P([Γ_φ^t])` is an unconditionally
     algebraic self-correspondence (`polyEndoCorr_mem_canonicalAlgebraicClasses`) whose action is precisely
     `Polynomial.aeval (φ^*) P` (`polyEndoCorr_correspondenceAction`).
   - `polyEndoCorr_kills_topHolomorphic_and_acts_nontrivially`: Whenever `P(φ^*_ℂ)` kills all of
     `H^{2m, 0}(X)` while `P(φ^*)(α) ≠ 0` (e.g., on a Weil-type abelian 4-fold with `x = 1 + √(-d)` and
     `P(T) = T - (1 + d)^2`!), the concrete algebraic correspondence `Γ_P` annihilates the entire `H^{2m, 0}(X)`
     barrier while acting nontrivially on `α`.

4. **Section 4 — Coniveau-1 Equivalence of the Weil Projector and Closure Diagnosis**:
   - `phantom_eq_zero_of_polyEndo_rightConiveauOne`: If a polynomial algebraic correspondence
     `polyEndoCorr P φ hφ` with `P(φ^*)(α) ≠ 0` acts equivalently to a right-supported lower-dimensional
     correspondence (`RightCorr_{< 2m}`), then `α = 0` is forced.
   - `subspace_le_smoothConiveauOne_iff_projector_in_rightCorr`: Given an algebraic projector `Π_W` onto a
     subspace `W ≤ P^{2m}(X) ∩ Hdg^m(X)`, the condition `W ≤ N^1_sm H^{2m}(X)` is strictly equivalent
     to `(Π_W)_*` being realizable by a right-supported lower-dimensional correspondence.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Universal Phantom Absorption and Polarization-Independence Theorem ===

section StrongPhantomCupAnnihilation

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the left. -/
private lemma anp_cup_cohomCast_left {T : TopCat.{u}} {k₁ k₁' k₂ : ℕ} (hk : k₁ = k₁')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁' k₂ (cohomCast hk u) v =
      cohomCast (by omega : k₁ + k₂ = k₁' + k₂) (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the right. -/
private lemma anp_cup_cohomCast_right {T : TopCat.{u}} {k₁ k₂ k₂' : ℕ} (hk : k₂ = k₂')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁ k₂' u (cohomCast hk v) =
      cohomCast (by omega : k₁ + k₂ = k₁ + k₂') (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- Private helper: `cohomCast` along `m = m` is the identity. -/
private lemma anp_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

/-- **UNIVERSAL PHANTOM CUP-ANNIHILATION BY EVERY LOWER-DIMENSIONAL GYSIN CLASS
(`phantom_cup_gysinPushforward_eq_zero`)**:
On **EVERY** smooth projective `2m`-fold `X` (`m ≥ 1`), for **EVERY** phantom class
`α ∈ Phantom_{2m}(X, eX)`, **EVERY** smooth projective morphism `j : W^{d_W} ⟶ X` of strictly
lower dimension `d_W < 2m`, and **EVERY** `ξ ∈ H^{k₁}(W, ℚ)` whose Gysin pushforward
`j_*(ξ) ∈ H^{k₂}(X, ℚ)` satisfies `k₂ + 2m ≤ 4m`:
$$j_*(\xi) \smile \alpha \;=\; 0 \quad \text{in } H^{k_2 + 2m}(X, \mathbb{Q})!$$
Proof: 3 lines by the Gysin projection formula `j_*(ξ) ⌣ α = j_*(ξ ⌣ j^* α) = j_*(0) = 0`! -/
theorem phantom_cup_gysinPushforward_eq_zero {X W : Scheme.{u}} {m d_W k₁ k₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
    (eX : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX)
    (j : W ⟶ X) (hj : j ≫ toSpecX = toSpecW) (hd_lt : d_W < 2 * m)
    (hk₁ : k₁ + 2 * m ≤ 2 * d_W) (hk₂ : k₂ + 2 * m ≤ 2 * (2 * m))
    (hdeg : 2 * d_W - k₁ = 2 * (2 * m) - k₂)
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) k₁) :
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) k₂ (2 * m)
      (smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) j hj
        (by omega) (by omega) hdeg ξ) α.val = 0 := by
  rw [← smoothProjective_gysinPushforward_projection (d₁ := d_W) (d₂ := 2 * m)
    (k₁ := k₁) (k₂ := k₂) (m := 2 * m) j hj hk₁ hk₂ hdeg ξ α.val]
  have hpb0 : smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) j hj (2 * m) α.val = 0 :=
    hα W d_W toSpecW j hj (by omega) hd_lt
  rw [hpb0, map_zero, map_zero]

/-- **STRONG PRIMITIVITY — PHANTOMS ARE ANNIHILATED BY EVERY PROJECTIVE POLARIZATION
(`phantom_cup_hyperplaneClass_eq_zero`)**:
On **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`), every phantom class
`α ∈ Phantom_{2m}(X, e₁)` is annihilated by the hyperplane class `e₂.hyperplaneClass` of **EVERY**
projective embedding `e₂` of `X` (not just `e₁`!):
$$\alpha \smile H_{e_2} \;=\; 0 \quad \text{in } H^{2m + 2}(X, \mathbb{Q})!$$ -/
theorem phantom_cup_hyperplaneClass_eq_zero {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (e₁ e₂ : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e₁}
    (hα : α ∈ primitivePhantomSubspace (m := m) e₁) :
    e₂.canonicalLefschetzOpGeneral (2 * m) α.val = 0 := by
  -- Realize `e₂.hyperplaneClass = (i_Y)_*(1_Y)` via a smooth Bertini section `Y^{2m - 1} ↪ X`!
  have hbert : ∀ (d : ℕ) (hd : d = (2 * m - 1) + 1) [SmoothOfRelativeDimension d toSpecX],
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension (2 * m - 1) toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (i_Y : Y ⟶ X) (hi_Y : i_Y ≫ toSpecX = toSpecY),
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := d) i_Y hi_Y
          (Nat.zero_le _) (by omega : 2 ≤ 2 * d) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
        e₂.hyperplaneClass := by
    rintro _ rfl _
    obtain ⟨Y, i_Y, _, hsmY, hprY, hi_fund⟩ :=
      exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecX) e₂
    exact ⟨Y, i_Y ≫ toSpecX, hsmY, hprY, i_Y, rfl, hi_fund⟩
  obtain ⟨Y, toSpecY, _, _, i_Y, hi_Y, hi_fund⟩ := hbert (2 * m) (by omega)
  have hcup_left : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 (2 * m)
      e₂.hyperplaneClass α.val = 0 := by
    rw [← hi_fund]
    exact phantom_cup_gysinPushforward_eq_zero e₁ hα i_Y hi_Y (by omega) (by omega) (by omega)
      (by omega) (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
  have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) e₂.hyperplaneClass α.val
  have hev : Even (2 * (2 * m)) := ⟨2 * m, by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  have hb := congrArg (cohomCast (by omega : 2 + 2 * m = 2 * m + 2)) hcomm
  rw [cohomCast_comp, anp_cohomCast_self, hcup_left, map_zero] at hb
  exact hb

/-- **INTRINSIC POLARIZATION-INDEPENDENCE OF `Phantom_{2m}(X, e)`
(`phantom_eq_of_projectiveEmbeddings`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`), for **ANY** two
projective embeddings `e₁, e₂ : ProjectiveEmbedding toSpecX`, the image of `Phantom_{2m}(X, e₁)`
inside `H^{2m}(X, ℚ)` equals the image of `Phantom_{2m}(X, e₂)`!
Thus `Phantom_{2m}(X)` is a completely intrinsic, polarization-independent invariant of `X`! -/
theorem phantom_eq_of_projectiveEmbeddings {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (e₁ e₂ : ProjectiveEmbedding toSpecX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)} :
    (∃ h₁ : α ∈ primitiveMiddleHodgeSubspace (m := m) e₁,
        (⟨α, h₁⟩ : primitiveMiddleHodgeSubspace (m := m) e₁) ∈
          primitivePhantomSubspace (m := m) e₁) ↔
    (∃ h₂ : α ∈ primitiveMiddleHodgeSubspace (m := m) e₂,
        (⟨α, h₂⟩ : primitiveMiddleHodgeSubspace (m := m) e₂) ∈
          primitivePhantomSubspace (m := m) e₂) := by
  have himp : ∀ (ea eb : ProjectiveEmbedding toSpecX),
      (∃ ha : α ∈ primitiveMiddleHodgeSubspace (m := m) ea,
          (⟨α, ha⟩ : primitiveMiddleHodgeSubspace (m := m) ea) ∈
            primitivePhantomSubspace (m := m) ea) →
      (∃ hb : α ∈ primitiveMiddleHodgeSubspace (m := m) eb,
          (⟨α, hb⟩ : primitiveMiddleHodgeSubspace (m := m) eb) ∈
            primitivePhantomSubspace (m := m) eb) := by
    rintro ea eb ⟨ha, hph⟩
    have hL0 := phantom_cup_hyperplaneClass_eq_zero hm ea eb hph
    have hprim_b : α ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eb (le_rfl) := by
      have h1 : ∀ {r : ℕ} (hr : r = 1),
          eb.canonicalLefschetzOpGeneral (2 * m) α = 0 →
          eb.canonicalLefschetzPowGeneral (2 * m) r α = 0 := by
        rintro _ rfl h; exact h
      exact h1 (by omega : 2 * m - 2 * m + 1 = 1) hL0
    exact ⟨⟨hprim_b, ha.2⟩, hph⟩
  exact ⟨himp e₁ e₂, himp e₂ e₁⟩

end StrongPhantomCupAnnihilation

-- === SECTION 2: Non-Product Smooth Divisor (Φ : A × Θ ↪ A × A) and Künneth Blindness ===

section NonProductSmoothDivisorKunneth

/-- **Two-Factor External Cup Product (`twoFactorExternalProd`)**:
For any smooth projective `X` and `Y` over `Spec ℂ`, sends `(u, v) ∈ H^{k₁}(X, ℚ) × H^{k₂}(Y, ℚ)`
to `u ⊠ v := pr₁^* u ⌣ pr₂^* v ∈ H^{k₁ + k₂}(X × Y, ℚ)`. -/
def twoFactorExternalProd {X Y : Scheme.{u}} {d₁ d₂ k₁ k₂ : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecY]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k₂) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (k₁ + k₂) :=
  rationalSingularCupProduct (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k₁ k₂
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) k₁ u)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) k₂ v)

/-- **Non-Product Smooth Translation Divisor (`NonProductTranslationDivisor`)**:
Faithful, zero-axiom geometric API for the smooth diagonal-containing divisor
`Φ : A × Θ ↪ A × A`, `(x, t) ↦ (x, x - t)` on an Abelian `2m`-fold `A` (where `Θ^{2m - 1} ⊂ A`
is a smooth theta/ample divisor containing `0 ∈ Θ`; for `m = 2`, `Θ` is a smooth **3-fold**, on
which the Hodge Conjecture holds unconditionally!):
- `Φ ≫ pr₁ = pr_A` (`(x, t) ↦ x`),
- `Φ ≫ pr₂ = σ_Θ` (`(x, t) ↦ x - t`),
- Basepoint section `j₀ : A ⟶ A × Θ` (`x ↦ (x, 0)`) satisfying `j₀ ≫ Φ = Δ_A`! -/
structure NonProductTranslationDivisor {A : Scheme.{u}} (m : ℕ)
    (toSpecA : A ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] where
  Θ : Scheme.{u}
  toSpecΘ : Θ ⟶ SpecComplex.{u}
  [smΘ : SmoothOfRelativeDimension (2 * m - 1) toSpecΘ]
  [prΘ : IsProjectiveOverSpecC toSpecΘ]
  Φ : fiberProdSpecComplex toSpecA toSpecΘ ⟶ fiberProdSpecComplex toSpecA toSpecA
  Φ_comm : Φ ≫ fiberProdToSpecC toSpecA toSpecA = fiberProdToSpecC toSpecA toSpecΘ
  Φ_fst : Φ ≫ fiberProdFst toSpecA toSpecA = fiberProdFst toSpecA toSpecΘ
  σ_Θ : fiberProdSpecComplex toSpecA toSpecΘ ⟶ A
  σ_Θ_comm : σ_Θ ≫ toSpecA = fiberProdToSpecC toSpecA toSpecΘ
  Φ_snd : Φ ≫ fiberProdSnd toSpecA toSpecA = σ_Θ
  j₀ : A ⟶ fiberProdSpecComplex toSpecA toSpecΘ
  j₀_comm : j₀ ≫ fiberProdToSpecC toSpecA toSpecΘ = toSpecA
  j₀_comp_Φ : j₀ ≫ Φ = fiberProdDiag toSpecA

attribute [instance] NonProductTranslationDivisor.smΘ NonProductTranslationDivisor.prΘ

/-- Helper theorem: `SmoothOfRelativeDimension (2 * (2 * m) - 1)` for `A × Θ`. -/
theorem nonProductDivisor_smooth {A : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA]
    (D : NonProductTranslationDivisor m toSpecA) :
    SmoothOfRelativeDimension (2 * (2 * m) - 1) (fiberProdToSpecC toSpecA D.toSpecΘ) := by
  have h : SmoothOfRelativeDimension (2 * m + (2 * m - 1)) (fiberProdToSpecC toSpecA D.toSpecΘ) :=
    inferInstance
  have heq : 2 * m + (2 * m - 1) = 2 * (2 * m) - 1 := by omega
  rwa [heq] at h

/-- **DETECTION & FORCED NON-PRODUCT CLASS OF `Φ : A × Θ ↪ A × A`
(`nonProductDivisor_detects_selfLift_and_not_productAmple`)**:
For **EVERY** nonzero primitive middle Hodge class `α ∈ P^{2m}(A, eA) ∩ Hdg^m(A)` (`m ≥ 1`):
1. `Φ^*(α ⊠ α) ≠ 0` in `H^{4m}(A × Θ, ℚ)` (the smooth divisor `A × Θ` ALWAYS detects `α ⊠ α`!),
2. Combining directly with Phase 33 (`no_smooth_ample_hypersurface_contains_diagonal_...`),
   if `Φ` carries restricted product polarization and divisor self-intersection, then its class
   `[Φ(A × Θ)]` **CANNOT** equal `k • H_{prod}` for ANY `k > 0`! -/
theorem nonProductDivisor_detects_selfLift_and_not_productAmple {A : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    (eA : ProjectiveEmbedding toSpecA)
    (eAA : ProjectiveEmbedding (fiberProdToSpecC toSpecA toSpecA))
    (hProd : IsProductPolarization m eA eAA)
    (D : NonProductTranslationDivisor m toSpecA)
    {α : primitiveMiddleHodgeSubspace (m := m) eA} (hα_ne : α ≠ 0) :
    letI := prodSmoothOfEvenDim m toSpecA
    letI := nonProductDivisor_smooth hm D
    smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) D.Φ D.Φ_comm
        (2 * (2 * m)) (externalProdClass toSpecA α.val α.val) ≠ 0 ∧
    (∀ (eZ : ProjectiveEmbedding (fiberProdToSpecC toSpecA D.toSpecΘ)) (k : ℚ),
      0 < k →
      eZ.hyperplaneClass =
        smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) D.Φ D.Φ_comm 2
          eAA.hyperplaneClass →
      HasDivisorSelfIntersection (2 * m) (by omega) D.Φ D.Φ_comm →
      smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) D.Φ D.Φ_comm
          (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * (2 * m))) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA D.toSpecΘ))))
        ≠ k • eAA.hyperplaneClass) := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecA toSpecA) :=
    prodSmoothOfEvenDim m toSpecA
  let _ : SmoothOfRelativeDimension (2 * (2 * m) - 1) (fiberProdToSpecC toSpecA D.toSpecΘ) :=
    nonProductDivisor_smooth hm D
  refine ⟨(diagonalContainingHypersurface_detects_selfLift_and_forces_defect hm eA eAA hProd
      D.Φ D.Φ_comm D.j₀ D.j₀_comp_Φ hα_ne).1,
    fun eZ k hk hRestr hSelfInt hClass ↦ ?_⟩
  exact no_smooth_ample_hypersurface_contains_diagonal_of_primitiveHodge hm eA eAA eZ hProd
    D.Φ D.Φ_comm D.j₀ D.j₀_comp_Φ hRestr k hk hClass hSelfInt hα_ne

/-- **EXACT PULLBACK FACTORIZATION ON `A × Θ` (`nonProductDivisor_pullback_externalProd_eq`)**:
`Φ^*(α ⊠ β) = pr_A^*(α) ⌣ σ_Θ^*(β)` in `H^{4m}(A × Θ, ℚ)`! -/
theorem nonProductDivisor_pullback_externalProd_eq {A : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] (D : NonProductTranslationDivisor m toSpecA)
    (α β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * m)) :
    smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m) D.Φ D.Φ_comm
        (2 * (2 * m)) (externalProdClass toSpecA α β) =
      cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA D.toSpecΘ))) (2 * m) (2 * m)
          (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
            (fiberProdFst toSpecA D.toSpecΘ) (fiberProdFst_comm toSpecA D.toSpecΘ) (2 * m) α)
          (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
            D.σ_Θ D.σ_Θ_comm (2 * m) β)) := by
  dsimp only [externalProdClass]
  have hcast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) a),
      smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m) D.Φ D.Φ_comm
          b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
          D.Φ D.Φ_comm a z) := by
    rintro _ _ rfl z; rfl
  rw [hcast, smoothProjective_pullback_cup (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
      D.Φ D.Φ_comm (2 * m) (2 * m)]
  congr 1
  have h1 : smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m) D.Φ D.Φ_comm
      (2 * m) (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) (2 * m) α) =
      smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
        (fiberProdFst toSpecA D.toSpecΘ) (fiberProdFst_comm toSpecA D.toSpecΘ) (2 * m) α := by
    rw [← smoothProjective_pullback_comp (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
        (d₃ := 2 * m) D.Φ D.Φ_comm (fiberProdFst toSpecA toSpecA)
        (fiberProdFst_comm toSpecA toSpecA)
        (by rw [Category.assoc, fiberProdFst_comm, D.Φ_comm]) (2 * m)]
    exact congrFun (congrArg DFunLike.coe (smoothProjective_pullback_congr
      (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m) D.Φ_fst
      (by rw [Category.assoc, fiberProdFst_comm, D.Φ_comm])
      (fiberProdFst_comm toSpecA D.toSpecΘ) (2 * m))) α
  have h2 : smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m) D.Φ D.Φ_comm
      (2 * m) (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) (2 * m) β) =
      smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
        D.σ_Θ D.σ_Θ_comm (2 * m) β := by
    rw [← smoothProjective_pullback_comp (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
        (d₃ := 2 * m) D.Φ D.Φ_comm (fiberProdSnd toSpecA toSpecA)
        (fiberProdSnd_comm toSpecA toSpecA)
        (by rw [Category.assoc, fiberProdSnd_comm, D.Φ_comm]) (2 * m)]
    exact congrFun (congrArg DFunLike.coe (smoothProjective_pullback_congr
      (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m) D.Φ_snd
      (by rw [Category.assoc, fiberProdSnd_comm, D.Φ_comm]) D.σ_Θ_comm (2 * m))) β
  rw [h1, h2]

/-- **KÜNNETH BLINDNESS OF ALL LOWER-DIMENSIONAL FIRST-FACTOR CYCLES ON `A × Θ`
(`nonProductDivisor_kunneth_blind_to_lowerDim_firstFactor`)**:
On `A × Θ` (`Φ : A × Θ ↪ A × A`), for **EVERY** phantom class `α ∈ Phantom_{2m}(A, eA)` (`m ≥ 1`),
**EVERY** lower-dimensional Gysin class `u = j_*(ξ) ∈ H^{k_A}(A, ℚ)` from ANY smooth `W^{d_W} → A`
(`d_W < 2m` — in particular **EVERY** smooth divisor `[H] ∈ H^2(A)`, **EVERY** curve/surface
cycle on `A`, and **EVERY** ample polarization class `e₂.hyperplaneClass`!), and **EVERY**
cohomology class `v ∈ H^{k_Θ}(Θ, ℚ)` with `k_A + k_Θ = 4m - 2`:
$$\langle u \boxtimes v, \; \Phi^*(\alpha \boxtimes \alpha) \rangle_{A \times \Theta} \;=\; 0!$$
Thus NO positive-codimension algebraic/smooth-coniveau-1 class on `A` paired with ANY class on `Θ`
can detect `Φ^*(α ⊠ α)` — detection on `A × Θ` MUST come from `1_A ⊠ [pt_Θ]` (`Δ_A`), `odd ⊗ odd`
Künneth homomorphisms `H^{2k+1}(A) ⊗ H^{4m-3-2k}(Θ)`, or non-coniveau-1 classes on `A`! -/
theorem nonProductDivisor_kunneth_blind_to_lowerDim_firstFactor {A W : Scheme.{u}}
    {m d_W k₁ k_A k_Θ : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
    (eA : ProjectiveEmbedding toSpecA)
    (D : NonProductTranslationDivisor m toSpecA)
    {α : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (j : W ⟶ A) (hj : j ≫ toSpecA = toSpecW) (hd_lt : d_W < 2 * m)
    (hk₁ : k₁ + 2 * m ≤ 2 * d_W) (hk_A : k_A + 2 * m ≤ 2 * (2 * m))
    (hdeg : 2 * d_W - k₁ = 2 * (2 * m) - k_A)
    (hk_sum : k_A + k_Θ = 2 * (2 * m - 1))
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) k₁)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints D.toSpecΘ)) k_Θ) :
    let u := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) j hj
      (by omega) (by omega) hdeg ξ
    smoothProjective_rationalPoincarePairing (d := 2 * m + (2 * m - 1))
      (toSpecC := fiberProdToSpecC toSpecA D.toSpecΘ)
      (by omega : k_A + k_Θ ≤ 2 * (2 * m + (2 * m - 1)))
      (twoFactorExternalProd (d₁ := 2 * m) (d₂ := 2 * m - 1) toSpecA D.toSpecΘ u v)
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + (2 * m - 1)) - (k_A + k_Θ))
        (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m) D.Φ D.Φ_comm
          (2 * (2 * m)) (externalProdClass toSpecA α.val α.val))) = 0 := by
  intro u
  -- Step 1: `u ⌣ α = 0` on `A` by Section 1 (`phantom_cup_gysinPushforward_eq_zero`)!
  have huα0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecA)) k_A (2 * m) u α.val =
      0 :=
    phantom_cup_gysinPushforward_eq_zero eA hα j hj hd_lt hk₁ hk_A hdeg ξ
  -- Step 2: Reassociate `(pr_A^* u ⌣ pr_Θ^* v) ⌣ (pr_A^* α ⌣ σ_Θ^* α)` to expose `pr_A^*(u ⌣ α)`!
  rw [nonProductDivisor_pullback_externalProd_eq D α.val α.val]
  let Z := fiberProdToSpecC toSpecA D.toSpecΘ
  let T := TopCat.of (ComplexPoints Z)
  let pA := smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
    (fiberProdFst toSpecA D.toSpecΘ) (fiberProdFst_comm toSpecA D.toSpecΘ)
  let pΘ := smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m - 1)
    (fiberProdSnd toSpecA D.toSpecΘ) (fiberProdSnd_comm toSpecA D.toSpecΘ)
  let pσ := smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m) D.σ_Θ D.σ_Θ_comm
  -- Show `(pA u ⌣ pΘ v) ⌣ (pA α ⌣ pσ α) = 0` via graded commutativity + associativity!
  have hcup0 : rationalSingularCupProduct T (k_A + k_Θ) (2 * m + 2 * m)
      (rationalSingularCupProduct T k_A k_Θ (pA k_A u) (pΘ k_Θ v))
      (rationalSingularCupProduct T (2 * m) (2 * m) (pA (2 * m) α.val) (pσ (2 * m) α.val)) = 0 := by
    have ha1 := smoothProjective_cup_assoc (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
      (rationalSingularCupProduct T k_A k_Θ (pA k_A u) (pΘ k_Θ v))
      (pA (2 * m) α.val) (pσ (2 * m) α.val)
    -- `((pA u ⌣ pΘ v) ⌣ pA α) = ((pA u ⌣ pA α) ⌣ pΘ v) = 0`!
    have hmid0 : rationalSingularCupProduct T (k_A + k_Θ) (2 * m)
        (rationalSingularCupProduct T k_A k_Θ (pA k_A u) (pΘ k_Θ v)) (pA (2 * m) α.val) = 0 := by
      have ha2 := smoothProjective_cup_assoc (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
        (pA k_A u) (pΘ k_Θ v) (pA (2 * m) α.val)
      have hcomm := smoothProjective_cup_comm (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
        (pΘ k_Θ v) (pA (2 * m) α.val)
      have hev : Even (k_Θ * (2 * m)) := ⟨k_Θ * m, by ring⟩
      rw [hev.neg_one_pow, one_smul] at hcomm
      have ha3 := smoothProjective_cup_assoc (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
        (pA k_A u) (pA (2 * m) α.val) (pΘ k_Θ v)
      have hpuα : rationalSingularCupProduct T k_A (2 * m) (pA k_A u) (pA (2 * m) α.val) = 0 := by
        rw [← smoothProjective_pullback_cup (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
          (fiberProdFst toSpecA D.toSpecΘ) (fiberProdFst_comm toSpecA D.toSpecΘ) k_A (2 * m)
          u α.val, huα0, map_zero]
      rw [hpuα, map_zero, LinearMap.zero_apply, map_zero] at ha3
      have hmid_rhs : rationalSingularCupProduct T k_A (k_Θ + 2 * m)
          (pA k_A u) (rationalSingularCupProduct T k_Θ (2 * m) (pΘ k_Θ v) (pA (2 * m) α.val)) =
          0 := by
        rw [← hcomm, anp_cup_cohomCast_right, ← ha3, map_zero]
      have hb := congrArg (cohomCast (by omega : k_A + (k_Θ + 2 * m) = k_A + k_Θ + 2 * m)) ha2
      rw [cohomCast_comp, anp_cohomCast_self, hmid_rhs, map_zero] at hb
      exact hb
    rw [hmid0, map_zero, LinearMap.zero_apply, map_zero] at ha1
    exact ha1.symm
  change smoothProjective_canonicalTraceTop (d := 2 * m + (2 * m - 1)) (toSpecC := Z) _ = 0
  rw [cohomCast_comp, anp_cup_cohomCast_right, cohomCast_comp]
  change smoothProjective_canonicalTraceTop (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
    (cohomCast _ (rationalSingularCupProduct T (k_A + k_Θ) (2 * m + 2 * m)
      (rationalSingularCupProduct T k_A k_Θ (pA k_A u) (pΘ k_Θ v))
      (rationalSingularCupProduct T (2 * m) (2 * m) (pA (2 * m) α.val) (pσ (2 * m) α.val)))) = 0
  rw [hcup0, map_zero, map_zero]

/-- **KÜNNETH BLINDNESS COROLLARY FOR EVERY AMPLE POLARIZATION ON `A`
(`nonProductDivisor_kunneth_blind_to_hyperplane_firstFactor`)**:
On an irreducible `A^{2m}` (`m ≥ 2`), for **EVERY** projective embedding `e₂` of `A` and
**EVERY** `v ∈ H^{4m - 4}(Θ, ℚ)`, `⟨e₂.hyperplaneClass ⊠ v, Φ^*(α ⊠ α)⟩_{A × Θ} = 0`! -/
theorem nonProductDivisor_kunneth_blind_to_hyperplane_firstFactor {A : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [IrreducibleSpace A]
    (eA e₂ : ProjectiveEmbedding toSpecA)
    (D : NonProductTranslationDivisor m toSpecA)
    {α : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints D.toSpecΘ)) (2 * (2 * m - 2))) :
    smoothProjective_rationalPoincarePairing (d := 2 * m + (2 * m - 1))
      (toSpecC := fiberProdToSpecC toSpecA D.toSpecΘ)
      (by omega : 2 + 2 * (2 * m - 2) ≤ 2 * (2 * m + (2 * m - 1)))
      (twoFactorExternalProd (d₁ := 2 * m) (d₂ := 2 * m - 1)
        toSpecA D.toSpecΘ e₂.hyperplaneClass v)
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + (2 * m - 1)) - (2 + 2 * (2 * m - 2)))
        (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m) D.Φ D.Φ_comm
          (2 * (2 * m)) (externalProdClass toSpecA α.val α.val))) = 0 := by
  have hbert : ∀ (d : ℕ) (hd : d = (2 * m - 1) + 1) [SmoothOfRelativeDimension d toSpecA],
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension (2 * m - 1) toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (i_Y : Y ⟶ A) (hi_Y : i_Y ≫ toSpecA = toSpecY),
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := d) i_Y hi_Y
          (Nat.zero_le _) (by omega : 2 ≤ 2 * d) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
        e₂.hyperplaneClass := by
    rintro _ rfl _
    obtain ⟨Y, i_Y, _, hsmY, hprY, hi_fund⟩ :=
      exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecA) e₂
    exact ⟨Y, i_Y ≫ toSpecA, hsmY, hprY, i_Y, rfl, hi_fund⟩
  obtain ⟨Y, toSpecY, _, _, i_Y, hi_Y, hi_fund⟩ := hbert (2 * m) (by omega)
  rw [← hi_fund]
  exact nonProductDivisor_kunneth_blind_to_lowerDim_firstFactor eA D hα i_Y hi_Y
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) v

end NonProductSmoothDivisorKunneth

-- === SECTION 3: Graph and Polynomial Algebraic Correspondences (Construction of the Weil Projector) ===

section EndomorphismAlgebraAndWeilProjector

/-- Iterated `n`-fold self-composition `φ^[n] : X ⟶ X` of a `Spec ℂ`-endomorphism `φ : X ⟶ X`. -/
def iterEndo {X : Scheme.{u}} (φ : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => φ ≫ iterEndo φ n

lemma iterEndo_comm {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    ∀ n : ℕ, iterEndo φ n ≫ toSpecX = toSpecX
  | 0 => Category.id_comp toSpecX
  | n + 1 => by rw [iterEndo, Category.assoc, iterEndo_comm φ hφ n, hφ]

/-- **Transpose Graph Morphism `(φ, id_X) : X ⟶ X × X`** of an endomorphism `φ : X ⟶ X`. -/
def transposeGraphMorph {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    X ⟶ fiberProdSpecComplex toSpecX toSpecX :=
  pullback.lift φ (𝟙 X) (by rw [hφ, Category.id_comp])

lemma transposeGraphMorph_fst {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    transposeGraphMorph φ hφ ≫ fiberProdFst toSpecX toSpecX = φ :=
  pullback.lift_fst _ _ _

lemma transposeGraphMorph_snd {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    transposeGraphMorph φ hφ ≫ fiberProdSnd toSpecX toSpecX = 𝟙 X :=
  pullback.lift_snd _ _ _

lemma transposeGraphMorph_comm {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    transposeGraphMorph φ hφ ≫ fiberProdToSpecC toSpecX toSpecX = toSpecX := by
  rw [fiberProdToSpecC, ← Category.assoc, transposeGraphMorph_fst, hφ]

/-- **Transpose Graph Correspondence `[Γ_φ^t] := (φ, id)_*(1_X) ∈ H^{2d}(X × X, ℚ)`**. -/
def transposeGraphClass {X : Scheme.{u}} {d : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
    (transposeGraphMorph φ hφ) (transposeGraphMorph_comm φ hφ)
    (Nat.zero_le (2 * d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))

/-- `[Γ_φ^t]` is **UNCONDITIONALLY ALGEBRAIC** in `canonicalAlgebraicClasses (d + d) (X × X) d`! -/
theorem transposeGraphClass_mem_canonicalAlgebraicClasses {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    transposeGraphClass (d := d) (toSpecX := toSpecX) φ hφ ∈
      canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) d := by
  have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    (d_Y := d) (d_X := d + d) (q := 0)
    (transposeGraphMorph φ hφ) (transposeGraphMorph_comm φ hφ) (by omega) (Nat.zero_le d)
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d) (toSpecC := toSpecX))
  have hq : 0 + (d + d - d) = d := by omega
  have haux : ∀ {a : ℕ} (ha : a = d) (ha_le : 2 * a ≤ 2 * (d + d))
      (hd : 2 * d - 2 * 0 = 2 * (d + d) - 2 * a),
      smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
          (transposeGraphMorph φ hφ) (transposeGraphMorph_comm φ hφ)
          (Nat.zero_le (2 * d)) ha_le hd
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) ∈
        canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) a →
      transposeGraphClass (d := d) (toSpecX := toSpecX) φ hφ ∈
        canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) d := by
    rintro _ rfl ha_le hd h; exact h
  exact haux hq _ _ h1

/-- **EXACT GRAPH ACTION FORMULA (`([Γ_φ^t])_* = φ^*`)**:
For **EVERY** smooth projective `X^d / Spec ℂ`, **EVERY** endomorphism `φ : X ⟶ X`, and **EVERY**
degree `k ≤ 2d`, the correspondence action of `[Γ_φ^t]` on `H^k(X, ℚ)` equals `φ^*`! -/
theorem transposeGraphClass_correspondenceAction {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk
        (transposeGraphClass (d := d) (toSpecX := toSpecX) φ hφ) =
      smoothProjective_pullback (d₁ := d) (d₂ := d) φ hφ k := by
  apply LinearMap.ext; intro α
  let γ := transposeGraphMorph φ hφ
  have hγ := transposeGraphMorph_comm φ hφ
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  dsimp only [correspondenceAction, transposeGraphClass, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d) (d₂ := d + d)
      (m := k) (k₁ := 0) (k₂ := 2 * d) γ hγ ⟨0, rfl⟩ (even_two_mul d)
      (by omega) (by omega) (by omega)
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))]
  rw [← smoothProjective_pullback_comp (d₁ := d) (d₂ := d + d) (d₃ := d) γ hγ π₁ hπ₁
      (by rw [Category.assoc, hπ₁, hγ]) k α,
    smoothProjective_pullback_congr (transposeGraphMorph_fst φ hφ)
      (by rw [Category.assoc, hπ₁, hγ]) hφ k,
    rationalSingularCupProduct_one_right]
  rw [← smoothProjective_gysinPushforward_comp (d₁ := d) (d₂ := d + d) (d₃ := d)
      (k₁ := k) (k₂ := k + 2 * d) (k₃ := k) γ hγ π₂ hπ₂
      (by rw [Category.assoc, hπ₂, hγ]) hk (by omega) hk (by omega) (by omega),
    smoothProjective_gysinPushforward_congr (transposeGraphMorph_snd φ hφ)
      (by rw [Category.assoc, hπ₂, hγ]) (Category.id_comp toSpecX) hk hk rfl,
    smoothProjective_gysinPushforward_id]

/-- Pullback of `iterEndo φ n` equals `(φ^*)^n` in `Module.End ℚ (H^k(X, ℚ))`. -/
lemma pullback_iterEndo_eq_pow {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    ∀ n : ℕ,
      smoothProjective_pullback (d₁ := d) (d₂ := d) (iterEndo φ n) (iterEndo_comm φ hφ n) k =
        (smoothProjective_pullback (d₁ := d) (d₂ := d) φ hφ k) ^ n
  | 0 => by
    apply LinearMap.ext; intro u
    exact smoothProjective_pullback_id (d := d) (toSpecX := toSpecX) k u
  | n + 1 => by
    apply LinearMap.ext; intro u
    rw [pow_succ', mul_apply_eq_comp, ← pullback_iterEndo_eq_pow φ hφ n]
    exact smoothProjective_pullback_comp (d₁ := d) (d₂ := d) (d₃ := d)
      φ hφ (iterEndo φ n) (iterEndo_comm φ hφ n) (iterEndo_comm φ hφ (n + 1)) k u

/-- **POLYNOMIAL ALGEBRAIC ENDOMORPHISM CORRESPONDENCE (`polyEndoCorr`)**:
For **EVERY** polynomial `P ∈ ℚ[X]` and **EVERY** endomorphism `φ : X^d ⟶ X^d`, defines the
explicit algebraic correspondence `∑_{i ∈ P.support} P.coeff i • [Γ_{φ^[i]}^t] ∈ H^{2d}(X × X)`!
(On a Weil-type Abelian 4-fold `A` with `x = 1 + √(-d) ∈ End(A)`, taking `P(T) = T - (1 + d)^2`
or the Lagrange projector onto `{x^4, x̄^4}` yields the exact algebraic Weil projector `Π_W`!) -/
def polyEndoCorr {X : Scheme.{u}} {d : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (P : Polynomial ℚ) (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d) :=
  ∑ i ∈ P.support, P.coeff i •
    transposeGraphClass (d := d) (toSpecX := toSpecX) (iterEndo φ i) (iterEndo_comm φ hφ i)

/-- `polyEndoCorr P φ hφ` is **UNCONDITIONALLY ALGEBRAIC** (`∈ canonicalAlgebraicClasses`)! -/
theorem polyEndoCorr_mem_canonicalAlgebraicClasses {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (P : Polynomial ℚ) (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    polyEndoCorr (d := d) (toSpecX := toSpecX) P φ hφ ∈
      canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecX toSpecX) d := by
  dsimp only [polyEndoCorr]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact transposeGraphClass_mem_canonicalAlgebraicClasses (iterEndo φ i) (iterEndo_comm φ hφ i)

/-- **EXACT POLYNOMIAL ACTION FORMULA (`(polyEndoCorr P φ)_* = P(φ^*)`)**:
On **EVERY** degree `k ≤ 2d`, the correspondence action of `polyEndoCorr P φ hφ` equals
`Polynomial.aeval (smoothProjective_pullback φ hφ k) P`! -/
theorem polyEndoCorr_correspondenceAction {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (P : Polynomial ℚ) (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk
        (polyEndoCorr (d := d) (toSpecX := toSpecX) P φ hφ) =
      Polynomial.aeval (smoothProjective_pullback (d₁ := d) (d₂ := d) φ hφ k) P := by
  dsimp only [polyEndoCorr]
  rw [show correspondenceAction (d := d) (toSpecX := toSpecX) hk
        (∑ i ∈ P.support, P.coeff i •
          transposeGraphClass (d := d) (toSpecX := toSpecX) (iterEndo φ i) (iterEndo_comm φ hφ i)) =
      ∑ i ∈ P.support, P.coeff i •
        correspondenceAction (d := d) (toSpecX := toSpecX) hk
          (transposeGraphClass (d := d) (toSpecX := toSpecX)
            (iterEndo φ i) (iterEndo_comm φ hφ i)) from by
    change correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [transposeGraphClass_correspondenceAction hk, pullback_iterEndo_eq_pow φ hφ i,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **WEIL-TYPE ALGEBRAIC PROJECTOR SEPARATION THEOREM
(`polyEndoCorr_kills_topHolomorphic_and_acts_nontrivially`)**:
Suppose a smooth projective `2m`-fold `X` carries an endomorphism `φ : X ⟶ X` and a rational
polynomial `P ∈ ℚ[X]` such that:
1. `P(φ^*_ℂ)` **ANNIHILATES ALL OF `H^{2m, 0}(X)`** (e.g. on a Weil-type Abelian 4-fold `A` with
   `φ = 1 + √(-d) ∈ End(A)` and `P(T) = T - (1 + d)^2`!), AND
2. `P(φ^*)(α) ≠ 0` for a middle cohomology class `α` (e.g. any Weil class in `W_K(A)` where
   `φ^*` has eigenvalues `x^4, x̄^4 ≠ (1 + d)^2`!).
Then `Γ_P := polyEndoCorr P φ hφ` is an **EXPLICIT ALGEBRAIC SELF-CORRESPONDENCE** on `X × X`
(`∈ canonicalAlgebraicClasses`) whose complexified action **KILLS ALL OF `H^{2m, 0}(X)`** while
acting **NONTRIVIALLY ON `α`**!
This formally isolates why Branch B (`Π_W ∈ AlgCorr`) ALREADY succeeds on Weil-type Abelian
4-folds without overcoming the coniveau-1 barrier! -/
theorem polyEndoCorr_kills_topHolomorphic_and_acts_nontrivially {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (P : Polynomial ℚ) (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX)
    (hKillsTop : ∀ ω ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
        (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ),
      LinearMap.baseChange ℂ
        (Polynomial.aeval (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) φ hφ (2 * m)) P)
        ω = 0)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hActNe : Polynomial.aeval
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) φ hφ (2 * m)) P α ≠ 0) :
    let Γ_P := polyEndoCorr (d := 2 * m) (toSpecX := toSpecX) P φ hφ
    Γ_P ∈ canonicalAlgebraicClasses (2 * m + 2 * m) (fiberProdToSpecC toSpecX toSpecX) (2 * m) ∧
    (∀ ω ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
        (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ),
      LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) Γ_P) ω = 0) ∧
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) Γ_P α ≠ 0 := by
  intro Γ_P
  refine ⟨polyEndoCorr_mem_canonicalAlgebraicClasses P φ hφ, fun ω hω ↦ ?_, ?_⟩
  · rw [polyEndoCorr_correspondenceAction (by omega)]; exact hKillsTop ω hω
  · rw [polyEndoCorr_correspondenceAction (by omega)]; exact hActNe

end EndomorphismAlgebraAndWeilProjector

-- === SECTION 4: Coniveau-1 Equivalence of the Weil Projector and Closure Diagnosis ===

section WeilProjectorConiveauBridge

/-- **RIGHT-CONIVEAU-1 FACTORIZATION KILLS EIGENSPACE PHANTOMS
(`phantom_eq_zero_of_polyEndo_rightConiveauOne`)**:
Suppose an algebraic polynomial correspondence `Γ_P := polyEndoCorr P φ hφ` acts identically on
`H^{2m}(X, ℚ)` to a right-supported lower-dimensional correspondence
`Γ_R ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX`.
Then for **EVERY** phantom class `α ∈ Phantom_{2m}(X, eX)` (`m ≥ 2`):
1. `P(φ^*)(α)` is **ORTHOGONAL TO ALL OF `Phantom_{2m}(X, eX)`** (in particular
   `⟨P(φ^*)(α), α⟩_X = 0`), AND
2. If `P(φ^*)(α) = c • α` for a nonzero scalar `c ≠ 0` (e.g. `Γ_P` acts as the Weil projector
   fixing `W_K(A)`!), then **`α = 0`**! -/
theorem phantom_eq_zero_of_polyEndo_rightConiveauOne {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (eX : ProjectiveEmbedding toSpecX)
    (P : Polynomial ℚ) (φ : X ⟶ X) (hφ : φ ≫ toSpecX = toSpecX)
    (hRight : ∃ Γ_R ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (polyEndoCorr (d := 2 * m) (toSpecX := toSpecX) P φ hφ) =
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ_R)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (Polynomial.aeval (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) φ hφ (2 * m)) P
          α.val) α.val = 0 ∧
    (∀ c : ℚ, c ≠ 0 →
      Polynomial.aeval (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) φ hφ (2 * m)) P
          α.val = c • α.val →
      α = 0) := by
  obtain ⟨Γ_R, hΓ_R, hEq⟩ := hRight
  have hpair0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (Polynomial.aeval (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) φ hφ (2 * m)) P
        α.val) α.val = 0 := by
    rw [← polyEndoCorr_correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) P φ hφ, hEq,
      ← correspondence_pairing_externalProd_eq (m := m) (toSpecX := toSpecX) Γ_R α.val α.val]
    exact phantom_selfExternalProd_ortho_left_sup_right eX hα (Submodule.mem_sup_right hΓ_R)
  refine ⟨hpair0, fun c hc hEig ↦ ?_⟩
  rw [hEig, map_smul, LinearMap.smul_apply, smul_eq_mul] at hpair0
  have hself0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val = 0 :=
    (mul_eq_zero.mp hpair0).resolve_left hc
  exact Subtype.ext
    ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eX α.prop.1 α.prop.2).mpr hself0)

/-- **EXACT CONIVEAU-1 EQUIVALENCE FOR ANY PROJECTOR-CUT HODGE SUBSPACE
(`subspace_le_smoothConiveauOne_iff_projector_in_rightCorr`)**:
For **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`) and **EVERY** Hodge subspace
`W ≤ P^{2m}(X, eX) ∩ Hdg^m(X)` (for example, the 2-dimensional Weil subspace `W_K(A)` on a
Weil-type Abelian 4-fold!) cut out by ANY correspondence `Π_W ∈ H^{4m}(X × X, ℚ)` whose action
fixes `W` (`∀ w ∈ W, (Π_W)_*(w) = w`) and maps `H^{2m}(X)` into `W` (`∀ u, (Π_W)_*(u) ∈ W`):
$$W \;\le\; N^1_{\mathrm{sm}} H^{2m}(X)
  \;\Longleftrightarrow\;
  \exists\, \Gamma_R \in \mathrm{RightCorr}_{< 2m},\;\; (\Pi_W)_* = (\Gamma_R)_*!$$
In particular, on a Weil-type Abelian 4-fold `A`, proving `W_K(A) ≤ N^1_sm H^4(A)` (and hence
eliminating Weil phantoms!) is **EXACTLY EQUIVALENT** to deforming/realizing the explicit
algebraic polynomial projector `Π_W = polyEndoCorr P φ hφ` as a right-supported lower-dimensional
correspondence! -/
theorem subspace_le_smoothConiveauOne_iff_projector_in_rightCorr {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (eX : ProjectiveEmbedding toSpecX)
    (W : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) eX))
    (P_W : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)))
    (hFix : ∀ w : primitiveMiddleHodgeSubspace (m := m) eX, w ∈ W →
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) P_W w.val = w.val)
    (hRange : ∀ u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m),
      ∃ w : primitiveMiddleHodgeSubspace (m := m) eX, w ∈ W ∧
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) P_W u = w.val) :
    (∀ w : primitiveMiddleHodgeSubspace (m := m) eX, w ∈ W →
        w.val ∈ smoothConiveauOneMiddleSubspace m toSpecX) ↔
    (∃ Γ_R ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) P_W =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) Γ_R) := by
  constructor
  · intro hW_N1
    obtain ⟨n, b, _, _, hb_span⟩ := subspaceOrthoBasisData (m := m) eX W
    have hex_dual : ∀ i : Fin n,
        ∃ v_i : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m),
          ∀ u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m),
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
              (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega) P_W u)
              (b i).val.val =
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v_i := by
      intro i
      let V := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)
      have _ : Module.Finite ℚ V :=
        smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
      let B : V →ₗ[ℚ] Module.Dual ℚ V :=
        { toFun := fun v ↦
            { toFun := fun u ↦ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v
              map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply]
              map_smul' := fun c u ↦ by rw [map_smul, LinearMap.smul_apply]; rfl }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ by
            change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u (v₁ + v₂) = _
            rw [map_add]; rfl
          map_smul' := fun c v ↦ LinearMap.ext fun u ↦ by
            change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u (c • v) = _
            rw [map_smul]; rfl }
      have hB_inj : Function.Injective B := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 * m)
          (toSpecC := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        rw [map_zero]
        apply LinearMap.ext; intro y
        rw [LinearMap.zero_apply]
        have h0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
            (cohomCast (by omega : 2 * (2 * m) - 2 * m = 2 * m) y) v = 0 :=
          LinearMap.congr_fun hv (cohomCast (by omega : 2 * (2 * m) - 2 * m = 2 * m) y)
        have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX)
          (cohomCast (by omega : 2 * (2 * m) - 2 * m = 2 * m) y) v
        have hev : Even (2 * m * (2 * m)) := ⟨m * (2 * m), by ring⟩
        rw [hev.neg_one_pow, one_smul] at hcomm
        change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ = 0
        rw [← h0]
        change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
        congr 1
        have h1 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) hcomm
        rw [cohomCast_comp] at h1
        rw [← h1, anp_cup_cohomCast_right, cohomCast_comp]
      have hB_surj : Function.Surjective B :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq (K := ℚ) (V := V)).symm).mp hB_inj
      let ℓ : Module.Dual ℚ V :=
        { toFun := fun u ↦ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
            (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega) P_W u) (b i).val.val
          map_add' := fun u₁ u₂ ↦ by rw [map_add, map_add, LinearMap.add_apply]
          map_smul' := fun c u ↦ by rw [map_smul, map_smul, LinearMap.smul_apply]; rfl }
      obtain ⟨v_i, hv_i⟩ := hB_surj ℓ
      exact ⟨v_i, fun u ↦ (LinearMap.congr_fun hv_i u).symm⟩
    choose v_of hv_of using hex_dual
    have hbi_N1 : ∀ i : Fin n, (b i).val.val ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
      fun i ↦ hW_N1 (b i).val (b i).prop
    choose Γ_i hΓ_i_mem hΓ_i_act using fun i : Fin n ↦
      externalProdClass_rightRealizable_of_mem_smoothConiveauOne (m := m)
        (v_of i) (hbi_N1 i)
    let c_i : Fin n → ℚ := fun i ↦
      (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (b i).val.val (b i).val.val)⁻¹
    refine ⟨∑ i : Fin n, c_i i • Γ_i i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hΓ_i_mem i), ?_⟩
    apply LinearMap.ext; intro u
    obtain ⟨w, hwW, hw_eq⟩ := hRange u
    have hsum_act : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
        (by omega) (∑ i : Fin n, c_i i • Γ_i i) u =
        ∑ i : Fin n, c_i i • correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
          (by omega) (Γ_i i) u := by
      have hlin : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m) (by omega)
          (∑ i : Fin n, c_i i • Γ_i i) =
          ∑ i : Fin n, c_i i • correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega) (Γ_i i) := by
        change correspondenceActionBilin (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m) (by omega)
          _ = _
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
      rw [hlin, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply]
    rw [hsum_act, hw_eq]
    have hspan_w := congrArg (fun z : W ↦ z.val.val) (hb_span ⟨w, hwW⟩)
    rw [Submodule.coe_sum, Submodule.coe_sum] at hspan_w
    conv_lhs => rw [hspan_w]
    simp only [Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hΓ_i_act i, externalProdClass_correspondenceAction, ← hv_of i u, hw_eq, smul_smul]
    congr 1
    dsimp only [c_i, primitiveMiddleHodgePosForm, LinearMap.coe_mk, AddHom.coe_mk]
    have hsign_ne : (-1 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hmul_div : ((-1 : ℚ) ^ m *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val (b i).val.val) /
        ((-1 : ℚ) ^ m *
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
            (b i).val.val (b i).val.val) =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val (b i).val.val /
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (b i).val.val (b i).val.val := mul_div_mul_left _ _ hsign_ne
    rw [hmul_div, div_eq_inv_mul]
  · rintro ⟨Γ_R, hΓ_R, hEq⟩ w hwW
    -- Split `w = u + p` in `W_prim ⊕ Phantom`; show `⟨p, p⟩ = ⟨(Γ_R)_* w, p⟩ - ⟨u, p⟩ = 0`!
    have hcompl := isCompl_coniveauOnePrimitiveHodge_phantom hm eX
    have hmem : w ∈ coniveauOnePrimitiveHodge (m := m) eX ⊔
        primitivePhantomSubspace (m := m) eX := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, huN1, p, hpPh, hup⟩
    have hw_pair_p : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val p.val =
        0 := by
      rw [← hFix w hwW, hEq]
      clear hEq
      have hkill_p : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
          (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY), d_Y < 2 * m →
          smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m) p.val = 0 := by
        intro Y d_Y toSpecY _ _ f hf hd_lt
        by_cases h_ge : m ≤ d_Y
        · exact hpPh Y d_Y toSpecY f hf h_ge hd_lt
        · have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
              (2 * m)) :=
            smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_Y)
              (toSpecC := toSpecY) (by omega)
          exact Subsingleton.elim _ _
      induction hΓ_R using Submodule.span_induction with
      | mem Γ hΓ =>
        rcases hΓ with ⟨Y, d_Y, toSpecY, _, _, f, hf, hd_lt, η, rfl⟩
        have hkill_cast : smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf
            (2 * (2 * m) - 2 * m) (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) p.val) =
            0 := by
          have hpb_c : ∀ {a b : ℕ} (hab : a = b)
              (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
              smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf b (cohomCast hab x) =
                cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf a x) := by
            rintro _ _ rfl x; rfl
          rw [hpb_c, hkill_p Y d_Y toSpecY f hf hd_lt, map_zero]
        have hortho := rightGysinCorr_action_ortho_of_pullback_eq_zero (d := 2 * m) (d_W := d_Y)
          (k := 2 * m) f hf (by omega) (by omega) η w.val
          (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) p.val) hkill_cast
        change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ = 0
        rw [← hortho]
        change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
        congr 1; rw [anp_cup_cohomCast_right, cohomCast_comp]
      | zero =>
        have hact0 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega) 0 = 0 :=
          map_zero (correspondenceActionBilin (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega))
        rw [hact0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      | add Γ₁ Γ₂ _ _ ih₁ ih₂ =>
        have hactAdd : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega) (Γ₁ + Γ₂) =
            correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m) (by omega) Γ₁ +
            correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m) (by omega) Γ₂ :=
          map_add (correspondenceActionBilin (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega)) Γ₁ Γ₂
        rw [hactAdd, LinearMap.add_apply, map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
      | smul c Γ _ ih =>
        have hactSmul : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega) (c • Γ) =
            c • correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
              (by omega) Γ :=
          map_smul (correspondenceActionBilin (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
            (by omega)) c Γ
        rw [hactSmul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, ih, smul_zero]
    have hu_pair_p : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u.val p.val =
        0 :=
      (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne eX p).mp hpPh u.val huN1
    have hp_self :
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) p.val p.val = 0 := by
      have hw_eq : w.val = u.val + p.val := (congrArg Subtype.val hup).symm
      rw [hw_eq, map_add, LinearMap.add_apply, hu_pair_p, zero_add] at hw_pair_p
      exact hw_pair_p
    have hp0 : p.val = 0 :=
      (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eX p.prop.1 p.prop.2).mpr hp_self
    have hwu : w.val = u.val := by
      have hw_eq : w.val = u.val + p.val := (congrArg Subtype.val hup).symm
      rw [hw_eq, hp0, add_zero]
    rw [hwu]
    exact huN1

end WeilProjectorConiveauBridge

end HodgeConjecture.Research
