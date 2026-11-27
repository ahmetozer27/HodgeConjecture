/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cycles.CycleClassMap

/-!
# [LEGACY] Packaged Hodge Conjecture Interface (`SmoothProjectiveHodgePackage`)

> **DEPRECATED / LEGACY INTERFACE**: This module is preserved strictly for backward-compatible
> abstract structural reductions (`Research/*`), non-projective compact Kähler counterexample
> separation (`CompactKahlerHodgePackage` in `Research/Obstructions.lean` and
> `Research/VoisinSpread.lean`), and packaged compatibility tests.
>
> **THE SOLE OFFICIAL MILLENNIUM PRIZE STATEMENT OF THIS PROJECT** is the zero-free-field
> `HodgeConjecture.Statement.ClayMillenniumHodgeConjecture` (together with
> `SatisfiesClayHodgeConjecture` and `SatisfiesClayHodgeConjectureAt`) defined in
> `HodgeConjecture/Statement/ClayHodgeConjecture.lean`.
>
> Do **NOT** target `HodgeConjecture.Legacy.SatisfiesHodgeConjecture` as a substitute for
> `HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`. For canonical instances populated with
> the Phase 22–24 constructions, exact equivalence is proved in
> `HodgeConjecture.Cohomology.satisfiesHodgeConjectureAt_iff_clay_of_canonical`.

## Contents (isolated in `namespace HodgeConjecture.Legacy`)
- `SatisfiesHodgeConjectureAt X p` & `SatisfiesHodgeConjecture X` on `SmoothProjectiveHodgePackage`
- `LefschetzOneOne X` and `HodgeConjectureForClass 𝒞`
- `SatisfiesKahlerHodgeConjectureAt M p`, `SatisfiesKahlerHodgeConjecture M`, and
  `KahlerHodgeConjectureForClass 𝒞` on `CompactKahlerHodgePackage`
- `satisfiesHodgeConjectureAt_specComplex` & `satisfiesHodgeConjecture_specComplex`
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Legacy

open CategoryTheory HodgeConjecture.Cycles

universe u

-- === BÖLÜM 1: [ESKİ PAKET ARAYÜZÜ] Belirli X ve Eşboyut p İçin Paketli Hodge Tanımı ===

/-- **[LEGACY]** Packaged Hodge Conjecture at codimension `p` for a `SmoothProjectiveHodgePackage`
`X`: every Hodge class `α ∈ Hdg^p(X) = H^{2p}_sing(X(ℂ), ℚ) ∩ H^{p, p}(X)` is in the image of
`X.cycleClassMap p`. For the official zero-free-field Clay statement, use
`HodgeConjecture.Statement.SatisfiesClayHodgeConjectureAt`. -/
def SatisfiesHodgeConjectureAt (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) : Prop :=
  ∀ α ∈ (X.cohomology p).hodgeClasses,
    ∃ z : RationalCodimCycle X.scheme p, X.cycleClassMap p z = α

/-- Equivalent packaged formulation: `im(cl_p) = Hdg^p(X)`. -/
theorem satisfiesHodgeConjectureAt_iff_algebraicClasses_eq
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    SatisfiesHodgeConjectureAt X p ↔ X.algebraicClasses p = (X.cohomology p).hodgeClasses := by
  constructor
  · intro h
    refine le_antisymm (X.algebraicClasses_le_hodgeClasses p) ?_
    intro α hα
    exact h α hα
  · intro h α hα
    rw [← h] at hα
    exact hα

/-- Equivalent packaged formulation: the corestricted cycle class map `Z^p(X)_ℚ → Hdg^p(X)` is
surjective. -/
theorem satisfiesHodgeConjectureAt_iff_surjective
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    SatisfiesHodgeConjectureAt X p ↔ Function.Surjective (X.cycleClassToHodge p) := by
  constructor
  · intro h ⟨α, hα⟩
    rcases h α hα with ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩
  · intro h α hα
    rcases h ⟨α, hα⟩ with ⟨z, hz⟩
    exact ⟨z, congrArg Subtype.val hz⟩

-- === BÖLÜM 2: [ESKİ PAKET ARAYÜZÜ] Tam Paket İfadesi, Funktoryel Aktarım ve Lefschetz (1,1) ===

/-- **[LEGACY]** Full packaged Hodge Conjecture for `X : SmoothProjectiveHodgePackage`.
For the official zero-free-field Clay statement, use
`HodgeConjecture.Statement.SatisfiesClayHodgeConjecture`. -/
def SatisfiesHodgeConjecture (X : SmoothProjectiveHodgePackage.{u}) : Prop :=
  ∀ p : ℕ, SatisfiesHodgeConjectureAt X p

/-- **Functorial Transfer Principle (Packaged)**: if a compatible Hodge map `Φ : X → Y` induces a
surjection on Hodge classes `Hdg^p(X) ↠ Hdg^p(Y)`, then `SatisfiesHodgeConjectureAt X p` implies
`SatisfiesHodgeConjectureAt Y p`. -/
theorem satisfiesHodgeConjectureAt_of_surjective_on_hodgeClasses
    {X Y : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (Φ : CompatibleHodgeMap X Y p)
    (hsurj : Function.Surjective Φ.onCohomology.restrictHodgeClasses)
    (hX : SatisfiesHodgeConjectureAt X p) :
    SatisfiesHodgeConjectureAt Y p := by
  intro β hβ
  rcases hsurj ⟨β, hβ⟩ with ⟨⟨α, hα⟩, hEq⟩
  rcases hX α hα with ⟨z, hz⟩
  refine ⟨Φ.onCycles z, ?_⟩
  rw [Φ.comm z, hz]
  exact congrArg Subtype.val hEq

/-- **[LEGACY]** Packaged Lefschetz `(1, 1)` statement (`SatisfiesHodgeConjectureAt X 1`).
For the zero-free-field statement, use `HodgeConjecture.Statement.ClayLefschetzOneOne`. -/
def LefschetzOneOne (X : SmoothProjectiveHodgePackage.{u}) : Prop :=
  SatisfiesHodgeConjectureAt X 1

/-- **[LEGACY]** Packaged Hodge Conjecture quantified over a class `𝒞` of
`SmoothProjectiveHodgePackage`s. For the official zero-free-field Clay Millennium statement, use
`HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`. -/
def HodgeConjectureForClass (𝒞 : Set SmoothProjectiveHodgePackage.{u}) : Prop :=
  ∀ X ∈ 𝒞, SatisfiesHodgeConjecture X

-- === BÖLÜM 3: Projektif Olmayan Kompakt Kähler Modelleri İçin Ayrılmış İfade ===

/-- **Kähler Hodge Conjecture at codimension `p`** on a general (not necessarily projective)
`CompactKahlerHodgePackage` `M`. This stronger statement is known to be **false** on
non-projective compact Kähler manifolds (Zucker 1977, Voisin 2002). -/
def SatisfiesKahlerHodgeConjectureAt (M : CompactKahlerHodgePackage.{u}) (p : ℕ) : Prop :=
  ∀ α ∈ (M.cohomology p).hodgeClasses, ∃ z : M.CycleSpace p, M.cycleClassMap p z = α

/-- **Full Kähler Hodge Conjecture** on a compact Kähler package `M`. -/
def SatisfiesKahlerHodgeConjecture (M : CompactKahlerHodgePackage.{u}) : Prop :=
  ∀ p : ℕ, SatisfiesKahlerHodgeConjectureAt M p

/-- **Global Kähler Hodge Conjecture** quantified over a class `𝒞` of compact Kähler
packages. -/
def KahlerHodgeConjectureForClass (𝒞 : Set CompactKahlerHodgePackage.{u}) : Prop :=
  ∀ M ∈ 𝒞, SatisfiesKahlerHodgeConjecture M

/-- On the underlying `CompactKahlerHodgePackage` of a `SmoothProjectiveHodgePackage`, the Kähler
Hodge statement is identical to `SatisfiesHodgeConjectureAt`. -/
@[simp]
theorem satisfiesKahlerHodgeConjectureAt_toCompactKahler_iff
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    SatisfiesKahlerHodgeConjectureAt X.toCompactKahlerHodgePackage p ↔
      SatisfiesHodgeConjectureAt X p :=
  Iff.rfl

-- === BÖLÜM 4: Spec ℂ (specComplexHodgePackage) İçin Paketli Kanıt ===

/-- **[LEGACY]** Packaged Hodge Conjecture at codimension `p` for `specComplexHodgePackage`.
For the zero-free-field proof, see `Statement.satisfiesClayHodgeConjecture_specComplex`. -/
theorem satisfiesHodgeConjectureAt_specComplex (p : ℕ) :
    SatisfiesHodgeConjectureAt specComplexHodgePackage.{u} p := by
  intro α _
  rcases p with _ | p
  · refine ⟨(pointCohom0LinearEquiv.{u} α) • specComplexUnitCycle.{u}, ?_⟩
    change pointCohom0LinearEquiv.{u}.symm
      (codimDegreeLinearMap (𝟙 SpecComplex.{u}) 0
        ((pointCohom0LinearEquiv.{u} α) • specComplexUnitCycle.{u})) = α
    rw [map_smul, codimDegreeLinearMap_apply, specComplexUnitCycle_degree, smul_eq_mul, mul_one]
    exact pointCohom0LinearEquiv.{u}.symm_apply_apply α
  · have hk : 2 * (p + 1) ≠ 0 := by omega
    exact ⟨0, @Subsingleton.elim (RationalSingularCohomology pointTop.{u} (2 * (p + 1)))
      (pointCohom_subsingleton_of_ne_zero.{u} hk) _ _⟩

/-- **[LEGACY]** Packaged full Hodge Conjecture for `specComplexHodgePackage`. -/
theorem satisfiesHodgeConjecture_specComplex :
    SatisfiesHodgeConjecture specComplexHodgePackage.{u} :=
  satisfiesHodgeConjectureAt_specComplex

end HodgeConjecture.Legacy
