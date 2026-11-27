/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture

/-!
# Çözüm ve Karşıt Örnek Doğrulama Çerçevesi (`Tests.SolutionHarness`)

**SIFIR-LEGACY POLİTİKASI:** Bu doğrulama çerçevesi **YALNIZCA** sıfır serbest alanlı tek resmi
Clay Milenyum hedefine (`HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`,
`SatisfiesClayHodgeConjecture`, `SatisfiesClayHodgeConjectureAt`) bağlıdır. Eski paketli
(`HodgeConjecture.Legacy`) kapılar tamamen kaldırılmıştır.

## Nasıl Kullanılır?
1. **Pozitif Çözüm Kapıları**: `verifyClayPositiveAt`, `verifyClayPositive`,
   `verifyClayMillenniumSolution`.
2. **Karşıt Örnek (Çürütme) Kapıları**: `IsClayHodgeCounterexample` ve
   `not_clayMillennium_of_counterexample`.
-/

@[expose] public section

namespace HodgeConjecture.Tests.SolutionHarness

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement

universe u

-- === 1. RESMİ CLAY MİLENYUM DOĞRULAMA KAPILARI (Sıfır Serbest Alan · Sıfır Legacy) ===

/-- Tek bir pürüzsüz projektif `X / Spec ℂ` ve eşboyut `p` için resmi Clay pozitif kanıt kapısı. -/
theorem verifyClayPositiveAt {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ)
    (proof : SatisfiesClayHodgeConjectureAt d toSpecC p) :
    canonicalAlgebraicClasses d toSpecC p =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses :=
  (satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq d toSpecC p).mp proof

/-- Bir pürüzsüz projektif `X / Spec ℂ` için tüm eşboyutlarda resmi Clay tam kanıt kapısı. -/
theorem verifyClayPositive {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (proof : SatisfiesClayHodgeConjecture d toSpecC) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge d toSpecC p) := fun p ↦
  (satisfiesClayHodgeConjectureAt_iff_surjective d toSpecC p).mp (proof p)

/-- Tam Clay Milenyum Hodge Varsayımı çözümünü doğrulama kapısı. -/
theorem verifyClayMillenniumSolution (proof : ClayMillenniumHodgeConjecture.{u}) :
    ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ),
      Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  fun X d toSpecC _ _ p ↦
    (satisfiesClayHodgeConjectureAt_iff_surjective d toSpecC p).mp (proof X d toSpecC p)

/-- Resmi sıfır-serbest-alanlı `ClayMillenniumHodgeConjecture` ifadesi için karşıt örnek tanımı. -/
def IsClayHodgeCounterexample : Prop :=
  ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC) (p : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)),
    α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses ∧
      ∀ z : RationalCodimCycle X p,
        smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z ≠ α

/-- Resmi bir Clay karşıt örneği, `ClayMillenniumHodgeConjecture` ifadesini doğrudan çürütür. -/
theorem not_clayMillennium_of_counterexample (hce : IsClayHodgeCounterexample.{u}) :
    ¬ ClayMillenniumHodgeConjecture.{u} := by
  intro hconj
  rcases hce with ⟨X, d, toSpecC, hsm, hpr, p, α, hα, hno⟩
  rcases hconj X d toSpecC p α hα with ⟨z, hz⟩
  exact hno z hz

-- === 2. RESMİ CLAY KAPI ÇALIŞMA TESTLERİ (∀ N ℙ^N_ℂ ve Spec ℂ) ===

/-- Somut resmi Clay pozitif doğrulama kapısı testi: tüm `N : ℕ` için `ℙ^N_ℂ` sıfır serbest alanla
`verifyClayPositive` kapısından geçer! -/
theorem projSpace_verified_clay_positive (N : ℕ) :
    ∀ p : ℕ, Function.Surjective
      (canonicalCycleClassToHodge (d := N) (projSpaceToSpecC.{0} N) p) :=
  verifyClayPositive (d := N) (projSpaceToSpecC.{0} N)
    (satisfiesClayHodgeConjecture_projSpace.{0} N)

/-- Somut resmi Clay pozitif doğrulama kapısı testi: `Spec ℂ` (`d = 0`) sıfır serbest alanla
`verifyClayPositive` kapısından geçer! -/
theorem specComplex_verified_clay_positive :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge (d := 0) (𝟙 SpecComplex.{0}) p) :=
  verifyClayPositive (d := 0) (𝟙 SpecComplex.{0}) satisfiesClayHodgeConjecture_specComplex.{0}

end HodgeConjecture.Tests.SolutionHarness
