/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture

/-!
# Çözüm ve Karşıt Örnek Doğrulama Çerçevesi (`Tests.SolutionHarness`)

**SIFIR-SERBEST-ALAN POLİTİKASI:** Bu doğrulama çerçevesi **YALNIZCA** sıfır serbest alanlı
resmi Clay Milenyum hedefine (`HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`,
`SatisfiesClayHodgeConjecture`, `SatisfiesClayHodgeConjectureAt`) bağlıdır. Eski paketli
kapılar tamamen kaldırılmıştır.

## Nasıl Kullanılır?
1. **Pozitif Çözüm Kapıları (§§1–4)**: `verifyClayPositiveAt`, `verifyClayPositive`,
   `verifyClayMillenniumSolution`, `fourfold_verified_clay_positive_of_coniveauOne`,
   `fivefold_verified_clay_positive_of_coniveauOne`,
   `allDim_codimTwo_verified_clay_positive_of_coniveauOne`,
   `verifyClayMillenniumSolution_of_lowerHalf_coniveauOne`,
   `verifyClayMillennium_iff_lowerHalf_coniveauOne_of_hironaka`, ve canlı koşulsuz 4-katlı
   tanığı `fermatQuarticProdProjLineSq_verified_clay_positive`.
2. **Karşıt Örnek (Çürütme) ve Engel Kapıları (§1 & §5)**: `IsClayHodgeCounterexample`,
   `not_clayMillennium_of_counterexample`, `isClayHodgeCounterexample_iff_not_clayMillennium`,
   `isClayHodgeCounterexample_iff_evenDim_middleCodim`,
   `isClayHodgeCounterexample_of_clayObstruction`,
   `monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive`,
   `nonmonodromy_necessary_of_clayObstruction_on_irreducible_primitive`,
   `flat_specialization_clayObstruction_vanishes`,
   `flat_family_algebraic_specialization_clayObstruction_vanishes`,
   `fourfold_counterexample_forces_nontrivial_unpolarizedPhantom`, ve
   `fourfold_counterexample_iff_exists_surface_ortho_primitive`.
-/

@[expose] public section

namespace HodgeConjecture.Tests.SolutionHarness

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture.Research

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

-- === 3. FAZ 26A & 26B KOŞULSUZ EVRENSEL RESMİ CLAY KAPI DOĞRULAMALARI ===

/-- Koşulsuz resmi Clay pozitif kapısı: **HER** pürüzsüz projektif `X / Spec ℂ` ve **HER** boyut
`d : ℕ` için eşboyut `p = 0` (`verifyClayPositiveAt`) sıfır serbest alanla doğrulanır! -/
theorem codimZero_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    canonicalAlgebraicClasses d toSpecC 0 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 0).hodgeClasses :=
  verifyClayPositiveAt d toSpecC 0 (satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC)

/-- Koşulsuz resmi Clay pozitif kapısı: **HER** pürüzsüz projektif `X / Spec ℂ` ve **HER** boyut
`d : ℕ` için Lefschetz `(1, 1)` (`p = 1`) sıfır serbest alanla doğrulanır! -/
theorem lefschetzOneOne_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    canonicalAlgebraicClasses d toSpecC 1 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 1).hodgeClasses :=
  verifyClayPositiveAt d toSpecC 1 (clay_lefschetz_one_one_unconditional d toSpecC)

/-- Koşulsuz resmi Clay pozitif kapısı: **HER** pozitif boyutlu (`1 ≤ d`) pürüzsüz projektif
`X / Spec ℂ` için eğri eşboyutu `p = d - 1` sıfır serbest alanla doğrulanır! -/
theorem predDim_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hd : 1 ≤ d) :
    canonicalAlgebraicClasses d toSpecC (d - 1) =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) (d - 1)).hodgeClasses :=
  verifyClayPositiveAt d toSpecC (d - 1)
    (satisfiesClayHodgeConjectureAt_pred_dim_unconditional d toSpecC hd)

/-- Koşulsuz resmi Clay pozitif kapısı: boyutu `d ≤ 3` olan **HER** pürüzsüz projektif
`X / Spec ℂ` (nokta, eğri, yüzey, üç-katlı) tüm eşboyutlarda tam olarak doğrulanır! -/
theorem dimLeThree_verified_clay_positive {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hd : d ≤ 3) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  verifyClayPositive d toSpecC (clayHodgeConjecture_of_dim_le_three_unconditional d toSpecC hd)

-- === 4. FAZ 147: KONİVEAU-1, LEFSCHETZ-B'SİZ KÜRESEL MİLENYUM & CANLI 4-KATLI KAPILARI ===

/-- 4-katlı resmi Clay pozitif kapısı (`[IrreducibleSpace]` ve Lefschetz `B` olmadan):
`Hdg²(X⁴) ≤ N¹_sm H⁴(X⁴, ℚ)` koşulunu sağlayan her pürüzsüz projektif 4-katlı tüm eşboyutlarda
`verifyClayPositive` kapısından geçer! -/
theorem fourfold_verified_clay_positive_of_coniveauOne {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 4 2 toSpecX) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge 4 toSpecX p) :=
  verifyClayPositive 4 toSpecX
    (satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne toSpecX hCon)

/-- 5-katlı resmi Clay pozitif kapısı (Lefschetz `B` olmadan):
tüm 4-katlılarda `Hdg² ≤ N¹_sm` ve bir 5-katlı `X⁵`'te `Hdg²(X⁵) ≤ N¹_sm H⁴(X⁵)` sağlanıyorsa,
`X⁵` tüm eşboyutlarda (`p = 0..5`) `verifyClayPositive` kapısından geçer! -/
theorem fivefold_verified_clay_positive_of_coniveauOne
    (hFour : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecW) 2).hodgeClasses ≤ smoothConiveauSubspace 1 4 2 toSpecW)
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hFive2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 5)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 5 2 toSpecX) :
    ∀ p : ℕ, Function.Surjective (canonicalCycleClassToHodge 5 toSpecX p) :=
  verifyClayPositive 5 toSpecX
    (fivefold_clayHodge_of_fourfold_and_codimTwo_coniveauOne hFour toSpecX hFive2)

/-- Tüm boyutlarda (`d : ℕ`) eşboyut-2 (`p = 2`) resmi Clay pozitif kapısı:
`Hdg²(X^d) ≤ N¹_sm H⁴(X^d, ℚ)` doğrudan `verifyClayPositiveAt d toSpecX 2` verir! -/
theorem allDim_codimTwo_verified_clay_positive_of_coniveauOne {X : Scheme.{u}} (d : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 d 2 toSpecX) :
    canonicalAlgebraicClasses d toSpecX 2 =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) 2).hodgeClasses :=
  verifyClayPositiveAt d toSpecX 2
    (satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne toSpecX hCon)

/-- **LEFSCHETZ-B'SİZ KÜRESEL MİLENYUM DOĞRULAMA KAPISI**:
Alt-yarı düzgün koniveau-1 ilkesi `LowerHalfSmoothConiveauOne`, Lefschetz Standart Varsayımı `B`
olmadan doğrudan tüm resmi `verifyClayMillenniumSolution` kapısını kapatır! -/
theorem verifyClayMillenniumSolution_of_lowerHalf_coniveauOne
    (hLow : LowerHalfSmoothConiveauOne.{u}) :
    ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ),
      Function.Surjective (canonicalCycleClassToHodge d toSpecC p) :=
  verifyClayMillenniumSolution (clayMillennium_of_lowerHalf_coniveauOne hLow)

/-- **HİRONAKA ALTINDA KÜRESEL `↔` KAPISI**:
Pürüzsüz çözünürlük altında resmi `ClayMillenniumHodgeConjecture` tam olarak
`LowerHalfSmoothConiveauOne` ile denktir (Lefschetz `B` olmadan!). -/
theorem verifyClayMillennium_iff_lowerHalf_coniveauOne_of_hironaka
    (hRes : ∀ (X : Scheme.{u}) (d p : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      (_ : 2 ≤ p) (_ : p ≤ d) (η : X) (hη : Order.coheight η = (p : ℕ∞)),
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension (d - p) toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
        smoothProjective_gysinPushforward (d₁ := d - p) (d₂ := d) f hi
          (Nat.zero_le _) (by omega : 2 * p ≤ 2 * d) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
          irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecX) η hη) :
    ClayMillenniumHodgeConjecture.{u} ↔ LowerHalfSmoothConiveauOne.{u} :=
  clayMillennium_iff_lowerHalf_coniveauOne_of_hironaka hRes

/-- **CANLI KOŞULSUZ 4-KATLI RESMİ CLAY KAPI TESTİ**:
Rasyonel olmayan somut pürüzsüz projektif 4-katlı `(X_4^2 × ℙ¹) × ℙ¹`, sıfır ek varsayımla
doğrudan `verifyClayPositive` kapısından geçer! -/
theorem fermatQuarticProdProjLineSq_verified_clay_positive :
    ∀ p : ℕ, Function.Surjective
      (canonicalCycleClassToHodge 4
        (fiberProdToSpecC
          (fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1))
          (projSpaceToSpecC.{u} 1)) p) :=
  verifyClayPositive 4 _ fermatQuartic_prod_projLine_sq_clayHodge.{u}

-- === 5. FAZ 147: KARŞIT ÖRNEK DENKLİĞİ, ENGEL KAPILARI & 4-KATLI HAYALET TETİKLEYİCİLERİ ===

/-- **TAM KARŞIT ÖRNEK DENKLİĞİ**:
Resmi `IsClayHodgeCounterexample` varlığı tam olarak `¬ ClayMillenniumHodgeConjecture` ile
denktir. -/
theorem isClayHodgeCounterexample_iff_not_clayMillennium :
    IsClayHodgeCounterexample.{u} ↔ ¬ ClayMillenniumHodgeConjecture.{u} := by
  constructor
  · exact not_clayMillennium_of_counterexample
  · intro hnot
    by_contra hno
    apply hnot
    intro X d toSpecC _ _ p α hα
    by_contra hnoCyc
    apply hno
    exact ⟨X, d, toSpecC, inferInstance, inferInstance, p, α, hα, fun z hz ↦ hnoCyc ⟨z, hz⟩⟩

/-- **ÇİFT-BOYUT ORTA-EŞBOYUT KARŞIT ÖRNEK DENKLİĞİ**:
`IsClayHodgeCounterexample` tam olarak `¬ EvenDimMiddleHodgeConjecture` (`d = 2m ≥ 4, p = m`)
ile denktir! -/
theorem isClayHodgeCounterexample_iff_evenDim_middleCodim :
    IsClayHodgeCounterexample.{u} ↔ ¬ EvenDimMiddleHodgeConjecture.{u} :=
  isClayHodgeCounterexample_iff_not_clayMillennium.trans
    (not_congr clayMillennium_iff_evenDim_middleCodim)

/-- **CEBİRSEL-SIFIRLANAN ENGEL TETİKLEYİCİSİ (`isClayHodgeCounterexample_of_clayObstruction`)**:
Tüm cebirsel döngülerde sıfırlanan bir `ClayAlgebraicObstructionInvariant` `𝒪` herhangi bir
Hodge sınıfı `α ∈ Hdg^p(X)` üzerinde sıfırdan farklı değer alıyorsa, doğrudan resmi
`IsClayHodgeCounterexample` üretilir! -/
theorem isClayHodgeCounterexample_of_clayObstruction {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (hne : 𝒪.eval α ≠ 0) :
    IsClayHodgeCounterexample.{u} :=
  ⟨X, d, toSpecC, inferInstance, inferInstance, p, α, hα,
    fun z hz ↦ hne (hz ▸ 𝒪.vanishes_on_algebraic z)⟩

/-- **4-KATLI KARŞIT ÖRNEK HAYALET ZORUNLULUĞU**:
İndirgenemez bir 4-katlıda resmi Clay Hodge Varsayımı başarısızsa, polarizasyonsuz hayalet alt
uzayı `unpolarizedPhantomSubspace 2 toSpecX` zorunlu olarak sıfırdan farklıdır (`≠ ⊥`)! -/
theorem fourfold_counterexample_forces_nontrivial_unpolarizedPhantom {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (hce : ¬ SatisfiesClayHodgeConjecture 4 toSpecX) :
    unpolarizedPhantomSubspace 2 toSpecX ≠ ⊥ :=
  fun hbot ↦ hce (fourfold_clayHodge_of_unpolarizedPhantom_eq_bot toSpecX hbot)

/-- **4-KATLI KARŞIT ÖRNEK ↔ TÜM YÜZEYLERE DİK PRİMİTİF HODGE SINIFI DENKLİĞİ**:
İndirgenemez her pürüzsüz projektif 4-katlıda `¬ SatisfiesClayHodgeConjecture 4 toSpecX` tam
olarak tüm indirgenemez yüzeylere (`coheight = 2`) Poincaré-dik sıfırdan farklı bir primitif
`(2, 2)` Hodge sınıfının varlığına denktir! -/
theorem fourfold_counterexample_iff_exists_surface_ortho_primitive {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ¬ SatisfiesClayHodgeConjecture 4 toSpecX ↔
      ∃ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4,
        γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 4) e (le_rfl : 4 ≤ 4) ∧
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := toSpecX) 2).hodgeClasses ∧
        (∀ (η : X) (hη : Order.coheight η = ((2 : ℕ) : ℕ∞)),
          smoothProjective_poincareFunctional (d := 4) (toSpecC := toSpecX) (by omega : 2 ≤ 4)
            (irreducibleCycleClass (d := 4) (p := 2) (toSpecC := toSpecX) η hη) γ = 0) ∧
        γ ≠ 0 := by
  rw [satisfiesClayHodgeConjecture_fourfold_iff_no_surface_ortho_primitive toSpecX e]
  push Not
  rfl

/-- **FAZ 148 MONODROMİ-İNDİRGENEMEZ ENGEL NO-GO KAPISI
(`monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive`)**:
Bir `ClayAlgebraicObstructionInvariant` `𝒪` sonlu-boyutlu, en az 2-boyutlu (`2 ≤ finrank ℚ W`)
ve indirgenemez bir monodromi etkisi `ρ : G → (W →ₗ[ℚ] W)` taşıyan bir alt-uzay
`W ≤ H^{2p}(X, ℚ)` (ör. `H⁴_prim(X_d⁴, ℚ)`) üzerinde `ρ`-değişmez ise, `𝒪.eval` `W` üzerinde
özdeş `0`'dır; dolayısıyla `W` içindeki hiçbir Hodge sınıfında
`isClayHodgeCounterexample_of_clayObstruction` kapısını ASLA tetikleyemez! -/
theorem monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive
    {X : Scheme.{u}} (d p : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)))
    [Module.Finite ℚ W] (hdim : 2 ≤ Module.finrank ℚ W)
    {G : Type*} (ρ : G → (W →ₗ[ℚ] W))
    (hirr : ∀ U : Submodule ℚ W, (∀ g : G, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    (hinv : ∀ (g : G) (w : W), 𝒪.eval (ρ g w).val = 𝒪.eval w.val) :
    (∀ w ∈ W, 𝒪.eval w = 0) ∧ ¬ ∃ α ∈ W, 𝒪.eval α ≠ 0 := by
  have hzero : 𝒪.eval.comp W.subtype = 0 :=
    monodromy_irreducible_invariant_map_eq_zero ρ hirr hdim (𝒪.eval.comp W.subtype) hinv
  have hvan : ∀ w ∈ W, 𝒪.eval w = 0 := fun w hw ↦
    LinearMap.congr_fun hzero ⟨w, hw⟩
  exact ⟨hvan, fun ⟨α, hα, hne⟩ ↦ hne (hvan α hα)⟩

/-- **FAZ 149 TEOREM B-3: MONODROMİ-DEĞİŞMEZ-OLMAMA ZORUNLULUĞU KAPISI
(`nonmonodromy_necessary_of_clayObstruction_on_irreducible_primitive`)**:
Bir `ClayAlgebraicObstructionInvariant` `𝒪`, sonlu-boyutlu, en az 2-boyutlu ve indirgenemez bir
monodromi etkisi `ρ : G → (W →ₗ[ℚ] W)` taşıyan bir alt-uzay `W ≤ H^{2p}(X, ℚ)` içindeki bir `α ∈ W`
üzerinde sıfırdan farklı değer alıyorsa (`𝒪.eval α ≠ 0`), o hâlde `𝒪` zorunlu olarak
**monodromi-değişmez değildir**: `∃ g w, 𝒪.eval (ρ g w).val ≠ 𝒪.eval w.val`. -/
theorem nonmonodromy_necessary_of_clayObstruction_on_irreducible_primitive
    {X : Scheme.{u}} (d p : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)))
    [Module.Finite ℚ W] (hdim : 2 ≤ Module.finrank ℚ W)
    {G : Type*} (ρ : G → (W →ₗ[ℚ] W))
    (hirr : ∀ U : Submodule ℚ W, (∀ g : G, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hαW : α ∈ W) (hne : 𝒪.eval α ≠ 0) :
    ∃ (g : G) (w : W), 𝒪.eval (ρ g w).val ≠ 𝒪.eval w.val := by
  by_contra h
  push Not at h
  exact (monodromy_invariant_clayObstruction_vanishes_on_irreducible_primitive
    d p toSpecC 𝒪 W hdim ρ hirr h).2 ⟨α, hαW, hne⟩

/-- **FAZ 149 TEOREM B-1: TEK-REFERANSLI İNJEKTİF DÜZ-KESİT ENGEL SIFIRLANMASI KAPISI
(`flat_specialization_clayObstruction_vanishes`)**:
Tek bir referans noktası `b_ref : B` üzerinden her `b : B` lifine injektif paralel taşıma haritası
`φ b : (𝒪 b_ref).Target →ₗ[ℚ] (𝒪 b).Target` ile düz olan (`(𝒪 b).eval = (φ b).comp (𝒪 b_ref).eval`)
bir `ClayAlgebraicObstructionInvariant` ailesi üzerinde bir kohomoloji sınıfı `α` herhangi bir
`b₀ : B` uzmanlaşma noktasında `(𝒪 b₀).eval α = 0` veriyorsa (injektiflik `(𝒪 b_ref).eval α = 0`
zorlar!), o hâlde `∀ b : B, (𝒪 b).eval α = 0`. -/
theorem flat_specialization_clayObstruction_vanishes
    {X : Scheme.{u}} (d p : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {B : Type*} (b_ref : B) (𝒪 : B → ClayAlgebraicObstructionInvariant d toSpecC p)
    (φ : ∀ b : B, (𝒪 b_ref).Target →ₗ[ℚ] (𝒪 b).Target)
    (hflat : ∀ b : B, Function.Injective (φ b) ∧
      (𝒪 b).eval = (φ b).comp (𝒪 b_ref).eval)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hspec : ∃ b₀ : B, (𝒪 b₀).eval α = 0) :
    ∀ b : B, (𝒪 b).eval α = 0 := by
  obtain ⟨b₀, hb₀⟩ := hspec
  have href : (𝒪 b_ref).eval α = 0 := by
    apply (hflat b₀).1
    have happ : (𝒪 b₀).eval α = φ b₀ ((𝒪 b_ref).eval α) := LinearMap.congr_fun (hflat b₀).2 α
    rw [← happ, hb₀, map_zero]
  intro b
  have happ : (𝒪 b).eval α = φ b ((𝒪 b_ref).eval α) := LinearMap.congr_fun (hflat b).2 α
  rw [happ, href, map_zero]

/-- **FAZ 149 TEOREM B-1B: ÇOK-LİFLİ AİLE CEBİRSEL UZMANLAŞMA ENGEL SIFIRLANMASI KAPISI
(`flat_family_algebraic_specialization_clayObstruction_vanishes`)**:
Keyfî bir taban `B` üzerinde değişen pürüzsüz projektif şema ailesi `X : B → Scheme.{u}` ve
düz kohomoloji kesiti `α : ∀ b, H^{2p}(X_b, ℚ)` boyunca injektif paralel taşınan
`ClayAlgebraicObstructionInvariant` ailesi `𝒪` üzerinde, `α b₀` herhangi bir `b₀ : B` lifinde
**gerçek bir cebirsel döngüye** (`∃ z : RationalCodimCycle (X b₀) p, cl_p z = α b₀`) uzmanlaşıyorsa
(hem `(𝒪 b₀).vanishes_on_algebraic z` hem `Function.Injective (φ b₀)` kullanılır!), o hâlde
`∀ b : B, (𝒪 b).eval (α b) = 0` — yani ailenin hiçbir lifinde
`isClayHodgeCounterexample_of_clayObstruction` kapısı tetiklenemez! -/
theorem flat_family_algebraic_specialization_clayObstruction_vanishes
    {B : Type*} (X : B → Scheme.{u}) (d p : ℕ)
    (toSpecC : ∀ b : B, X b ⟶ SpecComplex.{u})
    [∀ b : B, SmoothOfRelativeDimension d (toSpecC b)]
    [∀ b : B, IsProjectiveOverSpecC (toSpecC b)]
    (b_ref : B) (𝒪 : ∀ b : B, ClayAlgebraicObstructionInvariant d (toSpecC b) p)
    (α : ∀ b : B, RationalSingularCohomology (TopCat.of (ComplexPoints (toSpecC b))) (2 * p))
    (φ : ∀ b : B, (𝒪 b_ref).Target →ₗ[ℚ] (𝒪 b).Target)
    (hflat : ∀ b : B, Function.Injective (φ b) ∧
      (𝒪 b).eval (α b) = φ b ((𝒪 b_ref).eval (α b_ref)))
    (hspec : ∃ (b₀ : B) (z : RationalCodimCycle (X b₀) p),
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC b₀) p z = α b₀) :
    ∀ b : B, (𝒪 b).eval (α b) = 0 := by
  obtain ⟨b₀, z, hz⟩ := hspec
  have hb₀ : (𝒪 b₀).eval (α b₀) = 0 := hz ▸ (𝒪 b₀).vanishes_on_algebraic z
  have href : (𝒪 b_ref).eval (α b_ref) = 0 := by
    apply (hflat b₀).1
    rw [← (hflat b₀).2, hb₀, map_zero]
  intro b
  rw [(hflat b).2, href, map_zero]

end HodgeConjecture.Tests.SolutionHarness
