/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

-- === PROJE KÖK GİRİŞ NOKTASI ===
-- Lean derleyicisi tüm Hodge Varsayımı modüllerini buradan sırayla yükler.

-- 1. Temel Matematiksel Altyapı (Hodge Yapıları, Polarizasyon, Operasyonlar, Kähler, sl₂)
public import HodgeConjecture.Foundations.HodgeStructure
public import HodgeConjecture.Foundations.PolarizedHodge
public import HodgeConjecture.Foundations.HodgeOperations
public import HodgeConjecture.Foundations.ComplexGeometry
public import HodgeConjecture.Foundations.LinearKahler

-- 2. Cebirsel Döngüler, Projektif Analitifikasyon ve Tekil Kohomoloji Altyapısı
public import HodgeConjecture.Cycles.AlgebraicCycles
public import HodgeConjecture.Cycles.ProjectiveAnalytification
public import HodgeConjecture.Cycles.SingularCohomologyBase
public import HodgeConjecture.Cycles.CycleClassMap

-- 3. Kohomoloji, de Rham–Dolbeault–Kähler & Eliptik Hodge–Thom Döngü Altyapısı
-- DİKKAT: Projenin TEK RESMİ Clay Milenyum hedefi `HodgeConjecture.Statement.ClayHodgeConjecture`
-- modülündeki sıfır serbest alanlı `ClayMillenniumHodgeConjecture` ifadesidir.
public import HodgeConjecture.Cohomology.DolbeaultKahlerPackage
public import HodgeConjecture.Cohomology.ProjectiveComplexManifold
public import HodgeConjecture.Cohomology.ManifoldDifferentialForms
public import HodgeConjecture.Cohomology.ExteriorBidegreeDolbeault
public import HodgeConjecture.Cohomology.OrientedIntegration
public import HodgeConjecture.Cohomology.HodgeStarAndHarmonics
public import HodgeConjecture.Cohomology.SingularCupProduct
public import HodgeConjecture.Cohomology.ProjectiveHyperplaneClass
public import HodgeConjecture.Cohomology.KahlerIdentities
public import HodgeConjecture.Cohomology.DeRhamSingularComparison
public import HodgeConjecture.Cohomology.SmoothProjectiveManifold
public import HodgeConjecture.Cohomology.PoincareMayerVietoris
public import HodgeConjecture.Cohomology.ProjectiveGoodCover
public import HodgeConjecture.Cohomology.FiniteCohomologyAndPoincare
public import HodgeConjecture.Cohomology.CInfKahlerHarmonics
public import HodgeConjecture.Cohomology.EuclideanSobolevElliptic
public import HodgeConjecture.Cohomology.CompactEllipticHodge
public import HodgeConjecture.Cohomology.RelativeAndCompactCohomology
public import HodgeConjecture.Cohomology.DeRhamCupProduct
public import HodgeConjecture.Cohomology.RationalFundamentalClass
public import HodgeConjecture.Cohomology.SubvarietySmoothLocus
public import HodgeConjecture.Cohomology.LocalCohomologyThomClass
public import HodgeConjecture.Cohomology.FiniteUnionPoincareDuality
public import HodgeConjecture.Cohomology.CompactSupportThomPairing
public import HodgeConjecture.Cohomology.SubvarietyVolumeAndCutoff
public import HodgeConjecture.Cohomology.CanonicalCycleClassMap

-- 4. TEK RESMİ CLAY MİLENYUM İFADESİ (Sıfır Serbest Alanlı Ana Teorem & Kırmızı Takım Örnekleri)
public import HodgeConjecture.Statement.ClayHodgeConjecture
public import HodgeConjecture.Cohomology.CanonicalExamples
public import HodgeConjecture.Cohomology.FermatQuarticNonCollapse
public import HodgeConjecture.Cohomology.LefschetzOneOne
public import HodgeConjecture.Cohomology.DeRhamDolbeaultGAGA
public import HodgeConjecture.Cohomology.FrolicherAndCurrents

-- 5. Faz 25 — Evrensel Hard Lefschetz, Eşdüzey-1 (Coniveau) & Hayalet Hodge Sınıfı İkiliği
public import HodgeConjecture.Cohomology.CanonicalHardLefschetz
public import HodgeConjecture.Cohomology.ConiveauReductionEquiv
public import HodgeConjecture.Research.ConiveauVanishingDuality

-- 5b. Faz 26A & Faz 26B — Koşulsuz p = 0, Uygun İtme, Lefschetz (1,1), Bertini & d ≤ 3
public import HodgeConjecture.Cohomology.UnconditionalCodimZero
public import HodgeConjecture.Cohomology.ProperMorphismPushforward
public import HodgeConjecture.Research.SmoothMorphismPhantomDuality
public import HodgeConjecture.Cohomology.IntegralCechDolbeaultLineBundle
public import HodgeConjecture.Cohomology.TwistedBochnerKodairaNakano
public import HodgeConjecture.Cohomology.KodairaHormanderGlobalSection
public import HodgeConjecture.Cohomology.ChowHypersurfaceLefschetzOneOne
public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge

-- 5c. Faz 26C — Cebirsel Chern Karakteri, ℚ-Faktöriyellik Kusuru & Normal Fonksiyon Köprüsü
public import HodgeConjecture.Research.AlgebraicChernCharacterEquiv
public import HodgeConjecture.Research.QFactorialDefectAndHypersurfaceBlindness
public import HodgeConjecture.Research.NormalFunctionSingularityBridge

-- 5d. Faz 27A–27D — İlkel İndeks, Segre/Fubini, Yazışma, Köşegen/İzdüşüm & Yüksek Boyut Kusuru
public import HodgeConjecture.Cohomology.PrimitiveIndexAndBertiniReduction
public import HodgeConjecture.Cohomology.ProjectiveProductSegre
public import HodgeConjecture.Cohomology.ProductFubiniTrace
public import HodgeConjecture.Cohomology.CorrespondenceCalculus
public import HodgeConjecture.Research.CohomologicalDiagonalHodgeTheorem
public import HodgeConjecture.Research.HigherDimDefectAndLefschetzPencilFrontier

-- 6. Kol 1 (Pozitif/Motivik), Kol 2 (Engeller) ve Kol 3 (Hodge Halkası & Keşif Motoru)
public import HodgeConjecture.Research.KnownCases
public import HodgeConjecture.Research.Obstructions
public import HodgeConjecture.Research.AbelianFourfolds
public import HodgeConjecture.Research.WeilClassesFrontier
public import HodgeConjecture.Research.AbelianSixfolds
public import HodgeConjecture.Research.WeilSixfoldSymplecticCayley
public import HodgeConjecture.Research.WeilSixfoldDescentAndGAGA
public import HodgeConjecture.Research.WeilSixfoldFourSquareLift
public import HodgeConjecture.Research.K3Products
public import HodgeConjecture.Research.K3IsometryGap
public import HodgeConjecture.Research.K3CMvsRM
public import HodgeConjecture.Research.DeformationObstructions
public import HodgeConjecture.Research.NormalFunctions
public import HodgeConjecture.Research.VoisinSpread
public import HodgeConjecture.Research.DiagonalDecomposition
public import HodgeConjecture.Research.HypersurfaceJacobian
public import HodgeConjecture.Research.HodgeLocusCodimension
public import HodgeConjecture.Research.CubicVsQuinticIVHS
public import HodgeConjecture.Research.MaximalCodimensionRigidity
public import HodgeConjecture.Research.EquivariantFourfoldIVHS
public import HodgeConjecture.Research.HodgeRingInvariants
public import HodgeConjecture.Research.NovelCandidates
public import HodgeConjecture.Research.SimilitudeAndDefect
public import HodgeConjecture.Research.HigherDegreeRM
public import HodgeConjecture.Research.KugaSatakeBridge
public import HodgeConjecture.Research.KugaSatakeComplexStructure
public import HodgeConjecture.Research.SpinKugaSatake
public import HodgeConjecture.Research.SpecialOrthogonalDoubling
public import HodgeConjecture.Research.DoubledKugaSatake
public import HodgeConjecture.Research.CayleySpinAbsorption
public import HodgeConjecture.Research.RealDoubledKugaSatake
public import HodgeConjecture.Research.ChiralKugaSatakeDichotomy
public import HodgeConjecture.Research.OrthogonalSpinFactorization
public import HodgeConjecture.Research.MinusChiralityQuaternion
public import HodgeConjecture.Research.CayleySpinFourPlaneRotation
public import HodgeConjecture.Research.DoubledKugaSatakeDescent
public import HodgeConjecture.Research.Experiments

-- 7. Faz 28–37 — Genel Coniveau İndüksiyonu, Hayalet Saldırıları ve Brauer–Azumaya Engelleri
public import HodgeConjecture.Research.GeneralConiveauInduction
public import HodgeConjecture.Research.PhantomVanishingAttack
public import HodgeConjecture.Research.NormalFunctionAttack
public import HodgeConjecture.Research.ProductDiagonalAttack
public import HodgeConjecture.Research.MonodromyDeformationAttack
public import HodgeConjecture.Research.DiagonalDegenerationAttack
public import HodgeConjecture.Research.AbelianNonProductDivisorAttack
public import HodgeConjecture.Research.TwistedDivisorRightCorrAttack
public import HodgeConjecture.Research.ChernTwoHyperholomorphicAttack
public import HodgeConjecture.Research.BrauerAzumayaWeilAttack

-- 8. Faz 38–40 — Weil 6-Katlı Kaldırması, Casimir Geri Kazanımı, Spin(6,6) Orlov & Phantom Köprüsü
public import HodgeConjecture.Research.WeilIrreducibilityAndSixfoldLift
public import HodgeConjecture.Research.SixfoldToWeilKunnethTest
public import HodgeConjecture.Research.SpinSixSixSecantOrlovEngine
public import HodgeConjecture.Research.SixfoldSecantTransferAndPhantomBridge

-- 9. Faz 41 — Özgün Kusur Cebiri (DefectAlgebra) & Atiyah–Buchweitz–Flenner Motoru
public import HodgeConjecture.DefectAlgebra.ConiveauStarAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricCorrespondenceInstance
public import HodgeConjecture.Research.AtiyahDefectAndSemiregularityTest

-- 10. Faz 42 — Hayalet İlkelliği, Kesen Sıkışması, Fermat Egzotik & Weil Bölen Duvarı
public import HodgeConjecture.Research.PhantomPrimitivityAndSecantPinch
public import HodgeConjecture.Research.FermatShiodaConiveauAttack
public import HodgeConjecture.Research.WeilSingularDivisorDefectTest

-- 11. Faz 43 — Lefschetz-B'siz Kapatma, Koşulsuz Tek-Yönlü 4-Katlı & Fermat Aoki-Shioda Sınırı
public import HodgeConjecture.Research.ConiveauGeneralClosure
public import HodgeConjecture.Research.UniruledFourfoldClayHodge
public import HodgeConjecture.Research.FermatAokiGapAndClosure

-- 12. Faz 44 — Fermat d≤84, Tüm Boyutlu B×ℙ^r, Birasyonel 4-Katlı, 5-Katlı & Kusur Cebiri
public import HodgeConjecture.Research.FermatQuotientAndSuperHardFrontier
public import HodgeConjecture.Research.ProjProductAllDimClayHodge
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import HodgeConjecture.Research.PositiveDimSingularDefectAndFivefoldBarrier
public import HodgeConjecture.DefectAlgebra.ConiveauStarStructureTheory
public import HodgeConjecture.DefectAlgebra.GeometricDefectBridge

-- 13. Faz 45 — Wedderburn/Komütant, Genel Künneth, Tek-Yönlü-Olmayan 4-Katlı & 5/6-Katlı Patlatma
public import HodgeConjecture.DefectAlgebra.WedderburnAndFiltrationTower
public import HodgeConjecture.DefectAlgebra.SymmetryCommutantAndBicommutant
public import HodgeConjecture.Research.GeneralKunnethAndExternalCycleProduct
public import HodgeConjecture.Research.NonUniruledProductAndAllDimProjClayHodge
public import HodgeConjecture.Research.FivefoldBirationalAndHigherBlowupInvariance

-- 14. Faz 46 — Çift Komütant/Morita, Aşkın K3×K3, Koşulsuz E⁴ & Yüksek Boyutlu Hodge–Tate Monoidi
public import HodgeConjecture.DefectAlgebra.DoubleCommutantAndMoritaDefect
public import HodgeConjecture.Research.SurfaceProductTranscendentalClayHodge
public import HodgeConjecture.Research.EllipticFourthPowerClayHodge
public import HodgeConjecture.Research.HigherDimHodgeTateAndNonUniruledProducts

-- 15. Faz 47 — Morita/Spektral Kusur, Tüm Boyutlu E^n, Karma E₀×E₁×E₂×E₃ & Basit Aşkın K3×S
public import HodgeConjecture.DefectAlgebra.MoritaEquivalenceAndSpectralDefect
public import HodgeConjecture.Research.EllipticAllPowersAndIsogenousAbelianClayHodge
public import HodgeConjecture.Research.MixedEllipticFourfoldClayHodge
public import HodgeConjecture.Research.TranscendentalSimplicityK3AndSurfaceProducts

-- 16. Faz 48 — Deformasyon, Mukai–Chern, z_Ph → e_br Künneth Köprüsü & Aoki d=30
public import HodgeConjecture.DefectAlgebra.DeformationDefectAlgebra
public import HodgeConjecture.DefectAlgebra.MukaiChernDefectAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricBridgeAndKunnethMixing
public import HodgeConjecture.Research.FermatAokiUnirationalEscape

-- 17. Faz 49 — Açık Cephe Duvarları, Zarhin Cismi/RM K3, Deformasyon×Mukai & Fermat d=42/60
public import HodgeConjecture.Research.AbelianFourfoldSemiregularityWall
public import HodgeConjecture.Research.ZarhinFieldAndRMK3DefectBridge
public import HodgeConjecture.DefectAlgebra.DeformationMukaiCoupling
public import HodgeConjecture.Research.FermatSuperHardAbelianQuotientWall

-- 18. Faz 50 — Daraltılmış Açık Pencereler: 6D Lorentz, FM Karışım, M₂(A) & Fermat d=42
public import HodgeConjecture.Research.AbelianSixfoldHyperholomorphicLift
public import HodgeConjecture.DefectAlgebra.FourierMukaiDegreeMixingDefect
public import HodgeConjecture.Research.RMK3DoubledKugaSatakeMixerBridge
public import HodgeConjecture.Research.FermatNonAbelianWallAndD42EllipticFibration

-- 19. Faz 51 — 6D Dirac/Cl(5), Sylvester–Mukai, Zarhin–Rosati K3 & Fermat Mod-3 P⁴ Rasyonellik
public import HodgeConjecture.Research.AbelianSixfoldDiracCliffordLift
public import HodgeConjecture.DefectAlgebra.SylvesterMukaiSignatureDefect
public import HodgeConjecture.Research.ZarhinRosatiDichotomyAndOddPrimeK3ClayHodge
public import HodgeConjecture.Research.FermatMod3InvolutionRationality

-- 20. Faz 52 — 6D Çift-Kuaterniyonik Kaldırma, Sylvester–Mukai Kapasite, 20 K3 Picard & Fermat A–D
public import HodgeConjecture.Research.AbelianSixfoldFullSemiregularityLift
public import HodgeConjecture.DefectAlgebra.SylvesterMukaiCapacityAndReciprocalWall
public import HodgeConjecture.Research.CompleteK3PicardClassificationAndCMCayleyClayHodge
public import HodgeConjecture.Research.UniversalMod3FermatInfiniteRationality

-- 21. Faz 53 — 6D Çift-Kiral 225/225, Kuznetsov–K3, K3 Bileşik RM & Fermat Shioda 3+3
public import HodgeConjecture.Research.WeilSixfoldBiChiralWallAndFull225Lift
public import HodgeConjecture.DefectAlgebra.KuznetsovK3AbsorptionAndTwistInvariance
public import HodgeConjecture.Research.K3CompositeRMDegreeFourSixAndNonIsoSurfaceProducts
public import HodgeConjecture.Research.FermatShiodaSurfaceJoinAndNonInductiveFrontier

-- 22. Faz 54 — 6D İzotropik 221/225 & r≥6 Duvarı, Mukai B-Alanı, K3 Cl⁺≃ℍ & Fermat X₁₀₂–X₁₁₂
public import HodgeConjecture.Research.WeilSixfoldIsotropicNullTripleBreakthrough
public import HodgeConjecture.DefectAlgebra.MukaiChernIntegralityAndDerivedDescent
public import HodgeConjecture.Research.K3QuaternionicKugaSatakeDimThreeRM
public import HodgeConjecture.Research.FermatTwoPairConeJoinClosureAndFrontierRecords
public import HodgeConjecture.Research.FermatTwoPairExhaustiveCompleteness

-- 23. Faz 55 — 6D Eğri Ext²₀ / Mukai WIT-3, Bükümlü Defekt, K3 3+1 & Fermat d=70 + 6 X_m⁴ (m>100)
public import HodgeConjecture.DefectAlgebra.TwistedDeformationAndConiveauOneDefect
public import HodgeConjecture.Research.K3VanGeemenKSDescentAndDimFourHalfSpin
public import HodgeConjecture.Research.FermatD70ThreefoldJoinAndHighDegreeCompleteness
public import HodgeConjecture.Research.WeilSixfoldCurvedExt2AndSemiHomogeneousLift

-- 24. Faz 56 — 6D 18. NO-GO & Spin(2,4), Ayrık Engel / Shioda Defekt, K3 20/20 & Fermat 17 m>100
public import HodgeConjecture.Research.K3DimFiveBiquaternionAndAllTwentyRanksComplete
public import HodgeConjecture.DefectAlgebra.SplitObstructionAndShiodaJoinDefect
public import HodgeConjecture.Research.WeilSixfoldSplitSemiHomogeneousWallAndSpin24Bridge
public import HodgeConjecture.Research.FermatGeneralHypersurfaceSchemeAndLevelLiftClosures

-- 25. Faz 58 — Evrensel (n+1)-Homojen BDPP: X₇₀⁴, Aoki ξ₃₅, X₄₄⁶ (ξ₄₄) & m ∈ {110,114,168} Sınırı
public import HodgeConjecture.Research.FermatHomogeneousBDPPUniruledClosure

-- 26. Faz 63 — K = ℚ(i) TÜM Diskriminantlı Weil 6-Katlıları: W(E₈)·μ₄, Rank 15, Brauer-44 & Clay
public import HodgeConjecture.Research.WeilSixfoldAllDiscriminantsQIClosure

-- 27. Faz 64 — Dört Evrensel Cisim (ℚ(√(-3)), ℚ(√(-2)), ℚ(√(-7)) + ℚ(i)) & Clay 4-Katlı
public import HodgeConjecture.Research.WeilFourAndSixfoldUniversalFieldsClosure

-- 28. Faz 65–66 — Pozitif Kapanışlar: ℚ(√(-11)) PSL₂(11) Açık 4/4 & ℚ(√(-6)) Saf ℙ²→A₄
public import HodgeConjecture.Research.WeilGeneralFieldD11D6AndUniversalWallsClosure

-- 29. Faz 67-A — K = ℚ(√(-5)) Bükümlü Skaler Kısıtlama: G_{H₄} Açık 4/4 & G₄₈₀ Étale C₂₀
public import HodgeConjecture.Research.WeilFourfoldD5TwistedScalarRestrictionClosure

-- 30. Faz 69-A — K = ℚ(√(-15)) Açık 4/4 (G_{27}^+) & İki Bölünmemiş Yüzey (G_{720}, G_{96})
public import HodgeConjecture.Research.WeilFourfoldD15OpenAndNonSplitD15D6SurfacesClosure

-- 31. Faz 70-A — Tüm 7/7 Düzgün CICY4 Tipleri: F¹-Doygunluk, 16 K3, Fuchs O(7) & Cayley–Koszul
public import HodgeConjecture.Research.CICY4AllSevenTypesFanoAndSaturationClosure

-- 32. Faz 69-B — Shimada (2004) Ötesi (n = 21, 22) Tüm 9/9 Yeni Yüksek-Konivolu GHC Kapanışı
public import HodgeConjecture.Research.BeyondShimadaHighConiveauGHCClosure

-- 33. Faz 71-A & 71-C — 4 Bölünmemiş Weil 6-Katlısı (D∈{5,2,6,15}) & Siklotomik Galois CY4
public import HodgeConjecture.Research.NonSplitWeilSixfoldsAndCyclotomicCY4Closure

-- 34. Faz 73-C (Rapor 14) — Bükümlü 5+5 BDPP, ∀ d ≤ 64 Tüm Boyutlar & 13 Bileşik Derece (d ≤ 102)
public import HodgeConjecture.Research.FermatTwistedFivePlusFiveAllDimsClosure
