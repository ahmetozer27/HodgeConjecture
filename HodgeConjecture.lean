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
