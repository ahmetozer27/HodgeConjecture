/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

-- === PROJECT ROOT ENTRY POINT ===
-- The Lean compiler loads all Hodge Conjecture modules sequentially from here.

-- 1. Core Mathematical Infrastructure (Hodge Structures, Polarization, Operations, Kähler, sl₂)
public import HodgeConjecture.Foundations.HodgeStructure
public import HodgeConjecture.Foundations.PolarizedHodge
public import HodgeConjecture.Foundations.HodgeOperations
public import HodgeConjecture.Foundations.ComplexGeometry
public import HodgeConjecture.Foundations.LinearKahler

-- 2. Algebraic Cycles, Projective Analytification and Singular Cohomology Infrastructure
public import HodgeConjecture.Cycles.AlgebraicCycles
public import HodgeConjecture.Cycles.ProjectiveAnalytification
public import HodgeConjecture.Cycles.SingularCohomologyBase
public import HodgeConjecture.Cycles.CycleClassMap

-- 3. Cohomology, de Rham–Dolbeault–Kähler & Elliptic Hodge–Thom Cycle Infrastructure
-- WARNING: The project's SOLE OFFICIAL Clay Millennium target is the `HodgeConjecture.Statement.ClayHodgeConjecture`
-- module's zero-free-variable `ClayMillenniumHodgeConjecture` statement.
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

-- 4. SOLE OFFICIAL CLAY MILLENNIUM STATEMENT (Zero-Free-Variable Main Theorem & Red-Team Examples)
public import HodgeConjecture.Statement.ClayHodgeConjecture
public import HodgeConjecture.Cohomology.CanonicalExamples
public import HodgeConjecture.Cohomology.FermatQuarticNonCollapse
public import HodgeConjecture.Cohomology.LefschetzOneOne
public import HodgeConjecture.Cohomology.DeRhamDolbeaultGAGA
public import HodgeConjecture.Cohomology.FrolicherAndCurrents

-- 5. Phase 25 — Universal Hard Lefschetz, Level-1 (Coniveau) & Phantom Hodge Class Duality
public import HodgeConjecture.Cohomology.CanonicalHardLefschetz
public import HodgeConjecture.Cohomology.ConiveauReductionEquiv
public import HodgeConjecture.Research.ConiveauVanishingDuality

-- 5b. Phase 26A & Phase 26B — Unconditional p = 0, Proper Pushforward, Lefschetz (1,1), Bertini & d ≤ 3
public import HodgeConjecture.Cohomology.UnconditionalCodimZero
public import HodgeConjecture.Cohomology.ProperMorphismPushforward
public import HodgeConjecture.Research.SmoothMorphismPhantomDuality
public import HodgeConjecture.Cohomology.IntegralCechDolbeaultLineBundle
public import HodgeConjecture.Cohomology.TwistedBochnerKodairaNakano
public import HodgeConjecture.Cohomology.KodairaHormanderGlobalSection
public import HodgeConjecture.Cohomology.ChowHypersurfaceLefschetzOneOne
public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge

-- 5c. Phase 26C — Algebraic Chern Character, ℚ-Factoriality Defect & Normal Function Bridge
public import HodgeConjecture.Research.AlgebraicChernCharacterEquiv
public import HodgeConjecture.Research.QFactorialDefectAndHypersurfaceBlindness
public import HodgeConjecture.Research.NormalFunctionSingularityBridge

-- 5d. Phase 27A–27D — Primitive Index, Segre/Fubini, Correspondence, Diagonal/Projection & High-Dimension Defect
public import HodgeConjecture.Cohomology.PrimitiveIndexAndBertiniReduction
public import HodgeConjecture.Cohomology.ProjectiveProductSegre
public import HodgeConjecture.Cohomology.ProductFubiniTrace
public import HodgeConjecture.Cohomology.CorrespondenceCalculus
public import HodgeConjecture.Research.CohomologicalDiagonalHodgeTheorem
public import HodgeConjecture.Research.HigherDimDefectAndLefschetzPencilFrontier

-- 6. Branch 1 (Positive/Motivic), Branch 2 (Obstructions) and Branch 3 (Hodge Ring & Discovery Engine)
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

-- 7. Phase 28–37 — General Coniveau Induction, Phantom Attacks and Brauer–Azumaya Obstructions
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

-- 8. Phase 38–40 — Weil 6-Fold Lifting, Casimir Recovery, Spin(6,6) Orlov & Phantom Bridge
public import HodgeConjecture.Research.WeilIrreducibilityAndSixfoldLift
public import HodgeConjecture.Research.SixfoldToWeilKunnethTest
public import HodgeConjecture.Research.SpinSixSixSecantOrlovEngine
public import HodgeConjecture.Research.SixfoldSecantTransferAndPhantomBridge

-- 9. Phase 41 — Intrinsic Defect Algebra (DefectAlgebra) & Atiyah–Buchweitz–Flenner Engine
public import HodgeConjecture.DefectAlgebra.ConiveauStarAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricCorrespondenceInstance
public import HodgeConjecture.Research.AtiyahDefectAndSemiregularityTest

-- 10. Phase 42 — Phantom Primitivity, Secant Pinching, Fermat Exotic & Weil Divisor Wall
public import HodgeConjecture.Research.PhantomPrimitivityAndSecantPinch
public import HodgeConjecture.Research.FermatShiodaConiveauAttack
public import HodgeConjecture.Research.WeilSingularDivisorDefectTest

-- 11. Phase 43 — Lefschetz-B-Free Closure, Unconditional Unidirectional 4-Fold & Fermat Aoki-Shioda Bound
public import HodgeConjecture.Research.ConiveauGeneralClosure
public import HodgeConjecture.Research.UniruledFourfoldClayHodge
public import HodgeConjecture.Research.FermatAokiGapAndClosure

-- 12. Phase 44 — Fermat d≤84, All-Dimensional B×ℙ^r, Birational 4-Fold, 5-Fold & Defect Algebra
public import HodgeConjecture.Research.FermatQuotientAndSuperHardFrontier
public import HodgeConjecture.Research.ProjProductAllDimClayHodge
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import HodgeConjecture.Research.PositiveDimSingularDefectAndFivefoldBarrier
public import HodgeConjecture.DefectAlgebra.ConiveauStarStructureTheory
public import HodgeConjecture.DefectAlgebra.GeometricDefectBridge

-- 13. Phase 45 — Wedderburn/Commutant, General Künneth, Non-Unidirectional 4-Fold & 5/6-Fold Blow-Up
public import HodgeConjecture.DefectAlgebra.WedderburnAndFiltrationTower
public import HodgeConjecture.DefectAlgebra.SymmetryCommutantAndBicommutant
public import HodgeConjecture.Research.GeneralKunnethAndExternalCycleProduct
public import HodgeConjecture.Research.NonUniruledProductAndAllDimProjClayHodge
public import HodgeConjecture.Research.FivefoldBirationalAndHigherBlowupInvariance

-- 14. Phase 46 — Double Commutant/Morita, Transcendental K3×K3, Unconditional E⁴ & High-Dimensional Hodge–Tate Monoid
public import HodgeConjecture.DefectAlgebra.DoubleCommutantAndMoritaDefect
public import HodgeConjecture.Research.SurfaceProductTranscendentalClayHodge
public import HodgeConjecture.Research.EllipticFourthPowerClayHodge
public import HodgeConjecture.Research.HigherDimHodgeTateAndNonUniruledProducts

-- 15. Phase 47 — Morita/Spectral Defect, All-Dimensional E^n, Mixed E₀×E₁×E₂×E₃ & Simple Transcendental K3×S
public import HodgeConjecture.DefectAlgebra.MoritaEquivalenceAndSpectralDefect
public import HodgeConjecture.Research.EllipticAllPowersAndIsogenousAbelianClayHodge
public import HodgeConjecture.Research.MixedEllipticFourfoldClayHodge
public import HodgeConjecture.Research.TranscendentalSimplicityK3AndSurfaceProducts

-- 16. Phase 48 — Deformation, Mukai–Chern, z_Ph → e_br Künneth Bridge & Aoki d=30
public import HodgeConjecture.DefectAlgebra.DeformationDefectAlgebra
public import HodgeConjecture.DefectAlgebra.MukaiChernDefectAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricBridgeAndKunnethMixing
public import HodgeConjecture.Research.FermatAokiUnirationalEscape

-- 17. Phase 49 — Open Front Walls, Zarhin Field/RM K3, Deformation×Mukai & Fermat d=42/60
public import HodgeConjecture.Research.AbelianFourfoldSemiregularityWall
public import HodgeConjecture.Research.ZarhinFieldAndRMK3DefectBridge
public import HodgeConjecture.DefectAlgebra.DeformationMukaiCoupling
public import HodgeConjecture.Research.FermatSuperHardAbelianQuotientWall

-- 18. Phase 50 — Narrowed Open Windows: 6D Lorentz, FM Mixing, M₂(A) & Fermat d=42
public import HodgeConjecture.Research.AbelianSixfoldHyperholomorphicLift
public import HodgeConjecture.DefectAlgebra.FourierMukaiDegreeMixingDefect
public import HodgeConjecture.Research.RMK3DoubledKugaSatakeMixerBridge
public import HodgeConjecture.Research.FermatNonAbelianWallAndD42EllipticFibration

-- 19. Phase 51 — 6D Dirac/Cl(5), Sylvester–Mukai, Zarhin–Rosati K3 & Fermat Mod-3 P⁴ Rationality
public import HodgeConjecture.Research.AbelianSixfoldDiracCliffordLift
public import HodgeConjecture.DefectAlgebra.SylvesterMukaiSignatureDefect
public import HodgeConjecture.Research.ZarhinRosatiDichotomyAndOddPrimeK3ClayHodge
public import HodgeConjecture.Research.FermatMod3InvolutionRationality

-- 20. Phase 52 — 6D Biquaternionic Lifting, Sylvester–Mukai Capacity, 20 K3 Picard & Fermat A–D
public import HodgeConjecture.Research.AbelianSixfoldFullSemiregularityLift
public import HodgeConjecture.DefectAlgebra.SylvesterMukaiCapacityAndReciprocalWall
public import HodgeConjecture.Research.CompleteK3PicardClassificationAndCMCayleyClayHodge
public import HodgeConjecture.Research.UniversalMod3FermatInfiniteRationality

-- 21. Phase 53 — 6D Bi-Chiral 225/225, Kuznetsov–K3, K3 Composite RM & Fermat Shioda 3+3
public import HodgeConjecture.Research.WeilSixfoldBiChiralWallAndFull225Lift
public import HodgeConjecture.DefectAlgebra.KuznetsovK3AbsorptionAndTwistInvariance
public import HodgeConjecture.Research.K3CompositeRMDegreeFourSixAndNonIsoSurfaceProducts
public import HodgeConjecture.Research.FermatShiodaSurfaceJoinAndNonInductiveFrontier

-- 22. Phase 54 — 6D Isotropic 221/225 & r≥6 Wall, Mukai B-Field, K3 Cl⁺≃ℍ & Fermat X₁₀₂–X₁₁₂
public import HodgeConjecture.Research.WeilSixfoldIsotropicNullTripleBreakthrough
public import HodgeConjecture.DefectAlgebra.MukaiChernIntegralityAndDerivedDescent
public import HodgeConjecture.Research.K3QuaternionicKugaSatakeDimThreeRM
public import HodgeConjecture.Research.FermatTwoPairConeJoinClosureAndFrontierRecords
public import HodgeConjecture.Research.FermatTwoPairExhaustiveCompleteness

-- 23. Phase 55 — 6D Curved Ext²₀ / Mukai WIT-3, Twisted Defect, K3 3+1 & Fermat d=70 + 6 X_m⁴ (m>100)
public import HodgeConjecture.DefectAlgebra.TwistedDeformationAndConiveauOneDefect
public import HodgeConjecture.Research.K3VanGeemenKSDescentAndDimFourHalfSpin
public import HodgeConjecture.Research.FermatD70ThreefoldJoinAndHighDegreeCompleteness
public import HodgeConjecture.Research.WeilSixfoldCurvedExt2AndSemiHomogeneousLift

-- 24. Phase 56 — 6D 18th NO-GO & Spin(2,4), Discrete Obstruction / Shioda Defect, K3 20/20 & Fermat 17 m>100
public import HodgeConjecture.Research.K3DimFiveBiquaternionAndAllTwentyRanksComplete
public import HodgeConjecture.DefectAlgebra.SplitObstructionAndShiodaJoinDefect
public import HodgeConjecture.Research.WeilSixfoldSplitSemiHomogeneousWallAndSpin24Bridge
public import HodgeConjecture.Research.FermatGeneralHypersurfaceSchemeAndLevelLiftClosures

-- 25. Phase 58 — Universal (n+1)-Homogeneous BDPP: X₇₀⁴, Aoki ξ₃₅, X₄₄⁶ (ξ₄₄) & m ∈ {110,114,168} Bound
public import HodgeConjecture.Research.FermatHomogeneousBDPPUniruledClosure

-- 26. Phase 63 — K = ℚ(i) ALL-Discriminant Weil 6-Folds: W(E₈)·μ₄, Rank 15, Brauer-44 & Clay
public import HodgeConjecture.Research.WeilSixfoldAllDiscriminantsQIClosure

-- 27. Phase 64 — Four Universal Fields (ℚ(√(-3)), ℚ(√(-2)), ℚ(√(-7)) + ℚ(i)) & Clay 4-Fold
public import HodgeConjecture.Research.WeilFourAndSixfoldUniversalFieldsClosure

-- 28. Phase 65–66 — Positive Closures: ℚ(√(-11)) PSL₂(11) Explicit 4/4 & ℚ(√(-6)) Pure ℙ²→A₄
public import HodgeConjecture.Research.WeilGeneralFieldD11D6AndUniversalWallsClosure

-- 29. Phase 67-A — K = ℚ(√(-5)) Twisted Restriction of Scalars: G_{H₄} Explicit 4/4 & G₄₈₀ Étale C₂₀
public import HodgeConjecture.Research.WeilFourfoldD5TwistedScalarRestrictionClosure

-- 30. Phase 69-A — K = ℚ(√(-15)) Explicit 4/4 (G_{27}^+) & Two Unsplit Surfaces (G_{720}, G_{96})
public import HodgeConjecture.Research.WeilFourfoldD15OpenAndNonSplitD15D6SurfacesClosure

-- 31. Phase 70-A — All 7/7 Smooth CICY4 Types: F¹-Saturation, 16 K3, Fuchs O(7) & Cayley–Koszul
public import HodgeConjecture.Research.CICY4AllSevenTypesFanoAndSaturationClosure

-- 32. Phase 69-B — Beyond Shimada (2004) (n = 21, 22) All 9/9 New High-Coniveau GHC Closure
public import HodgeConjecture.Research.BeyondShimadaHighConiveauGHCClosure

-- 33. Phase 71-A & 71-C — 4 Unsplit Weil 6-Folds (D∈{5,2,6,15}) & Cyclotomic Galois CY4
public import HodgeConjecture.Research.NonSplitWeilSixfoldsAndCyclotomicCY4Closure

-- 34. Phase 73-C (Report 14) — Twisted 5+5 BDPP, ∀ d ≤ 64 All Dimensions & 13 Composite Degrees (d ≤ 102)
public import HodgeConjecture.Research.FermatTwistedFivePlusFiveAllDimsClosure

-- 35. Phase 73-B (Report 15) — 11-Field Zero-Sheaf Weil 6-Fold (D∈{1..21}) & Universal e = 4 TSR
public import HodgeConjecture.Research.WeilSixfoldElevenFieldsAndTwistedScalarRestrictionClosure

-- 36. Phase 73-A (Report 16) — Product CY4 Galois-F¹-Saturation, X₆ Aut≤270, BKU & Horrocks–Mumford
public import HodgeConjecture.Research.ProductCY4F1SaturationAndSexticNoetherLefschetzClosure

-- 37. Phase 78-W (Report 17) — 15-Field Zero-Sheaf Weil 6-Fold (D∈{19,13,39,35}) & Tensor TSR
public import HodgeConjecture.Research.WeilSixfoldFifteenFieldsAndTensorTSRClosure

-- 38. Phase 79-C / 80 (Report 18) — Non-CM CY4 X_{3,4}(-16, 3) (D=3) Explicit 2-Cycle & Inhomogeneous PF
public import HodgeConjecture.Research.X34D3NonCMCY4ExplicitTwoCycleAndInhomogeneousPFClosure

-- 39. Phase 80-R / 81 (Report 19) — Non-CM CY4 X_{3,4}(-16, 1) (D=43) Cubic e₃=0 2-Cycle & Coboundary
public import HodgeConjecture.Research.X34D43NonCMCY4CubicSectionTwoCycleAndCoboundaryClosure

-- 40. Phase 88–93 (Report 20) — Universal Part-2 de Rham Quadratic Obstruction Φ₁ & Residue-Transfer
public import HodgeConjecture.Research.UniversalDeRhamQuadraticObstructionAndResidueTransferClosure

-- 41. Phase 94 (Report 21) — Non-CM CY4 X_{2,2,2,3}(-1/64) (D=7) 3rd Explicit 2-Cycle & Coboundary
public import HodgeConjecture.Research.X2223D7NonCMCY4ExplicitTwoCycleAndCoboundaryClosure

-- 42. Phase 94 (Report 22) — First h_K = 3 Weil 4/6-Folds (D=23,31) & D=2 3rd Unsplit 4D
public import HodgeConjecture.Research.WeilFourAndSixfoldOddClassNumberH3AndNonSplitD2Closure

-- 43. Phase 95–98 (Report 23) — Piola, Λ³+pgl_n, Non-ODP Propagation, Parity & Eulerian
public import HodgeConjecture.Research.UniversalPiolaGaugeIdealPropagationParityAndEulerianClosure

-- 44. Phase 98–99 (Report 24) — Derived Cramer, CI Liaison, K3 2·m_RR & K3×K3 12B+9
public import HodgeConjecture.Research.UniversalDifferentiatedCramerCubicConiveauLiaisonAndK3BoundClosure

-- 45. Phase 99-CoreB (Report 25) — Quadric GIT, Plücker SP^{2,2}, K3×K3 25/56 & X₆^Fer 1001⊕750
public import HodgeConjecture.Research.QuadricGITStabilityPluckerConeAndFermatSexticSplitClosure

-- 46. Phase 100 (Report 26) — Galois-Norm Descent, CY4 Inflation, Surface Network, Q₄ Hasse & MUM
public import HodgeConjecture.Research.UniversalGaloisTwistBlowupSurfaceNetAndMumClosure

-- 47. Phase 101 (Report 27) — 4×4 Cubic MF, DT₄ Parity, RM K3×K3 SL₂, Dwork O(G,ℤ) & O(2k+1)
public import HodgeConjecture.Research.UniversalDT4MatrixFactorizationRMK3AndDworkMirrorMonodromyClosure

-- 48. Phase 102 (Report 28) — Main Semiregularity Identity, Repaired RM K3×K3 & X₆ Rank-4
public import HodgeConjecture.Research.UniversalSemiregularityEqualityRMK3RepairedWindowsAndRank4SteinerClosure

-- 49. Phase 104–105 (Report 29) — Dihedral 5D RM K3, 4D Cubic K3 & First Smooth CY4 RM Families
public import HodgeConjecture.Research.DihedralNonDivisibleRMK3AndSmoothCY4Closure

-- 50. Phase 108–109 (Report 30) — Maximal 8D (ρ=2) ℚ(√5) RM K3, 5D Smooth Quartic ℚ(√2) & Clay S×S
public import HodgeConjecture.Research.MaximalEightDimRMK3AndSmoothQuarticClosure

-- 51. Phase 114 (Report 31) — First Unsplit Weil 8-Folds (5 Fields, 63/63) & 4 Smooth X₅/X₆/X₇ RM
public import HodgeConjecture.Research.FirstNonSplitWeilEightfoldsAndSmoothHypersurfaceRMClosure

-- 52. Phase 121 (Report 32) — Markman n = 4 Secant/HYM/Bridgeland & Non-Splitting n = 3 Brauer
public import HodgeConjecture.Research.MarkmanSecantEightfoldAndNonSplitBrauerObstructionClosure

-- 53. Phase 122–123 (Report 33) — Cartan Real-Rank, Q-Spinor, n = 5 Liaison & Deligne CY4
public import HodgeConjecture.Research.MarkmanRealRankQSpinorN5WallAndDeligneCY4Closure

-- 54. Phase 124 (Report 34) — su(2) Curvature Wall (n ≥ 5), Canonical D < 0 Sec₂ & K_{2,2,2} CY4
public import HodgeConjecture.Research.Rank2SU2CurvatureWallN5CanonicalSecantAndUnifiedK222CY4Closure

-- 55. Phase 125 (Report 35) — n = 5 Torelli Cone Obstruction, HPD 10×10 & K_{2,2,2} / THIN-1 CY4
public import HodgeConjecture.Research.TorelliWallN5ConeObstructionAndHPDK222CY4TwoCycleClosure

-- 56. Phase 126 (Report 36) — X_{2,2,2,2,2}(-1/4) (D = 5) Explicit 2-Cycle S_+ & THIN-1 Dectic ℙ⁴
public import HodgeConjecture.Research.X22222D5NonCMCY4ExplicitTwoCycleAndThin1DecticClosure

-- 57. Phase 127 (Report 37) — THIN-1 Richelot (2,2)-Isogeny, Rootless Shioda–Inose & Schubert Obstruction
public import HodgeConjecture.Research.Thin1RichelotIsogenyInoseK3AndSchubertWallClosure

-- 58. Phase 128 (Report 38) — Core Attack 1–3: Clifford Bochner Collapse (n≥4), RM T⁴ & CY4 (3,2)
public import HodgeConjecture.Research.CoreAttacksBochnerCliffordAndCalibrationClosure

-- 59. Phase 129 (Report 39) — Remaining 2 Gaps: All-M Sign, Rank-3 No-Go, BPST & Non-Shimura X₅
public import HodgeConjecture.Research.CoreCracksRank3ChernSignChangeAndNonShimuraX5Closure

-- 60. Phase 130 (Report 40) — Non-Clifford Bochner, BPST Escape, Projective Monad & Non-Shimura
public import HodgeConjecture.Research.NonCliffordBochnerProjectiveMonadAndGlobalNonShimuraClosure

-- 61. Phase 131 (Report 41) — Gate 1: FM `6 ∣ r_F`, Cubic Weitzenböck `W`, Simplex Rigidity & `ℙ⁵`
public import HodgeConjecture.Research.MarkmanHKRCubicWeitzenbockThetaDivisorAndSimplexRigidity

-- 62. Phase 132 (Report 42) — Stokes–HKR, `A₅` DAG, `Sym³(C̃₆)`, Weil 4 & Rank-7 `X₄/G`
public import HodgeConjecture.Research.GlobalStokesHKRA5DAGRigidityPrymSym3NonSplitWeil4AndRank7NonShimura

-- 63. Phase 133 (Report 43) — Bidirectional `Ext¹`, Kähler–Bianchi, `B₁(n)`, `δ=3` Weil & `X_{3,3}`
public import HodgeConjecture.Research.BidirectionalExt1KahlerBianchiHRClosedBoxKuranishiDelta3WeilAndCICY4

-- 64. Phase 134 (Report 44) — `A₄` 3-Matched `J₂` Quartic-Zero, `Q(V)` & Weil-6
public import HodgeConjecture.Research.MiracleA4QuarticZeroClosedCartesianDelta3AndNonSplitWeilSixfold

-- 65. Phase 135 (Report 45) — `Q(V₁₆)`/`U=112`, Real Plücker, All-Rank Pruning & `A₄` FM Surfaces
public import HodgeConjecture.Research.Weil4UniversalQ16RealPluckerAllRankPruningAndA4FMSurface

-- 66. Phase 137–140 (Report 46) — `139-THM-QS`, `so(6)`/Nikulin, Ueno, `Sec₄` Bando–Siu/Wang, OT & CY4
public import HodgeConjecture.Research.UniversalCoreReductionsAndObstructionsClosure

-- 67. Phase 141 (Report 47) — `141-THM-K3P-SIM`, Mukai Identity, Rank-6 KS Dichotomy, `SO(3,4)` & `CY5`
public import HodgeConjecture.Research.K3pFixedLocusNormPSimilarityJumpAndKSDichotomyClosure

-- 68. Phase 142 (Report 48) — `142-THM-BKR-MUKAI`, `142-THM-CHAIN`, `OG6` `8+8` & `E₆` Pointwise
public import HodgeConjecture.Research.BKRMukaiChainingOG6AndRMA6PointwiseClosure

-- 69. Phase 143 (Report 49) — RM `A₆` Global `143-W1..W4` (Monad, Mukai-Mod-3, `∇F=0` & `A₃×A₃'`)
public import HodgeConjecture.Research.RMA6GlobalComplexesMukaiIndexConstantCurvatureAndA3xA3Closure

-- 70. Phase 144 (Report 50) — ADE McKay Shift, `W_aff`, `K3↪K3^{[2]}`, `OG6` & `THIN-1` `M₂`
public import HodgeConjecture.Research.AllWaffADEShiftK3InK3nOG6CaseIIAndThin1M2Closure

-- 71. Phase 145 (Report 51) — Hypersurfaces Synthesis: All-Degree Blow-Up, `X₄⁶`, `S₃₀` & `S6-PureCY`
public import HodgeConjecture.Research.HypersurfaceAllDegreeBlowupX4SixfoldS30AndPureCYClosure

-- 72. Phase 146 (Report 52) — First 3D Case-II `Q_K`-Abelian `A₈` (`G₁₃₈₂₄`), RM `A₄` Higgs & `X₄⁶`
public import HodgeConjecture.Research.CaseIIQKA8G13824ThreeFoldFamilyAndObstructions

-- 73. Phase 147 (Report 53) — Symmetry-Free `d ≥ 6` Hypersurface Core, Piola, HM `A₁₀` & `ℚ`-`Ob₂`
public import HodgeConjecture.Research.SymmetryFreeHypersurfaceCoreClosure

-- 74. Phase 148 (Report 54) — Zero-EGH `c = 36` & 2nd/3rd Gap, ACM, Reye `Y₂` & Monodromy No-Go
public import HodgeConjecture.Research.SymmetryFreeSexticZeroEGHSecondThirdGapACMAndReyeClosure

-- 75. Phase 149 (Report 55) — Pfaffian/Ulrich Ceiling, Porteous, Avg. Frobenius, `CY4_{648}` & Enriques
public import HodgeConjecture.Research.SymmetryFreePfaffianUlrichOrthFrobeniusAndEnriquesCY4Closure
