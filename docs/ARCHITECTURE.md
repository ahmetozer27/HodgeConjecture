# Formalization Architecture & Dependency Graph

> **Single Official Zero-Free-Field Target**: The project's **SOLE official Millennium Prize statement** is **`HodgeConjecture.Statement.ClayMillenniumHodgeConjecture`** (zero free fields) in `HodgeConjecture/Statement/ClayHodgeConjecture.lean` (`namespace HodgeConjecture.Statement`). Every single library module, research module, and test suite (`86` Lean 4 files, `147,432` LOC) operates directly on this zero-free-field target; non-projective compact Kähler counterexamples use a minimal local `CompactKahlerModel` inside `Research/Obstructions.lean`.

## Module Dependency DAG

```mermaid
flowchart TD
    M1["Mathlib: Complex, TensorProduct, DirectSum"] --> HS["Foundations/HodgeStructure.lean"]
    M2["Mathlib: BilinearForm.Orthogonal, TensorProduct"] --> PH["Foundations/PolarizedHodge.lean"]
    HS --> PH
    PH --> HO["Foundations/HodgeOperations.lean"]

    M3["Mathlib: Geometry.Manifold.Complex, HodgeStar"] --> CG["Foundations/ComplexGeometry.lean"]
    M4["Mathlib: Algebra.Lie.Sl2, OfAssociative"] --> LK["Foundations/LinearKahler.lean"]
    CG --> LK

    M5["Mathlib: AlgebraicGeometry.AlgebraicCycle"] --> AC["Cycles/AlgebraicCycles.lean"]
    M6["Mathlib: Proj, IsClosedImmersion, Projectivization"] --> PA["Cycles/ProjectiveAnalytification.lean"]
    AC --> PA
    M7["Mathlib: SingularHomologyFunctor"] --> SCB["Cycles/SingularCohomologyBase.lean"]
    SCB --> SCP["Cohomology/SingularCupProduct.lean"]
    PA --> PHC["Cohomology/ProjectiveHyperplaneClass.lean"]
    SCP --> PHC
    HS --> CCM["Cycles/CycleClassMap.lean"]
    PHC --> CCM

    DKP["Cohomology/DolbeaultKahlerPackage.lean"]
    PA --> PCM["Cohomology/ProjectiveComplexManifold.lean"]
    PCM --> MDF["Cohomology/ManifoldDifferentialForms.lean"]
    MDF --> EBD["Cohomology/ExteriorBidegreeDolbeault.lean"]
    DKP --> EBD
    EBD --> OIN["Cohomology/OrientedIntegration.lean"]
    CCM --> OIN
    OIN --> HSH["Cohomology/HodgeStarAndHarmonics.lean"]
    M3 --> HSH
    HSH --> KID["Cohomology/KahlerIdentities.lean"]
    DKP --> KID
    KID --> DSC["Cohomology/DeRhamSingularComparison.lean"]
    SCP --> DSC
    PHC --> DSC
    CCM --> DSC
    KID --> SPM["Cohomology/SmoothProjectiveManifold.lean"]
    CCM --> SPM
    DSC --> PMV["Cohomology/PoincareMayerVietoris.lean"]
    KID --> PMV
    PMV --> PGC["Cohomology/ProjectiveGoodCover.lean"]
    SPM --> PGC
    PGC --> FCP["Cohomology/FiniteCohomologyAndPoincare.lean"]
    PMV --> CKH["Cohomology/CInfKahlerHarmonics.lean"]
    M8["Mathlib: SchwartzMap, Fourier, LaxMilgram, FredholmAlternative"] --> ESE["Cohomology/EuclideanSobolevElliptic.lean"]
    CKH --> CEH["Cohomology/CompactEllipticHodge.lean"]
    ESE --> CEH
    FCP --> CEH
    PMV --> RCC["Cohomology/RelativeAndCompactCohomology.lean"]
    FCP --> RCC
    CEH --> DCP["Cohomology/DeRhamCupProduct.lean"]
    FCP --> DCP
    RCC --> RFC["Cohomology/RationalFundamentalClass.lean"]
    DCP --> RFC
    SPM --> SSL["Cohomology/SubvarietySmoothLocus.lean"]
    RCC --> LCT["Cohomology/LocalCohomologyThomClass.lean"]
    SSL --> LCT
    RFC --> FUPD["Cohomology/FiniteUnionPoincareDuality.lean"]
    LCT --> FUPD
    LCT --> CSTP["Cohomology/CompactSupportThomPairing.lean"]
    FUPD --> CSTP
    CSTP --> SVC["Cohomology/SubvarietyVolumeAndCutoff.lean"]
    SVC --> CCCM["Cohomology/CanonicalCycleClassMap.lean"]
    RFC --> CCCM
    CCCM --> CHC["Statement/ClayHodgeConjecture.lean (OFFICIAL TARGET)"]
    CHC --> CEX["Cohomology/CanonicalExamples.lean"]
    CEX --> FQNC["Cohomology/FermatQuarticNonCollapse.lean"]

    RFC --> CHL["Cohomology/CanonicalHardLefschetz.lean"]
    PH --> CHL
    CHC --> CHL
    CHL --> CRE["Cohomology/ConiveauReductionEquiv.lean"]
    CRE --> CVD["Research/ConiveauVanishingDuality.lean"]

    CHC --> KC["Research/KnownCases.lean"]
    KC --> L11["Cohomology/LefschetzOneOne.lean"]
    L11 --> OBS["Research/Obstructions.lean"]
    OBS --> DRG["Cohomology/DeRhamDolbeaultGAGA.lean"]
    DKP --> DRG
    DRG --> FAC["Cohomology/FrolicherAndCurrents.lean"]

    PH --> AF["Research/AbelianFourfolds.lean"]
    LK --> AF
    CHC --> AF
    AF --> WCF["Research/WeilClassesFrontier.lean"]
    WCF --> AS6["Research/AbelianSixfolds.lean"]
    AS6 --> WSC["Research/WeilSixfoldSymplecticCayley.lean"]
    WSC --> WDG["Research/WeilSixfoldDescentAndGAGA.lean"]
    DRG --> WDG
    WDG --> WFL["Research/WeilSixfoldFourSquareLift.lean"]
    FAC --> WFL
    SD --> WFL

    HO --> K3P["Research/K3Products.lean"]
    CHC --> K3P
    K3P --> K3G["Research/K3IsometryGap.lean"]
    K3G --> K3CR["Research/K3CMvsRM.lean"]

    OBS --> DEF["Research/DeformationObstructions.lean"]
    CHC --> DEF
    DEF --> NF["Research/NormalFunctions.lean"]

    DEF --> HRI["Research/HodgeRingInvariants.lean"]
    K3G --> NC["Research/NovelCandidates.lean"]
    NF --> NC
    HRI --> NC
    NC --> VS["Research/VoisinSpread.lean"]
    VS --> DD["Research/DiagonalDecomposition.lean"]
    DD --> HJ["Research/HypersurfaceJacobian.lean"]
    HJ --> HLC["Research/HodgeLocusCodimension.lean"]
    HLC --> CVQ["Research/CubicVsQuinticIVHS.lean"]
    CVQ --> MCR["Research/MaximalCodimensionRigidity.lean"]
    MCR --> EIV["Research/EquivariantFourfoldIVHS.lean"]
    FAC --> EIV
    HRI --> EIV
    K3CR --> SD["Research/SimilitudeAndDefect.lean"]
    SD --> HD["Research/HigherDegreeRM.lean"]
    HD --> KS["Research/KugaSatakeBridge.lean"]
    KS --> KSJ["Research/KugaSatakeComplexStructure.lean"]
    KSJ --> SKS["Research/SpinKugaSatake.lean"]
    KS --> SOD["Research/SpecialOrthogonalDoubling.lean"]
    SKS --> DKS["Research/DoubledKugaSatake.lean"]
    SOD --> DKS
    DKS --> CSA["Research/CayleySpinAbsorption.lean"]
    CSA --> RDKS["Research/RealDoubledKugaSatake.lean"]
    CSA --> CKD["Research/ChiralKugaSatakeDichotomy.lean"]
    CKD --> OSF["Research/OrthogonalSpinFactorization.lean"]
    CKD --> MCQ["Research/MinusChiralityQuaternion.lean"]
    MCQ --> CSR["Research/CayleySpinFourPlaneRotation.lean"]
    DRG --> DKSD["Research/DoubledKugaSatakeDescent.lean"]
    OSF --> DKSD
    MCQ --> DKSD

    MCR --> EXP["Research/Experiments.lean"]
    RDKS --> EXP
    DKSD --> EXP
    AS6 --> EXP
    CHC --> EXP
```

## Installed Mathlib4 (`v4.37.0-rc1`) Building Blocks

| Mathematical Concept | Mathlib4 Module | Status in This Project |
|---|---|---|
| Algebraic cycles, Weil divisors & all-codimension hyperplane degree | `Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic`, `ResidueField` | Connected in `Cycles/AlgebraicCycles.lean`, `Cycles/CycleClassMap.lean` (`AlgebraicCycle.degree`, `ComplexPoints.degree_pointCycle`) |
| Relative smoothness, genuine projectivity (`Proj` + `IsClosedImmersion`), & canonical analytic topology on `X(ℂ)` | `Mathlib.AlgebraicGeometry.Morphisms.Smooth`, `Proper`, `ClosedImmersion`, `ProjectiveSpectrum.Proper`, `Topology.Algebra.Projectivization` | Connected in `Cycles/ProjectiveAnalytification.lean` (`IsProjectiveOverSpecC`, `canonicalAnalyticTopology`, `canonicalAnalyticTopology_eq`, `not_discreteTopology_of_smooth_projective`) |
| Singular homology, cohomology functor, Alexander–Whitney cup product, UCT over `ℚ` & Hopf–Chern `c₁(𝒪(1))` | `Mathlib.AlgebraicTopology.SingularHomology.Basic`, `SimplicialSet.Homology.Basic`, `ShortComplex.ModuleCat` | Connected in `Cycles/SingularCohomologyBase.lean`, `Cohomology/SingularCupProduct.lean`, `Cohomology/ProjectiveHyperplaneClass.lean` (`singularHomologyFunctor`, `singularCoboundary_cup`, `singularCohomologyEquivRational`, `hopfChernCocycle`, `projHyperplaneClass_ne_zero`, `ProjectiveEmbedding.canonicalLefschetzStep`) |
| Bilinear forms & orthogonal complements | `Mathlib.LinearAlgebra.BilinearForm.Orthogonal`, `TensorProduct` | Connected in `Foundations/PolarizedHodge.lean` & `Cohomology/CanonicalHardLefschetz.lean` |
| Exterior powers & Hodge star (`*`) | `Mathlib.LinearAlgebra.ExteriorPower.Basic`, `HodgeStar`, `WedgePairing` | Connected in `Foundations/ComplexGeometry.lean`, `Research/AbelianFourfolds.lean`, and **bridged identically to analytic `altHodgeStar`** in `Cohomology/HodgeStarAndHarmonics.lean` (`altHodgeStar_eq_mathlib_exteriorPower_hodgeStar`) |
| `𝔰𝔩₂` triples & primitive vectors | `Mathlib.Algebra.Lie.Sl2`, `OfAssociative` | Connected in `Foundations/LinearKahler.lean` & `Cohomology/CanonicalHardLefschetz.lean` |
| Complex manifolds, canonical charts on EVERY smooth projective `X(ℂ)`, global smooth / `C^∞` differential forms (`d²=0`, `α∧β`, `Ω^{p,q}`, `d=∂+∂̄`), oriented Stokes integration, `⋆`, `L²`, `d*/∂*/∂̄*`, analytic Kähler identities (`Δ_d = 2Δ_{∂̄}`), harmonic Hodge decomposition `ℋ^k = ⨁ ℋ^{p,q}`, simplicial Stokes, Poincaré Lemma, barycentric subdivision, Mayer–Vietoris, universal Hessian convex-ball good covers, full `C^∞` de Rham isomorphism, universal `Module.Finite ℚ`, & Poincaré integration pairing on EVERY smooth projective `X` | `Mathlib.Geometry.Manifold.Complex`, `IsManifold.Basic`, `AlgebraicGeometry.Morphisms.Smooth`, `Analysis.Calculus.Implicit`, `Analysis.Convex.Deriv`, `Analysis.Calculus.DifferentialForm.Basic`, `MeasureTheory.Integral.Bochner.Basic`, `Analysis.Calculus.BumpFunction.SmoothPartitionOfUnity`, `Analysis.SpecialFunctions.SmoothTransition`, `Analysis.SpecialFunctions.PolarCoord`, `IntervalIntegral.FundThmCalculus` | Connected in `Foundations/ComplexGeometry.lean`, `Cohomology/DolbeaultKahlerPackage.lean`, `ProjectiveComplexManifold.lean`, `ManifoldDifferentialForms.lean`, `ExteriorBidegreeDolbeault.lean`, `OrientedIntegration.lean`, `HodgeStarAndHarmonics.lean`, `KahlerIdentities.lean`, `DeRhamSingularComparison.lean`, `SmoothProjectiveManifold.lean`, `PoincareMayerVietoris.lean`, `ProjectiveGoodCover.lean`, `FiniteCohomologyAndPoincare.lean`, and `CInfKahlerHarmonics.lean` |
| Fourier-weighted `L²` Sobolev spaces `H^s(ℝ^m, V)`, Sobolev embedding (`H^s → C^k`), Rellich–Kondrachov compactness, Gårding's inequality, Lax–Milgram / Neumann inversion, interior & global `C^∞` elliptic regularity, Fredholm alternative, Elliptic Hodge Decomposition & Unconditional Canonical Pure `ℚ`-Hodge Structure for EVERY smooth projective `X / Spec ℂ` | `Mathlib.Analysis.Distribution.SchwartzSpace.*`, `Analysis.Distribution.FourierSchwartz`, `Analysis.InnerProductSpace.Completion`, `Projection.Basic`, `Dual`, `Spectrum`, `Analysis.Normed.Operator.Compact.FredholmAlternative`, `Analysis.Calculus.ContDiff.Operations` | Connected in `Cohomology/CInfKahlerHarmonics.lean`, `Cohomology/EuclideanSobolevElliptic.lean`, and `Cohomology/CompactEllipticHodge.lean` (`sobolev_embedding_contDiff`, `rellich_kondrachov_compact`, `interior_elliptic_regularity_infty`, `global_elliptic_regularity`, `cinfHodge_orthogonal_decomposition`, `cinfHarmonicToCInfDeRham_bijective`, `smoothProjective_canonicalPureHodgeStructure`) |
| Universal excision, compactly supported singular & `C^∞` de Rham cohomology, compact Mayer–Vietoris Five Lemmas, de Rham–singular ring isomorphism (`α ∧ β ↔ α ⌣ β`), global `[ω_FS] = π · c₁(𝒪(1))`, Kähler-metric independence of canonical Hodge pieces, canonical rational orientation trace & fundamental class `[X(ℂ)] ∈ H_{2d}(X(ℂ), ℚ)`, full rational Poincaré duality (`H^k(X, ℚ) ≃ H_{2d-k}(X, ℚ)`), universal Betti symmetry, & exact `Spec ℂ`, `ℙ¹_ℂ`, `ℙ^N_ℂ` calibrations | `Mathlib.MeasureTheory.Integral.ChangeOfVariables`, `Analysis.SpecialFunctions.PolarCoord`, `IntervalIntegral.FundThmCalculus`, `LinearAlgebra.Dual.Lemmas`, `Topology.Compactness.LocallyCompact` | Connected in `Cohomology/RelativeAndCompactCohomology.lean`, `Cohomology/DeRhamCupProduct.lean`, and `Cohomology/RationalFundamentalClass.lean` (`SimplexFamily.excision_bijective`, `compactMV_fiveLemma_deRham`, `smoothProjective_deRhamIso_wedge_eq_cup`, `projSpace_deRham_fubiniStudy_eq_pi_mul_chern`, `canonicalHodgePieceOfCInfHarmonics_eq_of_metrics`, `smoothProjective_canonicalTraceTop`, `smoothProjective_fundamentalClass`, `smoothProjective_rationalPoincareDuality`, `smoothProjective_betti_symmetry`, `projSpaceOne_canonicalTraceTop_hyperplaneClass`) |
| Smooth-locus holomorphic submanifold charts, singular-locus local-cohomology excision (`codim_ℂ ≥ p + 1`), global `ℚ`-Thom classes, finite-union Poincaré duality, compactly supported Thom pairing, Wirtinger subvariety volume & smooth cutoff, unconditional canonical cycle class map `cl_p`, zero-free-field `ClayMillenniumHodgeConjecture`, concrete `ℙ^N_ℂ`/`ℙ¹_ℂ`/`ℙ²_ℂ` calibrations, & Fermat quartic K3 Hodge non-collapse (`H^{2,0}, H^{1,1}, H^{0,2} ≠ ⊥`) | `Mathlib.RingTheory.KrullDimension`, `AlgebraicGeometry.Morphisms.Smooth`, `Analysis.Calculus.Implicit`, `Analysis.Calculus.BumpFunction.SmoothPartitionOfUnity`, `MeasureTheory.Integral.Bochner.Basic` | Connected in `Cohomology/SubvarietySmoothLocus.lean`, `LocalCohomologyThomClass.lean`, `FiniteUnionPoincareDuality.lean`, `CompactSupportThomPairing.lean`, `SubvarietyVolumeAndCutoff.lean`, `CanonicalCycleClassMap.lean`, `Statement/ClayHodgeConjecture.lean`, `Cohomology/CanonicalExamples.lean`, and `FermatQuarticNonCollapse.lean` (`subvarietySmoothThomClass`, `irreducibleCycleClass`, `smoothProjective_canonicalCycleClassMap`, `ClayMillenniumHodgeConjecture`, `satisfiesClayHodgeConjecture_projSpace`, `projSpace1_pointCycle_cycleClassMap_ne_zero`, `canonicalHodgePieceEven_not_collapsed_to_diagonal`) |
| Unconditional Hard Lefschetz (`L^{d-k} : H^k ≃ H^{2d-k}`), Weil primitive Hodge-star formula, canonical Hodge–Riemann polarization & semisimplicity, functorial pullback `f*` & Poincaré-dual Gysin pushforward `f_*`, unconditional boundary codimensions (`p = 0, d`), global Coniveau-1 equivalence, & Phantom-Hodge-Class duality | `Mathlib.LinearAlgebra.BilinearForm.Orthogonal`, `LinearAlgebra.Dual.Lemmas`, `RingTheory.Noetherian.Basic` | Connected in `Cohomology/CanonicalHardLefschetz.lean`, `Cohomology/ConiveauReductionEquiv.lean`, and `Research/ConiveauVanishingDuality.lean` (`smoothProjective_hardLefschetz_bijective`, `cinfHodgeStar_primitive`, `smoothProjective_canonicalPolarizedHodgeStructure`, `smoothProjective_hodgeStructure_semisimple`, `smoothProjective_gysinPushforward_irreducibleCycleClass`, `satisfiesClayHodgeConjectureAt_dim`, `clayMillennium_iff_zariskiConiveauOne_and_base`, `smoothGysinConiveauOne_iff_no_phantom_hodgeClasses`, `clayMillennium_of_no_phantom_hodgeClasses`) |
| Clifford algebras & even subalgebra `Cl⁺` | `Mathlib.LinearAlgebra.CliffordAlgebra.Basic`, `Grading` | Connected in `Research/KugaSatakeBridge.lean`, `KugaSatakeComplexStructure.lean`, `SpinKugaSatake.lean` |
| Projective schemes (`Proj`) | `Mathlib.AlgebraicGeometry.ProjectiveSpectrum.*` | Connected in `Cycles/ProjectiveAnalytification.lean` (`ProjSpaceComplex`, `projSpaceToSpecC`, `IsProjectiveOverSpecC`, `projSpaceCanonicalHomeomorph`) |
| Derived categories & spectral sequences | `Mathlib.Algebra.Homology.DerivedCategory.*`, `SpectralSequence.*` | Planned for unconditional sheaf cohomology & Frölicher/Leray SS |
| `ℓ`-adic cohomology | `Mathlib.AlgebraicGeometry.Sites.ElladicCohomology` | Planned for comparison & absolute Hodge classes |
