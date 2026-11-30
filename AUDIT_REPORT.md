# AUDIT_REPORT.md

## 1. Tek Resmi Sıfır-Serbest-Alanlı İfade (`ClayMillenniumHodgeConjecture`)

### `HodgeConjecture/Statement/ClayHodgeConjecture.lean` (L57-L78)

```lean
def SatisfiesClayHodgeConjectureAt {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) : Prop :=
  ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p).hodgeClasses,
    ∃ z : RationalCodimCycle X p,
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z = α

/-- **Official Zero-Free-Field Full Hodge Conjecture** (`SatisfiesClayHodgeConjecture`) for a
smooth complex projective variety `toSpecC : X ⟶ Spec ℂ` of dimension `d`: holds at every
codimension `p : ℕ`. -/
def SatisfiesClayHodgeConjecture {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] : Prop :=
  ∀ p : ℕ, SatisfiesClayHodgeConjectureAt d toSpecC p

/-- **Clay Mathematics Institute Millennium Prize Problem — The Hodge Conjecture**
(`ClayMillenniumHodgeConjecture`):
Every smooth complex projective algebraic variety `X / Spec ℂ` of any complex dimension `d : ℕ`
satisfies the canonical zero-free-field Hodge Conjecture at every codimension `p : ℕ`. -/
def ClayMillenniumHodgeConjecture : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
    SatisfiesClayHodgeConjecture d toSpecC
```

> **Sıfır Serbest Alan & Sıfır Paketli Sarmalayıcı Garantisi:** Proje içinde herhangi bir serbest
> alanlı paket yapısı veya eski sarmalayıcı modül bulunmamaktadır; tüm kütüphane (`103` dosya,
> `199.073` satır) doğrudan `SmoothOfRelativeDimension d toSpecC` ve
> `IsProjectiveOverSpecC toSpecC` üzerinde tanımlı kanonik nesnelerle çalışır.

## 2. Kanonik `def` Gövdeleri (`hodgePiece`, `cycleClassMap`, `traceTop`, `lefschetzStep`, Hard Lefschetz & Gysin)

### 2.1 `hodgePiece` ve Saf / Polarize $\mathbb{Q}$-Hodge Yapısı

#### `HodgeConjecture/Cohomology/CInfKahlerHarmonics.lean`

```lean
def canonicalHodgePieceOfCInfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    (r : ℤ) :
    Submodule ℂ (Complexification (RationalSingularCohomology (TopCat.of M) k)) :=
  if 0 ≤ r then
    (CInfHarmonicBidegree g k r.toNat).map
      (cinfHarmonicToComplexSingularEquiv g k hsurj hDR hSing).toLinearMap
  else ⊥
```

#### `HodgeConjecture/Cohomology/CompactEllipticHodge.lean`

```lean
def smoothProjective_kahlerMetric
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC] :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    KahlerManifoldMetric d (ComplexPoints toSpecC) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  ((Classical.choice hproj.exists_closedImmersion).holomorphicImmersion
    (d := d)).inducedKahlerMetric

def smoothProjective_canonicalPureHodgeStructure
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    PureHodgeStructure (k : ℤ) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  haveI := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  canonicalPureHodgeStructureOfCInfHarmonics
    (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) k).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
```

#### `HodgeConjecture/Cohomology/DeRhamCupProduct.lean`

```lean
def smoothProjective_canonicalPureHodgeStructureEven
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    PureHodgeStructure (2 * (p : ℤ)) :=
  let H := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * p)
  { carrier := H.carrier
    addCommGroup := H.addCommGroup
    moduleQ := H.moduleQ
    finiteDimensional := H.finiteDimensional
    hodgePiece := H.hodgePiece
    isInternal := H.isInternal
    hodgeSymmetry := fun r x hx ↦ by
      have hs := H.hodgeSymmetry r x hx
      have hEq : ((2 * p : ℕ) : ℤ) - r = 2 * (p : ℤ) - r := by push_cast; ring
      rwa [hEq] at hs }
```

### 2.2 Kanonik Rasyonel Döngü Sınıfı Haritası (`smoothProjective_canonicalCycleClassMap`)

#### `HodgeConjecture/Cohomology/LocalCohomologyThomClass.lean`

```lean
def subvarietyThomClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    (contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
      (subvarietyComplexPoints toSpecC η)ᶜ (2 * p) :=
  (subvariety_excision_singularLocus_equiv (d := d) (p := p) (toSpecC := toSpecC) η hη).symm
    (subvarietySmoothThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)

def irreducibleCycleClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) :=
  contCohomEquivRationalSingular (ComplexPoints toSpecC) (2 * p)
    (((contSimplexFamily (ComplexPoints toSpecC)).relativePairSES ℚ
      (subvarietyComplexPoints toSpecC η)ᶜ).i.cohom (2 * p)
      (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη))
```

#### `HodgeConjecture/Cohomology/CanonicalCycleClassMap.lean`

```lean
def smoothProjective_canonicalCycleClassMap
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    RationalCodimCycle X p →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) where
  toFun z :=
    finsum fun η : X ↦
      if hη : Order.coheight η = (p : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη
      else 0
```

### 2.3 Kanonik Rasyonel Yönelim İzi (`smoothProjective_canonicalTraceTop`)

#### `HodgeConjecture/Cohomology/RationalFundamentalClass.lean`

```lean
def smoothProjective_canonicalTraceTop
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d) →ₗ[ℚ] ℚ where
  toFun α := (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC) α).choose
```

### 2.4 Kanonik Lefschetz, Hard Lefschetz, Polarizasyon & Konivo / Hayalet-Sınıf İkiliği

- `HodgeConjecture/Cohomology/SingularCupProduct.lean`: `canonicalLefschetzOp`
- `HodgeConjecture/Cohomology/ProjectiveHyperplaneClass.lean`: `ProjectiveEmbedding.canonicalLefschetzStep`, `canonicalLefschetzPow`, `lefschetzToTopCanonical`
- `HodgeConjecture/Cohomology/CanonicalHardLefschetz.lean` (7.491 satır):
  - `smoothProjective_hardLefschetz_bijective`
  - `smoothProjective_hardLefschetz_hodgeClasses_bijective`
  - `cinfHodgeStar_primitive` (Weil ilkel Hodge-yıldızı formülü)
  - `smoothProjective_canonicalPolarizedHodgeStructure` & `smoothProjective_hodgeStructure_semisimple`
- `HodgeConjecture/Cohomology/ConiveauReductionEquiv.lean` (4.122 satır):
  - `smoothProjective_gysinPushforward_irreducibleCycleClass`
  - `satisfiesClayHodgeConjectureAt_dim` & `satisfiesClayHodgeConjectureAt_zero_of_connected`
  - `clayMillennium_implies_zariskiConiveauOne` & `clayMillennium_iff_zariskiConiveauOne_and_base`
- `HodgeConjecture/Research/ConiveauVanishingDuality.lean` (1.362 satır):
  - `hodgeClasses_poincarePairing_nondegenerate`
  - `mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses`
  - `smoothGysinConiveauOne_iff_no_phantom_hodgeClasses` & `clayMillennium_of_no_phantom_hodgeClasses`

### 2.5 Faz 26A & Faz 26B — Koşulsuz `p = 0`, Uygun Morfizma İtme, Lefschetz `(1, 1)`, Bertini & `d ≤ 3`

- **Faz 26A (3 modül · 9.800 satır)**:
  - `HodgeConjecture/Cohomology/UnconditionalCodimZero.lean` (3.242 satır):
    `irreducible_smoothProjective_connectedSpace`, `satisfiesClayHodgeConjectureAt_zero_unconditional`
  - `HodgeConjecture/Cohomology/ProperMorphismPushforward.lean` (5.852 satır):
    `smoothProjective_dominant_dim_le`, `smoothProjective_gysinPushforward_irreducibleCycleClass_of_dim_drop`, `smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism`, `smoothProjective_gysinPushforward_cycleClassMap`, `smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism`, `smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le`, `smoothProjective_blowup_preserves_canonicalAlgebraicClasses`, `smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses`
  - `HodgeConjecture/Research/SmoothMorphismPhantomDuality.lean` (706 satır):
    `smoothMorphismConiveauOne_iff_no_smoothMorphism_phantom`, `clayMillennium_of_smoothMorphismConiveauOne`, `clayMillennium_of_no_smoothMorphism_phantom`
- **Faz 26B (5 modül · 28.797 satır)**:
  - `HodgeConjecture/Cohomology/IntegralCechDolbeaultLineBundle.lean` (5.542 satır):
    `exists_dbar_sol_polydisc`, `exists_ddbar_potential_polydisc`, `exists_hermHolLineBundle_of_hodgeClass_one`
  - `HodgeConjecture/Cohomology/TwistedBochnerKodairaNakano.lean` (6.483 satır):
    `lbLaplacianDbar_sub_del_d1`, `pointwise_nakano_d1_le`, `bochner_kodaira_nakano_ineq`
  - `HodgeConjecture/Cohomology/KodairaHormanderGlobalSection.lean` (6.505 satır):
    `lbGlobalEllipticRegularity`, `exists_smooth_dbar_sol_of_pos_curv`, `exists_nonzero_holomorphic_section_twist`
  - `HodgeConjecture/Cohomology/ChowHypersurfaceLefschetzOneOne.lean` (8.209 satır):
    `satisfiesClayHodgeConjectureAt_of_irreducible`, `exists_properZariskiClosed_superset_zeroLocus`, `poincare_lelong_global_section`, `clay_lefschetz_one_one_unconditional`
  - `HodgeConjecture/Cohomology/BertiniAndLowDimHodge.lean` (2.058 satır):
    `rationalSingularCupUnit_eq_sum_codimZero`, `exists_smooth_hyperplane_section_bertini`, `satisfiesClayHodgeConjectureAt_pred_dim_unconditional`, `clayHodgeConjecture_of_dim_le_three_unconditional`, `clay_counterexample_must_have_dim_ge_four_unconditional`, `clayMillennium_of_no_smoothMorphism_phantom_unconditional`

### 2.6 Faz 26C (Milestone 2) — Cebirsel Chern Karakteri, Global $\mathbb{Q}$-Faktöriyellik Kusuru, Düğümlü Teğet-Koni Engeli & Normal Fonksiyon Köprüsü

- **Faz 26C (3 modül · 3.901 satır · 94 teorem/lemma)**:
  - `HodgeConjecture/Research/AlgebraicChernCharacterEquiv.lean` (1.698 satır · 61 teorem):
    `adamsVandermonde_det_ne_zero`, `adams_eigenvalue_projection`, `satisfiesClayHodgeConjecture_iff_chernCharacter_covers_hodge`, `satisfiesClayHodgeConjectureAt_iff_adamsEigenspace_surjective`, `satisfiesClayHodgeConjecture_iff_topologicalHodgeK_lifts_to_algebraic`, `counterexample_via_kTheory_lifting_obstruction`, `chernCharacter_factorial_denominator_phenomenon`, `clayMillennium_iff_forall_kTheory_bridge_hodgeLifting`, `dimLeThree_topologicalHodgeK_lifts_to_algebraic`, `kTheory_lifting_obstruction_forces_dim_ge_four`, `fourfold_bogomolovDiscriminant_primitive_eq_zero`
  - `HodgeConjecture/Research/QFactorialDefectAndHypersurfaceBlindness.lean` (922 satır · 17 teorem):
    `primitive_pullback_mem_ker_gysinPushforward`, `primitive_mem_ker_scaledAmpleHypersurface_pullback`, `primitive_pullback_pairing_pullback_eq_zero`, `primitive_pullback_mem_ker_gysinPushforward_of_finrank_H2_eq_one`, `residueDegree_pos_of_eq_dim`, `contractedDivisor_gysinPushforward_eq_zero`, `primitive_pullback_ortho_qFactorialTrivialDivisors`, `primitive_pullback_eq_zero_of_subsingleton_qFactorialDefect`, `primitive_detected_by_threefold_iff_nonContracted_surface_witness`, `fourfold_threefold_detection_forces_qFactorialDefect_and_surface`, `nodalSurfaceMap_doublePoint_and_injective`, `nodalSurfaceMap_unramified_bezout`, `nodalSurfaceMap_transverse_tangentPlanes_det`, `nodalSurfaceMap_vanishingPoly_grad_zero`
  - `HodgeConjecture/Research/NormalFunctionSingularityBridge.lean` (1.281 satır · 16 teorem):
    `bertini_pullback_zero_implies_primitive`, `satisfiesClayHodgeConjecture_fourfold_of_no_primitive_phantom`, `noFourfoldPrimitivePhantom_iff_surface_or_defectiveThreefold_of_finrank_H2_eq_one`, `satisfiesClayHodgeConjecture_fourfold_iff_no_surface_ortho_primitive`, `clayMillennium_of_normalFunctionSingularityDetection`, `calabiYau_sextic_isolation_threshold`, `fermatSextic_sporadic_shioda_witness`

### 2.7 Faz 27A–27D (Milestone 3A + 3B) — Genel Çözüm Otoyolu: Çift-Boyutlu Orta-Eşboyut Ana Denkliği, Segre/Fubini Yazışma Hesabı, Köşegen/İzdüşüm Teoremi, $H^{d,0}$ Duvarı & 6-Katlı Calabi–Yau Eşiği

- **Faz 27A (1 modül · 1.276 satır · 21 teorem/lemma)**:
  - `HodgeConjecture/Cohomology/PrimitiveIndexAndBertiniReduction.lean`:
    `primitive_hodgeClasses_poincareSelfPairing_pos`, `fourfold_primitive_selfIntersection_pos`, `primitive_hodgeClasses_eq_zero_iff_selfPairing`, `primitiveMiddleHodge_isCompl_ortho`, `bertini_pullback_injective_of_lt_dim`, `bertini_lefschetzStep_mem_algebraicClasses`, `satisfiesClayHodgeConjectureAt_upperHalf_of_evenMiddle`, `satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle`, `surfaceClasses_allDims_of_fourfold_hodge`, `fivefold_codimThree_of_fourfold_hodge`, `sixfold_codimFour_of_fourfold_hodge`, `clayMillennium_of_lowerHalf_normalFunctionSingularityDetection`
- **Faz 27B (3 modül · 4.552 satır · 88 teorem/lemma)**:
  - `HodgeConjecture/Cohomology/ProjectiveProductSegre.lean` (1.398 satır · 35 teorem):
    `instSmoothOfRelativeDimension_fiberProd`, `instIsClosedImmersion_fiberProdDiag`, `instIsClosedImmersion_segreHom`, `instIsProjectiveOverSpecC_fiberProd`
  - `HodgeConjecture/Cohomology/ProductFubiniTrace.lean` (1.938 satır · 27 teorem):
    `complexPointsFiberProdHomeo_contDiffOn`, `altWedge_prod_stdRealBasis`, `manifoldIntegral_prod_wedge`, `smoothProjective_traceTop_prod_cup`, `smoothProjective_prodFst_gysinPushforward_cup_snd`, `smoothProjective_prodSnd_gysinPushforward_fst_cup`, `rationalSingularCupUnit_mem_canonicalAlgebraicClasses`, `projSpace_exists_unitTrace_algebraicPointClass`
  - `HodgeConjecture/Cohomology/CorrespondenceCalculus.lean` (1.216 satır · 26 teorem):
    `satisfiesClayHodgeConjectureAt_of_le_half_dim_of_evenMiddle`, **`clayMillennium_iff_evenDim_middleCodim`** (`ClayMillenniumHodgeConjecture ↔ EvenDimMiddleHodgeConjecture`), `codimTwo_allDims_of_evenMiddle`, `smoothProjective_pullback_comp`, `smoothProjective_gysinPushforward_comp`, `diagonalClass_mem_canonicalAlgebraicClasses`, **`diagonalClass_correspondenceAction_eq_id`**, `correspondenceAction_mem_hodgeClasses`, **`externalProdClass_correspondenceAction`**, `leftGysinCorr_action_eq_zero_of_pullback_eq_zero`, `rightGysinCorr_action_ortho_of_pullback_eq_zero`, `leftGysinCorr_baseChange_action_eq_zero`, `rightGysinCorr_baseChange_pairing_eq_zero`
- **Faz 27C (1 modül · 1.428 satır · 30 teorem/lemma)**:
  - `HodgeConjecture/Research/CohomologicalDiagonalHodgeTheorem.lean`:
    `no_primitive_phantom_of_cohomologicalDiagonalDecomposition`, **`satisfiesClayHodgeConjecture_fourfold_of_cohomologicalDiagonalDecomposition`**, `primitiveMiddleHodgeOrthoBasisData`, `canonicalPrimitiveHodgeProjector_mem_hodgeClasses`, `canonicalPrimitiveHodgeProjector_action_of_mem`, `canonicalPrimitiveHodgeProjector_action_of_ortho`, `canonicalPrimitiveHodgeProjector_idempotent`, `rightGysinCorr_externalProd_action_eq`, **`hasRightConiveauOneHodgeProjector_iff_no_fourfold_primitive_phantom`**, **`satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector`**, `smoothProjective_hodgePiece_eq_bot_of_gt_dim`, `topHolomorphic_middlePairing_conj_ne_zero`, **`not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot`**, **`fermatQuartic_not_cohomologicalDiagonalDecomposition`**, **`canonicalPrimitiveHodgeProjector_baseChange_kills_topHolomorphic`**
- **Faz 27D (1 modül · 1.303 satır · 16 teorem/lemma + Wave-3 Python Rüzgar Tüneli `scripts/wind_tunnel_wave3.py`)**:
  - `HodgeConjecture/Research/HigherDimDefectAndLefschetzPencilFrontier.lean`:
    `contractedMiddleCycle_gysinPushforward_eq_zero`, `evenDim_primitive_pullback_ortho_qFactorialTrivial`, **`evenDim_primitive_blind_of_subsingleton_defect`**, **`evenDim_primitive_detection_forces_nontrivial_defect`**, `evenDim_defect_capture_dichotomy`, `noEvenDimPrimitivePhantom_iff_lower_or_defective_of_finrank_H2_eq_one`, `evenDim_middle_of_no_primitive_phantom_of_lower_codim`, `evenDim_middle_of_cohomologicalDiagonalDecomposition_of_lower_codim`, **`calabiYau_sixfold_octic_isolation_threshold`**, **`fermatSextic_shiodaAoki_threePlusThree_splitting`**

## 3. Aksiyom ve Yasaklı Kelime Denetimi

### 3.1 `scripts/audit_sorries.ps1` (103 Kayıtlı Lean Dosyası · 199.073 Satır · 3.479 Teorem/Lemma)

```text
$ .\scripts\audit_sorries.ps1
=== Auditing Lean files for sorry / admit / custom axiom / opaque ===
Total Lean source files scanned: 103
Custom axioms found: 0
Opaque declarations found: 0
Sorries/admits found: 0
```

### 3.2 `.\scripts\check.ps1` ve `#print axioms` Çekirdek Doğrulaması (937 Bildirim: 933 Aksiyom Raporu + 4 Sıfır-Aksiyom `decide`)

```text
$ .\scripts\check.ps1
Build completed successfully (8737 jobs library / 8746 jobs with Tests).
Verified theorem axiom reports: 933
(931 standard [propext, Classical.choice, Quot.sound] + 2 [propext, Classical.choice] + 4 pure zero-axiom `decide` = 937 total `#print axioms` in Tests/AxiomCheck.lean; 0 warnings)
=== ALL TESTS & KERNEL CHECKS PASSED ===
Log saved to: D:\Milenyum Projeleri\HodgeConjecture\logs\runs\test_20261130_094627.log
```

Ana sıfır-serbest-alanlı, Faz 25 ve Faz 26A/26B/26C çekirdek `#print axioms` çıktılarından örnekler:

```text
'HodgeConjecture.Statement.SatisfiesClayHodgeConjectureAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.SatisfiesClayHodgeConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.ClayMillenniumHodgeConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.satisfiesClayHodgeConjecture_projSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalPureHodgeStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalCycleClassMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalTraceTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_hardLefschetz_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalPolarizedHodgeStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_hodgeStructure_semisimple' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_gysinPushforward_irreducibleCycleClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.satisfiesClayHodgeConjectureAt_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.satisfiesClayHodgeConjectureAt_zero_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.irreducible_smoothProjective_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_gysinPushforward_cycleClassMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.smoothMorphismConiveauOne_iff_no_smoothMorphism_phantom' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_hermHolLineBundle_of_hodgeClass_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.bochner_kodaira_nakano_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_smooth_dbar_sol_of_pos_curv' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_nonzero_holomorphic_section_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_properZariskiClosed_superset_zeroLocus' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.poincare_lelong_global_section' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.clay_lefschetz_one_one_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.rationalSingularCupUnit_eq_sum_codimZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_smooth_hyperplane_section_bertini' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.satisfiesClayHodgeConjectureAt_pred_dim_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.clayHodgeConjecture_of_dim_le_three_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.clay_counterexample_must_have_dim_ge_four_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.clayMillennium_of_no_smoothMorphism_phantom_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Tests.SolutionHarness.dimLeThree_verified_clay_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_finrank_H2' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_pointCycle_traceTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_pointCycle_cycleClassMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace2_cycleClassMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_canonicalCycleClassMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.fermatQuartic_hodgePiece_2_0_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.fermatQuartic_hodgePiece_1_1_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.fermatQuartic_hodgePiece_0_2_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.canonicalHodgePieceEven_not_collapsed_to_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.dimLeThree_topologicalHodgeK_lifts_to_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.fourfold_bogomolovDiscriminant_primitive_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.primitive_pullback_eq_zero_of_subsingleton_qFactorialDefect' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.fourfold_threefold_detection_forces_qFactorialDefect_and_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.nodalSurfaceMap_vanishingPoly_grad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.bertini_pullback_zero_implies_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.satisfiesClayHodgeConjecture_fourfold_of_no_primitive_phantom' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.noFourfoldPrimitivePhantom_iff_surface_or_defectiveThreefold_of_finrank_H2_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.satisfiesClayHodgeConjecture_fourfold_iff_no_surface_ortho_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.clayMillennium_of_normalFunctionSingularityDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.calabiYau_sextic_isolation_threshold' depends on axioms: [propext, Classical.choice]
'HodgeConjecture.Research.fermatSextic_sporadic_shioda_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.primitive_hodgeClasses_poincareSelfPairing_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.surfaceClasses_allDims_of_fourfold_hodge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.instIsProjectiveOverSpecC_fiberProd' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_traceTop_prod_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.clayMillennium_iff_evenDim_middleCodim' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.diagonalClass_correspondenceAction_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.externalProdClass_correspondenceAction' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.satisfiesClayHodgeConjecture_fourfold_of_cohomologicalDiagonalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.hasRightConiveauOneHodgeProjector_iff_no_fourfold_primitive_phantom' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.fermatQuartic_not_cohomologicalDiagonalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.canonicalPrimitiveHodgeProjector_baseChange_kills_topHolomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.evenDim_primitive_blind_of_subsingleton_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.evenDim_primitive_detection_forces_nontrivial_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.noEvenDimPrimitivePhantom_iff_lower_or_defective_of_finrank_H2_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.evenDim_middle_of_no_primitive_phantom_of_lower_codim' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Research.calabiYau_sixfold_octic_isolation_threshold' depends on axioms: [propext, Classical.choice]
'HodgeConjecture.Research.fermatSextic_shiodaAoki_threePlusThree_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.3 `.lake/packages/mathlib/` Git Hash & Status

```text
$ git -C .lake/packages/mathlib rev-parse HEAD ; git -C .lake/packages/mathlib status --short
31ce06eaadf4a200c0e1407c5f10953cf606b8f8
(clean — zero local modifications)
```

## 4. Somut Örnek (Boşluktan Doğruluk / Vacuity) Testi ($\mathbb{P}^1_{\mathbb{C}}$ ve $\mathbb{P}^2_{\mathbb{C}}$)

### `HodgeConjecture/Cohomology/CanonicalExamples.lean`

```lean
theorem projSpace1_finrank_H2 :
    Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2) = 1 := by
  rw [projSpace_rationalSingularCohomology_finrank.{u} 1 2]
  simp

def projSpace1_pointCycle : RationalCodimCycle (ProjSpaceComplex.{u} 1) 1 :=
  singleCodimCycle (projLinearSubspacePoint.{u} 1 1)
    (projLinearSubspacePoint_coheight.{u} 1 1 le_rfl) 1

theorem projSpace1_pointCycle_traceTop :
    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1)
      (smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
        projSpace1_pointCycle.{u}) = 1

theorem projSpace1_pointCycle_cycleClassMap_ne_zero :
    smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
      projSpace1_pointCycle.{u} ≠ 0

theorem projSpace1_anyPoint_cycleClassMap_ne_zero
    (pt : ComplexPoints (projSpaceToSpecC.{u} 1)) :
    smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
      (singleCodimCycle pt.toSchemePoint (projSpace1_complexPoint_coheight.{u} pt) 1) ≠ 0

theorem projSpace2_finrank_even (p : ℕ) (hp : p ≤ 2) :
    Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 2)))
        (2 * p)) = 1

theorem projSpace2_cycleClassMap_ne_zero (p : ℕ) (hp : p ≤ 2) :
    smoothProjective_canonicalCycleClassMap (d := 2) (toSpecC := projSpaceToSpecC.{u} 2) p ≠ 0
```

## 5. Kırmızı Takım (Red-Team) Kontrolü — Fermat Kuartik K3 Yüzeyi

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean`

```lean
theorem exists_canonicalCycleClassMap_ne_zero :
    ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC) (p : ℕ),
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p ≠ 0

instance instSmoothFermatQuartic : SmoothOfRelativeDimension 2 fermatQuarticToSpecC.{u}

theorem fermatHolomorphicTwoForm_mem_harmonic :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u} ∈
      CInfHarmonicForms
        (smoothProjective_kahlerMetric (d := 2) (toSpecC := fermatQuarticToSpecC.{u})) 2

theorem fermatQuartic_hodgePiece_2_0_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 2 ≠ ⊥

theorem fermatQuartic_hodgePiece_0_2_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 0 ≠ ⊥

theorem fermatQuartic_hodgePiece_1_1_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 1 ≠ ⊥

theorem canonicalHodgePieceEven_not_collapsed_to_diagonal :
    ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC)
      (p : ℕ) (r : ℤ),
      r ≠ (p : ℤ) ∧
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgePiece r ≠ ⊥
```
