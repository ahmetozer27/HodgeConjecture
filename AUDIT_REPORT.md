# AUDIT_REPORT.md

## 1. Ana Yapı (`SmoothProjectiveHodgePackage`)

### `HodgeConjecture/Cycles/CycleClassMap.lean` (L178-L266)

```lean
structure SmoothProjectiveHodgePackage where
  /-- The underlying algebraic scheme `X`. -/
  scheme : Scheme.{u}
  /-- Complex dimension `n = dim_ℂ(X)`. -/
  dim : ℕ
  /-- Structural morphism `X ⟶ Spec ℂ`. -/
  toSpecC : scheme ⟶ SpecComplex.{u}
  /-- Relative smoothness of dimension `dim` over `Spec ℂ` (linking `scheme` and `dim`). -/
  [isSmoothOfDim : SmoothOfRelativeDimension dim toSpecC]
  /-- Explicit projective closed immersion `e : X ↪ ℙ^N_ℂ = Proj (ℂ[X₀, ..., X_N])` over
  `Spec ℂ`. Automatically yields `IsProjectiveOverSpecC toSpecC`, `IsProper toSpecC`,
  `CompactSpace scheme`, the canonical analytic topology on `ComplexPoints toSpecC`, and the
  canonical Alexander–Whitney Lefschetz cup-product operator `X.lefschetzStep` via
  `e^*(c₁(𝒪_{ℙ^N}(1)))`! -/
  projEmbedding : ProjectiveEmbedding toSpecC
  /-- Finite-dimensionality of even rational singular cohomology `H^{2p}_sing(X(ℂ), ℚ)`. -/
  [singularCohomology_finite :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ p : ℕ, Module.Finite ℚ (RationalSingularCohomology (complexPointsTop toSpecC) (2 * p))]
  /-- The `(r, 2p - r)` Hodge piece `H^{r, 2p-r}(X) ⊆ ℂ ⊗_ℚ H^{2p}_sing(X(ℂ), ℚ)`. -/
  hodgePiece :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    (p : ℕ) → ℤ →
      Submodule ℂ
        (Complexification (RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)))
  /-- Internal direct sum `ℂ ⊗_ℚ H^{2p}_sing(X(ℂ), ℚ) = ⨁_r H^{r, 2p-r}(X)`. -/
  hodge_isInternal : ∀ p : ℕ, DirectSum.IsInternal (hodgePiece p)
  /-- Hodge conjugation symmetry `conj(H^{r, 2p-r}(X)) = H^{2p-r, r}(X)`. -/
  hodge_symmetry :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ (p : ℕ) (r : ℤ)
      (x : Complexification (RationalSingularCohomology (complexPointsTop toSpecC) (2 * p))),
      x ∈ hodgePiece p r → complexificationConj _ x ∈ hodgePiece p (2 * (p : ℤ) - r)
  /-- The `ℚ`-linear cycle class map `cl_p : Z^p(X)_ℚ → H^{2p}_sing(X(ℂ), ℚ)`. -/
  cycleClassMap :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    (p : ℕ) →
      RationalCodimCycle scheme p →ₗ[ℚ]
        RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)
  /-- Every algebraic cycle class is a rational Hodge class of bidegree `(p, p)`. -/
  cycleClassMap_mem_hodgeClasses' :
    ∀ (p : ℕ) (z : RationalCodimCycle scheme p),
      complexificationMap _ (cycleClassMap p z) ∈ hodgePiece p (p : ℤ)
  /-- **Step-by-Step Cycle Hyperplane Intersection (`z ↦ z · H`)**:
  intersects a codimension-`p` rational algebraic cycle with the ample hyperplane section `H`
  to produce a codimension-`(p + 1)` rational algebraic cycle. -/
  hyperplaneIntersectStep :
    (p : ℕ) → RationalCodimCycle scheme p →ₗ[ℚ] RationalCodimCycle scheme (p + 1)
  /-- The **canonical** Alexander–Whitney Lefschetz hyperplane operator
  `L_e = (- ⌣ e^*(c₁(𝒪(1))))` preserves rational Hodge classes (mapping `(p, p)` Hodge classes to
  `(p + 1, p + 1)` Hodge classes). -/
  lefschetzStep_mem_hodgeClasses' :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ (p : ℕ)
      (α : RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)),
      complexificationMap _ α ∈ hodgePiece p (p : ℤ) →
        complexificationMap _ (projEmbedding.canonicalLefschetzStep p α) ∈
          hodgePiece (p + 1) ((p + 1 : ℕ) : ℤ)
  /-- **Step-by-Step Hyperplane Intersection Compatibility of the Cycle Class Map**:
  for every codimension `p : ℕ` and cycle `z ∈ Z^p(X)_ℚ`, the cycle class of the hyperplane
  section `z · H ∈ Z^{p+1}(X)_ℚ` equals the **canonical** Lefschetz cup-product
  `projEmbedding.canonicalLefschetzStep p (cl_p(z))`. -/
  cycleClassMap_hyperplaneIntersectStep :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ (p : ℕ) (z : RationalCodimCycle scheme p),
      cycleClassMap (p + 1) (hyperplaneIntersectStep p z) =
        projEmbedding.canonicalLefschetzStep p (cycleClassMap p z)
  /-- Top-degree orientation trace map `∫_{X(ℂ)} : H^{2n}_sing(X(ℂ), ℚ) → ℚ`. -/
  traceTop :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * dim) →ₗ[ℚ] ℚ
  /-- **Top-Degree Calibration**: on top-codimension 0-cycles `z ∈ Z^n(X)_ℚ`, the cycle class map
  followed by `traceTop` agrees identically with Mathlib's `AlgebraicCycle.degree toSpecC`. -/
  traceTop_cycleClassMap :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    have : CompactSpace scheme := compactSpace_of_isProperToSpecC toSpecC
    ∀ z : RationalCodimCycle scheme dim,
      traceTop (cycleClassMap dim z) = AlgebraicCycle.degree toSpecC z.val
  /-- **Fundamental Projective Hyperplane Degree Witness (`deg_H(X) ≠ 0`)**:
  there exists a fundamental rational codimension-`0` cycle `z₀ ∈ Z⁰(X)_ℚ` (such as `[X]`) whose
  iterated top hyperplane intersection `z₀ · H^{dim} ∈ Z^{dim}(X)_ℚ` has non-zero Mathlib degree
  `AlgebraicCycle.degree toSpecC`. -/
  exists_fundamental_hyperplaneDegree_ne_zero :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    have : CompactSpace scheme := compactSpace_of_isProperToSpecC toSpecC
    ∃ z₀ : RationalCodimCycle scheme 0,
      AlgebraicCycle.degree toSpecC
        (hyperplaneIntersectToTopOf hyperplaneIntersectStep dim 0 z₀).val ≠ 0

```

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

### `HodgeConjecture/Statement/HodgeConjecture.lean` (L49-L51)

```lean
def SatisfiesHodgeConjectureAt (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) : Prop :=
  ∀ α ∈ (X.cohomology p).hodgeClasses,
    ∃ z : RationalCodimCycle X.scheme p, X.cycleClassMap p z = α
```

### `HodgeConjecture/Statement/HodgeConjecture.lean` (L83-L84)

```lean
def SatisfiesHodgeConjecture (X : SmoothProjectiveHodgePackage.{u}) : Prop :=
  ∀ p : ℕ, SatisfiesHodgeConjectureAt X p
```

## 2. Kanonik `def` Gövdeleri (`hodgePiece`, `cycleClassMap`, `traceTop`, `lefschetzStep`, `hyperplaneIntersectStep`)

### 2.1 `hodgePiece`

### `HodgeConjecture/Cohomology/CInfKahlerHarmonics.lean` (L4588-L4600)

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

### `HodgeConjecture/Cohomology/CInfKahlerHarmonics.lean` (L4716-L4728)

```lean
def canonicalPureHodgeStructureOfCInfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    [Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) k)] :
    PureHodgeStructure (k : ℤ) where
  carrier := RationalSingularCohomology (TopCat.of M) k
  hodgePiece := canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing
  isInternal := canonicalHodgePieceOfCInfHarmonics_isInternal g k hsurj hDR hSing
  hodgeSymmetry := canonicalHodgePieceOfCInfHarmonics_symmetry g k hsurj hDR hSing
```

### `HodgeConjecture/Cohomology/CompactEllipticHodge.lean` (L4762-L4771)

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
```

### `HodgeConjecture/Cohomology/CompactEllipticHodge.lean` (L4795-L4806)

```lean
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

### `HodgeConjecture/Cohomology/CompactEllipticHodge.lean` (L4983-L4991)

```lean
def canonicalPureHodgeStructure (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    PureHodgeStructure (k : ℤ) :=
  letI := X.chartedSpace
  letI := X.isManifold
  haveI := X.rationalSingularCohomology_finite k
  canonicalPureHodgeStructureOfCInfHarmonics X.kahlerMetric k
    (X.cinfHarmonicToCInfDeRham_bijective k).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := X.dim) (toSpecC := X.toSpecC) k)
    (smoothProjective_singularToSmoothSingular_bijective (d := X.dim) (toSpecC := X.toSpecC) k)
```

### `HodgeConjecture/Cohomology/DeRhamCupProduct.lean` (L3587-L3601)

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

### 2.2 `cycleClassMap`

### `HodgeConjecture/Cohomology/LocalCohomologyThomClass.lean` (L9780-L9911)

```lean
def subvarietySmoothThomClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    (contSimplexFamily U₀).RelativeCohomology ℚ (Subtype.val ⁻¹' Z_ptsᶜ) (2 * p) :=
  match p, hη with
  | 0, hη => by
    classical
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
      (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
        continuous_subtypeVal⟩
    -- Codimension `0`: `S_reg = U₀ ∩ Z_pts` is clopen in `U₀`, glue `1` on `S_reg` and `0` on `A₀`!
    have hZ_open : IsOpen (Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts) := by
      rw [isOpen_iff_forall_mem_open]
      intro y hy
      have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
      obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := 0) η hη y.val hy_sm
      refine ⟨Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source, fun y' hy' ↦ ?_,
        Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal, Φ.mem_source⟩
      exact (Φ.mem_subvariety_iff y'.val hy').mpr (Subsingleton.elim _ _)
    let U_Z : Opens U₀ := ⟨Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts, hZ_open⟩
    have hcov0 : U_Z ⊔ A₀ = ⊤ := by
      apply Opens.ext; ext y
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      exact em (y.val ∈ Z_pts)
    have hEmpty : IsEmpty (U_Z ⊓ A₀ : Opens U₀) := ⟨fun p ↦ p.prop.2 p.prop.1⟩
    have : Subsingleton (((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) 0) :=
      ((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).relativeCohomology_subsingleton_isEmpty
        ℚ _ 0
    let one_Z : ((contSimplexFamily U₀).restrictOpens U_Z).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) 0 :=
      Submodule.Quotient.mk ⟨⟨fun _ ↦ 1, fun σ hσ ↦ by
        obtain ⟨q, hq⟩ := (((contSimplexFamily U₀).restrictOpens U_Z).simplexRange_nonempty σ)
        exact ((hσ hq) q.prop).elim⟩, by
        apply Subtype.ext; funext σ
        change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
        rw [Fin.sum_univ_two]; norm_num⟩
    exact ((contSimplexFamily U₀).relativeOpenMV_gluing ℚ hcov0 A₀ 0 (fun _ hm ↦ nomatch hm)
      one_Z 0 (Subsingleton.elim _ _)).choose
  | p' + 1, hη => by
    classical
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
      (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
        continuous_subtypeVal⟩
    have hvan : ∀ (O : Opens U₀) (m : ℕ), 2 * (p' + 1) = m + 1 →
        Subsingleton (((contSimplexFamily U₀).restrictOpens O).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A₀ : Set U₀)) m) := by
      intro O m hm
      have hm_lt : m < 2 * (p' + 1) := by omega
      let S_O : Set O := {y | y.val.val ∈ Z_pts}
      have hSO_cl : IsClosed S_O :=
        (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage
          (continuous_subtypeVal.comp continuous_subtypeVal)
      have hcharts_O : ∀ y ∈ S_O,
          ∃ e : OpenPartialHomeomorph O ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)),
            y ∈ e.source ∧ ∀ y' ∈ e.source, y' ∈ S_O ↔ (e y').2 = 0 := by
        intro y hy
        have hy_sm : y.val.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η :=
          ⟨hy, y.val.prop⟩
        obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p' + 1)
          η hη y.val.val hy_sm
        let e_tot := ((O.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans
          (U₀.openPartialHomeomorphSubtypeCoe ⟨y.val⟩)).trans Φ.toOpenPartialHomeomorph
        refine ⟨e_tot, ⟨⟨trivial, trivial⟩, Φ.mem_source⟩, fun y' hy' ↦ ?_⟩
        exact Φ.mem_subvariety_iff y'.val.val hy'.2
      have hcompl_eq : S_Oᶜ = Subtype.val ⁻¹' (A₀ : Set U₀) := rfl
      have : Subsingleton ((contSimplexFamily O).RelativeCohomology ℚ
          (Subtype.val ⁻¹' (A₀ : Set U₀)) m) := by
        rw [← hcompl_eq]
        exact submanifold_relativeCohomology_subsingleton (d := d) (q := p' + 1) S_O hSO_cl
          hcharts_O hm_lt
      exact (SimplexFamily.contRestrictOpensRelativeEquiv ℚ O (A₀ : Set U₀)
        m).injective.subsingleton
    let Z_reg_sub :=
      {z : ComplexPoints toSpecC // z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η}
    let pickChart (w : Z_reg_sub) : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η w.val :=
      Classical.choice (exists_holomorphicSubmanifoldChart_subvariety η hη w.val w.prop)
    let U_cov : Unit ⊕ Z_reg_sub → Opens U₀ := fun idx ↦
      match idx with
      | Sum.inl () => A₀
      | Sum.inr w => chartOpenInSmoothLocus (pickChart w)
    have hU_cov : ⨆ idx, U_cov idx = ⊤ := by
      apply Opens.ext; ext y
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      by_cases hy : y.val ∈ Z_pts
      · have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
        exact Opens.mem_iSup.mpr ⟨Sum.inr ⟨y.val, hy_sm⟩, (pickChart ⟨y.val, hy_sm⟩).mem_source⟩
      · exact Opens.mem_iSup.mpr ⟨Sum.inl (), hy⟩
    let τ_loc : ∀ idx, ((contSimplexFamily U₀).restrictOpens (U_cov idx)).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1)) := fun idx ↦
      match idx with
      | Sum.inl () => 0
      | Sum.inr w => localSubmanifoldThomClass (pickChart w)
    have hoverlap : ∀ i j,
        ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
            (inf_le_left : U_cov i ⊓ U_cov j ≤ U_cov i)
            (A₀ : Set U₀)).cohom (2 * (p' + 1)) (τ_loc i) =
          ((contSimplexFamily U₀).restrictOpensLeRelativeHom ℚ
            (inf_le_right : U_cov i ⊓ U_cov j ≤ U_cov j)
            (A₀ : Set U₀)).cohom (2 * (p' + 1)) (τ_loc j) := by
      intro i j
      rcases i with ⟨⟩ | w₁ <;> rcases j with ⟨⟩ | w₂
      · simp [τ_loc]
      · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
            (Set.univ : Set (U_cov (Sum.inl ()) ⊓ U_cov (Sum.inr w₂) : Opens U₀)) := by
          ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.1
        have : Subsingleton (((contSimplexFamily U₀).restrictOpens
            (U_cov (Sum.inl ()) ⊓ U_cov (Sum.inr w₂))).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
          rw [huniv]
          exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
            ℚ (2 * (p' + 1))
        exact Subsingleton.elim _ _
      · have huniv : Subtype.val ⁻¹' (A₀ : Set U₀) =
            (Set.univ : Set (U_cov (Sum.inr w₁) ⊓ U_cov (Sum.inl ()) : Opens U₀)) := by
          ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact p.prop.2
        have : Subsingleton (((contSimplexFamily U₀).restrictOpens
            (U_cov (Sum.inr w₁) ⊓ U_cov (Sum.inl ()))).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀)) (2 * (p' + 1))) := by
          rw [huniv]
          exact ((contSimplexFamily U₀).restrictOpens _).relativeCohomology_subsingleton_univ
            ℚ (2 * (p' + 1))
        exact Subsingleton.elim _ _
      · exact localSubmanifoldThomClass_overlap_eq (pickChart w₁) (pickChart w₂)
    exact ((contSimplexFamily U₀).relativeCohomology_gluing_of_cover ℚ A₀ (2 * (p' + 1))
      hvan U_cov hU_cov τ_loc hoverlap).choose
```

### `HodgeConjecture/Cohomology/LocalCohomologyThomClass.lean` (L10043-L10061)

```lean
def subvarietyThomClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    (contSimplexFamily (ComplexPoints toSpecC)).RelativeCohomology ℚ
      (subvarietyComplexPoints toSpecC η)ᶜ (2 * p) :=
  (subvariety_excision_singularLocus_equiv (d := d) (p := p) (toSpecC := toSpecC) η hη).symm
    (subvarietySmoothThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)

/-- **Canonical Rational Cycle Class (`irreducibleCycleClass`)**:
image of `subvarietyThomClass η hη` under `(X(ℂ), ∅) → (X(ℂ), X(ℂ) \ Z(ℂ))` in
`RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)`! -/
def irreducibleCycleClass {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) :=
  contCohomEquivRationalSingular (ComplexPoints toSpecC) (2 * p)
    (((contSimplexFamily (ComplexPoints toSpecC)).relativePairSES ℚ
      (subvarietyComplexPoints toSpecC η)ᶜ).i.cohom (2 * p)
      (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη))
```

### `HodgeConjecture/Cohomology/CanonicalCycleClassMap.lean` (L428-L454)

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
  map_add' z₁ z₂ := by
    have hfin₁ := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z₁
    have hfin₂ := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z₂
    rw [← finsum_add_distrib hfin₁ hfin₂]
    refine finsum_congr fun η ↦ ?_
    split_ifs with hη
    · change (z₁.val η + z₂.val η) • _ = _
      rw [add_smul]
    · simp
  map_smul' q z := by
    have hfin := canonicalCycleClassMap_summand_finite_support (d := d) (toSpecC := toSpecC) p z
    rw [RingHom.id_apply, smul_finsum' q hfin]
    refine finsum_congr fun η ↦ ?_
    split_ifs with hη
    · change (q * z.val η) • _ = _
      rw [mul_smul]
    · simp
```

### `HodgeConjecture/Cohomology/CanonicalCycleClassMap.lean` (L2130-L2133)

```lean
def canonicalCycleClassMap (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalCodimCycle X.scheme p →ₗ[ℚ]
      RationalSingularCohomology X.analyticSpace (2 * p) :=
  smoothProjective_canonicalCycleClassMap (d := X.dim) (toSpecC := X.toSpecC) p
```

### 2.3 `traceTop`

### `HodgeConjecture/Cohomology/FiniteCohomologyAndPoincare.lean` (L436-L444)

```lean
def smoothProjective_canonicalTraceTopC {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d))
      →ₗ[ℂ] ℂ :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  (cinfDeRhamTraceTop d (ComplexPoints toSpecC)).comp
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)).symm.toLinearMap
```

### `HodgeConjecture/Cohomology/RationalFundamentalClass.lean` (L3408-L3434)

```lean
def smoothProjective_canonicalTraceTop
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d) →ₗ[ℚ] ℚ where
  toFun α := (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC) α).choose
  map_add' α β := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_add,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        (α + β)).choose_spec.symm,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        α).choose_spec.symm,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        β).choose_spec.symm,
      map_add, map_add]
  map_smul' r α := by
    apply Rat.cast_injective (α := ℂ)
    rw [RingHom.id_apply, smul_eq_mul, Rat.cast_mul,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        (r • α)).choose_spec.symm,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        α).choose_spec.symm]
    have hsm : complexificationMap _ (r • α) = (r : ℂ) • complexificationMap _ α := by
      change (1 : ℂ) ⊗ₜ[ℚ] (r • α) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] α)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        Algebra.smul_def, smul_eq_mul, mul_one, mul_one]; rfl
    rw [hsm, map_smul, smul_eq_mul]
```

### `HodgeConjecture/Cohomology/RationalFundamentalClass.lean` (L4993-L4995)

```lean
def canonicalTraceTop (X : SmoothProjectiveHodgePackage.{u}) :
    RationalSingularCohomology X.analyticSpace (2 * X.dim) →ₗ[ℚ] ℚ :=
  smoothProjective_canonicalTraceTop (d := X.dim) (toSpecC := X.toSpecC)
```

### 2.4 `lefschetzStep`

### `HodgeConjecture/Cohomology/SingularCupProduct.lean` (L1152-L1154)

```lean
def canonicalLefschetzOp (T : TopCat.{u}) (h : RationalSingularCohomology T 2) (p : ℕ) :
    RationalSingularCohomology T (2 * p) →ₗ[ℚ] RationalSingularCohomology T (2 * (p + 1)) :=
  (rationalSingularCupProduct T (2 * p) 2).flip h
```

### `HodgeConjecture/Cohomology/ProjectiveHyperplaneClass.lean` (L1812-L1826)

```lean
def ProjectiveEmbedding.canonicalLefschetzStep {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (p : ℕ) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * (p + 1)) :=
  canonicalLefschetzOp (complexPointsTop toSpecC) e.hyperplaneClass p

/-- **Iterated Canonical Lefschetz Operator `L_e^k`**: applies `e.canonicalLefschetzStep` `k`
times starting from degree `2 * p` to degree `2 * (p + k)`! -/
def ProjectiveEmbedding.canonicalLefschetzPow {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (p k : ℕ) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * (p + k)) :=
  match k with
  | 0 => LinearMap.id
  | k + 1 => (e.canonicalLefschetzStep (p + k)).comp (e.canonicalLefschetzPow p k)
```

### `HodgeConjecture/Cohomology/ProjectiveHyperplaneClass.lean` (L1842-L1859)

```lean
def ProjectiveEmbedding.iterLefschetzToTop {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (d k p : ℕ)
    (hk : d - p = k) (hp : p ≤ d) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * d) :=
  match k, hk with
  | 0, _ => cohomCast (by omega)
  | k + 1, _ =>
    (e.iterLefschetzToTop d k (p + 1) (by omega) (by omega)).comp (e.canonicalLefschetzStep p)

/-- **Canonical Top Lefschetz Operator `L_e^{d - p}`**:
equals `LinearMap.id` at `p = d`, factors as `L_e^{d - (p + 1)} ∘ L_e` for every `p + 1 ≤ d`,
and is `0` for `p > d`! -/
def ProjectiveEmbedding.lefschetzToTopCanonical {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (d p : ℕ) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * d) :=
  if h : p ≤ d then e.iterLefschetzToTop d (d - p) p rfl h else 0
```

### `HodgeConjecture/Cycles/CycleClassMap.lean` (L305-L308)

```lean
def lefschetzStep (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalSingularCohomology X.analyticSpace (2 * p) →ₗ[ℚ]
      RationalSingularCohomology X.analyticSpace (2 * (p + 1)) :=
  X.projEmbedding.canonicalLefschetzStep p
```

### 2.5 `hyperplaneIntersectStep`

### `HodgeConjecture/Cycles/CycleClassMap.lean` (L113-L127)

```lean
def iterHyperplaneIntersectToTop {S : Scheme.{u}}
    (step : (p : ℕ) → RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S (p + 1))
    (d k p : ℕ) (hk : d - p = k) (hp : p ≤ d) :
    RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S d :=
  match k, hk with
  | 0, _ => cycleCast (by omega)
  | k + 1, _ =>
    (iterHyperplaneIntersectToTop step d k (p + 1) (by omega) (by omega)).comp (step p)

/-- Iterated cycle hyperplane intersection `z ↦ z · H^{d - p}` derived canonically from
step-by-step `step : Z^p(X)_ℚ →ₗ[ℚ] Z^{p+1}(X)_ℚ`. -/
def hyperplaneIntersectToTopOf {S : Scheme.{u}}
    (step : (p : ℕ) → RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S (p + 1))
    (d p : ℕ) : RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S d :=
  if h : p ≤ d then iterHyperplaneIntersectToTop step d (d - p) p rfl h else 0
```

### `HodgeConjecture/Cycles/CycleClassMap.lean` (L1017-L1019)

```lean
def specComplexHyperplaneIntersectStep (p : ℕ) :
    RationalCodimCycle SpecComplex.{u} p →ₗ[ℚ] RationalCodimCycle SpecComplex.{u} (p + 1) :=
  0
```

### `HodgeConjecture/Cohomology/CanonicalExamples.lean` (L111-L121)

```lean
def projSpaceHyperplaneIntersectStep (N p : ℕ) :
    RationalCodimCycle (ProjSpaceComplex.{u} N) p →ₗ[ℚ]
      RationalCodimCycle (ProjSpaceComplex.{u} N) (p + 1) :=
  if hp : p + 1 ≤ N then
    (singleCodimCycleHom (projLinearSubspacePoint.{u} N (p + 1))
      (projLinearSubspacePoint_coheight.{u} N (p + 1) hp)).comp
      ((projSpaceEvenCohomEquivRat.{u} N (p + 1) hp).symm.toLinearMap.comp
        (((projSpaceIdEmbedding.{u} N).canonicalLefschetzStep p).comp
          (smoothProjective_canonicalCycleClassMap (d := N)
            (toSpecC := projSpaceToSpecC.{u} N) p)))
  else 0
```

## 3. Aksiyom ve Yasaklı Kelime Denetimi

### 3.1 `scripts/audit_sorries.ps1`

```text
$ .\scripts\audit_sorries.ps1
=== Auditing Lean files for sorry / admit / custom axiom / opaque ===
Total Lean source files scanned: 83
Custom axioms found: 0
Opaque declarations found: 0
Sorries/admits found: 0
```

### 3.2 `sorry | admit | axiom | opaque | implemented_by | unsafe | set_option` Taraması

```text
$ Select-String -Pattern '\b(sorry|admit|axiom|opaque|implemented_by|unsafe|set_option)\b' (83 .lean files)
\HodgeConjecture\Cohomology\CompactEllipticHodge.lean:4794: extra hypotheses, ZERO axioms, and ZERO `sorry`! -/
\HodgeConjecture\Cohomology\DeRhamSingularComparison.lean:24: `H^k_{dR}(M, ℂ) → H^k_{sm}(M, ℂ) ← ℂ ⊗_ℚ H^k_{sing}(M, ℚ)` with **zero `sorry`** and **zero
\HodgeConjecture\Cohomology\PoincareMayerVietoris.lean:11056: ZERO elliptic PDEs, ZERO `sorry`, ZERO custom axioms — proved unconditionally from
\HodgeConjecture\Cohomology\ProjectiveHyperplaneClass.lean:18: with **zero `sorry`**, **zero custom axioms**, and **without excision or barycentric subdivision**,
\HodgeConjecture\Cohomology\ProjectiveHyperplaneClass.lean:440: `StdSimplex.topologicalSpace` and `simplexContract` opaque to avoid `whnf` blowup. -/
\HodgeConjecture\Cohomology\RationalFundamentalClass.lean:19: üzerinde sıfır `sorry` ve sıfır özel `axiom` ile kanıtlar:
\HodgeConjecture\Cycles\CycleClassMap.lean:59:    - Finally, we construct the concrete, zero-`sorry` geometric instance
\HodgeConjecture\Research\AbelianSixfolds.lean:20: This file formalizes (with zero `sorry`):
\HodgeConjecture\Research\CayleySpinAbsorption.lean:22: **Main Original Theorems (All Proved with Zero `sorry`):**
\HodgeConjecture\Research\CayleySpinFourPlaneRotation.lean:22: **Main Original Theorems (All Proved with Zero `sorry`):**
\HodgeConjecture\Research\ChiralKugaSatakeDichotomy.lean:22: **Main Original Theorems (All Proved with Zero `sorry`):**
\HodgeConjecture\Research\DiagonalDecomposition.lean:127: 2. `X` CANNOT admit ANY Voisin diagonal support package through ANY variety `Y` satisfying
\HodgeConjecture\Research\DoubledKugaSatake.lean:22: **Main Original Results (All Proved with Zero `sorry`):**
\HodgeConjecture\Research\Experiments.lean:19: - Never commit `axiom` workarounds into main modules.
\HodgeConjecture\Research\Experiments.lean:20: - Experimental lemmas with `sorry` belong in temporary branches or isolated declarations here
\HodgeConjecture\Research\HypersurfaceJacobian.lean:19: This file formalizes (with zero `sorry`):
\HodgeConjecture\Research\K3IsometryGap.lean:19: This file proves (with zero `sorry`):
\HodgeConjecture\Research\K3Products.lean:19: This file formalizes and proves (with zero `sorry`):
\HodgeConjecture\Research\MaximalCodimensionRigidity.lean:30:    **`T_{(1, 1)} = ⊥`**, proving that degree-`d ≥ 5` fourfolds admit primitive `(2, 2)` classes
\HodgeConjecture\Research\MinusChiralityQuaternion.lean:19: **Main Original Theorems (All Proved with Zero `sorry`):**
\HodgeConjecture\Research\OrthogonalSpinFactorization.lean:22: This file proves (with zero `sorry`):
\HodgeConjecture\Research\RealDoubledKugaSatake.lean:19: `ℝ ⊗[ℚ] Cl⁺(V ⊕ V)` and proves (with zero `sorry`):
\HodgeConjecture\Research\WeilSixfoldSymplecticCayley.lean:26: **Main Original Theorems (All Proved with Zero `sorry`):**
\HodgeConjecture\Statement\HodgeConjecture.lean:30: No unproved conjectures are introduced as `axiom`s in this file. Every open statement is
\Tests\AxiomCheck.lean:16: - `sorryAx` veya kullanıcı tanımlı herhangi bir `axiom` görülürse test BAŞARISIZ olur.
\Tests\SanityTests.lean:946: `projSpace_canonicalTraceTopC ≠ 0` sıfır `sorry` ile makine-denetimli çalışır! -/
\Tests\SolutionHarness.lean:99: `verifyPositiveClass` kapısından sıfır `sorry` ile geçer. -/
```

### 3.3 `#print axioms` Ham Lean Çıktısı

```text
$ lake env lean <print_axioms_audit.lean>
'HodgeConjecture.Statement.SatisfiesHodgeConjectureAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.SatisfiesHodgeConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.SatisfiesClayHodgeConjectureAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.SatisfiesClayHodgeConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.ClayMillenniumHodgeConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Statement.satisfiesHodgeConjectureAt_iff_clay_of_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Statement.satisfiesClayHodgeConjecture_projSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.canonicalHodgePieceOfCInfHarmonics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalPureHodgeStructure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalPureHodgeStructureEven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.irreducibleCycleClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalCycleClassMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.smoothProjective_canonicalTraceTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cycles.ProjectiveEmbedding.canonicalLefschetzStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.projSpaceHyperplaneIntersectStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpaceHodgePackage' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_finrank_H2' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_pointCycle_traceTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_pointCycle_cycleClassMap_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.projSpace1_anyPoint_cycleClassMap_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.projSpace2_finrank_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.projSpace2_cycleClassMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'HodgeConjecture.Cohomology.exists_smoothProjective_cycleClassMap_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.exists_canonicalCycleClassMap_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.fermatQuartic_hodgePiece_2_0_ne_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.fermatQuartic_hodgePiece_1_1_ne_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.fermatQuartic_hodgePiece_0_2_ne_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'HodgeConjecture.Cohomology.canonicalHodgePieceEven_not_collapsed_to_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 3.4 `.lake/packages/mathlib/` Git Hash & Status

```text
$ git -C .lake/packages/mathlib rev-parse HEAD ; git -C .lake/packages/mathlib status --short --branch ; git -C .lake/packages/mathlib diff --stat
31ce06eaadf4a200c0e1407c5f10953cf606b8f8
## HEAD (no branch)
```

## 4. Somut Örnek (Boşluktan Doğruluk / Vacuity) Testi ($\mathbb{P}^1_{\mathbb{C}}$ ve $\mathbb{P}^2_{\mathbb{C}}$)

### `HodgeConjecture/Cohomology/CanonicalExamples.lean` (L211-L318)

```lean
def projSpaceHodgePackage (N : ℕ) : SmoothProjectiveHodgePackage.{u} where
  scheme := ProjSpaceComplex.{u} N
  dim := N
  toSpecC := projSpaceToSpecC.{u} N
  isSmoothOfDim := instSmoothOfRelativeDimensionProjSpace.{u} N
  projEmbedding := projSpaceIdEmbedding.{u} N
  singularCohomology_finite := fun p ↦
    smoothProjective_rationalSingularCohomology_finite (d := N)
      (toSpecC := projSpaceToSpecC.{u} N) (2 * p)
  hodgePiece := fun p ↦
    (smoothProjective_canonicalPureHodgeStructureEven (d := N)
      (toSpecC := projSpaceToSpecC.{u} N) p).hodgePiece
  hodge_isInternal := fun p ↦
    (smoothProjective_canonicalPureHodgeStructureEven (d := N)
      (toSpecC := projSpaceToSpecC.{u} N) p).isInternal
  hodge_symmetry := fun p r x hx ↦
    (smoothProjective_canonicalPureHodgeStructureEven (d := N)
      (toSpecC := projSpaceToSpecC.{u} N) p).hodgeSymmetry r x hx
  cycleClassMap :=
    smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N)
  cycleClassMap_mem_hodgeClasses' := fun p z ↦
    smoothProjective_canonicalCycleClassMap_mem_hodgeClasses (d := N)
      (toSpecC := projSpaceToSpecC.{u} N) p z
  hyperplaneIntersectStep := projSpaceHyperplaneIntersectStep.{u} N
  lefschetzStep_mem_hodgeClasses' := fun p α hα ↦
    smoothProjective_canonicalLefschetzStep_mem_hodgeClasses (d := N)
      (projSpaceIdEmbedding.{u} N) p hα
  cycleClassMap_hyperplaneIntersectStep := projSpace_cycleClassMap_hyperplaneIntersectStep.{u} N
  traceTop := smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N)
  traceTop_cycleClassMap :=
    smoothProjective_canonicalTraceTop_cycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N)
  exists_fundamental_hyperplaneDegree_ne_zero := by
    let η₀ := projLinearSubspacePoint.{u} N 0
    have hη₀ : Order.coheight η₀ = (0 : ℕ∞) :=
      projLinearSubspacePoint_coheight.{u} N 0 (Nat.zero_le N)
    let z₀ : RationalCodimCycle (ProjSpaceComplex.{u} N) 0 := singleCodimCycle η₀ hη₀ 1
    refine ⟨z₀, ?_⟩
    have hdeg := smoothProjective_canonicalTraceTop_cycleClassMap (d := N)
      (toSpecC := projSpaceToSpecC.{u} N)
      (hyperplaneIntersectToTopOf (projSpaceHyperplaneIntersectStep.{u} N) N 0 z₀)
    rw [← hdeg,
      projSpace_cycleClassMap_hyperplaneIntersectToTop.{u} N 0 (Nat.zero_le N) z₀,
      smoothProjective_canonicalCycleClassMap_single (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) η₀ hη₀ 1,
      one_smul,
      irreducibleCycleClass_zero_eq_cupUnit_of_connected (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) η₀ hη₀,
      lefschetzToTopCanonical_zero_eq_pow (projSpaceIdEmbedding.{u} N) N]
    exact ne_of_gt (projSpace_canonicalTraceTop_hyperplaneClass_pow_pos.{u} N)

/-- Unconditional full Hodge Conjecture on `projSpaceHodgePackage.{u} N` for EVERY `N : ℕ`. -/
theorem satisfiesHodgeConjecture_projSpaceHodgePackage (N : ℕ) :
    SatisfiesHodgeConjecture (projSpaceHodgePackage.{u} N) := fun p ↦
  (satisfiesHodgeConjectureAt_iff_clay_of_canonical (projSpaceHodgePackage.{u} N) p rfl rfl).mpr
    (satisfiesClayHodgeConjectureAt_projSpace.{u} N p)

-- === BÖLÜM 2: Somut `ℙ¹_ℂ` ve `ℙ²_ℂ` Örnekleri (Boşluktan Doğruluk / Vacuity Denetimi) ===

/-- Concrete `SmoothProjectiveHodgePackage` for the complex projective line `ℙ¹_ℂ`. -/
abbrev projSpace1HodgePackage : SmoothProjectiveHodgePackage.{u} :=
  projSpaceHodgePackage.{u} 1

/-- Concrete `SmoothProjectiveHodgePackage` for the complex projective plane `ℙ²_ℂ`. -/
abbrev projSpace2HodgePackage : SmoothProjectiveHodgePackage.{u} :=
  projSpaceHodgePackage.{u} 2

/-- **Vacuity Exclusion Check 1 (`dim_ℚ H²_sing(ℂℙ¹, ℚ) = 1`)**:
the second rational singular cohomology of `projSpace1HodgePackage` has exact dimension `1`. -/
theorem projSpace1_finrank_H2 :
    Module.finrank ℚ
      (RationalSingularCohomology projSpace1HodgePackage.{u}.analyticSpace 2) = 1 := by
  change Module.finrank ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2) = 1
  rw [projSpace_rationalSingularCohomology_finrank.{u} 1 2]
  simp

/-- Explicit rational point cycle `[pt] ∈ Z¹(ℙ¹_ℂ)_ℚ` given by the standard origin point
`L_{1, 1} = [0 : 1] ∈ ℙ¹_ℂ`. -/
def projSpace1_pointCycle : RationalCodimCycle projSpace1HodgePackage.{u}.scheme 1 :=
  singleCodimCycle (projLinearSubspacePoint.{u} 1 1)
    (projLinearSubspacePoint_coheight.{u} 1 1 le_rfl) 1

/-- **Vacuity Exclusion Check 2 (Trace Calibration `traceTop (cl_1([pt])) = 1`)** on `ℙ¹_ℂ`. -/
theorem projSpace1_pointCycle_traceTop :
    projSpace1HodgePackage.{u}.traceTop
      (projSpace1HodgePackage.{u}.cycleClassMap 1 projSpace1_pointCycle.{u}) = 1 := by
  change smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1)
      (smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
        (singleCodimCycle (projLinearSubspacePoint.{u} 1 1)
          (projLinearSubspacePoint_coheight.{u} 1 1 le_rfl) 1)) = 1
  rw [smoothProjective_canonicalCycleClassMap_single (d := 1)
    (toSpecC := projSpaceToSpecC.{u} 1), one_smul]
  exact smoothProjective_canonicalTraceTop_irreducibleCycleClass_top (d := 1)
    (toSpecC := projSpaceToSpecC.{u} 1) _ _

/-- **Vacuity Exclusion Check 3 (`cl_1([pt]) ≠ 0` on `ℙ¹_ℂ`)**:
the image of the point cycle `projSpace1_pointCycle` under `projSpace1HodgePackage.cycleClassMap 1`
is strictly nonzero in `H²_sing(ℂℙ¹, ℚ)`. -/
theorem projSpace1_pointCycle_cycleClassMap_ne_zero :
    projSpace1HodgePackage.{u}.cycleClassMap 1 projSpace1_pointCycle.{u} ≠ 0 := by
  intro h0
  have htr := projSpace1_pointCycle_traceTop.{u}
  rw [h0] at htr
  change smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 0 = 1
    at htr
  rw [map_zero] at htr
  exact zero_ne_one htr

```

### `HodgeConjecture/Cohomology/CanonicalExamples.lean` (L320-L321)

```lean
theorem projSpace1_complexPoint_coheight (pt : ComplexPoints (projSpaceToSpecC.{u} 1)) :
    Order.coheight pt.toSchemePoint = ((1 : ℕ) : ℕ∞) := by
```

### `HodgeConjecture/Cohomology/CanonicalExamples.lean` (L457-L466)

```lean
theorem projSpace1_anyPoint_cycleClassMap_ne_zero
    (pt : ComplexPoints (projSpaceToSpecC.{u} 1)) :
    projSpace1HodgePackage.{u}.cycleClassMap 1
      (singleCodimCycle pt.toSchemePoint (projSpace1_complexPoint_coheight.{u} pt) 1) ≠ 0 := by
  change smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
      (singleCodimCycle pt.toSchemePoint (projSpace1_complexPoint_coheight.{u} pt) 1) ≠ 0
  rw [smoothProjective_canonicalCycleClassMap_single (d := 1) (toSpecC := projSpaceToSpecC.{u} 1),
    one_smul]
  exact irreducibleCycleClass_ne_zero (d := 1) (p := 1) (toSpecC := projSpaceToSpecC.{u} 1)
    pt.toSchemePoint (projSpace1_complexPoint_coheight.{u} pt)
```

### `HodgeConjecture/Cohomology/CanonicalExamples.lean` (L470-L491)

```lean
theorem projSpace2_finrank_even (p : ℕ) (hp : p ≤ 2) :
    Module.finrank ℚ
      (RationalSingularCohomology projSpace2HodgePackage.{u}.analyticSpace (2 * p)) = 1 := by
  change Module.finrank ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 2))) (2 * p)) = 1
  rw [projSpace_rationalSingularCohomology_finrank.{u} 2 (2 * p)]
  have h : Even (2 * p) ∧ 2 * p ≤ 2 * 2 := ⟨⟨p, by omega⟩, by omega⟩
  simp [h]

/-- **Vacuity Exclusion Check 5 (`ℙ²_ℂ` Non-Vanishing Cycle Class Maps)**:
`projSpace2HodgePackage.cycleClassMap p ≠ 0` for every codimension `p ≤ 2` (`p = 0, 1, 2`). -/
theorem projSpace2_cycleClassMap_ne_zero (p : ℕ) (hp : p ≤ 2) :
    projSpace2HodgePackage.{u}.cycleClassMap p ≠ 0 := by
  intro h0
  let η := projLinearSubspacePoint.{u} 2 p
  have hη : Order.coheight η = (p : ℕ∞) := projLinearSubspacePoint_coheight.{u} 2 p hp
  have hev := LinearMap.congr_fun h0 (singleCodimCycle η hη 1)
  change smoothProjective_canonicalCycleClassMap (d := 2) (toSpecC := projSpaceToSpecC.{u} 2) p
      (singleCodimCycle η hη 1) = 0 at hev
  rw [smoothProjective_canonicalCycleClassMap_single (d := 2) (toSpecC := projSpaceToSpecC.{u} 2),
    one_smul] at hev
  exact irreducibleCycleClass_ne_zero (d := 2) (p := p) (toSpecC := projSpaceToSpecC.{u} 2) η hη hev
```

### 4.1 `lake build HodgeConjecture.Cohomology.CanonicalExamples`

```text
$ lake build HodgeConjecture.Cohomology.CanonicalExamples
Build completed successfully (8528 jobs).
EXIT=0
```

## 5. Kırmızı Takım (Red-Team) Kontrolü

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L64-L80)

```lean
theorem exists_smoothProjective_cycleClassMap_ne_zero :
    ∃ (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ), X.cycleClassMap p ≠ 0 := by
  refine ⟨projSpace1HodgePackage.{u}, 1, fun h0 ↦ ?_⟩
  have h1 := LinearMap.congr_fun h0 projSpace1_pointCycle.{u}
  exact projSpace1_pointCycle_cycleClassMap_ne_zero.{u} h1

/-- **Red-Team Non-Vanishing Theorem (Zero-Free-Field Canonical `cl_p`)**:
there exists a smooth complex projective variety `X / Spec ℂ` and codimension `p` such that
`smoothProjective_canonicalCycleClassMap p ≠ 0`. -/
theorem exists_canonicalCycleClassMap_ne_zero :
    ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC) (p : ℕ),
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p ≠ 0 := by
  refine ⟨ProjSpaceComplex.{u} 1, 1, projSpaceToSpecC.{u} 1, inferInstance, inferInstance, 1,
    fun h0 ↦ ?_⟩
  have h1 := LinearMap.congr_fun h0 projSpace1_pointCycle.{u}
  exact projSpace1_pointCycle_cycleClassMap_ne_zero.{u} h1
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L105-L110)

```lean
def fermatQuarticScheme : Scheme.{u} :=
  fermatQuarticIdeal.{u}.subscheme

/-- Closed immersion `ι : S ↪ ℙ³_ℂ`. -/
def fermatQuarticIncl : fermatQuarticScheme.{u} ⟶ ProjSpaceComplex.{u} 3 :=
  fermatQuarticIdeal.{u}.subschemeι
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L579-L580)

```lean
instance instSmoothFermatQuartic : SmoothOfRelativeDimension 2 fermatQuarticToSpecC.{u} where
  exists_isStandardSmoothOfRelativeDimension x := by
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L1530-L1533)

```lean
def fermatHolomorphicTwoForm :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    CInfDifferentialForm 2 (ComplexPoints fermatQuarticToSpecC.{u}) 2 := by
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L1892-L1897)

```lean
theorem fermatHolomorphicTwoForm_mem_harmonic :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u} ∈
      CInfHarmonicForms
        (smoothProjective_kahlerMetric (d := 2) (toSpecC := fermatQuarticToSpecC.{u})) 2 :=
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L1909-L1912)

```lean
theorem fermatHolomorphicTwoForm_ne_zero :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u} ≠ 0 := by
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L2086-L2091)

```lean
theorem fermatQuartic_hodgePiece_2_0_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 2 ≠ ⊥ :=
  smoothProjective_hodgePiece_ne_bot_of_harmonic_bidegree (d := 2) (p := 1) (r := 2)
    fermatHolomorphicTwoForm.{u} fermatHolomorphicTwoForm_mem_harmonic.{u}
    fermatHolomorphicTwoForm_mem_bidegree.{u} fermatHolomorphicTwoForm_ne_zero.{u}
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L2096-L2098)

```lean
theorem fermatQuartic_hodgePiece_0_2_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 0 ≠ ⊥ := by
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L2123-L2125)

```lean
theorem fermatQuartic_hodgePiece_1_1_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 1 ≠ ⊥ := by
```

### `HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean` (L2231-L2239)

```lean
theorem canonicalHodgePieceEven_not_collapsed_to_diagonal :
    ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC)
      (p : ℕ) (r : ℤ),
      r ≠ (p : ℤ) ∧
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgePiece r ≠ ⊥ :=
  ⟨fermatQuarticScheme.{u}, 2, fermatQuarticToSpecC.{u}, inferInstance, inferInstance,
    1, 2, by decide, fermatQuartic_hodgePiece_2_0_ne_bot.{u}⟩
```

### 5.1 `lake build HodgeConjecture.Cohomology.FermatQuarticNonCollapse`

```text
$ lake build HodgeConjecture.Cohomology.FermatQuarticNonCollapse
Build completed successfully (8530 jobs).
EXIT=0
```

