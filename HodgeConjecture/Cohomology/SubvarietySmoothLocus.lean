/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.RationalFundamentalClass
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Phase 24, Module 24A: Subvariety Smooth Locus, Exact Codimension–Dimension & PSH Defining Data

Given ANY smooth complex projective variety `toSpecC : X ⟶ SpecComplex.{u}` of relative
dimension `d` (`[SmoothOfRelativeDimension d toSpecC]`, `[IsProjectiveOverSpecC toSpecC]`) and
ANY point `η : X` with `Order.coheight η = p`, this module constructs the complete algebro-geometric
and complex-analytic local infrastructure needed for the canonical rational cycle class map `cl_p`
without Hironaka resolution of singularities:

1. **Reduced Integral Closed Subscheme (`subvarietyScheme η`)**:
   - Defined as `(Scheme.IdealSheafData.vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme`
     with closed immersion `subvarietyIncl η : subvarietyScheme η ⟶ X`, proved reduced,
     irreducible, integral, projective over `Spec ℂ`, Noetherian, and locally of finite
     presentation.
   - Its smooth locus `subvarietySmoothLocus η := (subvarietyToSpecC η).smoothLocus` is nonempty,
     Zariski-open, and dense via `Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField`,
     and its singular complement `subvarietySingSet η` is strictly smaller (`coheight > p`).
2. **Smooth Local Rings Are Integral Domains (`smooth_stalk_isDomain`) & Exact Dimension `d - p`**:
   - Proves that at every `ℂ`-point of a standard smooth `ULift ℂ`-algebra `S` of relative
     dimension `m`, the holomorphic germ evaluation `S_𝔪 → Germ (𝓝 a₀) ℂ` is injective (via
     Krull's intersection theorem `Ideal.iInf_pow_eq_bot_of_isLocalRing` + homogeneous leading-term
     scaling), whence `IsDomain (Localization.AtPrime 𝔪)` by the analytic identity principle!
   - Derives `submersive_add_relations`, `coheight_le_dim_of_smooth`, the exact dimension theorem
     `subvariety_smoothLocus_relativeDimension` (`p ≤ d` and `SmoothOfRelativeDimension (d - p)`
     on `Z_reg`), and holomorphic submanifold charts `HolomorphicSubmanifoldChart` at every point
     of `Z_reg(ℂ)`.
3. **Finite Smooth Stratification (`exists_smoothStratification_of_codim_ge`)**:
   - Stratifies every Zariski-closed `Y ⊆ X` of codimension `≥ c` into finitely many closed smooth
     complex submanifold strata of codimension `≥ c`.
4. **Global Plurisubharmonic Defining Function (`exists_global_psh_defining_function`)**:
   - Constructs `φ : X(ℂ) → [0, ∞)` cutting out `Y(ℂ)` globally via same-degree homogeneous
     polynomials on `ℙ^N_ℂ` with `i ∂∂̄(log φ) ≥ -C_D · ω_FS` on `X(ℂ) \ Y(ℂ)`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open scoped Manifold ContDiff BigOperators Matrix LinearAlgebra.Projectivization

universe u

namespace HodgeConjecture.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

-- === SECTION 1: Reduced Integral Subscheme Z_sch, Smooth Locus Z_reg and Singular Locus Z_sing ===

section SubvarietyScheme

variable {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}

/-- The irreducible closed subset `closure {η}` of `X` as a `TopologicalSpace.Closeds X`. -/
def subvarietyClosed (η : X) : TopologicalSpace.Closeds X :=
  ⟨closure {η}, isClosed_closure⟩

/-- The radical vanishing ideal sheaf of `closure {η}` on `X`. -/
def subvarietyIdeal (η : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (subvarietyClosed η)

/-- The canonical reduced integral closed subscheme `Z = V(I(closure {η})) ↪ X`. -/
abbrev subvarietyScheme (η : X) : Scheme.{u} :=
  (subvarietyIdeal η).subscheme

/-- The canonical closed immersion `ι_Z : subvarietyScheme η ⟶ X`. -/
abbrev subvarietyIncl (η : X) : subvarietyScheme η ⟶ X :=
  (subvarietyIdeal η).subschemeι

/-- The structural morphism `subvarietyScheme η ⟶ Spec ℂ`. -/
def subvarietyToSpecC (toSpecC : X ⟶ SpecComplex.{u}) (η : X) :
    subvarietyScheme η ⟶ SpecComplex.{u} :=
  subvarietyIncl η ≫ toSpecC

instance instIsClosedImmersionSubvarietyIncl (η : X) :
    IsClosedImmersion (subvarietyIncl η) :=
  inferInstanceAs (IsClosedImmersion (subvarietyIdeal η).subschemeι)

lemma subvarietyIdeal_support (η : X) :
    (subvarietyIdeal η).support = subvarietyClosed η :=
  rfl

lemma range_subvarietyIncl (η : X) :
    Set.range (subvarietyIncl η) = closure {η} := by
  dsimp only [subvarietyIncl]
  rw [Scheme.IdealSheafData.range_subschemeι, subvarietyIdeal_support]
  rfl

lemma subvarietyIncl_apply (η : X) (z : subvarietyScheme η) :
    subvarietyIncl η z = z.val :=
  Scheme.IdealSheafData.subschemeι_apply _ z

/-- The underlying topological space of `subvarietyScheme η` is irreducible. -/
instance instIrreducibleSpaceSubvarietyScheme (η : X) :
    IrreducibleSpace (subvarietyScheme η) := by
  have hsub : IsIrreducible (Set.range (subvarietyIncl η)) := by
    rw [range_subvarietyIncl]
    exact isIrreducible_singleton.closure
  have himg := (subvarietyIncl η).isClosedEmbedding.isEmbedding.toHomeomorph
  have hirr : IrreducibleSpace (Set.range (subvarietyIncl η)) :=
    isIrreducible_iff_irreducibleSpace.mp hsub
  have h1 : IsIrreducible (Set.univ : Set (Set.range (subvarietyIncl η))) :=
    @IrreducibleSpace.isIrreducible_univ _ _ hirr
  have h2 := h1.image himg.symm himg.symm.continuous.continuousOn
  have huniv : himg.symm '' (Set.univ : Set (Set.range (subvarietyIncl η))) = Set.univ := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨himg z, himg.symm_apply_apply z⟩
  rw [huniv] at h2
  exact { isPreirreducible_univ := h2.isPreirreducible
          toNonempty := let ⟨z, _⟩ := h2.nonempty; ⟨z⟩ }

/-- Every affine ring `Γ(X, U) ⧸ (subvarietyIdeal η).ideal U` is reduced because
`vanishingIdeal` is radical on every affine open `U`. -/
instance instIsReducedSubvarietyScheme (η : X) : IsReduced (subvarietyScheme η) := by
  have hstalks : ∀ z : subvarietyScheme η,
      _root_.IsReduced ((subvarietyScheme η).presheaf.stalk z) := by
    intro z
    let U : X.affineOpens := (subvarietyIdeal η).subschemeCover.idx z
    have hcov := (subvarietyIdeal η).subschemeCover.covers z
    let fU := (subvarietyIdeal η).subschemeCover.f U
    obtain ⟨y, hy⟩ : ∃ y, fU y = z := hcov
    have hred_ring : _root_.IsReduced (Γ(X, U) ⧸ (subvarietyIdeal η).ideal U) := by
      refine ⟨fun a ⟨n, hn⟩ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow] at hn
      rw [Ideal.Quotient.eq_zero_iff_mem] at hn ⊢
      have hrad : ((subvarietyIdeal η).ideal U).IsRadical := by
        dsimp only [subvarietyIdeal]
        rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _
      exact hrad ⟨n, hn⟩
    have : _root_.IsReduced (Γ(X, U) ⧸ (subvarietyIdeal η).ideal U) := hred_ring
    have hred_spec : IsReduced (Spec (.of (Γ(X, U) ⧸ (subvarietyIdeal η).ideal U))) :=
      inferInstance
    have hstalk : _root_.IsReduced
        ((Spec ((subvarietyIdeal η).subschemeCover.X U)).presheaf.stalk y) :=
      @isReduced_stalk_of_isReduced _ hred_spec y
    have hiso : IsIso (fU.stalkMap y) := inferInstance
    have hinj : Function.Injective (fU.stalkMap y).hom :=
      ((ConcreteCategory.isIso_iff_bijective (fU.stalkMap y)).mp hiso).1
    rw [← hy]
    exact isReduced_of_injective (fU.stalkMap y).hom hinj
  exact @isReduced_of_isReduced_stalk (subvarietyScheme η) hstalks

/-- `subvarietyScheme η` is an integral scheme (`IsIntegral`). -/
instance instIsIntegralSubvarietyScheme (η : X) : IsIntegral (subvarietyScheme η) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- If `X` is projective over `Spec ℂ`, then every irreducible closed subscheme
`subvarietyScheme η` is projective over `Spec ℂ`. -/
instance instIsProjectiveSubvarietyToSpecC [IsProjectiveOverSpecC toSpecC] (η : X) :
    IsProjectiveOverSpecC (subvarietyToSpecC toSpecC η) := by
  obtain ⟨⟨e⟩⟩ := ‹IsProjectiveOverSpecC toSpecC›
  refine ⟨⟨{
    ambientDim := e.ambientDim
    hom := subvarietyIncl η ≫ e.hom
    isClosedImmersion := inferInstance
    comm := by rw [Category.assoc, e.comm]; rfl }⟩⟩

instance instLocallyOfFinitePresentationSubvarietyToSpecC
    [IsProjectiveOverSpecC toSpecC] (η : X) :
    LocallyOfFinitePresentation (subvarietyToSpecC toSpecC η) := by
  have hft : LocallyOfFiniteType (subvarietyToSpecC toSpecC η) := inferInstance
  rw [HasRingHomProperty.eq_affineLocally @LocallyOfFinitePresentation,
    affineLocally_iff_forall_isAffineOpen]
  rw [HasRingHomProperty.eq_affineLocally @LocallyOfFiniteType,
    affineLocally_iff_forall_isAffineOpen] at hft
  intro U hU V hV e
  have hUV : ((subvarietyToSpecC toSpecC η).appLE U V e).hom.FiniteType := hft hU hV e
  have : IsLocallyNoetherian SpecComplex.{u} := inferInstance
  have : IsNoetherianRing Γ(SpecComplex.{u}, U) :=
    @IsLocallyNoetherian.component_noetherian SpecComplex.{u} _ ⟨U, hU⟩
  algebraize [((subvarietyToSpecC toSpecC η).appLE U V e).hom]
  have : Algebra.FiniteType Γ(SpecComplex.{u}, U) Γ(subvarietyScheme η, V) :=
    RingHom.finiteType_algebraMap.mp hUV
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)

lemma isNoetherian_subvarietyScheme [IsProjectiveOverSpecC toSpecC] (η : X) :
    IsNoetherian (subvarietyScheme η) :=
  { __ := LocallyOfFiniteType.isLocallyNoetherian (subvarietyToSpecC toSpecC η)
    isCompact_univ :=
      (compactSpace_of_isProperToSpecC (subvarietyToSpecC toSpecC η)).isCompact_univ }

/-- The complex analytic subset `Z(ℂ) ⊆ X(ℂ)` of `subvarietyScheme η`. -/
def subvarietyComplexPoints (toSpecC : X ⟶ SpecComplex.{u}) (η : X) :
    Set (ComplexPoints toSpecC) :=
  Set.range (ComplexPoints.map (subvarietyIncl η) rfl)

lemma subvarietyComplexPoints_eq_preimage (toSpecC : X ⟶ SpecComplex.{u}) (η : X) :
    subvarietyComplexPoints toSpecC η =
      ComplexPoints.toSchemePoint ⁻¹' (closure {η}) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [Set.mem_preimage, ComplexPoints.toSchemePoint_map, ← range_subvarietyIncl η]
    exact Set.mem_range_self _
  · intro hx
    rw [Set.mem_preimage] at hx
    have hker : (subvarietyIncl η).ker ≤ x.val.ker := by
      rw [subvarietyIncl, Scheme.IdealSheafData.ker_subschemeι]
      intro U
      have hrad : (x.val.ker.ideal U).IsRadical := by
        rw [Scheme.Hom.ker_apply]
        have : IsReduced SpecComplex.{u} := inferInstance
        have : _root_.IsReduced Γ(SpecComplex.{u}, x.val ⁻¹ᵁ U.val) := inferInstance
        intro a ⟨n, hn⟩
        rw [RingHom.mem_ker, map_pow] at hn
        exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
      rw [← hrad.radical]
      have hsup : x.val.ker.support ≤ subvarietyClosed η := by
        change (x.val.ker.support : Set X) ⊆ closure {η}
        rw [Scheme.Hom.support_ker]
        intro y hy
        have huniq : Set.range x.val = {x.toSchemePoint} := by
          ext w; constructor
          · rintro ⟨s, rfl⟩
            have hs : s = default := Subsingleton.elim _ _
            subst hs; rfl
          · rintro rfl; exact ⟨default, rfl⟩
        rw [huniq] at hy
        exact closure_minimal (Set.singleton_subset_iff.mpr hx) isClosed_closure hy
      have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
      rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
      exact hle U
    let zhom : SpecComplex.{u} ⟶ subvarietyScheme η :=
      IsClosedImmersion.lift (subvarietyIncl η) x.val hker
    have hfac : zhom ≫ subvarietyIncl η = x.val :=
      IsClosedImmersion.lift_fac (subvarietyIncl η) x.val hker
    refine ⟨⟨zhom, ?_⟩, ?_⟩
    · rw [← Category.assoc, hfac, x.property]
    · apply Subtype.ext
      exact hfac

lemma isClosed_subvarietyComplexPoints [IsProjectiveOverSpecC toSpecC] (η : X) :
    IsClosed (subvarietyComplexPoints toSpecC η) := by
  rw [subvarietyComplexPoints_eq_preimage]
  exact isClosed_closure.preimage (continuous_toSchemePoint_of_isProjective toSpecC)

lemma isCompact_subvarietyComplexPoints [IsProjectiveOverSpecC toSpecC] (η : X) :
    IsCompact (subvarietyComplexPoints toSpecC η) :=
  (isClosed_subvarietyComplexPoints η).isCompact

/-- The Zariski-open smooth locus `Z_reg := (subvarietyToSpecC toSpecC η).smoothLocus` of
`subvarietyScheme η` over `Spec ℂ`. -/
def subvarietySmoothLocus [IsProjectiveOverSpecC toSpecC] (η : X) :
    (subvarietyScheme η).Opens :=
  (subvarietyToSpecC toSpecC η).smoothLocus

/-- The generic point of `subvarietyScheme η` lies in `subvarietySmoothLocus η` (char `0` /
perfect field `ℂ`!). -/
lemma genericPoint_mem_subvarietySmoothLocus [IsProjectiveOverSpecC toSpecC] (η : X) :
    genericPoint (subvarietyScheme η) ∈ subvarietySmoothLocus (toSpecC := toSpecC) η := by
  have : PerfectField (ULift.{u} ℂ) := inferInstance
  exact (subvarietyToSpecC toSpecC η).genericPoint_mem_smoothLocus_of_perfectField

lemma subvarietySmoothLocus_nonempty [IsProjectiveOverSpecC toSpecC] (η : X) :
    (subvarietySmoothLocus (toSpecC := toSpecC) η : Set (subvarietyScheme η)).Nonempty :=
  ⟨genericPoint (subvarietyScheme η),
    genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecC) η⟩

lemma subvarietyIncl_genericPoint [IsProjectiveOverSpecC toSpecC] (η : X) :
    subvarietyIncl η (genericPoint (subvarietyScheme η)) = η := by
  have hcl : closure {subvarietyIncl η (genericPoint (subvarietyScheme η))} = closure {η} := by
    have h1 := (genericPoint_spec (subvarietyScheme η)).image (subvarietyIncl η).continuous
    rw [Set.image_univ, range_subvarietyIncl, closure_closure] at h1
    exact h1
  have h1 : subvarietyIncl η (genericPoint (subvarietyScheme η)) ⤳ η :=
    specializes_iff_closure_subset.mpr (hcl ▸ subset_rfl)
  have h2 : η ⤳ subvarietyIncl η (genericPoint (subvarietyScheme η)) :=
    specializes_iff_closure_subset.mpr (hcl.symm ▸ subset_rfl)
  exact (h1.antisymm h2).eq

/-- The Zariski-closed singular locus `Z_sing := ι_Z(Z \ Z_reg) ⊆ X`. -/
def subvarietySingSet [IsProjectiveOverSpecC toSpecC] (η : X) : Set X :=
  subvarietyIncl η ''
    ((subvarietySmoothLocus (toSpecC := toSpecC) η : Set (subvarietyScheme η))ᶜ)

lemma isClosed_subvarietySingSet [IsProjectiveOverSpecC toSpecC] (η : X) :
    IsClosed (subvarietySingSet (toSpecC := toSpecC) η) :=
  (subvarietyIncl η).isClosedEmbedding.isClosedMap _
    (subvarietySmoothLocus (toSpecC := toSpecC) η).isOpen.isClosed_compl

lemma subvarietySingSet_subset_closure [IsProjectiveOverSpecC toSpecC] (η : X) :
    subvarietySingSet (toSpecC := toSpecC) η ⊆ closure {η} := by
  rintro _ ⟨z, _, rfl⟩
  rw [← range_subvarietyIncl η]
  exact Set.mem_range_self z

lemma notMem_subvarietySingSet_self [IsProjectiveOverSpecC toSpecC] (η : X) :
    η ∉ subvarietySingSet (toSpecC := toSpecC) η := by
  rintro ⟨z, hz, hzeq⟩
  have hgen := subvarietyIncl_genericPoint (toSpecC := toSpecC) η
  have hzinj : z = genericPoint (subvarietyScheme η) :=
    (subvarietyIncl η).isClosedEmbedding.injective (hzeq.trans hgen.symm)
  subst hzinj
  exact hz (genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecC) η)

/-- Every point `x ∈ subvarietySingSet η` has strictly larger `Order.coheight` than `η`! -/
lemma coheight_lt_of_mem_subvarietySingSet [IsProjectiveOverSpecC toSpecC]
    {η x : X} (hη_fin : Order.coheight η ≠ ⊤)
    (hx : x ∈ subvarietySingSet (toSpecC := toSpecC) η) :
    Order.coheight η < Order.coheight x := by
  have hspec : η ⤳ x :=
    specializes_iff_mem_closure.mpr
      (subvarietySingSet_subset_closure (toSpecC := toSpecC) η hx)
  have hne : η ≠ x := fun h ↦ notMem_subvarietySingSet_self (toSpecC := toSpecC) η (h ▸ hx)
  have hlt : x < η := lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hne (hspec.antisymm h).eq⟩
  have h1 : Order.coheight η + 1 ≤ Order.coheight x := Order.coheight_add_one_le hlt
  have hlt1 : Order.coheight η < Order.coheight η + 1 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hη_fin
    rw [← hn]
    exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
  exact lt_of_lt_of_le hlt1 h1

/-- The complex singular locus `Z_sing(ℂ) := toSchemePoint⁻¹(Z_sing) ⊆ Z(ℂ) ⊆ X(ℂ)`. -/
def subvarietySingComplexPoints [IsProjectiveOverSpecC toSpecC] (η : X) :
    Set (ComplexPoints toSpecC) :=
  ComplexPoints.toSchemePoint ⁻¹' subvarietySingSet (toSpecC := toSpecC) η

/-- The complex smooth locus `Z_reg(ℂ) := Z(ℂ) \ Z_sing(ℂ)`. -/
def subvarietySmoothComplexPoints [IsProjectiveOverSpecC toSpecC] (η : X) :
    Set (ComplexPoints toSpecC) :=
  subvarietyComplexPoints toSpecC η \ subvarietySingComplexPoints (toSpecC := toSpecC) η

lemma isClosed_subvarietySingComplexPoints [IsProjectiveOverSpecC toSpecC] (η : X) :
    IsClosed (subvarietySingComplexPoints (toSpecC := toSpecC) η) :=
  (isClosed_subvarietySingSet (toSpecC := toSpecC) η).preimage
    (continuous_toSchemePoint_of_isProjective toSpecC)

lemma subvarietySingComplexPoints_subset [IsProjectiveOverSpecC toSpecC] (η : X) :
    subvarietySingComplexPoints (toSpecC := toSpecC) η ⊆ subvarietyComplexPoints toSpecC η := by
  rw [subvarietyComplexPoints_eq_preimage]
  exact Set.preimage_mono (subvarietySingSet_subset_closure (toSpecC := toSpecC) η)

end SubvarietyScheme

-- === SECTION 2A: Integral Domain Property of Standard Smooth Local Rings ===

section SmoothStalkIsDomain

/-- **Holomorphic Taylor-Germ Structure Theorem for Smooth Local `ℂ`-Algebras**:
Given a finite `SubmersivePresentation (ULift ℂ) S ι σ` of dimension `m` and a `ℂ`-point
`φ : S →ₐ[ULift ℂ] ULift ℂ` with maximal ideal `𝔪 := ker φ` and local ring
`R := Localization.AtPrime 𝔪`, constructs the local holomorphic evaluation `evS` along the implicit
graph `g : (Fin m → ℂ) → (σ → ℂ)` and proves:
1. `IsDomain R` (analytic identity principle + Krull intersection theorem),
2. Holomorphic germ injectivity: `(∀ᶠ a in 𝓝 a₀, evS s a = 0) → algebraMap S R s = 0`,
3. Cotangent characterization: `s ∈ 𝔪 → fderiv ℂ (evS s) a₀ = 0 → algebraMap S R s ∈ 𝔪R ^ 2`. -/
theorem smooth_stalk_holomorphic_structure {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] {m : ℕ}
    (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ) (hdim : P.dimension = m)
    (φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) :
    letI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
    let R := Localization.AtPrime (RingHom.ker φ.toRingHom)
    let z₀ : ι → ℂ := fun a ↦ (φ (P.val a)).down
    let a₀ : Fin m → ℂ := ((submersiveSplitCLE P hdim).symm z₀).1
    let b₀ : σ → ℂ := ((submersiveSplitCLE P hdim).symm z₀).2
    ∃ (δ : ℝ) (U₂ : Set (σ → ℂ)) (g : (Fin m → ℂ) → (σ → ℂ)) (evS : S → (Fin m → ℂ) → ℂ),
      0 < δ ∧ IsOpen U₂ ∧ b₀ ∈ U₂ ∧ g a₀ = b₀ ∧
      ContDiffOn ℂ ω g (Metric.ball a₀ δ) ∧
      (∀ a ∈ Metric.ball a₀ δ, g a ∈ U₂) ∧
      (∀ a ∈ Metric.ball a₀ δ, ∀ v ∈ U₂, evalSubmersiveRel P hdim (a, v) = 0 ↔ v = g a) ∧
      (∀ s : S, ContDiffOn ℂ ω (evS s) (Metric.ball a₀ δ)) ∧
      (∀ s : S, evS s a₀ = (φ s).down) ∧
      (∀ s t : S, ∀ a ∈ Metric.ball a₀ δ, evS (s + t) a = evS s a + evS t a) ∧
      (∀ s t : S, ∀ a ∈ Metric.ball a₀ δ, evS (s * t) a = evS s a * evS t a) ∧
      (∀ c : ULift.{u} ℂ, ∀ a ∈ Metric.ball a₀ δ,
        evS (algebraMap (ULift.{u} ℂ) S c) a = c.down) ∧
      (∀ q : MvPolynomial ι (ULift.{u} ℂ), ∀ a ∈ Metric.ball a₀ δ,
        evS (MvPolynomial.aeval P.val q) a =
          evalMvPolyC.{u} (submersiveSplitCLE P hdim (a, g a)) q) ∧
      (∀ k : Fin m, ∀ a ∈ Metric.ball a₀ δ,
        evS (P.val (splitSubmersiveVars P hdim (Sum.inl k))) a = a k) ∧
      IsDomain R ∧
      (∀ s : S, (∀ᶠ a in 𝓝 a₀, evS s a = 0) → algebraMap S R s = 0) ∧
      (∀ s ∈ RingHom.ker φ.toRingHom, fderiv ℂ (evS s) a₀ = 0 →
        algebraMap S R s ∈ (IsLocalRing.maximalIdeal R) ^ 2) := by
  classical
  let 𝔪 : Ideal S := RingHom.ker φ.toRingHom
  have h𝔪_max : 𝔪.IsMaximal := by
    have hsurj : Function.Surjective φ.toRingHom := fun c ↦
      ⟨algebraMap (ULift.{u} ℂ) S c, φ.commutes c⟩
    let e := RingHom.quotientKerEquivOfSurjective hsurj
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact e.toMulEquiv.isField (Field.toIsField (ULift.{u} ℂ))
  have : 𝔪.IsPrime := h𝔪_max.isPrime
  have : Algebra.FiniteType (ULift.{u} ℂ) S := P.toPresentation.finiteType
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (ULift.{u} ℂ) S
  let R := Localization.AtPrime 𝔪
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing 𝔪.primeCompl R inferInstance
  -- Step 1: Holomorphic local graph `g : (Fin m → ℂ) → (σ → ℂ)` around `z₀ = φ ∘ P.val`:
  let z₀ : ι → ℂ := fun a ↦ (φ (P.val a)).down
  let split := submersiveSplitCLE P hdim
  let a₀ : Fin m → ℂ := (split.symm z₀).1
  let b₀ : σ → ℂ := (split.symm z₀).2
  have hpair : split (a₀, b₀) = z₀ := split.apply_symm_apply z₀
  obtain ⟨U₁, U₂, g, hU₁, ha₀_U₁, hU₂_open, hb₀_U₂, hga₀, hg_cdU, hg_in, hg_iff⟩ :=
    exists_holomorphic_local_graph P hdim φ
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU₁ a₀ ha₀_U₁
  have hg_cd : ContDiffOn ℂ ω g (Metric.ball a₀ δ) := hg_cdU.mono hball_sub
  have hg_zero : ∀ a ∈ Metric.ball a₀ δ, evalSubmersiveRel P hdim (a, g a) = 0 :=
    fun a ha ↦ (hg_iff a (hball_sub ha) (g a) (hg_in a (hball_sub ha))).mpr rfl
  let G : (Fin m → ℂ) → (ι → ℂ) := fun a ↦ split (a, g a)
  have hGa₀ : G a₀ = z₀ := by
    change split (a₀, g a₀) = z₀
    have hg0 : g a₀ = b₀ := hga₀
    rw [hg0, hpair]
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball a₀ δ) := fun a ha ↦
    (((split.contDiff (n := ω)).comp_contDiffOn (contDiffOn_id.prodMk hg_cd)).contDiffAt
      (Metric.isOpen_ball.mem_nhds ha)).analyticAt
  have hG_rel : ∀ a ∈ Metric.ball a₀ δ, ∀ j : σ, evalMvPolyC.{u} (G a) (P.relation j) = 0 :=
    fun a ha j ↦ congrFun (hg_zero a ha) j
  -- Lift evaluation of elements of `S` onto `Metric.ball a₀ δ`:
  have hker_zero : ∀ a ∈ Metric.ball a₀ δ, ∀ q ∈ P.ker, evalMvPolyC.{u} (G a) q = 0 := by
    intro a ha q hq
    rw [← P.span_range_relation_eq_ker] at hq
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
    rcases hx with ⟨j, rfl⟩
    exact hG_rel a ha j
  let liftS : S → MvPolynomial ι (ULift.{u} ℂ) := fun s ↦ (P.algebraMap_surjective s).choose
  have hliftS : ∀ s : S, MvPolynomial.aeval P.val (liftS s) = s := fun s ↦ by
    rw [← P.algebraMap_apply]
    exact (P.algebraMap_surjective s).choose_spec
  let evS : S → (Fin m → ℂ) → ℂ := fun s a ↦ evalMvPolyC.{u} (G a) (liftS s)
  have hevS_of_poly : ∀ (q : MvPolynomial ι (ULift.{u} ℂ)) (a : Fin m → ℂ),
      a ∈ Metric.ball a₀ δ →
      evS (MvPolynomial.aeval P.val q) a = evalMvPolyC.{u} (G a) q := by
    intro q a ha
    have hdiff : liftS (MvPolynomial.aeval P.val q) - q ∈ P.ker := by
      rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub, hliftS, sub_self]
    have h0 := hker_zero a ha _ hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hevS_an : ∀ s : S, AnalyticOnNhd ℂ (evS s) (Metric.ball a₀ δ) := fun s ↦
    ((contDiff_evalMvPolyC (liftS s)).analyticOnNhd.comp hG_an (fun _ _ ↦ Set.mem_univ _))
  have hevS_a₀ : ∀ s : S, evS s a₀ = (φ s).down := fun s ↦ by
    dsimp only [evS]
    rw [hGa₀, evalMvPolyC_of_algHom P φ, hliftS]
  have hevS_add : ∀ s t : S, ∀ a ∈ Metric.ball a₀ δ, evS (s + t) a = evS s a + evS t a := by
    intro s t a ha
    have h1 : s + t = MvPolynomial.aeval P.val (liftS s + liftS t) := by
      rw [map_add, hliftS, hliftS]
    rw [h1, hevS_of_poly _ a ha, map_add]
  have hevS_mul : ∀ s t : S, ∀ a ∈ Metric.ball a₀ δ, evS (s * t) a = evS s a * evS t a := by
    intro s t a ha
    have h1 : s * t = MvPolynomial.aeval P.val (liftS s * liftS t) := by
      rw [map_mul, hliftS, hliftS]
    rw [h1, hevS_of_poly _ a ha, map_mul]
  have hevS_alg : ∀ (c : ULift.{u} ℂ) (a : Fin m → ℂ), a ∈ Metric.ball a₀ δ →
      evS (algebraMap (ULift.{u} ℂ) S c) a = c.down := by
    intro c a ha
    have h1 : algebraMap (ULift.{u} ℂ) S c = MvPolynomial.aeval P.val (MvPolynomial.C c) := by
      simp
    rw [h1, hevS_of_poly _ a ha, evalMvPolyC_C]
  -- Step 2: Coordinate generators `u_k` of `𝔪R`:
  let splitVar : Fin m ⊕ σ ≃ ι := splitSubmersiveVars P hdim
  let uS : Fin m → S := fun k ↦
    P.val (splitVar (Sum.inl k)) -
      algebraMap (ULift.{u} ℂ) S (φ (P.val (splitVar (Sum.inl k))))
  have huS_mem : ∀ k : Fin m, uS k ∈ 𝔪 := fun k ↦ by
    change φ (uS k) = 0
    simp [uS]
  have hevS_uS : ∀ (k : Fin m) (a : Fin m → ℂ), a ∈ Metric.ball a₀ δ →
      evS (uS k) a = a k - a₀ k := by
    intro k a ha
    let q : MvPolynomial ι (ULift.{u} ℂ) :=
      MvPolynomial.X (splitVar (Sum.inl k)) -
        MvPolynomial.C (φ (P.val (splitVar (Sum.inl k))))
    have hq : uS k = MvPolynomial.aeval P.val q := by simp [uS, q]
    rw [hq, hevS_of_poly q a ha, map_sub, evalMvPolyC_X, evalMvPolyC_C]
    have hGa : G a (splitVar (Sum.inl k)) = a k := by
      change (split (a, g a)) (splitVar (Sum.inl k)) = a k
      simp [split, submersiveSplitCLE, splitVar]
    have ha₀k : (φ (P.val (splitVar (Sum.inl k)))).down = a₀ k := by
      change z₀ (splitVar (Sum.inl k)) = a₀ k
      rw [← hGa₀]
      change (split (a₀, g a₀)) (splitVar (Sum.inl k)) = a₀ k
      simp [split, submersiveSplitCLE, splitVar]
    rw [hGa, ha₀k]
  -- Show `𝔪R = Ideal.span (Set.range (algebraMap S R ∘ uS))` via Nakayama's Lemma!
  let 𝔪R : Ideal R := IsLocalRing.maximalIdeal R
  have h𝔪R_eq : 𝔪R = 𝔪.map (algebraMap S R) :=
    (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪)).symm
  let U_id : Ideal R := Ideal.span (Set.range fun k : Fin m ↦ algebraMap S R (uS k))
  have hU_le : U_id ≤ 𝔪R := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [h𝔪R_eq]
    exact Ideal.mem_map_of_mem _ (huS_mem k)
  -- Every `s ∈ 𝔪` lies in `U_id + 𝔪R ^ 2` since each `v_j` lies in `U_id + 𝔪R ^ 2`!
  have h𝔪R_le_sup : 𝔪R ≤ U_id ⊔ (𝔪R • 𝔪R) := by
    let vS : σ → S := fun j ↦
      P.val (P.map j) - algebraMap (ULift.{u} ℂ) S (φ (P.val (P.map j)))
    have hcomp_φ : ∀ q : MvPolynomial ι (ULift.{u} ℂ),
        φ (MvPolynomial.aeval P.val q) = MvPolynomial.aeval (fun a ↦ φ (P.val a)) q :=
      fun q ↦ AlgHom.congr_fun
        (MvPolynomial.algHom_ext (f := φ.comp (MvPolynomial.aeval P.val))
          (g := MvPolynomial.aeval (fun a ↦ φ (P.val a))) fun a ↦ by simp) q
    have hpoly_lin : ∀ (q : MvPolynomial ι (ULift.{u} ℂ)),
        MvPolynomial.aeval P.val q -
          algebraMap (ULift.{u} ℂ) S (MvPolynomial.aeval (fun a ↦ φ (P.val a)) q) -
          ∑ a : ι, algebraMap (ULift.{u} ℂ) S
              (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a q)) *
            (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) ∈ 𝔪 ^ 2 := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
          Finset.sum_const_zero, sub_zero]
        change algebraMap (ULift.{u} ℂ) S c - algebraMap (ULift.{u} ℂ) S c ∈ 𝔪 ^ 2
        rw [sub_self]
        exact Ideal.zero_mem _
      | add p₁ p₂ hp₁ hp₂ =>
        have hEq :
            MvPolynomial.aeval P.val (p₁ + p₂) -
              algebraMap (ULift.{u} ℂ) S (MvPolynomial.aeval (fun a ↦ φ (P.val a)) (p₁ + p₂)) -
              ∑ a : ι, algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (p₁ + p₂))) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) =
            (MvPolynomial.aeval P.val p₁ -
              algebraMap (ULift.{u} ℂ) S (MvPolynomial.aeval (fun a ↦ φ (P.val a)) p₁) -
              ∑ a : ι, algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a p₁)) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) +
            (MvPolynomial.aeval P.val p₂ -
              algebraMap (ULift.{u} ℂ) S (MvPolynomial.aeval (fun a ↦ φ (P.val a)) p₂) -
              ∑ a : ι, algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a p₂)) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) := by
          simp only [map_add, add_mul, Finset.sum_add_distrib]
          ring
        rw [hEq]
        exact Ideal.add_mem _ hp₁ hp₂
      | mul_X p j hp =>
        let A := MvPolynomial.aeval P.val p
        let A0 := algebraMap (ULift.{u} ℂ) S (MvPolynomial.aeval (fun a ↦ φ (P.val a)) p)
        let B := P.val j
        let B0 := algebraMap (ULift.{u} ℂ) S (φ (P.val j))
        have hA_mem : A - A0 ∈ 𝔪 := by
          change φ (A - A0) = 0
          rw [map_sub]
          have h1 : φ A = MvPolynomial.aeval (fun a ↦ φ (P.val a)) p := hcomp_φ p
          have h2 : φ A0 = MvPolynomial.aeval (fun a ↦ φ (P.val a)) p := φ.commutes _
          rw [h1, h2, sub_self]
        have hB_mem : B - B0 ∈ 𝔪 := by change φ (B - B0) = 0; simp [B, B0]
        have hprod_mem : (A - A0) * (B - B0) ∈ 𝔪 ^ 2 := by
          rw [pow_two]; exact Ideal.mul_mem_mul hA_mem hB_mem
        have hsum_eq :
            ∑ a : ι, algebraMap (ULift.{u} ℂ) S
                (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                  (MvPolynomial.pderiv a (p * MvPolynomial.X j))) *
              (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) =
            B0 * (∑ a : ι, algebraMap (ULift.{u} ℂ) S
                (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a p)) *
              (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) +
            A0 * (B - B0) := by
          have hterm : ∀ a : ι,
              algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                    (MvPolynomial.pderiv a (p * MvPolynomial.X j))) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) =
              B0 * (algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a p)) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) +
              if j = a then A0 * (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) else 0 := by
            intro a
            rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
              MvPolynomial.pderiv_X, Pi.single_apply]
            by_cases hja : j = a
            · subst hja; simp only [↓reduceIte, map_one, mul_one, map_add, map_mul, A0, B0]; ring
            · simp only [hja, ↓reduceIte, map_zero, mul_zero, add_zero, map_mul, B0]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_ite_eq Finset.univ j]
          simp [B, B0]
        have hgoal_eq :
            MvPolynomial.aeval P.val (p * MvPolynomial.X j) -
              algebraMap (ULift.{u} ℂ) S
                (MvPolynomial.aeval (fun a ↦ φ (P.val a)) (p * MvPolynomial.X j)) -
              ∑ a : ι, algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                    (MvPolynomial.pderiv a (p * MvPolynomial.X j))) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) =
            (A - A0) * (B - B0) +
              B0 * (A - A0 - ∑ a : ι, algebraMap (ULift.{u} ℂ) S
                  (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a p)) *
                (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) := by
          rw [hsum_eq]
          simp only [map_mul, MvPolynomial.aeval_X, A, A0, B, B0]
          ring
        rw [hgoal_eq]
        exact Ideal.add_mem _ hprod_mem (Ideal.mul_mem_left _ B0 hp)
    -- Invert the `σ × σ` Jacobian matrix at `φ` to express every `vS j` in `U_id ⊔ 𝔪R^2`:
    let Jmat : Matrix σ σ (ULift.{u} ℂ) := Matrix.of fun i j ↦
      MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv (P.map j) (P.relation i))
    have hJdet : IsUnit Jmat.det := by
      have hM_eq : Jmat =
          ((MvPolynomial.aeval (fun b ↦ φ (P.val b))).toRingHom.mapMatrix P.jacobiMatrix)ᵀ := by
        ext i j
        dsimp only [Jmat]
        rw [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          P.jacobiMatrix_apply j i]
        rfl
      have hdet_eq : Jmat.det = φ P.jacobian := by
        rw [hM_eq, Matrix.det_transpose, ← RingHom.map_det, P.jacobian_eq_jacobiMatrix_det,
          P.algebraMap_eq]
        exact (hcomp_φ _).symm
      rw [hdet_eq]
      exact P.jacobian_isUnit.map φ.toRingHom
    have hvS_in : ∀ j : σ, algebraMap S R (vS j) ∈ U_id ⊔ (𝔪R • 𝔪R) := by
      have hrel_row : ∀ i : σ,
          ∑ j : σ, algebraMap (ULift.{u} ℂ) R (Jmat i j) * algebraMap S R (vS j) ∈
            U_id ⊔ (𝔪R • 𝔪R) := by
        intro i
        have hlin := hpoly_lin (P.relation i)
        have hrel0 : MvPolynomial.aeval P.val (P.relation i) = 0 := P.aeval_val_relation i
        have hrel0φ : MvPolynomial.aeval (fun a ↦ φ (P.val a)) (P.relation i) = 0 := by
          rw [← hcomp_φ, hrel0, map_zero]
        rw [hrel0, hrel0φ, map_zero, sub_zero, zero_sub] at hlin
        have hneg : ∑ a : ι, algebraMap (ULift.{u} ℂ) S
            (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (P.relation i))) *
            (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a))) ∈ 𝔪 ^ 2 :=
          neg_mem_iff.mp hlin
        have hmap : algebraMap S R (∑ a : ι, algebraMap (ULift.{u} ℂ) S
            (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (P.relation i))) *
            (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) ∈ 𝔪R • 𝔪R := by
          rw [smul_eq_mul, ← pow_two, h𝔪R_eq, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ hneg
        rw [map_sum] at hmap
        have hsplit := Fintype.sum_equiv splitVar
          (fun x : Fin m ⊕ σ ↦ algebraMap S R (algebraMap (ULift.{u} ℂ) S
            (MvPolynomial.aeval (fun b ↦ φ (P.val b))
              (MvPolynomial.pderiv (splitVar x) (P.relation i))) *
            (P.val (splitVar x) -
              algebraMap (ULift.{u} ℂ) S (φ (P.val (splitVar x))))))
          (fun a : ι ↦ algebraMap S R (algebraMap (ULift.{u} ℂ) S
            (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (P.relation i))) *
            (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))))
          (fun _ ↦ rfl)
        rw [← hsplit, Fintype.sum_sum_type] at hmap
        have hleft_mem :
            ∑ k : Fin m, algebraMap S R (algebraMap (ULift.{u} ℂ) S
              (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                (MvPolynomial.pderiv (splitVar (Sum.inl k)) (P.relation i))) *
              uS k) ∈ U_id := by
          refine Submodule.sum_mem _ fun k _ ↦ ?_
          rw [map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
        have hright_eq :
            ∑ j : σ, algebraMap (ULift.{u} ℂ) R (Jmat i j) * algebraMap S R (vS j) =
            (∑ k : Fin m, algebraMap S R (algebraMap (ULift.{u} ℂ) S
                (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                  (MvPolynomial.pderiv (splitVar (Sum.inl k)) (P.relation i))) *
                uS k) +
              ∑ j : σ, algebraMap S R (algebraMap (ULift.{u} ℂ) S
                (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                  (MvPolynomial.pderiv (splitVar (Sum.inr j)) (P.relation i))) *
                (P.val (splitVar (Sum.inr j)) -
                  algebraMap (ULift.{u} ℂ) S (φ (P.val (splitVar (Sum.inr j))))))) -
            ∑ k : Fin m, algebraMap S R (algebraMap (ULift.{u} ℂ) S
                (MvPolynomial.aeval (fun b ↦ φ (P.val b))
                  (MvPolynomial.pderiv (splitVar (Sum.inl k)) (P.relation i))) *
                uS k) := by
          rw [add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsr : splitVar (Sum.inr j) = P.map j := splitSubmersiveVars_inr P hdim j
          rw [hsr, map_mul, IsScalarTower.algebraMap_apply (ULift.{u} ℂ) S R]
          rfl
        rw [hright_eq]
        exact Ideal.sub_mem _ (Ideal.mem_sup_right hmap) (Ideal.mem_sup_left hleft_mem)
      intro j
      let Jinv := Jmat⁻¹
      have hmul : Jinv * Jmat = 1 := Matrix.nonsing_inv_mul Jmat hJdet
      have hEq : algebraMap S R (vS j) =
          ∑ i : σ, algebraMap (ULift.{u} ℂ) R (Jinv j i) *
            (∑ k : σ, algebraMap (ULift.{u} ℂ) R (Jmat i k) * algebraMap S R (vS k)) := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, ← map_sum]
        have hdot : ∀ k : σ, ∑ i : σ, Jinv j i * Jmat i k = if j = k then 1 else 0 := fun k ↦ by
          have := congrFun (congrFun hmul j) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp_rw [hdot]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hEq]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      exact Ideal.mul_mem_left _ _ (hrel_row i)
    -- Now every `s ∈ 𝔪` maps into `U_id ⊔ (𝔪R • 𝔪R)` via `hpoly_lin (liftS s)`:
    rw [h𝔪R_eq, Ideal.map_le_iff_le_comap]
    intro s hs
    have hlin := hpoly_lin (liftS s)
    have hs0 : MvPolynomial.aeval (fun a ↦ φ (P.val a)) (liftS s) = 0 := by
      rw [← hcomp_φ, hliftS]
      exact hs
    rw [hliftS, hs0, map_zero, sub_zero] at hlin
    have hdiff_R : algebraMap S R (s - ∑ a : ι, algebraMap (ULift.{u} ℂ) S
        (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (liftS s))) *
        (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) ∈ 𝔪R • 𝔪R := by
      rw [smul_eq_mul, ← pow_two, h𝔪R_eq, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hlin
    have hsum_R : algebraMap S R (∑ a : ι, algebraMap (ULift.{u} ℂ) S
        (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (liftS s))) *
        (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) ∈ U_id ⊔ (𝔪R • 𝔪R) := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      rw [map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      rcases hx : splitVar.symm a with k | j
      · have ha : a = splitVar (Sum.inl k) := by rw [← hx, splitVar.apply_symm_apply]
        rw [ha]
        exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
      · have ha : a = P.map j := by
          rw [← splitSubmersiveVars_inr P hdim j, ← hx, splitVar.apply_symm_apply]
        rw [ha]
        exact hvS_in j
    have hs_eq : algebraMap S R s =
        algebraMap S R (s - ∑ a : ι, algebraMap (ULift.{u} ℂ) S
          (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (liftS s))) *
          (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) +
        algebraMap S R (∑ a : ι, algebraMap (ULift.{u} ℂ) S
          (MvPolynomial.aeval (fun b ↦ φ (P.val b)) (MvPolynomial.pderiv a (liftS s))) *
          (P.val a - algebraMap (ULift.{u} ℂ) S (φ (P.val a)))) := by
      rw [← map_add, sub_add_cancel]
    rw [Ideal.mem_comap, hs_eq, ← h𝔪R_eq]
    exact Ideal.add_mem (U_id ⊔ (𝔪R • 𝔪R))
      (Ideal.mem_sup_right hdiff_R) hsum_R
  have h𝔪R_eq_U : 𝔪R = U_id := by
    have hle : 𝔪R ≤ U_id :=
      Submodule.le_of_le_smul_of_le_jacobson (I := 𝔪R) (N := U_id) (N' := 𝔪R)
        (IsNoetherian.noetherian 𝔪R)
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge h𝔪R_le_sup
    exact le_antisymm hle hU_le
  -- Step 3: Analytic evaluation on `R = Localization.AtPrime 𝔪`:
  -- Every `x : R` has a representation `mk' R s ⟨t, ht⟩` with `t ∉ 𝔪`, so `evS t a₀ ≠ 0`.
  have hR_ev : ∀ x : R, ∃ (s t : S) (ht : t ∈ 𝔪.primeCompl) (r : ℝ),
      0 < r ∧ r ≤ δ ∧ x = IsLocalization.mk' R s ⟨t, ht⟩ ∧
      (∀ a ∈ Metric.ball a₀ r, evS t a ≠ 0) := by
    intro x
    obtain ⟨⟨s, ⟨t, ht⟩⟩, hx⟩ := IsLocalization.surj 𝔪.primeCompl x
    have hx' : x = IsLocalization.mk' R s ⟨t, ht⟩ :=
      (IsLocalization.mk'_eq_iff_eq_mul.mpr hx.symm).symm
    have ht0 : evS t a₀ ≠ 0 := by
      rw [hevS_a₀]
      intro h0
      exact ht (show φ t = 0 from ULift.ext h0)
    have hcont : ContinuousAt (evS t) a₀ :=
      ((hevS_an t) a₀ (Metric.mem_ball_self hδ)).continuousAt
    have hopen : ∀ᶠ a in 𝓝 a₀, evS t a ≠ 0 := hcont.eventually_ne ht0
    obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp hopen
    refine ⟨s, t, ht, min r₁ δ, lt_min hr₁ hδ, min_le_right _ _, hx', fun a ha ↦ ?_⟩
    exact hball (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _))
  -- Define germ evaluation `germEv : R →+* Filter.Germ (𝓝 a₀) ℂ`:
  let evGermHom : S →+* Filter.Germ (𝓝 a₀) ℂ :=
    { toFun := fun s ↦ (evS s : Filter.Germ (𝓝 a₀) ℂ)
      map_one' := by
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
        simpa using hevS_alg 1 a ha
      map_mul' := fun s₁ s₂ ↦ by
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
        exact hevS_mul s₁ s₂ a ha
      map_zero' := by
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
        simpa using hevS_alg 0 a ha
      map_add' := fun s₁ s₂ ↦ by
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
        exact hevS_add s₁ s₂ a ha }
  let germEv : R →+* Filter.Germ (𝓝 a₀) ℂ :=
    IsLocalization.lift (M := 𝔪.primeCompl) (g := evGermHom)
      (fun ⟨t, ht⟩ ↦ by
        have ht0 : evS t a₀ ≠ 0 := by
          rw [hevS_a₀]; intro h0; exact ht (show φ t = 0 from ULift.ext h0)
        have hcont : ContinuousAt (evS t) a₀ :=
          ((hevS_an t) a₀ (Metric.mem_ball_self hδ)).continuousAt
        have hne : ∀ᶠ a in 𝓝 a₀, evS t a ≠ 0 := hcont.eventually_ne ht0
        refine ⟨⟨(evS t : Filter.Germ (𝓝 a₀) ℂ), ((fun a ↦ (evS t a)⁻¹) : Filter.Germ (𝓝 a₀) ℂ),
          ?_, ?_⟩, rfl⟩
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [hne] with a ha; exact mul_inv_cancel₀ ha
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [hne] with a ha; exact inv_mul_cancel₀ ha)
  have hgerm_map : ∀ s : S, germEv (algebraMap S R s) = (evS s : Filter.Germ (𝓝 a₀) ℂ) :=
    fun s ↦ IsLocalization.lift_eq (M := 𝔪.primeCompl) _ s
  -- Helper: evaluate `germEv` at `a₀` and bound elements of `𝔪R^N` by `O(‖a - a₀‖^N)`:
  have hgerm_alg : ∀ c : ULift.{u} ℂ,
      germEv (algebraMap (ULift.{u} ℂ) R c) =
        ((fun _ : Fin m → ℂ ↦ c.down) : Filter.Germ (𝓝 a₀) ℂ) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (ULift.{u} ℂ) S R, hgerm_map]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
    exact hevS_alg c a ha
  have hgerm_uS : ∀ k : Fin m,
      germEv (algebraMap S R (uS k)) = ((fun a : Fin m → ℂ ↦ a k - a₀ k) : Filter.Germ (𝓝 a₀) ℂ) :=
    fun k ↦ by
      rw [hgerm_map]
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
      exact hevS_uS k a ha
  have hgerm_bigO_zero : ∀ r : R,
      ∃ (f : (Fin m → ℂ) → ℂ), germEv r = (f : Filter.Germ (𝓝 a₀) ℂ) ∧
        ∃ C : ℝ, ∀ᶠ a in 𝓝 a₀, ‖f a‖ ≤ C := by
    intro r
    obtain ⟨s, t, ht, rad, hrad, _, rfl, hne⟩ := hR_ev r
    refine ⟨fun a ↦ evS s a / evS t a, ?_, ?_⟩
    · have hmul := congrArg germEv (IsLocalization.mk'_spec' R s ⟨t, ht⟩)
      rw [map_mul, hgerm_map, hgerm_map] at hmul
      have h1 : ∀ᶠ a in 𝓝 a₀, evS t a * (evS s a / evS t a) = evS s a := by
        filter_upwards [Metric.ball_mem_nhds a₀ hrad] with a ha
        exact mul_div_cancel₀ _ (hne a ha)
      have h2 : germEv (IsLocalization.mk' R s ⟨t, ht⟩) * (evS t : Filter.Germ (𝓝 a₀) ℂ) =
          ((fun a ↦ evS s a / evS t a) : Filter.Germ (𝓝 a₀) ℂ) *
            (evS t : Filter.Germ (𝓝 a₀) ℂ) := by
        rw [mul_comm (germEv _), hmul]
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [h1] with a ha; rw [mul_comm, ha]
      have hu : IsUnit (evS t : Filter.Germ (𝓝 a₀) ℂ) := by
        refine ⟨⟨(evS t : _), ((fun a ↦ (evS t a)⁻¹) : _), ?_, ?_⟩, rfl⟩
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [Metric.ball_mem_nhds a₀ hrad] with a ha
          exact mul_inv_cancel₀ (hne a ha)
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [Metric.ball_mem_nhds a₀ hrad] with a ha
          exact inv_mul_cancel₀ (hne a ha)
      exact hu.mul_right_cancel h2
    · have hcont : ContinuousAt (fun a ↦ evS s a / evS t a) a₀ :=
        ((hevS_an s a₀ (Metric.mem_ball_self hδ)).continuousAt).div
          ((hevS_an t a₀ (Metric.mem_ball_self hδ)).continuousAt)
          (hne a₀ (Metric.mem_ball_self hrad))
      refine ⟨‖evS s a₀ / evS t a₀‖ + 1, ?_⟩
      filter_upwards [hcont.norm.eventually (gt_mem_nhds (lt_add_one _))] with a ha
      exact ha.le
  have hgerm_bigO : ∀ (N : ℕ) (r : R), r ∈ 𝔪R ^ N →
      ∃ (f : (Fin m → ℂ) → ℂ), germEv r = (f : Filter.Germ (𝓝 a₀) ℂ) ∧
        ∃ C : ℝ, ∀ᶠ a in 𝓝 a₀, ‖f a‖ ≤ C * ‖a - a₀‖ ^ N := by
    intro N
    induction N with
    | zero =>
      intro r _
      obtain ⟨f, hf, C, hC⟩ := hgerm_bigO_zero r
      exact ⟨f, hf, C, by filter_upwards [hC] with a ha; simpa using ha⟩
    | succ N ih =>
      intro r hr
      rw [pow_succ, ← smul_eq_mul] at hr
      refine Submodule.smul_induction_on hr (fun x₁ hx₁ x₂ hx₂ ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
      · obtain ⟨f₁, hf₁, C₁, hC₁⟩ := ih x₁ hx₁
        -- `x₂ ∈ 𝔪R = U_id`: bound `germEv x₂` by `C₂ * ‖a - a₀‖`:
        have hx₂_bound : ∃ (f₂ : (Fin m → ℂ) → ℂ), germEv x₂ = (f₂ : Filter.Germ (𝓝 a₀) ℂ) ∧
            ∃ C₂ : ℝ, ∀ᶠ a in 𝓝 a₀, ‖f₂ a‖ ≤ C₂ * ‖a - a₀‖ := by
          rw [h𝔪R_eq_U] at hx₂
          refine Submodule.span_induction (fun y hy ↦ ?_) ?_ ?_ ?_ hx₂
          · rcases hy with ⟨k, rfl⟩
            refine ⟨fun a ↦ a k - a₀ k, hgerm_uS k, 1, Filter.Eventually.of_forall fun a ↦ ?_⟩
            rw [one_mul]
            exact norm_le_pi_norm (a - a₀) k
          · exact ⟨0, map_zero _, 0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
          · rintro y₁ y₂ _ _ ⟨g₁, hg₁, D₁, hD₁⟩ ⟨g₂, hg₂, D₂, hD₂⟩
            refine ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂]; rfl, D₁ + D₂, ?_⟩
            filter_upwards [hD₁, hD₂] with a ha₁ ha₂
            calc ‖g₁ a + g₂ a‖ ≤ ‖g₁ a‖ + ‖g₂ a‖ := norm_add_le _ _
              _ ≤ D₁ * ‖a - a₀‖ + D₂ * ‖a - a₀‖ := add_le_add ha₁ ha₂
              _ = (D₁ + D₂) * ‖a - a₀‖ := by ring
          · rintro c y _ ⟨gy, hgy, Dy, hDy⟩
            obtain ⟨gc, hgc, Dc, hDc⟩ := hgerm_bigO_zero c
            refine ⟨fun a ↦ gc a * gy a, by rw [smul_eq_mul, map_mul, hgc, hgy]; rfl,
              max Dc 0 * max Dy 0, ?_⟩
            filter_upwards [hDc, hDy] with a hac hay
            have hc1 : ‖gc a‖ ≤ max Dc 0 := hac.trans (le_max_left _ _)
            have hy1 : ‖gy a‖ ≤ max Dy 0 * ‖a - a₀‖ :=
              hay.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            calc ‖gc a * gy a‖ = ‖gc a‖ * ‖gy a‖ := norm_mul _ _
              _ ≤ max Dc 0 * (max Dy 0 * ‖a - a₀‖) :=
                mul_le_mul hc1 hy1 (norm_nonneg _) (le_max_right _ _)
              _ = max Dc 0 * max Dy 0 * ‖a - a₀‖ := by ring
        obtain ⟨f₂, hf₂, C₂, hC₂⟩ := hx₂_bound
        refine ⟨fun a ↦ f₁ a * f₂ a, by rw [smul_eq_mul, map_mul, hf₁, hf₂]; rfl,
          max C₁ 0 * max C₂ 0, ?_⟩
        filter_upwards [hC₁, hC₂] with a ha₁ ha₂
        have h1 : ‖f₁ a‖ ≤ max C₁ 0 * ‖a - a₀‖ ^ N :=
          ha₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
        have h2 : ‖f₂ a‖ ≤ max C₂ 0 * ‖a - a₀‖ :=
          ha₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        calc ‖f₁ a * f₂ a‖ = ‖f₁ a‖ * ‖f₂ a‖ := norm_mul _ _
          _ ≤ (max C₁ 0 * ‖a - a₀‖ ^ N) * (max C₂ 0 * ‖a - a₀‖) :=
            mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))
          _ = max C₁ 0 * max C₂ 0 * ‖a - a₀‖ ^ (N + 1) := by rw [pow_succ]; ring
      · obtain ⟨g₁, hg₁, D₁, hD₁⟩ := h₁
        obtain ⟨g₂, hg₂, D₂, hD₂⟩ := h₂
        refine ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂]; rfl, D₁ + D₂, ?_⟩
        filter_upwards [hD₁, hD₂] with a ha₁ ha₂
        calc ‖g₁ a + g₂ a‖ ≤ ‖g₁ a‖ + ‖g₂ a‖ := norm_add_le _ _
          _ ≤ D₁ * ‖a - a₀‖ ^ (N + 1) + D₂ * ‖a - a₀‖ ^ (N + 1) := add_le_add ha₁ ha₂
          _ = (D₁ + D₂) * ‖a - a₀‖ ^ (N + 1) := by ring
  -- Residue-field splitting `R = ℂ ⊕ 𝔪R`:
  let φR : R →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    IsLocalization.liftAlgHom (M := 𝔪.primeCompl) (f := φ) fun ⟨t, ht⟩ ↦
      isUnit_iff_ne_zero.mpr ht
  have hsub_φR : ∀ r : R, r - algebraMap (ULift.{u} ℂ) R (φR r) ∈ 𝔪R := fun r ↦ by
    obtain ⟨s, t, ht, _, _, _, rfl, _⟩ := hR_ev r
    have h1 : IsLocalization.mk' R s ⟨t, ht⟩ -
        algebraMap (ULift.{u} ℂ) R (φR (IsLocalization.mk' R s ⟨t, ht⟩)) =
        IsLocalization.mk' R
          (s - algebraMap (ULift.{u} ℂ) S (φR (IsLocalization.mk' R s ⟨t, ht⟩)) * t) ⟨t, ht⟩ := by
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul, sub_mul, mul_comm (IsLocalization.mk' R s _),
        IsLocalization.mk'_spec' R s ⟨t, ht⟩, map_sub, map_mul,
        IsScalarTower.algebraMap_apply (ULift.{u} ℂ) S R]
    rw [h1, h𝔪R_eq]
    have hmem : s - algebraMap (ULift.{u} ℂ) S (φR (IsLocalization.mk' R s ⟨t, ht⟩)) * t ∈ 𝔪 := by
      change φ (s - algebraMap (ULift.{u} ℂ) S (φR (IsLocalization.mk' R s ⟨t, ht⟩)) * t) = 0
      rw [map_sub, map_mul, φ.commutes]
      have hspec := congrArg φR (IsLocalization.mk'_spec' R s ⟨t, ht⟩)
      have hφR_alg : ∀ a : S, φR (algebraMap S R a) = φ a := fun a ↦ by
        simp [φR]
      rw [map_mul, hφR_alg t, hφR_alg s] at hspec
      change φ s - φR (IsLocalization.mk' R s ⟨t, ht⟩) * φ t = 0
      rw [mul_comm, hspec, sub_self]
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)
  -- Step 4: Every `x ∈ 𝔪R ^ N` expands as degree-`N` homogeneous poly in `u_k` + `r ∈ 𝔪R^{N+1}`!
  have hdecomp : ∀ (N : ℕ) (x : R), x ∈ 𝔪R ^ N →
      ∃ (Q : MvPolynomial (Fin m) (ULift.{u} ℂ)) (r : R),
        Q.IsHomogeneous N ∧ r ∈ 𝔪R ^ (N + 1) ∧
        x = MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) Q + r := by
    intro N
    induction N with
    | zero =>
      intro x _
      refine ⟨MvPolynomial.C (φR x), x - algebraMap (ULift.{u} ℂ) R (φR x),
        MvPolynomial.isHomogeneous_C _ _, by simpa using hsub_φR x, ?_⟩
      simp
    | succ N ih =>
      intro x hx
      rw [pow_succ, ← smul_eq_mul] at hx
      refine Submodule.smul_induction_on hx (fun x₁ hx₁ x₂ hx₂ ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
      · obtain ⟨Q₁, r₁, hQ₁, hr₁, hx₁_eq⟩ := ih x₁ hx₁
        -- `x₂ ∈ 𝔪R = U_id` splits into `ULift ℂ`-linear combo of `u_k` + `r₂ ∈ 𝔪R^2`:
        have hx₂_lin : ∃ (L : MvPolynomial (Fin m) (ULift.{u} ℂ)) (r₂ : R),
            L.IsHomogeneous 1 ∧ r₂ ∈ 𝔪R ^ 2 ∧
            x₂ = MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) L + r₂ := by
          rw [h𝔪R_eq_U] at hx₂
          refine Submodule.span_induction (fun z hz ↦ ?_) ?_ ?_ ?_ hx₂
          · rcases hz with ⟨k, rfl⟩
            exact ⟨MvPolynomial.X k, 0, MvPolynomial.isHomogeneous_X _ _, Ideal.zero_mem _, by simp⟩
          · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, Ideal.zero_mem _, by simp⟩
          · rintro z₁ z₂ _ _ ⟨L₁, r₁', hL₁, hr₁', hz₁⟩ ⟨L₂, r₂', hL₂, hr₂', hz₂⟩
            exact ⟨L₁ + L₂, r₁' + r₂', hL₁.add hL₂, Ideal.add_mem _ hr₁' hr₂', by
              rw [hz₁, hz₂, map_add]; ring⟩
          · rintro c z _ ⟨Lz, rz, hLz, hrz, hz⟩
            have hc : c - algebraMap (ULift.{u} ℂ) R (φR c) ∈ 𝔪R := hsub_φR c
            have hLz_mem : MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) Lz ∈ 𝔪R := by
              have h1 : z = MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Lz + rz := hz
              have hrz_m : rz ∈ 𝔪R :=
                (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) hrz
              have hz_m : z ∈ 𝔪R := hU_le ‹_›
              have : MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Lz = z - rz := by
                rw [h1]; ring
              rw [this]; exact Ideal.sub_mem _ hz_m hrz_m
            refine ⟨MvPolynomial.C (φR c) * Lz,
              (c - algebraMap (ULift.{u} ℂ) R (φR c)) *
                MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Lz + c * rz,
              by simpa using (MvPolynomial.isHomogeneous_C _ _).mul hLz,
              Ideal.add_mem _ (by rw [pow_two]; exact Ideal.mul_mem_mul hc hLz_mem)
                (Ideal.mul_mem_left _ c hrz), ?_⟩
            rw [smul_eq_mul, hz, map_mul, MvPolynomial.aeval_C]
            ring
        obtain ⟨L, r₂, hL, hr₂, hx₂_eq⟩ := hx₂_lin
        have hQ₁_mem : MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) Q₁ ∈ 𝔪R ^ N := by
          have hr₁_N : r₁ ∈ 𝔪R ^ N := Ideal.pow_le_pow_right (Nat.le_succ N) hr₁
          have : MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) Q₁ = x₁ - r₁ := by
            rw [hx₁_eq]; ring
          rw [this]; exact Ideal.sub_mem _ hx₁ hr₁_N
        refine ⟨Q₁ * L,
          MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Q₁ * r₂ + r₁ * x₂,
          hQ₁.mul hL,
          Ideal.add_mem _
            (by rw [show N + 1 + 1 = N + 2 from rfl, pow_add]; exact Ideal.mul_mem_mul hQ₁_mem hr₂)
            (by rw [pow_succ]; exact Ideal.mul_mem_mul hr₁ hx₂), ?_⟩
        rw [smul_eq_mul, map_mul]
        calc x₁ * x₂
            = (MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Q₁ + r₁) * x₂ := by
              rw [hx₁_eq]
          _ = MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Q₁ * x₂ + r₁ * x₂ := by ring
          _ = MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Q₁ *
                (MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) L + r₂) + r₁ * x₂ := by
              rw [hx₂_eq]
          _ = MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Q₁ *
                MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) L +
              (MvPolynomial.aeval (fun k ↦ algebraMap S R (uS k)) Q₁ * r₂ + r₁ * x₂) := by ring
      · obtain ⟨Q₁, r₁, hQ₁, hr₁, hy₁⟩ := h₁
        obtain ⟨Q₂, r₂, hQ₂, hr₂, hy₂⟩ := h₂
        exact ⟨Q₁ + Q₂, r₁ + r₂, hQ₁.add hQ₂, Ideal.add_mem _ hr₁ hr₂, by
          rw [hy₁, hy₂, map_add]; ring⟩
  -- Step 5: `germEv x = 0 → x = 0` via induction `x ∈ 𝔪R^N` + Krull's Intersection Theorem!
  have hgerm_inj : ∀ x : R, germEv x = 0 → x = 0 := by
    intro x hx0
    have hpow : ∀ N : ℕ, x ∈ 𝔪R ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        obtain ⟨Q, r, hQ, hr, hx_eq⟩ := hdecomp N x ih
        obtain ⟨fr, hfr, C, hC⟩ := hgerm_bigO (N + 1) r hr
        have hgerm_Q_all : ∀ P0 : MvPolynomial (Fin m) (ULift.{u} ℂ),
            germEv (MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) P0) =
              ((fun a : Fin m → ℂ ↦ evalMvPolyC.{u} (a - a₀) P0) : Filter.Germ (𝓝 a₀) ℂ) := by
          intro P0
          induction P0 using MvPolynomial.induction_on with
          | C c =>
            simp only [MvPolynomial.aeval_C, evalMvPolyC_C]
            exact hgerm_alg c
          | add p₁ p₂ hp₁ hp₂ =>
            rw [map_add, map_add, hp₁, hp₂]
            apply Filter.Germ.coe_eq.mpr
            exact Filter.Eventually.of_forall fun a ↦ (map_add _ p₁ p₂).symm
          | mul_X p k hp =>
            rw [map_mul, MvPolynomial.aeval_X, map_mul, hp, hgerm_uS k]
            apply Filter.Germ.coe_eq.mpr
            exact Filter.Eventually.of_forall fun a ↦ by
              change evalMvPolyC.{u} (a - a₀) p * (a k - a₀ k) =
                evalMvPolyC.{u} (a - a₀) (p * MvPolynomial.X k)
              rw [map_mul, evalMvPolyC_X]; rfl
        have hgerm_Q := hgerm_Q_all Q
        have hev_zero : ∀ᶠ a in 𝓝 a₀, evalMvPolyC.{u} (a - a₀) Q + fr a = 0 := by
          have h1 : ((fun a ↦ evalMvPolyC.{u} (a - a₀) Q + fr a) : Filter.Germ (𝓝 a₀) ℂ) = 0 := by
            have h2 := congrArg germEv hx_eq
            rw [hx0, map_add, hgerm_Q, hfr] at h2
            exact h2.symm
          exact Filter.Germ.coe_eq.mp h1
        -- Show `evalMvPolyC w Q = 0` for EVERY `w : Fin m → ℂ` by scaling `a = a₀ + (t : ℂ) • w`!
        have hQ_eval_zero : ∀ w : Fin m → ℂ, evalMvPolyC.{u} w Q = 0 := by
          intro w
          have hhom : ∀ (t : ℝ),
              evalMvPolyC.{u} ((t : ℂ) • w) Q = (t : ℂ) ^ N * evalMvPolyC.{u} w Q := by
            intro t
            dsimp only [evalMvPolyC]
            change MvPolynomial.eval₂ ULift.ringEquiv.toRingHom ((t : ℂ) • w) Q =
              (t : ℂ) ^ N * MvPolynomial.eval₂ ULift.ringEquiv.toRingHom w Q
            rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hsum_d : ∑ k : Fin m, d k = N := by
              have h1 : (Finsupp.weight (1 : Fin m → ℕ)) d = N :=
                hQ (MvPolynomial.mem_support_iff.mp hd)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
            have hprod : (∏ i : Fin m, ((t : ℂ) • w) i ^ d i) =
                (t : ℂ) ^ N * ∏ i : Fin m, w i ^ d i := by
              simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
                Finset.prod_pow_eq_pow_sum]
              rw [hsum_d]
            rw [hprod]
            ring
          have htend : Filter.Tendsto (fun t : ℝ ↦ a₀ + (t : ℂ) • w) (𝓝[>] (0 : ℝ)) (𝓝 a₀) := by
            have hc : Continuous (fun t : ℝ ↦ a₀ + (t : ℂ) • w) :=
              continuous_const.add ((Complex.continuous_ofReal.smul continuous_const))
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have hbd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
              ‖evalMvPolyC.{u} w Q‖ ≤ max C 0 * ‖w‖ ^ (N + 1) * t := by
            filter_upwards [htend.eventually hev_zero, htend.eventually hC,
              self_mem_nhdsWithin] with t h0 hC' (ht : 0 < t)
            have hsub : a₀ + (t : ℂ) • w - a₀ = (t : ℂ) • w := add_sub_cancel_left _ _
            rw [hsub, hhom t] at h0
            rw [hsub] at hC'
            have hnorm_eq :
                ‖(t : ℂ) ^ N * evalMvPolyC.{u} w Q‖ = t ^ N * ‖evalMvPolyC.{u} w Q‖ := by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
            have hnorm_tw : ‖(t : ℂ) • w‖ = t * ‖w‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
            have hle1 : t ^ N * ‖evalMvPolyC.{u} w Q‖ ≤ max C 0 * (t * ‖w‖) ^ (N + 1) := by
              rw [← hnorm_eq, show (t : ℂ) ^ N * evalMvPolyC.{u} w Q = -fr (a₀ + (t : ℂ) • w) from
                eq_neg_of_add_eq_zero_left h0, norm_neg, ← hnorm_tw]
              exact hC'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (pow_nonneg (norm_nonneg _) _))
            have htpos : 0 < t ^ N := pow_pos ht N
            have hle2 : t ^ N * ‖evalMvPolyC.{u} w Q‖ ≤
                t ^ N * (max C 0 * ‖w‖ ^ (N + 1) * t) := by
              calc t ^ N * ‖evalMvPolyC.{u} w Q‖ ≤ max C 0 * (t * ‖w‖) ^ (N + 1) := hle1
                _ = t ^ N * (max C 0 * ‖w‖ ^ (N + 1) * t) := by
                  rw [mul_pow, pow_succ]; ring
            exact le_of_mul_le_mul_left hle2 htpos
          have hlim : Filter.Tendsto (fun t : ℝ ↦ max C 0 * ‖w‖ ^ (N + 1) * t)
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc2 : Continuous (fun t : ℝ ↦ max C 0 * ‖w‖ ^ (N + 1) * t) :=
              continuous_const.mul continuous_id
            simpa using (hc2.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have hle0 : ‖evalMvPolyC.{u} w Q‖ ≤ 0 :=
            ge_of_tendsto hlim hbd
          exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
        have hQ0 : Q = 0 := by
          apply MvPolynomial.funext
          intro v
          apply ULift.ext
          have h1 : (MvPolynomial.eval v Q).down = evalMvPolyC.{u} (fun k ↦ (v k).down) Q := by
            have hhom : ULift.ringEquiv.toRingHom.comp (MvPolynomial.eval v) =
                evalMvPolyC.{u} (fun k ↦ (v k).down) := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp [evalMvPolyC_C]; rfl
              · intro k; simp [evalMvPolyC_X]; rfl
            exact RingHom.congr_fun hhom Q
          rw [h1, hQ_eval_zero]; rfl
        rw [hx_eq, hQ0, map_zero, zero_add]
        exact hr
    have hmem_inf : x ∈ ⨅ N : ℕ, 𝔪R ^ N := Ideal.mem_iInf.mpr hpow
    have hbot : (⨅ N : ℕ, 𝔪R ^ N) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪R Ideal.IsPrime.ne_top'
    rw [hbot, Ideal.mem_bot] at hmem_inf
    exact hmem_inf
  -- Step 6: Conclude `IsDomain R` via the analytic identity principle on a connected ball!
  have hnozd : NoZeroDivisors R := ⟨fun {x y} hxy ↦ by
    by_contra hne
    push Not at hne
    obtain ⟨hx_ne, hy_ne⟩ := hne
    obtain ⟨s₁, t₁, ht₁, r₁, hr₁, hr₁_le, hx_eq, hne₁⟩ := hR_ev x
    obtain ⟨s₂, t₂, ht₂, r₂, hr₂, hr₂_le, hy_eq, hne₂⟩ := hR_ev y
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hr_le : r ≤ δ := (min_le_left _ _).trans hr₁_le
    have hf₁_an : AnalyticOnNhd ℂ (evS s₁) (Metric.ball a₀ r) :=
      (hevS_an s₁).mono (Metric.ball_subset_ball hr_le)
    have hf₂_an : AnalyticOnNhd ℂ (evS s₂) (Metric.ball a₀ r) :=
      (hevS_an s₂).mono (Metric.ball_subset_ball hr_le)
    have hprod0 : ∀ᶠ a in 𝓝 a₀, evS s₁ a * evS s₂ a = 0 := by
      have h0 : germEv (x * y) = 0 := by rw [hxy, map_zero]
      have hmul : germEv (algebraMap S R (s₁ * s₂)) = 0 := by
        have h1 : algebraMap S R (s₁ * s₂) = (x * y) * algebraMap S R (t₁ * t₂) := by
          rw [hx_eq, hy_eq, map_mul, map_mul]
          have ht1 := IsLocalization.mk'_spec' R s₁ ⟨t₁, ht₁⟩
          have ht2 := IsLocalization.mk'_spec' R s₂ ⟨t₂, ht₂⟩
          calc algebraMap S R s₁ * algebraMap S R s₂
              = (IsLocalization.mk' R s₁ ⟨t₁, ht₁⟩ * algebraMap S R t₁) *
                  (IsLocalization.mk' R s₂ ⟨t₂, ht₂⟩ * algebraMap S R t₂) := by
                rw [mul_comm (IsLocalization.mk' R s₁ _), mul_comm (IsLocalization.mk' R s₂ _),
                  ht1, ht2]
            _ = _ := by ring
        rw [h1, map_mul, h0, zero_mul]
      rw [hgerm_map] at hmul
      filter_upwards [Filter.Germ.coe_eq.mp hmul, Metric.ball_mem_nhds a₀ hδ] with a ha hba
      rw [← hevS_mul s₁ s₂ a hba]
      exact ha
    -- Shrink ball so `evS s₁ * evS s₂ = 0` everywhere on `Metric.ball a₀ r'`:
    obtain ⟨r', hr', hprod_ball⟩ := Metric.eventually_nhds_iff.mp hprod0
    let r₀ := min r r'
    have hr₀ : 0 < r₀ := lt_min hr hr'
    have hs₁_an₀ : AnalyticOnNhd ℂ (evS s₁) (Metric.ball a₀ r₀) :=
      hf₁_an.mono (Metric.ball_subset_ball (min_le_left _ _))
    have hs₂_an₀ : AnalyticOnNhd ℂ (evS s₂) (Metric.ball a₀ r₀) :=
      hf₂_an.mono (Metric.ball_subset_ball (min_le_left _ _))
    -- Either `evS s₁ ≡ 0` on `ball a₀ r₀`, or `evS s₁` is nonzero at some `a₁ ∈ ball a₀ r₀`:
    by_cases h1 : ∃ a₁ ∈ Metric.ball a₀ r₀, evS s₁ a₁ ≠ 0
    · obtain ⟨a₁, ha₁, hne_a₁⟩ := h1
      have hcont₁ : ContinuousAt (evS s₁) a₁ := (hs₁_an₀ a₁ ha₁).continuousAt
      have hev_s₂ : ∀ᶠ a in 𝓝 a₁, evS s₂ a = 0 := by
        filter_upwards [hcont₁.eventually_ne hne_a₁,
          Metric.isOpen_ball.mem_nhds ha₁] with a hna hba
        have hba' : dist a a₀ < r' := lt_of_lt_of_le (Metric.mem_ball.mp hba) (min_le_right _ _)
        exact (mul_eq_zero.mp (hprod_ball hba')).resolve_left hna
      -- Restrict to the 1-complex-variable line `t ↦ a₁ + t • (a - a₁)` inside the convex ball!
      have hzero₂ : Set.EqOn (evS s₂) 0 (Metric.ball a₀ r₀) := by
        intro a ha
        let line : ℂ → (Fin m → ℂ) := fun t ↦ a₁ + t • (a - a₁)
        let Ω : Set ℂ := line ⁻¹' Metric.ball a₀ r₀
        have hline_an : AnalyticOnNhd ℂ line Set.univ := fun t _ ↦
          ((contDiff_const.add (contDiff_id.smul contDiff_const) :
            ContDiff ℂ ω line).contDiffAt).analyticAt
        have hΩ_conv : Convex ℝ Ω := by
          intro t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hsum
          change a₁ + (c₁ • t₁ + c₂ • t₂) • (a - a₁) ∈ Metric.ball a₀ r₀
          have hlin : a₁ + (c₁ • t₁ + c₂ • t₂) • (a - a₁) =
              c₁ • line t₁ + c₂ • line t₂ := by
            funext k
            simp only [line, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
              smul_eq_mul]
            have hsumC : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hsum
            linear_combination (a₁ k) * hsumC.symm
          rw [hlin]
          exact (convex_ball a₀ r₀) ht₁ ht₂ hc₁ hc₂ hsum
        have h0_mem : (0 : ℂ) ∈ Ω := by simpa [Ω, line] using ha₁
        have h1_mem : (1 : ℂ) ∈ Ω := by simpa [Ω, line] using ha
        have hcomp_an : AnalyticOnNhd ℂ (evS s₂ ∘ line) Ω :=
          hs₂_an₀.comp (hline_an.mono (Set.subset_univ _)) (fun _ ht ↦ ht)
        have hline_cont0 : ContinuousAt line 0 := (hline_an 0 trivial).continuousAt
        have hev0 : ∀ᶠ t : ℂ in 𝓝 0, (evS s₂ ∘ line) t = 0 := by
          have hmap : Filter.Tendsto line (𝓝 0) (𝓝 a₁) := by
            simpa [line] using hline_cont0.tendsto
          exact hmap.eventually hev_s₂
        have hfreq : ∃ᶠ t : ℂ in 𝓝[≠] 0, (evS s₂ ∘ line) t = 0 :=
          (hev0.filter_mono nhdsWithin_le_nhds).frequently
        have hzero_line :=
          hcomp_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
            hΩ_conv.isPreconnected h0_mem hfreq
        have h10 := hzero_line h1_mem
        simpa [line] using h10
      have h0 : germEv y = 0 := by
        rw [hy_eq]
        have hmul := congrArg germEv (IsLocalization.mk'_spec' R s₂ ⟨t₂, ht₂⟩)
        rw [map_mul, hgerm_map, hgerm_map] at hmul
        have hs0 : (evS s₂ : Filter.Germ (𝓝 a₀) ℂ) = 0 :=
          Filter.Germ.coe_eq.mpr (by
            filter_upwards [Metric.ball_mem_nhds a₀ hr₀] with a ha; exact hzero₂ ha)
        rw [hs0] at hmul
        have hu : IsUnit (evS t₂ : Filter.Germ (𝓝 a₀) ℂ) := by
          refine ⟨⟨(evS t₂ : _), ((fun a ↦ (evS t₂ a)⁻¹) : _), ?_, ?_⟩, rfl⟩
          · apply Filter.Germ.coe_eq.mpr
            filter_upwards [Metric.ball_mem_nhds a₀ hr₂] with a ha
            exact mul_inv_cancel₀ (hne₂ a ha)
          · apply Filter.Germ.coe_eq.mpr
            filter_upwards [Metric.ball_mem_nhds a₀ hr₂] with a ha
            exact inv_mul_cancel₀ (hne₂ a ha)
        exact hu.mul_left_eq_zero.mp (by rw [mul_comm]; exact hmul)
      exact hy_ne (hgerm_inj y h0)
    · push Not at h1
      have h0 : germEv x = 0 := by
        rw [hx_eq]
        have hmul := congrArg germEv (IsLocalization.mk'_spec' R s₁ ⟨t₁, ht₁⟩)
        rw [map_mul, hgerm_map, hgerm_map] at hmul
        have hs0 : (evS s₁ : Filter.Germ (𝓝 a₀) ℂ) = 0 :=
          Filter.Germ.coe_eq.mpr (by
            filter_upwards [Metric.ball_mem_nhds a₀ hr₀] with a ha; exact h1 a ha)
        rw [hs0] at hmul
        have hu : IsUnit (evS t₁ : Filter.Germ (𝓝 a₀) ℂ) := by
          refine ⟨⟨(evS t₁ : _), ((fun a ↦ (evS t₁ a)⁻¹) : _), ?_, ?_⟩, rfl⟩
          · apply Filter.Germ.coe_eq.mpr
            filter_upwards [Metric.ball_mem_nhds a₀ hr₁] with a ha
            exact mul_inv_cancel₀ (hne₁ a ha)
          · apply Filter.Germ.coe_eq.mpr
            filter_upwards [Metric.ball_mem_nhds a₀ hr₁] with a ha
            exact inv_mul_cancel₀ (hne₁ a ha)
        exact hu.mul_left_eq_zero.mp (by rw [mul_comm]; exact hmul)
      exact hx_ne (hgerm_inj x h0)⟩
  have hdom : IsDomain R := NoZeroDivisors.to_isDomain R
  have hevS_cd : ∀ s : S, ContDiffOn ℂ ω (evS s) (Metric.ball a₀ δ) := fun s ↦
    (contDiff_evalMvPolyC (liftS s)).comp_contDiffOn
      ((split.contDiff (n := ω)).comp_contDiffOn (contDiffOn_id.prodMk hg_cd))
  have hevS_var : ∀ k : Fin m, ∀ a ∈ Metric.ball a₀ δ,
      evS (P.val (splitSubmersiveVars P hdim (Sum.inl k))) a = a k := fun k a ha ↦ by
    have h1 := hevS_of_poly (MvPolynomial.X (splitVar (Sum.inl k))) a ha
    rw [MvPolynomial.aeval_X, evalMvPolyC_X] at h1
    rw [h1]
    change (split (a, g a)) (splitVar (Sum.inl k)) = a k
    simp [split, submersiveSplitCLE, splitVar]
  have hevS_vanish_imp : ∀ s : S, (∀ᶠ a in 𝓝 a₀, evS s a = 0) → algebraMap S R s = 0 := by
    intro s hs0
    apply hgerm_inj
    rw [hgerm_map]
    exact Filter.Germ.coe_eq.mpr hs0
  have hd_zero_imp : ∀ s ∈ 𝔪, fderiv ℂ (evS s) a₀ = 0 → algebraMap S R s ∈ 𝔪R ^ 2 := by
    intro s hs_mem hdf
    have hs_mR : algebraMap S R s ∈ 𝔪R ^ 1 := by
      rw [pow_one, h𝔪R_eq]
      exact Ideal.mem_map_of_mem _ hs_mem
    obtain ⟨Q, r, hQ, hr, hx_eq⟩ := hdecomp 1 (algebraMap S R s) hs_mR
    obtain ⟨fr, hfr, C, hC⟩ := hgerm_bigO 2 r hr
    have hgerm_Q_all : ∀ P0 : MvPolynomial (Fin m) (ULift.{u} ℂ),
        germEv (MvPolynomial.aeval (fun k : Fin m ↦ algebraMap S R (uS k)) P0) =
          ((fun a : Fin m → ℂ ↦ evalMvPolyC.{u} (a - a₀) P0) : Filter.Germ (𝓝 a₀) ℂ) := by
      intro P0
      induction P0 using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.aeval_C, evalMvPolyC_C]; exact hgerm_alg c
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, hp₁, hp₂]
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun a ↦ (map_add _ p₁ p₂).symm)
      | mul_X p k hp =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul, hp, hgerm_uS k]
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun a ↦ by
          change evalMvPolyC.{u} (a - a₀) p * (a k - a₀ k) =
            evalMvPolyC.{u} (a - a₀) (p * MvPolynomial.X k)
          rw [map_mul, evalMvPolyC_X]; rfl)
    have hev_eq : ∀ᶠ a in 𝓝 a₀, evS s a = evalMvPolyC.{u} (a - a₀) Q + fr a := by
      have h1 : (evS s : Filter.Germ (𝓝 a₀) ℂ) =
          ((fun a ↦ evalMvPolyC.{u} (a - a₀) Q + fr a) : Filter.Germ (𝓝 a₀) ℂ) := by
        have h2 := congrArg germEv hx_eq
        rw [hgerm_map, map_add, hgerm_Q_all Q, hfr] at h2
        exact h2
      exact Filter.Germ.coe_eq.mp h1
    have hQ_eval_zero : ∀ w : Fin m → ℂ, evalMvPolyC.{u} w Q = 0 := by
      intro w
      have hhom : ∀ (t : ℝ),
          evalMvPolyC.{u} ((t : ℂ) • w) Q = (t : ℂ) * evalMvPolyC.{u} w Q := by
        intro t
        dsimp only [evalMvPolyC]
        change MvPolynomial.eval₂ ULift.ringEquiv.toRingHom ((t : ℂ) • w) Q =
          (t : ℂ) * MvPolynomial.eval₂ ULift.ringEquiv.toRingHom w Q
        rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hsum_d : ∑ k : Fin m, d k = 1 := by
          have h1 : (Finsupp.weight (1 : Fin m → ℕ)) d = 1 :=
            hQ (MvPolynomial.mem_support_iff.mp hd)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
        have hprod : (∏ i : Fin m, ((t : ℂ) • w) i ^ d i) =
            (t : ℂ) * ∏ i : Fin m, w i ^ d i := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, hsum_d, pow_one]
        rw [hprod]; ring
      have hs0 : evS s a₀ = 0 := by
        rw [hevS_a₀]; exact congrArg ULift.down hs_mem
      have hhas : HasFDerivAt (evS s) (0 : (Fin m → ℂ) →L[ℂ] ℂ) a₀ := by
        rw [← hdf]
        exact ((hevS_cd s).contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hδ))).differentiableAt (by simp) |>.hasFDerivAt
      have hderiv_line :=
        have hline : HasDerivAt (fun t : ℂ ↦ a₀ + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add a₀
        have hhas0 : HasFDerivAt (evS s) (0 : (Fin m → ℂ) →L[ℂ] ℂ) (a₀ + (0 : ℂ) • w) := by
          simpa using hhas
        hhas0.comp_hasDerivAt (0 : ℂ) hline
      have hslope : Filter.Tendsto
          (fun t : ℝ ↦ ‖evS s (a₀ + (t : ℂ) • w)‖ / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv_line
        simp only [zero_apply] at h1
        have hmap : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · exact (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            exact Complex.ofReal_ne_zero.mpr ht.ne'
        have h2 := (h1.comp hmap).norm
        simp only [Function.comp_def, slope_def_field, zero_smul, add_zero, hs0, sub_zero,
          norm_zero, norm_div, Complex.norm_real] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Real.norm_of_nonneg ht.le]
      have htend : Filter.Tendsto (fun t : ℝ ↦ a₀ + (t : ℂ) • w) (𝓝[>] (0 : ℝ)) (𝓝 a₀) := by
        have hc : Continuous (fun t : ℝ ↦ a₀ + (t : ℂ) • w) :=
          continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ‖evalMvPolyC.{u} w Q‖ ≤
            ‖evS s (a₀ + (t : ℂ) • w)‖ / t + max C 0 * ‖w‖ ^ 2 * t := by
        filter_upwards [htend.eventually hev_eq, htend.eventually hC,
          self_mem_nhdsWithin] with t heq hC' (ht : 0 < t)
        have hsub : a₀ + (t : ℂ) • w - a₀ = (t : ℂ) • w := add_sub_cancel_left _ _
        rw [hsub, hhom t] at heq
        rw [hsub] at hC'
        have hnorm_tw : ‖(t : ℂ) • w‖ = t * ‖w‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have h1 : t * ‖evalMvPolyC.{u} w Q‖ =
            ‖evS s (a₀ + (t : ℂ) • w) - fr (a₀ + (t : ℂ) • w)‖ := by
          rw [heq, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have h2 : t * ‖evalMvPolyC.{u} w Q‖ ≤
            ‖evS s (a₀ + (t : ℂ) • w)‖ + max C 0 * (t * ‖w‖) ^ 2 := by
          rw [h1]
          calc ‖evS s (a₀ + (t : ℂ) • w) - fr (a₀ + (t : ℂ) • w)‖
              ≤ ‖evS s (a₀ + (t : ℂ) • w)‖ + ‖fr (a₀ + (t : ℂ) • w)‖ := norm_sub_le _ _
            _ ≤ ‖evS s (a₀ + (t : ℂ) • w)‖ + max C 0 * (t * ‖w‖) ^ 2 := by
              gcongr
              rw [← hnorm_tw]
              exact hC'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (pow_nonneg (norm_nonneg _) _))
        have h3 : t * ‖evalMvPolyC.{u} w Q‖ ≤
            t * (‖evS s (a₀ + (t : ℂ) • w)‖ / t + max C 0 * ‖w‖ ^ 2 * t) := by
          calc t * ‖evalMvPolyC.{u} w Q‖
              ≤ ‖evS s (a₀ + (t : ℂ) • w)‖ + max C 0 * (t * ‖w‖) ^ 2 := h2
            _ = t * (‖evS s (a₀ + (t : ℂ) • w)‖ / t + max C 0 * ‖w‖ ^ 2 * t) := by
              rw [mul_add, mul_div_cancel₀ _ ht.ne']; ring
        exact le_of_mul_le_mul_left h3 ht
      have hlim : Filter.Tendsto
          (fun t : ℝ ↦ ‖evS s (a₀ + (t : ℂ) • w)‖ / t + max C 0 * ‖w‖ ^ 2 * t)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc2 : Continuous (fun t : ℝ ↦ max C 0 * ‖w‖ ^ 2 * t) :=
          continuous_const.mul continuous_id
        have hlim2 : Filter.Tendsto (fun t : ℝ ↦ max C 0 * ‖w‖ ^ 2 * t)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (hc2.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hslope.add hlim2
      exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hbd) (norm_nonneg _))
    have hQ0 : Q = 0 := by
      apply MvPolynomial.funext
      intro v
      apply ULift.ext
      have h1 : (MvPolynomial.eval v Q).down = evalMvPolyC.{u} (fun k ↦ (v k).down) Q := by
        have hhom : ULift.ringEquiv.toRingHom.comp (MvPolynomial.eval v) =
            evalMvPolyC.{u} (fun k ↦ (v k).down) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [evalMvPolyC_C]; rfl
          · intro k; simp [evalMvPolyC_X]; rfl
        exact RingHom.congr_fun hhom Q
      rw [h1, hQ_eval_zero]; rfl
    rw [hx_eq, hQ0, map_zero, zero_add]
    exact hr
  exact ⟨δ, U₂, g, evS, hδ, hU₂_open, hb₀_U₂, hga₀, hg_cd,
    fun a ha ↦ hg_in a (hball_sub ha), fun a ha v hv ↦ hg_iff a (hball_sub ha) v hv,
    hevS_cd, hevS_a₀, hevS_add, hevS_mul, hevS_alg, hevS_of_poly, hevS_var,
    hdom, hevS_vanish_imp, hd_zero_imp⟩

/-- **Holomorphic Taylor-Germ Injectivity & `IsDomain` for Smooth Local `ℂ`-Algebras**:
If `S` admits a finite `SubmersivePresentation (ULift ℂ) S ι σ` of dimension `m` and
`φ : S →ₐ[ULift ℂ] ULift ℂ` is a `ℂ`-point with maximal ideal `𝔪 := ker φ`, then the local ring
`Localization.AtPrime 𝔪` is an **integral domain** (`IsDomain`)! -/
theorem smooth_stalk_isDomain {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Finite ι] [Finite σ] {m : ℕ}
    (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ) (hdim : P.dimension = m)
    (φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) :
    letI : (RingHom.ker φ.toRingHom).IsPrime :=
      RingHom.ker_isPrime (φ.toRingHom)
    IsDomain (Localization.AtPrime (RingHom.ker φ.toRingHom)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _, _⟩ :=
    smooth_stalk_holomorphic_structure P hdim φ
  exact hdom

end SmoothStalkIsDomain

-- === SECTION 2B: Submersive Presentation with Additional Relations, Exact Codimension and Submanifold Chart ===

section ExactCodimensionAndCharts

/-- **Adding Transverse Relations to a `SubmersivePresentation`**:
Given `P : SubmersivePresentation (ULift ℂ) S ι σ` (`P.dimension = d`), elements `g : Fin c → S`
with polynomial lifts `G : Fin c → MvPolynomial ι (ULift ℂ)` (`aeval P.val (G k) = g k`), and an
injective choice `idx : Fin c → Fin d` of `c` free variables whose combined `(σ ⊕ Fin c)` Jacobian
determinant `h ∈ S` does not vanish at `φ : S →ₐ[ULift ℂ] ULift ℂ`, the localized quotient
`Localization.Away (Ideal.Quotient.mk I h)` of `S ⧸ Ideal.span (Set.range g)` is standard smooth
of relative dimension `d - c` (with explicit `SubmersivePresentation`) and its local ring at `φ` is
an integral domain (`IsDomain`)! -/
theorem submersive_add_relations {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] {d c : ℕ}
    (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ) (hdim : P.dimension = d)
    (g : Fin c → S) (G : Fin c → MvPolynomial ι (ULift.{u} ℂ))
    (hG : ∀ k : Fin c, MvPolynomial.aeval P.val (G k) = g k)
    (idx : Fin c → Fin d) (hidx : Function.Injective idx)
    (φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ)
    (hg_ker : ∀ k : Fin c, φ (g k) = 0)
    (hdet_ne :
      letI mapAll : σ ⊕ Fin c → ι :=
        Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim (Sum.inl (idx k)))
      letI relAll : σ ⊕ Fin c → MvPolynomial ι (ULift.{u} ℂ) := Sum.elim P.relation G
      (Matrix.of fun i j : σ ⊕ Fin c ↦
        (φ (MvPolynomial.aeval P.val (MvPolynomial.pderiv (mapAll i) (relAll j)))).down).det ≠ 0) :
    letI I : Ideal S := Ideal.span (Set.range g)
    letI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
    letI R := Localization.AtPrime (RingHom.ker φ.toRingHom)
    letI mapAll : σ ⊕ Fin c → ι :=
      Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim (Sum.inl (idx k)))
    letI relAll : σ ⊕ Fin c → MvPolynomial ι (ULift.{u} ℂ) := Sum.elim P.relation G
    letI h_det : S := MvPolynomial.aeval P.val
      (Matrix.of fun i j : σ ⊕ Fin c ↦ MvPolynomial.pderiv (mapAll i) (relAll j)).det
    φ h_det ≠ 0 ∧
    Algebra.IsStandardSmoothOfRelativeDimension (d - c) (ULift.{u} ℂ)
      (Localization.Away (Ideal.Quotient.mk I h_det)) ∧
    (I.map (algebraMap S R)).IsPrime := by
  classical
  let I : Ideal S := Ideal.span (Set.range g)
  let mkI : S →ₐ[ULift.{u} ℂ] S ⧸ I := Ideal.Quotient.mkₐ (ULift.{u} ℂ) I
  let mapAll : σ ⊕ Fin c → ι :=
    Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim (Sum.inl (idx k)))
  let relAll : σ ⊕ Fin c → MvPolynomial ι (ULift.{u} ℂ) := Sum.elim P.relation G
  let Jmat : Matrix (σ ⊕ Fin c) (σ ⊕ Fin c) (MvPolynomial ι (ULift.{u} ℂ)) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (mapAll i) (relAll j)
  let h_det : S := MvPolynomial.aeval P.val Jmat.det
  have hφ_det_ne : φ h_det ≠ 0 := by
    intro h0
    apply hdet_ne
    have h1 : (φ h_det).down = 0 := congrArg ULift.down h0
    have h2 : (Matrix.of fun i j : σ ⊕ Fin c ↦
        (φ (MvPolynomial.aeval P.val (MvPolynomial.pderiv (mapAll i) (relAll j)))).down).det =
        (φ h_det).down := by
      dsimp only [h_det, Jmat]
      let evC : MvPolynomial ι (ULift.{u} ℂ) →+* ℂ :=
        ULift.ringEquiv.toRingHom.comp (φ.comp (MvPolynomial.aeval P.val)).toRingHom
      have hring : evC.mapMatrix
          (Matrix.of fun i j ↦ MvPolynomial.pderiv (mapAll i) (relAll j)) =
          Matrix.of fun i j ↦
            (φ (MvPolynomial.aeval P.val (MvPolynomial.pderiv (mapAll i) (relAll j)))).down := by
        ext i j; rfl
      rw [← hring, ← RingHom.map_det]
      rfl
    rw [h2, h1]
  have hmapAll_inj : Function.Injective mapAll := by
    rintro (j₁ | k₁) (j₂ | k₂) h
    · exact congrArg Sum.inl (P.map_inj h)
    · exfalso
      have h1 : splitSubmersiveVars P hdim (Sum.inr j₁) =
          splitSubmersiveVars P hdim (Sum.inl (idx k₂)) := h
      exact Sum.inr_ne_inl ((splitSubmersiveVars P hdim).injective h1)
    · exfalso
      have h1 : splitSubmersiveVars P hdim (Sum.inl (idx k₁)) =
          splitSubmersiveVars P hdim (Sum.inr j₂) := h
      exact Sum.inl_ne_inr ((splitSubmersiveVars P hdim).injective h1)
    · exact congrArg Sum.inr (hidx (Sum.inl.inj ((splitSubmersiveVars P hdim).injective h)))
  -- Build `PreSubmersivePresentation (ULift ℂ) (S ⧸ I) ι (σ ⊕ Fin c)`:
  let liftQ : (S ⧸ I) → MvPolynomial ι (ULift.{u} ℂ) :=
    fun x ↦ P.σ (Ideal.Quotient.mk_surjective x).choose
  have hliftQ : ∀ x : S ⧸ I, MvPolynomial.aeval (fun a ↦ mkI (P.val a)) (liftQ x) = x := by
    intro x
    have hcomp : MvPolynomial.aeval (fun a ↦ mkI (P.val a)) =
        mkI.comp (MvPolynomial.aeval P.val) :=
      MvPolynomial.algHom_ext fun a ↦ by simp
    rw [hcomp, AlgHom.comp_apply]
    dsimp only [liftQ]
    rw [P.aeval_val_σ]
    exact (Ideal.Quotient.mk_surjective x).choose_spec
  have hkerQ : Ideal.span (Set.range relAll) =
      RingHom.ker (MvPolynomial.aeval (fun a ↦ mkI (P.val a))).toRingHom := by
    have hcomp : MvPolynomial.aeval (fun a ↦ mkI (P.val a)) =
        mkI.comp (MvPolynomial.aeval P.val) :=
      MvPolynomial.algHom_ext fun a ↦ by simp
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j | k, rfl⟩
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp,
          AlgHom.comp_apply]
        dsimp only [relAll]
        rw [Sum.elim_inl, P.aeval_val_relation j, map_zero]
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp,
          AlgHom.comp_apply]
        dsimp only [relAll]
        rw [Sum.elim_inr, hG k]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    · intro q hq
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp, AlgHom.comp_apply] at hq
      have hmemI : MvPolynomial.aeval P.val q ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp hq
      have hmem_comb : ∃ r : MvPolynomial ι (ULift.{u} ℂ),
          r ∈ Ideal.span (Set.range G) ∧
          MvPolynomial.aeval P.val r = MvPolynomial.aeval P.val q := by
        refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, Ideal.zero_mem _, map_zero _⟩
          (fun y₁ y₂ _ _ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
            ⟨r₁ + r₂, Ideal.add_mem _ hr₁ hr₂, by rw [map_add, h₁, h₂]⟩)
          (fun c y _ ⟨r, hr, h⟩ ↦
            ⟨P.σ c * r, Ideal.mul_mem_left _ _ hr, by
              rw [map_mul, P.aeval_val_σ, h, smul_eq_mul]⟩) hmemI
        rcases hy with ⟨k, rfl⟩
        exact ⟨G k, Ideal.subset_span ⟨k, rfl⟩, hG k⟩
      obtain ⟨r, hr_span, hr_eq⟩ := hmem_comb
      have hdiff_ker : q - r ∈ P.ker := by
        rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub, hr_eq, sub_self]
      rw [← P.span_range_relation_eq_ker] at hdiff_ker
      have h1 : q - r ∈ Ideal.span (Set.range relAll) :=
        Ideal.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) hdiff_ker
      have h2 : r ∈ Ideal.span (Set.range relAll) :=
        Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inr k, rfl⟩) hr_span
      have hq_eq : q = (q - r) + r := by ring
      rw [hq_eq]
      exact Ideal.add_mem _ h1 h2
  let Q_pre : Algebra.PreSubmersivePresentation (ULift.{u} ℂ) (S ⧸ I) ι (σ ⊕ Fin c) :=
    { val := fun a ↦ mkI (P.val a)
      σ' := liftQ
      aeval_val_σ' := hliftQ
      relation := relAll
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_eq_ker_aeval_val]
        exact hkerQ
      map := mapAll
      map_inj := hmapAll_inj }
  have hQ_jac : Q_pre.jacobian = mkI h_det := by
    rw [Q_pre.jacobian_eq_jacobiMatrix_det]
    have hmat : Q_pre.jacobiMatrix = Jmat := by
      funext i j
      exact Q_pre.jacobiMatrix_apply i j
    rw [hmat, Q_pre.algebraMap_eq]
    have hcomp : MvPolynomial.aeval (fun a ↦ mkI (P.val a)) =
        mkI.comp (MvPolynomial.aeval P.val) :=
      MvPolynomial.algHom_ext fun a ↦ by simp
    exact AlgHom.congr_fun hcomp Jmat.det
  -- Compose with `PreSubmersivePresentation.localizationAway` at `mkI h_det`:
  let T := Localization.Away (mkI h_det)
  let L_pre : Algebra.PreSubmersivePresentation (S ⧸ I) T Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway T (mkI h_det)
  let P_T : Algebra.SubmersivePresentation (ULift.{u} ℂ) T (Unit ⊕ ι) (Unit ⊕ (σ ⊕ Fin c)) :=
    { toPreSubmersivePresentation := L_pre.comp Q_pre
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, hQ_jac, Algebra.smul_def]
        have hu : IsUnit (algebraMap (S ⧸ I) T (mkI h_det)) :=
          IsLocalization.map_units T (⟨mkI h_det, 1, by simp⟩ : Submonoid.powers (mkI h_det))
        exact hu.mul hu }
  have hP_T_dim : P_T.dimension = d - c := by
    dsimp only [Algebra.Presentation.dimension, P_T]
    have h1 : Nat.card (Unit ⊕ ι) = 1 + Nat.card ι := by simp
    have h2 : Nat.card (Unit ⊕ (σ ⊕ Fin c)) = 1 + (Nat.card σ + c) := by simp
    rw [h1, h2]
    have hPd : Nat.card ι - Nat.card σ = d := hdim
    omega
  have hsm_T : Algebra.IsStandardSmoothOfRelativeDimension (d - c) (ULift.{u} ℂ) T :=
    P_T.isStandardSmoothOfRelativeDimension hP_T_dim
  -- Finally deduce `(I.map (algebraMap S R)).IsPrime` via `smooth_stalk_isDomain` on `P_T`:
  let 𝔪 : Ideal S := RingHom.ker φ.toRingHom
  have h𝔪_prime : 𝔪.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let R := Localization.AtPrime 𝔪
  have hI_le_𝔪 : I ≤ 𝔪 := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hg_ker k
  let φQ : (S ⧸ I) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    Ideal.Quotient.liftₐ I φ (fun a ha ↦ hI_le_𝔪 ha)
  have hφQ_det : φQ (mkI h_det) ≠ 0 := by
    change φ h_det ≠ 0
    exact hφ_det_ne
  let φT : T →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (mkI h_det)) (f := φQ)
      (by
        rintro ⟨_, n, rfl⟩
        change IsUnit (φQ (mkI h_det ^ n))
        rw [map_pow]
        exact (isUnit_iff_ne_zero.mpr hφQ_det).pow n)
  have hφT_mk : ∀ a : S, φT (algebraMap (S ⧸ I) T (mkI a)) = φ a := fun a ↦ by
    change IsLocalization.lift _ (algebraMap (S ⧸ I) T (mkI a)) = φ a
    rw [IsLocalization.lift_eq]
    exact Ideal.Quotient.liftₐ_apply I φ _ a
  have hT_dom :
      letI : (RingHom.ker φT.toRingHom).IsPrime := RingHom.ker_isPrime φT.toRingHom
      IsDomain (Localization.AtPrime (RingHom.ker φT.toRingHom)) :=
    smooth_stalk_isDomain P_T hP_T_dim φT
  -- Construct ring isomorphism `R ⧸ (I.map (algebraMap S R)) ≃+* Localization.AtPrime (ker φT)`:
  have : (RingHom.ker φT.toRingHom).IsPrime := RingHom.ker_isPrime φT.toRingHom
  let RT := Localization.AtPrime (RingHom.ker φT.toRingHom)
  have : IsDomain RT := hT_dom
  let toRT_S : S →+* RT :=
    (algebraMap T RT).comp ((algebraMap (S ⧸ I) T).comp mkI.toRingHom)
  have htoRT_units : ∀ t : 𝔪.primeCompl, IsUnit (toRT_S t.val) := by
    rintro ⟨t, ht⟩
    exact IsLocalization.map_units RT
      (⟨algebraMap (S ⧸ I) T (mkI t), by
        change φT (algebraMap (S ⧸ I) T (mkI t)) ≠ 0
        rw [hφT_mk t]
        exact ht⟩ : (RingHom.ker φT.toRingHom).primeCompl)
  let toRT_R : R →+* RT := IsLocalization.lift (M := 𝔪.primeCompl) (g := toRT_S) htoRT_units
  have hI_ker_toRT : I.map (algebraMap S R) ≤ RingHom.ker toRT_R := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    change toRT_R (algebraMap S R (g k)) = 0
    rw [IsLocalization.lift_eq]
    change algebraMap T RT (algebraMap (S ⧸ I) T (mkI (g k))) = 0
    have hg0 : mkI (g k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    rw [hg0, map_zero, map_zero]
  let fromQuot : (R ⧸ I.map (algebraMap S R)) →+* RT :=
    Ideal.Quotient.lift (I.map (algebraMap S R)) toRT_R (fun _ h ↦ hI_ker_toRT h)
  -- Inverse map `RT →+* R ⧸ I.map (algebraMap S R)`:
  let toQuot_Q : (S ⧸ I) →+* (R ⧸ I.map (algebraMap S R)) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map (algebraMap S R))).comp (algebraMap S R))
      (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have htoQuot_det : IsUnit (toQuot_Q (mkI h_det)) := by
    change IsUnit (Ideal.Quotient.mk (I.map (algebraMap S R)) (algebraMap S R h_det))
    exact (IsLocalization.map_units R (⟨h_det, hφ_det_ne⟩ : 𝔪.primeCompl)).map _
  let toQuot_T : T →+* (R ⧸ I.map (algebraMap S R)) :=
    IsLocalization.lift (M := Submonoid.powers (mkI h_det)) (g := toQuot_Q)
      (by
        rintro ⟨_, n, rfl⟩
        change IsUnit (toQuot_Q (mkI h_det ^ n))
        rw [map_pow]
        exact htoQuot_det.pow n)
  have htoQuot_T_units : ∀ y : (RingHom.ker φT.toRingHom).primeCompl, IsUnit (toQuot_T y.val) := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨q, ⟨_, n, rfl⟩⟩, hqy⟩ := IsLocalization.surj (Submonoid.powers (mkI h_det)) y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hs_ne : φ s ≠ 0 := by
      intro hs0
      apply hy
      have hmul := congrArg φT hqy
      rw [map_mul] at hmul
      have hq0 : φT (algebraMap (S ⧸ I) T (Ideal.Quotient.mk I s)) = 0 := by
        change φT (algebraMap (S ⧸ I) T (mkI s)) = 0
        rw [hφT_mk s, hs0]
      have hd_ne : φT (algebraMap (S ⧸ I) T (mkI h_det ^ n)) ≠ 0 := by
        rw [map_pow, map_pow, hφT_mk h_det]
        exact pow_ne_zero n hφ_det_ne
      rw [hq0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hd_ne
    have hmulQ := congrArg toQuot_T hqy
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hmulQ
    have hu_s : IsUnit (toQuot_Q (Ideal.Quotient.mk I s)) := by
      change IsUnit (Ideal.Quotient.mk (I.map (algebraMap S R)) (algebraMap S R s))
      exact (IsLocalization.map_units R (⟨s, hs_ne⟩ : 𝔪.primeCompl)).map _
    have hu_prod : IsUnit (toQuot_T y * toQuot_Q (mkI h_det ^ n)) := by
      rw [hmulQ]; exact hu_s
    exact isUnit_of_mul_isUnit_left hu_prod
  let toQuot_RT : RT →+* (R ⧸ I.map (algebraMap S R)) :=
    IsLocalization.lift (M := (RingHom.ker φT.toRingHom).primeCompl) (g := toQuot_T) htoQuot_T_units
  have hleft : Function.Injective fromQuot := by
    refine Function.LeftInverse.injective (g := toQuot_RT) ?_
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨s, ⟨t, ht⟩⟩, hr⟩ := IsLocalization.surj 𝔪.primeCompl r
    have hmul : toQuot_RT (fromQuot (Ideal.Quotient.mk _ (r * algebraMap S R t))) =
        Ideal.Quotient.mk _ (r * algebraMap S R t) := by
      rw [hr]
      change toQuot_RT (toRT_R (algebraMap S R s)) = _
      rw [IsLocalization.lift_eq]
      change toQuot_RT (algebraMap T RT (algebraMap (S ⧸ I) T (mkI s))) = _
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
      rfl
    have hmul2 : toQuot_RT (fromQuot (Ideal.Quotient.mk _ (algebraMap S R t))) =
        Ideal.Quotient.mk _ (algebraMap S R t) := by
      change toQuot_RT (toRT_R (algebraMap S R t)) = _
      rw [IsLocalization.lift_eq]
      change toQuot_RT (algebraMap T RT (algebraMap (S ⧸ I) T (mkI t))) = _
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
      rfl
    have hu_t : IsUnit (Ideal.Quotient.mk (I.map (algebraMap S R)) (algebraMap S R t)) :=
      (IsLocalization.map_units R ⟨t, ht⟩).map _
    rw [map_mul, map_mul, map_mul, hmul2] at hmul
    exact hu_t.mul_right_cancel hmul
  have hdom_quot : IsDomain (R ⧸ I.map (algebraMap S R)) :=
    Function.Injective.isDomain fromQuot hleft
  have hprime : (I.map (algebraMap S R)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom_quot
  exact ⟨hφ_det_ne, hsm_T, hprime⟩

/-- **Linear-Algebraic Pivot Row Extraction**:
Given an injective `ℂ`-linear map `L : (Fin r → ℂ) →ₗ[ℂ] (Fin d → ℂ)`, proves `r ≤ d` and produces
a row-splitting equivalence `e : Fin r ⊕ Fin (d - r) ≃ Fin d` such that the top `r × r` matrix
`M₁ i j := L (Pi.single j 1) (e (Sum.inl i))` is invertible (`M₁.det ≠ 0`). -/
lemma exists_row_equiv_of_injective_linearMap {r d : ℕ}
    (L : (Fin r → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (hL : Function.Injective L) :
    r ≤ d ∧ ∃ (e : Fin r ⊕ Fin (d - r) ≃ Fin d),
      (Matrix.of fun i j : Fin r ↦ L (Pi.single j 1) (e (Sum.inl i))).det ≠ 0 := by
  classical
  have hrd : r ≤ d := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hL
    simpa [Module.finrank_fin_fun] using h1
  -- The `d` rows `row k : Fin r → ℂ := fun j ↦ L (Pi.single j 1) k` span `Fin r → ℂ`.
  let row : Fin d → (Fin r → ℂ) := fun k j ↦ L (Pi.single j 1) k
  -- Dual/transpose map `Lᵀ : (Fin d → ℂ) →ₗ[ℂ] (Fin r → ℂ)` sending `Pi.single k 1` to `row k`:
  let Lt : (Fin d → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    (Pi.basisFun ℂ (Fin d)).constr ℂ row
  have hLt_surj : Function.Surjective Lt := by
    -- Show `range Lt = ⊤`; otherwise a nonzero functional `f` kills `range Lt`, giving `L w = 0`.
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : LinearMap.range Lt < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf_ne, hf_zero⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range Lt) hlt
    let w : Fin r → ℂ := fun j ↦ f (Pi.single j 1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hf_ne
      apply LinearMap.ext
      intro v
      have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, show f (Pi.single j 1) = w j from rfl, hw0, Pi.zero_apply, smul_zero]
    have hLw : L w = 0 := by
      ext k
      have h1 : f (row k) = 0 := by
        apply hf_zero
        refine ⟨Pi.single k 1, ?_⟩
        dsimp only [Lt]
        rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
      have h2 : f (row k) = L w k := by
        have hrow : row k = ∑ j : Fin r, L (Pi.single j 1) k • Pi.single j (1 : ℂ) := by
          ext j; simp [row, Finset.sum_apply, Pi.single_apply]
        have hw_sum : w = ∑ j : Fin r, w j • Pi.single j (1 : ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hrow, map_sum]
        conv_rhs => rw [hw_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [← h2, h1]; rfl
    exact hw_ne (hL (hLw.trans (map_zero L).symm))
  -- Extract a basis subset `s ⊆ Fin d` on which `row` is a basis of `Fin r → ℂ`:
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range row) := by
    intro v _
    obtain ⟨u, rfl⟩ := hLt_surj v
    have hu : u = ∑ k : Fin d, u k • Pi.single k (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have h1 : Lt (Pi.single k 1) = row k := by
      dsimp only [Lt]; rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
    rw [h1]
    exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℂ (Set.range row)
  have hspan_s : ⊤ ≤ Submodule.span ℂ s := by
    rw [hs_span]; exact hspan
  have hfin_s : Finite s := ((Set.finite_range row).subset hs_sub).to_subtype
  let : Fintype s := Fintype.ofFinite s
  let bS : Module.Basis s ℂ (Fin r → ℂ) :=
    Module.Basis.mk hs_li (by simpa [Subtype.range_coe] using hspan_s)
  have hcard_s : Fintype.card s = r := by
    have h1 := Module.finrank_eq_card_basis bS
    simpa [Module.finrank_fin_fun] using h1.symm
  -- Choose preimages in `Fin d` for each element of `s`:
  let pick : s → Fin d := fun x ↦ (hs_sub x.property).choose
  have hpick_row : ∀ x : s, row (pick x) = x.val := fun x ↦ (hs_sub x.property).choose_spec
  have hpick_inj : Function.Injective pick := fun x₁ x₂ h ↦ by
    apply Subtype.ext
    rw [← hpick_row x₁, ← hpick_row x₂, h]
  let e_s : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let S_idx : Set (Fin d) := Set.range (pick ∘ e_s)
  have hS_inj : Function.Injective (pick ∘ e_s) := hpick_inj.comp e_s.injective
  have hcard_compl : Nat.card (S_idxᶜ : Set (Fin d)) = d - r := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_range_of_injective hS_inj,
      Nat.card_fin, Nat.card_fin]
  let e_compl : Fin (d - r) ≃ (S_idxᶜ : Set (Fin d)) :=
    (Finite.equivFinOfCardEq hcard_compl).symm
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    ((Equiv.ofInjective (pick ∘ e_s) hS_inj).sumCongr e_compl).trans (Equiv.Set.sumCompl S_idx)
  refine ⟨hrd, e, ?_⟩
  let M₁ : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun i j : Fin r ↦ L (Pi.single j 1) (e (Sum.inl i))
  -- Rows of `M₁` are `row (pick (e_s i)) = (e_s i).val`, which are `ℂ`-linearly independent!
  have hM₁_rows : ∀ i : Fin r, M₁ i = (e_s i).val := fun i ↦ by
    funext j
    change row (pick (e_s i)) j = (e_s i).val j
    rw [hpick_row]
  have hli_rows : LinearIndependent ℂ (fun i : Fin r ↦ M₁ i) := by
    have hli_b : LinearIndependent ℂ (fun i : Fin r ↦ (e_s i).val) :=
      hs_li.comp e_s e_s.injective
    have hfun : (fun i : Fin r ↦ M₁ i) = fun i ↦ (e_s i).val := funext hM₁_rows
    rw [hfun]
    exact hli_b
  -- Linear independence of rows of a square matrix over `ℂ` implies `M₁.det ≠ 0`!
  intro hdet0
  have hdetT0 : M₁ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet0]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  have hlin0 : ∑ i : Fin r, v i • M₁ i = 0 := by
    funext j
    have hj := congrFun hv_mul j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hj
  rw [Fintype.linearIndependent_iff] at hli_rows
  exact hv_ne (funext fun i ↦ hli_rows v hlin0 i)

/-- **Local Complete Intersection, Exact Height `d - r`, & Transverse Coordinates**:
Suppose `P : SubmersivePresentation (ULift ℂ) S ι σ` has dimension `d`, `𝔭 : Ideal S` is prime,
`B := S ⧸ 𝔭` admits `Q : SubmersivePresentation (ULift ℂ) B ι' σ'` of dimension `r`, and
`φ : B →ₐ[ULift ℂ] ULift ℂ` is a `ℂ`-point (`φ_S := φ ∘ mk_𝔭`, `𝔪 := ker φ_S`). Then:
1. `r ≤ d` and **`𝔭.height = d - r`**,
2. On the local holomorphic coordinates `a ∈ Metric.ball a₀ δ ⊆ ℂ^d` of `S` near `φ_S`, there exist
   `e_row : Fin r ⊕ Fin (d - r) ≃ Fin d`, elements `g : Fin (d - r) → S` in `𝔭`, and `0 < δ' ≤ δ`
   such that `Φ(a) := (a ∘ e_row ∘ inl - a₀ ∘ ..., fun k ↦ evS (g k) a)` has invertible derivative
   at `a₀` and cuts out `V(𝔭)` exactly on `Metric.ball a₀ δ'`:
   `(∀ f ∈ 𝔭, evS f a = 0) ↔ (∀ k, evS (g k) a = 0)`! -/
theorem smooth_subvariety_local_complete_intersection
    {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {ι σ ι' σ' : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    [Finite ι'] [Finite σ']
    {d r : ℕ}
    (P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S ι σ) (hdimP : P.dimension = d)
    (𝔭 : Ideal S) [h𝔭_prime : 𝔭.IsPrime]
    (Q : Algebra.SubmersivePresentation (ULift.{u} ℂ) (S ⧸ 𝔭) ι' σ') (hdimQ : Q.dimension = r)
    (φ : (S ⧸ 𝔭) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) :
    let mk𝔭 : S →ₐ[ULift.{u} ℂ] S ⧸ 𝔭 := Ideal.Quotient.mkₐ (ULift.{u} ℂ) 𝔭
    let φS : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := φ.comp mk𝔭
    let z₀ : ι → ℂ := fun a ↦ (φS (P.val a)).down
    let a₀ : Fin d → ℂ := ((submersiveSplitCLE P hdimP).symm z₀).1
    ∃ (_ : r ≤ d),
      𝔭.height = (d - r : ℕ) ∧
      ∃ (δ : ℝ) (U₂ : Set (σ → ℂ)) (gS : (Fin d → ℂ) → (σ → ℂ)) (evS : S → (Fin d → ℂ) → ℂ)
        (e_row : Fin r ⊕ Fin (d - r) ≃ Fin d) (g : Fin (d - r) → S)
        (LΦ : (Fin d → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin (d - r) → ℂ))),
        0 < δ ∧ IsOpen U₂ ∧ ((submersiveSplitCLE P hdimP).symm z₀).2 ∈ U₂ ∧
        gS a₀ = ((submersiveSplitCLE P hdimP).symm z₀).2 ∧
        ContDiffOn ℂ ω gS (Metric.ball a₀ δ) ∧
        (∀ a ∈ Metric.ball a₀ δ, gS a ∈ U₂) ∧
        (∀ a ∈ Metric.ball a₀ δ, ∀ v ∈ U₂, evalSubmersiveRel P hdimP (a, v) = 0 ↔ v = gS a) ∧
        (∀ s : S, ContDiffOn ℂ ω (evS s) (Metric.ball a₀ δ)) ∧
        (∀ q : MvPolynomial ι (ULift.{u} ℂ), ∀ a ∈ Metric.ball a₀ δ,
          evS (MvPolynomial.aeval P.val q) a =
            evalMvPolyC.{u} (submersiveSplitCLE P hdimP (a, gS a)) q) ∧
        (∀ k : Fin (d - r), g k ∈ 𝔭) ∧
        HasFDerivAt
          (fun a : Fin d → ℂ ↦
            (fun l : Fin r ↦ a (e_row (Sum.inl l)) - a₀ (e_row (Sum.inl l)),
             fun k : Fin (d - r) ↦ evS (g k) a))
          (LΦ : (Fin d → ℂ) →L[ℂ] ((Fin r → ℂ) × (Fin (d - r) → ℂ))) a₀ ∧
        (∀ a ∈ Metric.ball a₀ δ,
          (∀ f ∈ 𝔭, evS f a = 0) ↔ (∀ k : Fin (d - r), evS (g k) a = 0)) := by
  classical
  let : Fintype ι' := Fintype.ofFinite ι'
  let : Fintype σ' := Fintype.ofFinite σ'
  let mk𝔭 : S →ₐ[ULift.{u} ℂ] S ⧸ 𝔭 := Ideal.Quotient.mkₐ (ULift.{u} ℂ) 𝔭
  let φS : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := φ.comp mk𝔭
  let 𝔪S : Ideal S := RingHom.ker φS.toRingHom
  let 𝔪B : Ideal (S ⧸ 𝔭) := RingHom.ker φ.toRingHom
  have h𝔪S_prime : 𝔪S.IsPrime := RingHom.ker_isPrime φS.toRingHom
  have h𝔪B_prime : 𝔪B.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let RS := Localization.AtPrime 𝔪S
  let RB := Localization.AtPrime 𝔪B
  let z₀ : ι → ℂ := fun a ↦ (φS (P.val a)).down
  let a₀ : Fin d → ℂ := ((submersiveSplitCLE P hdimP).symm z₀).1
  let b₀S : σ → ℂ := ((submersiveSplitCLE P hdimP).symm z₀).2
  let w₀ : ι' → ℂ := fun a ↦ (φ (Q.val a)).down
  let b₀ : Fin r → ℂ := ((submersiveSplitCLE Q hdimQ).symm w₀).1
  -- Step 1: Extract holomorphic structures for BOTH `P` on `S` and `Q` on `S ⧸ 𝔭`:
  obtain ⟨δS, U₂S, gS, evS, hδS, hU₂S_open, hb₀S_U₂, hgS_a₀, hgS_cd, hgS_in, hgS_iff,
    hevS_cd, hevS_a₀, hevS_add, hevS_mul, hevS_alg, hevS_poly, hevS_var,
    hRS_dom, hevS_vanish, hevS_dzero⟩ :=
    smooth_stalk_holomorphic_structure P hdimP φS
  obtain ⟨δB, _, gB, evB, hδB, _, _, _, _, _, _,
    hevB_cd, hevB_b₀, hevB_add, hevB_mul, hevB_alg, _, hevB_var,
    _, _, hevB_dzero⟩ :=
    smooth_stalk_holomorphic_structure Q hdimQ φ
  -- Step 2: Holomorphic immersion `πB : (Fin r → ℂ) → (Fin d → ℂ)` of `B` into `S`-coordinates:
  let splitVarP := splitSubmersiveVars P hdimP
  let splitVarQ := splitSubmersiveVars Q hdimQ
  let πB : (Fin r → ℂ) → (Fin d → ℂ) :=
    fun w k ↦ evB (mk𝔭 (P.val (splitVarP (Sum.inl k)))) w
  have hπB_cd : ContDiffOn ℂ ω πB (Metric.ball b₀ δB) :=
    contDiffOn_pi.mpr fun k ↦ hevB_cd _
  have hπB_b₀ : πB b₀ = a₀ := by
    funext k
    dsimp only [πB]
    rw [hevB_b₀]
    change z₀ (splitVarP (Sum.inl k)) = a₀ k
    have h1 := congrFun ((submersiveSplitCLE P hdimP).apply_symm_apply z₀) (splitVarP (Sum.inl k))
    rw [← h1]
    change (submersiveSplitCLE P hdimP (a₀, b₀S)) (splitVarP (Sum.inl k)) = a₀ k
    simp [submersiveSplitCLE, splitVarP]
  -- Compatibility `evB (mk𝔭 s) w = evS s (πB w)` near `b₀`:
  have hπB_compat : ∃ δ₁ > 0, δ₁ ≤ δB ∧
      (∀ w ∈ Metric.ball b₀ δ₁, πB w ∈ Metric.ball a₀ δS) ∧
      (∀ (s : S), ∀ w ∈ Metric.ball b₀ δ₁, evB (mk𝔭 s) w = evS s (πB w)) := by
    let ψB : (Fin r → ℂ) → (σ → ℂ) := fun w j ↦ evB (mk𝔭 (P.val (P.map j))) w
    have hψB_cd : ContDiffOn ℂ ω ψB (Metric.ball b₀ δB) := contDiffOn_pi.mpr fun j ↦ hevB_cd _
    have hψB_b₀ : ψB b₀ = b₀S := by
      funext j
      dsimp only [ψB]
      rw [hevB_b₀]
      change z₀ (P.map j) = b₀S j
      have h1 := congrFun ((submersiveSplitCLE P hdimP).apply_symm_apply z₀) (P.map j)
      rw [← h1]
      change (submersiveSplitCLE P hdimP (a₀, b₀S)) (P.map j) = b₀S j
      simp [submersiveSplitCLE]
    have hπ_cont : ContinuousAt πB b₀ :=
      (hπB_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδB))).continuousAt
    have hψ_cont : ContinuousAt ψB b₀ :=
      (hψB_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδB))).continuousAt
    have hnhds : ∀ᶠ w in 𝓝 b₀, πB w ∈ Metric.ball a₀ δS ∧ ψB w ∈ U₂S := by
      have h1 : ∀ᶠ w in 𝓝 b₀, πB w ∈ Metric.ball a₀ δS :=
        hπ_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
          (by rw [hπB_b₀]; exact Metric.mem_ball_self hδS))
      have h2 : ∀ᶠ w in 𝓝 b₀, ψB w ∈ U₂S :=
        hψ_cont.preimage_mem_nhds (hU₂S_open.mem_nhds (by rw [hψB_b₀]; exact hb₀S_U₂))
      exact h1.and h2
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hnhds
    let δ₁ := min r₁ δB
    have hδ₁ : 0 < δ₁ := lt_min hr₁ hδB
    have hδ₁_le : δ₁ ≤ δB := min_le_right _ _
    have hmem₁ : ∀ w ∈ Metric.ball b₀ δ₁, πB w ∈ Metric.ball a₀ δS ∧ ψB w ∈ U₂S := fun w hw ↦
      hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
    -- Show `evB (mk𝔭 (aeval P.val q)) w = evalMvPolyC (split (πB w, ψB w)) q` on `ball b₀ δ₁`:
    have hevB_poly : ∀ (q : MvPolynomial ι (ULift.{u} ℂ)) (w : Fin r → ℂ),
        w ∈ Metric.ball b₀ δ₁ →
        evB (mk𝔭 (MvPolynomial.aeval P.val q)) w =
          evalMvPolyC.{u} (submersiveSplitCLE P hdimP (πB w, ψB w)) q := by
      intro q w hw
      have hwB : w ∈ Metric.ball b₀ δB := Metric.ball_subset_ball hδ₁_le hw
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C, mk𝔭.commutes, evalMvPolyC_C]
        exact hevB_alg c w hwB
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, map_add, hevB_add _ _ w hwB, hp₁, hp₂]
      | mul_X p a hp =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul, map_mul, evalMvPolyC_X,
          hevB_mul _ _ w hwB, hp]
        congr 1
        rcases ha : splitVarP.symm a with k | j
        · have ha_eq : a = splitVarP (Sum.inl k) := by rw [← ha, splitVarP.apply_symm_apply]
          rw [ha_eq]
          change πB w k = (submersiveSplitCLE P hdimP (πB w, ψB w)) (splitVarP (Sum.inl k))
          simp [submersiveSplitCLE, splitVarP]
        · have ha_eq : a = P.map j := by
            rw [← splitSubmersiveVars_inr P hdimP j, ← ha, splitVarP.apply_symm_apply]
          rw [ha_eq]
          change ψB w j = (submersiveSplitCLE P hdimP (πB w, ψB w)) (P.map j)
          simp [submersiveSplitCLE]
    have hψ_eq_gS : ∀ w ∈ Metric.ball b₀ δ₁, ψB w = gS (πB w) := by
      intro w hw
      have ⟨hπw, hψw⟩ := hmem₁ w hw
      rw [← hgS_iff (πB w) hπw (ψB w) hψw]
      funext j
      change evalMvPolyC.{u} (submersiveSplitCLE P hdimP (πB w, ψB w)) (P.relation j) = 0
      rw [← hevB_poly (P.relation j) w hw, P.aeval_val_relation j, map_zero]
      have h0 := hevB_alg 0 w (Metric.ball_subset_ball hδ₁_le hw)
      simpa using h0
    refine ⟨δ₁, hδ₁, hδ₁_le, fun w hw ↦ (hmem₁ w hw).1, fun s w hw ↦ ?_⟩
    have hlift := P.aeval_val_σ s
    rw [← hlift, hevB_poly (P.σ s) w hw, hψ_eq_gS w hw,
      hevS_poly (P.σ s) (πB w) (hmem₁ w hw).1]
  obtain ⟨δ₁, hδ₁, hδ₁_le, hπB_in, hπB_ev⟩ := hπB_compat
  -- Step 3: `fderiv ℂ πB b₀` is injective (left inverse given by lifts of `Q`'s free vars)!
  let Lπ : (Fin r → ℂ) →L[ℂ] (Fin d → ℂ) := fderiv ℂ πB b₀
  have hLπ_has : HasFDerivAt πB Lπ b₀ :=
    ((hπB_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδB))).differentiableAt
      (by simp)).hasFDerivAt
  have hLπ_inj : Function.Injective Lπ.toLinearMap := by
    let liftB : Fin r → S := fun l ↦
      (Ideal.Quotient.mk_surjective (Q.val (splitVarQ (Sum.inl l)))).choose
    have hliftB : ∀ l : Fin r, mk𝔭 (liftB l) = Q.val (splitVarQ (Sum.inl l)) :=
      fun l ↦ (Ideal.Quotient.mk_surjective (Q.val (splitVarQ (Sum.inl l)))).choose_spec
    let ψL : (Fin d → ℂ) → (Fin r → ℂ) := fun a l ↦ evS (liftB l) a
    have hψL_cd : ContDiffAt ℂ ω ψL a₀ :=
      (contDiffOn_pi.mpr fun l ↦ hevS_cd (liftB l)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδS))
    have hψL_has : HasFDerivAt ψL (fderiv ℂ ψL a₀) a₀ :=
      (hψL_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp_id : (ψL ∘ πB) =ᶠ[𝓝 b₀] id := by
      filter_upwards [Metric.ball_mem_nhds b₀ hδ₁] with w hw
      funext l
      change evS (liftB l) (πB w) = w l
      rw [← hπB_ev (liftB l) w hw, hliftB l]
      exact hevB_var l w (Metric.ball_subset_ball hδ₁_le hw)
    have hψL_has' : HasFDerivAt ψL (fderiv ℂ ψL a₀) (πB b₀) := by rwa [hπB_b₀]
    have hcomp_has : HasFDerivAt (ψL ∘ πB) ((fderiv ℂ ψL a₀).comp Lπ) b₀ :=
      hψL_has'.comp b₀ hLπ_has
    have hcomp_id_has : HasFDerivAt (ψL ∘ πB) (ContinuousLinearMap.id ℂ (Fin r → ℂ)) b₀ :=
      (hasFDerivAt_id b₀).congr_of_eventuallyEq hcomp_id
    have hleft_inv : (fderiv ℂ ψL a₀).comp Lπ = ContinuousLinearMap.id ℂ (Fin r → ℂ) :=
      hcomp_has.unique hcomp_id_has
    intro u₁ u₂ h
    have h1 := congrArg (fun f ↦ f u₁) hleft_inv
    have h2 := congrArg (fun f ↦ f u₂) hleft_inv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fderiv ℂ ψL a₀) h
  -- Step 4: Pivot row extraction `e_row : Fin r ⊕ Fin (d - r) ≃ Fin d` & `c := d - r` equations!
  obtain ⟨hrd, e_row, hM₁_det⟩ := exists_row_equiv_of_injective_linearMap Lπ.toLinearMap hLπ_inj
  let c : ℕ := d - r
  let M₁ : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun i j ↦ Lπ (Pi.single j 1) (e_row (Sum.inl i))
  let M₂ : Matrix (Fin c) (Fin r) ℂ :=
    Matrix.of fun k j ↦ Lπ (Pi.single j 1) (e_row (Sum.inr k))
  have hM₁_unit : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁_det
  let Kmat : Matrix (Fin c) (Fin r) ℂ := -(M₂ * M₁⁻¹)
  -- For each `k : Fin c`, define `vLin k : (Fin d → ℂ) →L[ℂ] ℂ` vanishing on `range Lπ`
  -- with `vLin k (Pi.single (e_row (Sum.inr j)) 1) = δ_{kj}`!
  let coeffV : Fin c → Fin d → ℂ := fun k idx ↦
    match e_row.symm idx with
    | Sum.inl i => Kmat k i
    | Sum.inr j => if k = j then 1 else 0
  let vLin : Fin c → (Fin d → ℂ) →L[ℂ] ℂ := fun k ↦
    ∑ idx : Fin d, coeffV k idx •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idx
  have hvLin_comp : ∀ k : Fin c, (vLin k).comp Lπ = 0 := by
    intro k
    have hbasis : ∀ j : Fin r, ((vLin k).comp Lπ) (Pi.single j 1) = 0 := by
      intro j
      have h1 : ((vLin k).comp Lπ) (Pi.single j 1) =
          ∑ idx : Fin d, coeffV k idx * Lπ (Pi.single j 1) idx := by
        simp [vLin, ContinuousLinearMap.comp_apply, smul_eq_mul]
      rw [h1, ← Equiv.sum_comp e_row, Fintype.sum_sum_type]
      have hleft :
          ∑ i : Fin r, coeffV k (e_row (Sum.inl i)) * Lπ (Pi.single j 1) (e_row (Sum.inl i)) =
          (Kmat * M₁) k j := by
        simp only [Matrix.mul_apply, coeffV, Equiv.symm_apply_apply]
        rfl
      have hright :
          ∑ l : Fin c, coeffV k (e_row (Sum.inr l)) * Lπ (Pi.single j 1) (e_row (Sum.inr l)) =
          M₂ k j := by
        simp only [coeffV, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single k]
        · simp [M₂]
        · intro l _ hlk; simp [hlk.symm]
        · intro hnot; exact (hnot (Finset.mem_univ k)).elim
      rw [hleft, hright]
      have hKM : Kmat * M₁ = -M₂ := by
        dsimp only [Kmat]
        rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM₁_unit, Matrix.mul_one]
      rw [hKM, Matrix.neg_apply, neg_add_cancel]
    ext u
    have hu : u = ∑ j : Fin r, u j • Pi.single j (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, hbasis j, smul_zero]
  -- Step 5: Lift each `vLin k` to `g k ∈ 𝔭` with `fderiv ℂ (evS (g k)) a₀ = vLin k`!
  let uS : Fin d → S := fun idx ↦
    P.val (splitVarP (Sum.inl idx)) -
      algebraMap (ULift.{u} ℂ) S (φS (P.val (splitVarP (Sum.inl idx))))
  have huS_ev : ∀ idx : Fin d, ∀ a ∈ Metric.ball a₀ δS, evS (uS idx) a = a idx - a₀ idx := by
    intro idx a ha
    have hsub : uS idx = P.val (splitVarP (Sum.inl idx)) +
        algebraMap (ULift.{u} ℂ) S (-φS (P.val (splitVarP (Sum.inl idx)))) := by
      simp [uS, sub_eq_add_neg]
    rw [hsub, hevS_add _ _ a ha, hevS_var idx a ha, hevS_alg _ a ha]
    have ha₀_idx : (φS (P.val (splitVarP (Sum.inl idx)))).down = a₀ idx := by
      rw [← hevS_a₀, hevS_var idx a₀ (Metric.mem_ball_self hδS)]
    change a idx + -(φS (P.val (splitVarP (Sum.inl idx)))).down = a idx - a₀ idx
    rw [ha₀_idx, sub_eq_add_neg]
  have huS_fderiv : ∀ idx : Fin d,
      HasFDerivAt (evS (uS idx))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idx) a₀ := by
    intro idx
    have hev : evS (uS idx) =ᶠ[𝓝 a₀] fun a : Fin d → ℂ ↦ a idx - a₀ idx := by
      filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
      exact huS_ev idx a ha
    have h1 : HasFDerivAt (fun a : Fin d → ℂ ↦ a idx - a₀ idx)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idx) a₀ := by
      simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idx).hasFDerivAt)
        |>.fun_sub (hasFDerivAt_const (a₀ idx) a₀)
    exact h1.congr_of_eventuallyEq hev
  -- For any `q ∈ 𝔪S ^ 2`, `fderiv ℂ (evS q) a₀ = 0`:
  have h𝔪S_sq_fderiv : ∀ q ∈ 𝔪S ^ 2, HasFDerivAt (evS q) (0 : (Fin d → ℂ) →L[ℂ] ℂ) a₀ := by
    intro q hq
    rw [pow_two, ← smul_eq_mul] at hq
    refine Submodule.smul_induction_on hq (fun x₁ hx₁ x₂ hx₂ ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
    · have hev : evS (x₁ * x₂) =ᶠ[𝓝 a₀] fun a ↦ evS x₁ a * evS x₂ a := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        exact hevS_mul x₁ x₂ a ha
      have h1 : HasFDerivAt (evS x₁) (fderiv ℂ (evS x₁) a₀) a₀ :=
        ((hevS_cd x₁).contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hδS))).differentiableAt (by simp) |>.hasFDerivAt
      have h2 : HasFDerivAt (evS x₂) (fderiv ℂ (evS x₂) a₀) a₀ :=
        ((hevS_cd x₂).contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hδS))).differentiableAt (by simp) |>.hasFDerivAt
      have hx₁0 : evS x₁ a₀ = 0 := by rw [hevS_a₀]; exact congrArg ULift.down hx₁
      have hx₂0 : evS x₂ a₀ = 0 := by rw [hevS_a₀]; exact congrArg ULift.down hx₂
      have hprod := h1.mul h2
      rw [hx₁0, hx₂0, zero_smul, zero_smul, add_zero] at hprod
      rw [smul_eq_mul]
      exact hprod.congr_of_eventuallyEq hev
    · have hev : evS (y₁ + y₂) =ᶠ[𝓝 a₀] fun a ↦ evS y₁ a + evS y₂ a := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        exact hevS_add y₁ y₂ a ha
      simpa using (h₁.add h₂).congr_of_eventuallyEq hev
  have hex_g : ∀ k : Fin c, ∃ gk : S, gk ∈ 𝔭 ∧ HasFDerivAt (evS gk) (vLin k) a₀ := by
    intro k
    let sk : S := ∑ idx : Fin d, algebraMap (ULift.{u} ℂ) S (ULift.up (coeffV k idx)) * uS idx
    have hsk_mem : sk ∈ 𝔪S := by
      refine Ideal.sum_mem _ fun idx _ ↦ Ideal.mul_mem_left _ _ ?_
      change φS (uS idx) = 0
      simp [uS]
    have hsk_has : HasFDerivAt (evS sk) (vLin k) a₀ := by
      have hev : evS sk =ᶠ[𝓝 a₀] fun a ↦ ∑ idx : Fin d, coeffV k idx * evS (uS idx) a := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        have hsum_ev : ∀ (F : Finset (Fin d)) (f : Fin d → S),
            evS (∑ idx ∈ F, f idx) a = ∑ idx ∈ F, evS (f idx) a := by
          intro F f
          induction F using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            simpa using hevS_alg 0 a ha
          | insert x F hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, hevS_add _ _ a ha, ih]
        rw [hsum_ev]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [hevS_mul _ _ a ha, hevS_alg _ a ha]
      have hsum_has : HasFDerivAt (fun a ↦ ∑ idx : Fin d, coeffV k idx * evS (uS idx) a)
          (vLin k) a₀ := by
        have h1 : HasFDerivAt (fun a ↦ ∑ idx : Fin d, coeffV k idx * evS (uS idx) a)
            (∑ idx : Fin d, coeffV k idx •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idx) a₀ :=
          HasFDerivAt.fun_sum fun idx _ ↦ (huS_fderiv idx).const_mul (coeffV k idx)
        exact h1
      exact hsum_has.congr_of_eventuallyEq hev
    have hsk_B_has : HasFDerivAt (evB (mk𝔭 sk)) (0 : (Fin r → ℂ) →L[ℂ] ℂ) b₀ := by
      have hev : evB (mk𝔭 sk) =ᶠ[𝓝 b₀] (evS sk ∘ πB) := by
        filter_upwards [Metric.ball_mem_nhds b₀ hδ₁] with w hw
        exact hπB_ev sk w hw
      have hsk_has' : HasFDerivAt (evS sk) (vLin k) (πB b₀) := by rwa [hπB_b₀]
      have hcomp := hsk_has'.comp b₀ hLπ_has
      rw [hvLin_comp k] at hcomp
      exact hcomp.congr_of_eventuallyEq hev
    have hsk_B_mem : mk𝔭 sk ∈ 𝔪B := hsk_mem
    have hsk_mB2 : algebraMap (S ⧸ 𝔭) RB (mk𝔭 sk) ∈ (IsLocalRing.maximalIdeal RB) ^ 2 :=
      hevB_dzero (mk𝔭 sk) hsk_B_mem hsk_B_has.fderiv
    have hmB2_eq : (IsLocalRing.maximalIdeal RB) ^ 2 = (𝔪B ^ 2).map (algebraMap (S ⧸ 𝔭) RB) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪B), Ideal.map_pow]
    rw [hmB2_eq, IsLocalization.mem_map_algebraMap_iff 𝔪B.primeCompl RB] at hsk_mB2
    obtain ⟨⟨⟨qB, hqB⟩, ⟨tB, htB⟩⟩, hqt_eq⟩ := hsk_mB2
    rw [← map_mul, IsLocalization.eq_iff_exists 𝔪B.primeCompl RB] at hqt_eq
    obtain ⟨⟨uB, huB⟩, hu_eq⟩ := hqt_eq
    obtain ⟨t0, rfl⟩ := Ideal.Quotient.mk_surjective tB
    obtain ⟨u0, rfl⟩ := Ideal.Quotient.mk_surjective uB
    let t : S := u0 * t0
    have ht_ne : φS t ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero huB htB
    -- Lift `u0 * qB ∈ 𝔪B ^ 2` to `q ∈ 𝔪S ^ 2`:
    have hq_lift : ∃ q ∈ 𝔪S ^ 2, mk𝔭 q = mk𝔭 u0 * qB := by
      have hqB' : mk𝔭 u0 * qB ∈ 𝔪B ^ 2 := Ideal.mul_mem_left _ _ hqB
      have hmap_eq : 𝔪B ^ 2 = (𝔪S ^ 2).map mk𝔭.toRingHom := by
        rw [Ideal.map_pow]
        congr 1
        apply le_antisymm
        · intro y hy
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact Ideal.mem_map_of_mem _ hy
        · rw [Ideal.map_le_iff_le_comap]
          intro x hx; exact hx
      rw [hmap_eq] at hqB'
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, Ideal.zero_mem _, map_zero _⟩
        (fun _ _ _ _ ⟨q₁, hq₁, heq₁⟩ ⟨q₂, hq₂, heq₂⟩ ↦
          ⟨q₁ + q₂, Ideal.add_mem _ hq₁ hq₂, by rw [map_add, heq₁, heq₂]⟩)
        (fun cB _ _ ⟨q, hq, heq⟩ ↦ by
          obtain ⟨cS, rfl⟩ := Ideal.Quotient.mk_surjective cB
          exact ⟨cS * q, Ideal.mul_mem_left _ _ hq, by rw [map_mul, heq]; rfl⟩) hqB'
      rcases hy with ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    obtain ⟨q, hq_mem, hq_eq⟩ := hq_lift
    have hmem_p : t * sk - q ∈ 𝔭 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mk𝔭 (t * sk - q) = 0
      rw [map_sub, map_mul, hq_eq]
      have h1 : mk𝔭 t * mk𝔭 sk = mk𝔭 u0 * qB := by
        dsimp only [t]
        rw [map_mul]
        calc mk𝔭 u0 * mk𝔭 t0 * mk𝔭 sk
            = mk𝔭 u0 * (mk𝔭 t0 * mk𝔭 sk) := by ring
          _ = mk𝔭 u0 * qB := by
              simpa [mk𝔭, mul_comm, mul_left_comm, mul_assoc] using hu_eq
      rw [h1, sub_self]
    let invt : ULift.{u} ℂ := (φS t)⁻¹
    let gk : S := algebraMap (ULift.{u} ℂ) S invt * (t * sk - q)
    refine ⟨gk, Ideal.mul_mem_left _ _ hmem_p, ?_⟩
    have htsk_has : HasFDerivAt (evS (t * sk - q)) ((φS t).down • vLin k) a₀ := by
      have hts : HasFDerivAt (evS (t * sk)) ((φS t).down • vLin k) a₀ := by
        have hev : evS (t * sk) =ᶠ[𝓝 a₀] fun a ↦ evS t a * evS sk a := by
          filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
          exact hevS_mul t sk a ha
        have ht_has : HasFDerivAt (evS t) (fderiv ℂ (evS t) a₀) a₀ :=
          ((hevS_cd t).contDiffAt (Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self hδS))).differentiableAt (by simp) |>.hasFDerivAt
        have hsk0 : evS sk a₀ = 0 := by rw [hevS_a₀]; exact congrArg ULift.down hsk_mem
        have hprod := ht_has.mul hsk_has
        rw [hsk0, hevS_a₀, zero_smul, add_zero] at hprod
        exact hprod.congr_of_eventuallyEq hev
      have hev_sub : evS (t * sk - q) =ᶠ[𝓝 a₀] fun a ↦ evS (t * sk) a - evS q a := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        have h1 : t * sk - q + q = t * sk := sub_add_cancel _ _
        have h2 := hevS_add (t * sk - q) q a ha
        rw [h1] at h2
        exact eq_sub_of_add_eq h2.symm
      simpa using (hts.sub (h𝔪S_sq_fderiv q hq_mem)).congr_of_eventuallyEq hev_sub
    have hgk_hev : evS gk =ᶠ[𝓝 a₀] fun a ↦ invt.down * evS (t * sk - q) a := by
      filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
      rw [hevS_mul _ _ a ha, hevS_alg _ a ha]
    have hgk_has := (htsk_has.const_mul invt.down).congr_of_eventuallyEq hgk_hev
    have hinv_mul : invt.down * (φS t).down = 1 := by
      change ((φS t)⁻¹ * φS t).down = 1
      rw [inv_mul_cancel₀ ht_ne]; rfl
    rw [smul_smul, hinv_mul, one_smul] at hgk_has
    exact hgk_has
  choose g hg_mem hg_has using hex_g
  let G : Fin c → MvPolynomial ι (ULift.{u} ℂ) := fun k ↦ P.σ (g k)
  have hG : ∀ k : Fin c, MvPolynomial.aeval P.val (G k) = g k := fun k ↦ P.aeval_val_σ (g k)
  -- Step 6: Schur complement formula for ANY prefix `0 ≤ m ≤ c` (`Fin m → Fin c`)!
  -- The Schur complement of the `(σ ⊕ Fin m)` Jacobian matrix at `φS` is `1 : Matrix (Fin m) ...`!
  have hprefix_det : ∀ (m : ℕ) (hm : m ≤ c),
      let idxM : Fin m → Fin d := fun j ↦ e_row (Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
      let GM : Fin m → MvPolynomial ι (ULift.{u} ℂ) :=
        fun j ↦ G ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
      let mapAll : σ ⊕ Fin m → ι :=
        Sum.elim P.map (fun j ↦ splitVarP (Sum.inl (idxM j)))
      let relAll : σ ⊕ Fin m → MvPolynomial ι (ULift.{u} ℂ) := Sum.elim P.relation GM
      (Matrix.of fun i j : σ ⊕ Fin m ↦
        (φS (MvPolynomial.aeval P.val (MvPolynomial.pderiv (mapAll i) (relAll j)))).down).det ≠
        0 := by
    intro m hm idxM GM mapAll relAll
    -- Express the `(σ ⊕ Fin m) × (σ ⊕ Fin m)` matrix in 2×2 block form `fromBlocks A B C D`:
    let A : Matrix σ σ ℂ := Matrix.of fun i j ↦
      (φS (MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map i) (P.relation j)))).down
    let B : Matrix σ (Fin m) ℂ := Matrix.of fun i l ↦
      (φS (MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map i) (GM l)))).down
    let C : Matrix (Fin m) σ ℂ := Matrix.of fun k j ↦
      (φS (MvPolynomial.aeval P.val
        (MvPolynomial.pderiv (splitVarP (Sum.inl (idxM k))) (P.relation j)))).down
    let D : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k l ↦
      (φS (MvPolynomial.aeval P.val
        (MvPolynomial.pderiv (splitVarP (Sum.inl (idxM k))) (GM l)))).down
    have hmat_eq : (Matrix.of fun i j : σ ⊕ Fin m ↦
        (φS (MvPolynomial.aeval P.val (MvPolynomial.pderiv (mapAll i) (relAll j)))).down) =
        Matrix.fromBlocks A B C D := by
      ext (i | k) (j | l) <;> rfl
    have hA_det : A.det ≠ 0 := by
      have hdet : A.det = (φS P.jacobian).down := by
        rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_eq]
        let evC : MvPolynomial ι (ULift.{u} ℂ) →+* ℂ :=
          ULift.ringEquiv.toRingHom.comp (φS.comp (MvPolynomial.aeval P.val)).toRingHom
        have hA' : A = evC.mapMatrix P.jacobiMatrix := by
          ext i j
          change (φS (MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map i) (P.relation j)))).down
            = evC (P.jacobiMatrix i j)
          rw [P.jacobiMatrix_apply]
          rfl
        rw [hA', ← RingHom.map_det]
        rfl
      rw [hdet]
      exact ((P.jacobian_isUnit.map φS.toRingHom).map ULift.ringEquiv.toRingHom).ne_zero
    let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA_det)
    -- Compute `D - C * ⅟A * B = 1` via implicit differentiation of `evalSubmersiveRel = 0`:
    have hgS_has : HasFDerivAt gS (fderiv ℂ gS a₀) a₀ :=
      ((hgS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hδS))).differentiableAt (by simp)).hasFDerivAt
    let Dg : Matrix (Fin m) σ ℂ := Matrix.of fun k i ↦
      (fderiv ℂ gS a₀ (Pi.single (idxM k) 1)) i
    -- Differentiating `evalSubmersiveRel (a, gS a) = 0` at `a₀` along `Pi.single (idxM k) 1`:
    have hchain_rel : C + Dg * A = 0 := by
      ext k j
      have hF_zero : (fun a ↦ evalSubmersiveRel P hdimP (a, gS a) j) =ᶠ[𝓝 a₀] 0 := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        exact congrFun ((hgS_iff a ha (gS a) (hgS_in a ha)).mpr rfl) j
      let Gfun : (Fin d → ℂ) → (ι → ℂ) := fun a ↦ submersiveSplitCLE P hdimP (a, gS a)
      have hG_has : HasFDerivAt Gfun
          ((submersiveSplitCLE P hdimP).toContinuousLinearMap.comp
            ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).prod (fderiv ℂ gS a₀))) a₀ :=
        (submersiveSplitCLE P hdimP).hasFDerivAt.comp a₀ ((hasFDerivAt_id a₀).prodMk hgS_has)
      have hG_a₀ : Gfun a₀ = z₀ := by
        change submersiveSplitCLE P hdimP (a₀, gS a₀) = z₀
        rw [hgS_a₀]
        exact (submersiveSplitCLE P hdimP).apply_symm_apply z₀
      have hpoly_has : HasFDerivAt (fun a ↦ evalMvPolyC.{u} (Gfun a) (P.relation j))
          ((∑ i : ι, evalMvPolyC.{u} z₀ (MvPolynomial.pderiv i (P.relation j)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
            ((submersiveSplitCLE P hdimP).toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).prod (fderiv ℂ gS a₀)))) a₀ := by
        have h1 : HasFDerivAt (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (P.relation j))
            (∑ i : ι, evalMvPolyC.{u} z₀ (MvPolynomial.pderiv i (P.relation j)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) (Gfun a₀) := by
          rw [hG_a₀]; exact hasFDerivAt_evalMvPolyC (P.relation j) z₀
        exact h1.comp a₀ hG_has
      have hzero_has : HasFDerivAt (fun a ↦ evalMvPolyC.{u} (Gfun a) (P.relation j)) 0 a₀ :=
        (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) a₀).congr_of_eventuallyEq hF_zero
      have hderiv0 := hpoly_has.unique hzero_has
      have heval := congrArg (fun f ↦ f (Pi.single (idxM k) (1 : ℂ))) hderiv0
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        ContinuousLinearEquiv.coe_coe, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at heval
      rw [← Equiv.sum_comp splitVarP, Fintype.sum_sum_type] at heval
      have hpart1 : ∑ r₀ : Fin d,
          evalMvPolyC.{u} z₀ (MvPolynomial.pderiv (splitVarP (Sum.inl r₀)) (P.relation j)) *
            (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inl r₀)) = C k j := by
        rw [Finset.sum_eq_single (idxM k)]
        · have hco : (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inl (idxM k))) = 1 := by
            simp [submersiveSplitCLE, splitVarP]
          rw [hco, mul_one, evalMvPolyC_of_algHom P φS]; rfl
        · intro r₀ _ hr₀
          have hco : (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inl r₀)) = 0 := by
            simp [submersiveSplitCLE, splitVarP, Pi.single_eq_of_ne hr₀]
          rw [hco, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hpart2 : ∑ i : σ,
          evalMvPolyC.{u} z₀ (MvPolynomial.pderiv (splitVarP (Sum.inr i)) (P.relation j)) *
            (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inr i)) = (Dg * A) k j := by
        simp only [Matrix.mul_apply, Dg, A, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsp : splitVarP (Sum.inr i) = P.map i := splitSubmersiveVars_inr P hdimP i
        have hco : (submersiveSplitCLE P hdimP
            (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1))) (P.map i) =
            (fderiv ℂ gS a₀ (Pi.single (idxM k) 1)) i := by
          simp [submersiveSplitCLE]
        rw [hsp, hco, evalMvPolyC_of_algHom P φS, mul_comm]
      rw [hpart1, hpart2] at heval
      exact heval
    -- Differentiating `evS (g l) a = evalMvPolyC (split (a, gS a)) (GM l)`:
    have hchain_G : D + Dg * B = 1 := by
      ext k l
      let Gfun : (Fin d → ℂ) → (ι → ℂ) := fun a ↦ submersiveSplitCLE P hdimP (a, gS a)
      have hG_has : HasFDerivAt Gfun
          ((submersiveSplitCLE P hdimP).toContinuousLinearMap.comp
            ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).prod (fderiv ℂ gS a₀))) a₀ :=
        (submersiveSplitCLE P hdimP).hasFDerivAt.comp a₀ ((hasFDerivAt_id a₀).prodMk hgS_has)
      have hG_a₀ : Gfun a₀ = z₀ := by
        change submersiveSplitCLE P hdimP (a₀, gS a₀) = z₀
        rw [hgS_a₀]
        exact (submersiveSplitCLE P hdimP).apply_symm_apply z₀
      have hev_g : (fun a ↦ evalMvPolyC.{u} (Gfun a) (GM l)) =ᶠ[𝓝 a₀]
          evS (g ⟨l.val, lt_of_lt_of_le l.isLt hm⟩) := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        have h1 := hevS_poly (GM l) a ha
        rw [show MvPolynomial.aeval P.val (GM l) = g ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ from
          hG ⟨l.val, lt_of_lt_of_le l.isLt hm⟩] at h1
        exact h1.symm
      have hpoly_has : HasFDerivAt (fun a ↦ evalMvPolyC.{u} (Gfun a) (GM l))
          ((∑ i : ι, evalMvPolyC.{u} z₀ (MvPolynomial.pderiv i (GM l)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
            ((submersiveSplitCLE P hdimP).toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).prod (fderiv ℂ gS a₀)))) a₀ := by
        have h1 : HasFDerivAt (fun w : ι → ℂ ↦ evalMvPolyC.{u} w (GM l))
            (∑ i : ι, evalMvPolyC.{u} z₀ (MvPolynomial.pderiv i (GM l)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) (Gfun a₀) := by
          rw [hG_a₀]; exact hasFDerivAt_evalMvPolyC (GM l) z₀
        exact h1.comp a₀ hG_has
      have hderiv_eq := hpoly_has.unique
        ((hg_has ⟨l.val, lt_of_lt_of_le l.isLt hm⟩).congr_of_eventuallyEq hev_g)
      have heval := congrArg (fun f ↦ f (Pi.single (idxM k) (1 : ℂ))) hderiv_eq
      conv_lhs at heval =>
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
      rw [← Equiv.sum_comp splitVarP, Fintype.sum_sum_type] at heval
      have hpart1 : ∑ r₀ : Fin d,
          evalMvPolyC.{u} z₀ (MvPolynomial.pderiv (splitVarP (Sum.inl r₀)) (GM l)) *
            (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inl r₀)) = D k l := by
        rw [Finset.sum_eq_single (idxM k)]
        · have hco : (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inl (idxM k))) = 1 := by
            simp [submersiveSplitCLE, splitVarP]
          rw [hco, mul_one, evalMvPolyC_of_algHom P φS]; rfl
        · intro r₀ _ hr₀
          have hco : (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inl r₀)) = 0 := by
            simp [submersiveSplitCLE, splitVarP, Pi.single_eq_of_ne hr₀]
          rw [hco, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hpart2 : ∑ i : σ,
          evalMvPolyC.{u} z₀ (MvPolynomial.pderiv (splitVarP (Sum.inr i)) (GM l)) *
            (submersiveSplitCLE P hdimP
              (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1)))
              (splitVarP (Sum.inr i)) = (Dg * B) k l := by
        simp only [Matrix.mul_apply, Dg, B, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsp : splitVarP (Sum.inr i) = P.map i := splitSubmersiveVars_inr P hdimP i
        have hco : (submersiveSplitCLE P hdimP
            (Pi.single (idxM k) 1, fderiv ℂ gS a₀ (Pi.single (idxM k) 1))) (P.map i) =
            (fderiv ℂ gS a₀ (Pi.single (idxM k) 1)) i := by
          simp [submersiveSplitCLE]
        rw [hsp, hco, evalMvPolyC_of_algHom P φS, mul_comm]
      have hrhs : vLin ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ (Pi.single (idxM k) 1) =
          (1 : Matrix (Fin m) (Fin m) ℂ) k l := by
        simp only [vLin, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single (idxM k)]
        · simp only [Pi.single_eq_same, mul_one, coeffV, idxM, Equiv.symm_apply_apply,
            Matrix.one_apply]
          by_cases hkl : k = l
          · subst hkl; simp
          · have hne : (⟨l.val, lt_of_lt_of_le l.isLt hm⟩ : Fin c) ≠
                ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ := fun h ↦
              hkl (Fin.ext (congrArg Fin.val h).symm)
            simp [hkl, hne]
        · intro idx _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hpart1, hpart2, hrhs] at heval
      exact heval
    have hDg_eq : Dg = -(C * ⅟A) := by
      have h1 : Dg * A = -C := eq_neg_of_add_eq_zero_right hchain_rel
      calc Dg = Dg * (A * ⅟A) := by rw [mul_invOf_self, Matrix.mul_one]
        _ = (Dg * A) * ⅟A := by rw [Matrix.mul_assoc]
        _ = -(C * ⅟A) := by rw [h1, Matrix.neg_mul]
    have hschur : D - C * ⅟A * B = 1 := by
      rw [← hchain_G, hDg_eq, Matrix.neg_mul, sub_eq_add_neg]
    rw [hmat_eq, Matrix.det_fromBlocks₁₁, hschur, Matrix.det_one, mul_one]
    exact hA_det
  -- Step 7: Build the biholomorphism `Φ : (Fin d → ℂ) → (Fin r → ℂ) × (Fin c → ℂ)` & prove
  -- `V(𝔭) = V(g_0, ..., g_{c-1})` near `a₀`, plus `𝔭 RS = (g_0, ..., g_{c-1}) RS`!
  let Φ : (Fin d → ℂ) → ((Fin r → ℂ) × (Fin c → ℂ)) := fun a ↦
    (fun l : Fin r ↦ a (e_row (Sum.inl l)) - a₀ (e_row (Sum.inl l)),
     fun k : Fin c ↦ evS (g k) a)
  let LΦ_map : (Fin d → ℂ) →L[ℂ] ((Fin r → ℂ) × (Fin c → ℂ)) :=
    (ContinuousLinearMap.pi fun l : Fin r ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) (e_row (Sum.inl l))).prod
    (ContinuousLinearMap.pi fun k : Fin c ↦ vLin k)
  have hΦ_has : HasFDerivAt Φ LΦ_map a₀ := by
    refine HasFDerivAt.prodMk ?_ ?_
    · refine hasFDerivAt_pi.mpr fun l ↦ ?_
      simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ)
        (e_row (Sum.inl l))).hasFDerivAt).fun_sub (hasFDerivAt_const (a₀ (e_row (Sum.inl l))) a₀)
    · exact hasFDerivAt_pi.mpr fun k ↦ hg_has k
  -- Explicit inverse of `LΦ_map`: given `(u, y) ∈ ℂ^r × ℂ^c`, `a (e_row (inl l)) = u l` and
  -- `a (e_row (inr k)) = y k - ∑ l, Kmat k l * u l`!
  let LΦ_inv : ((Fin r → ℂ) × (Fin c → ℂ)) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun idx : Fin d ↦
      match e_row.symm idx with
      | Sum.inl l =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) l).comp
          (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin c → ℂ))
      | Sum.inr k =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin c ↦ ℂ) k).comp
            (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin c → ℂ)) -
          ∑ l : Fin r, Kmat k l •
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) l).comp
              (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin c → ℂ)))
  let LΦ : (Fin d → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin c → ℂ)) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap LΦ_map.toLinearMap LΦ_inv.toLinearMap
        (by
          apply LinearMap.ext; rintro ⟨u, y⟩
          ext l
          · simp [LΦ_map, LΦ_inv]
          · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
              LΦ_map, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
              vLin, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
              Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
            rw [← Equiv.sum_comp e_row, Fintype.sum_sum_type]
            have h1 : ∑ i : Fin r,
                coeffV l (e_row (Sum.inl i)) * LΦ_inv (u, y) (e_row (Sum.inl i)) =
                ∑ i : Fin r, Kmat l i * u i := by
              refine Finset.sum_congr rfl fun i _ ↦ by simp [coeffV, LΦ_inv]
            have h2 : ∑ j : Fin c,
                coeffV l (e_row (Sum.inr j)) * LΦ_inv (u, y) (e_row (Sum.inr j)) =
                y l - ∑ i : Fin r, Kmat l i * u i := by
              rw [Finset.sum_eq_single l]
              · simp [coeffV, LΦ_inv]
              · intro j _ hjl; simp [coeffV, hjl.symm]
              · intro hnot; exact (hnot (Finset.mem_univ l)).elim
            rw [h1, h2, add_sub_cancel])
        (by
          apply LinearMap.ext; intro a
          funext idx
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
            LΦ_inv, LΦ_map, ContinuousLinearMap.pi_apply]
          rcases hidx : e_row.symm idx with l | k
          · have hi : idx = e_row (Sum.inl l) := by rw [← hidx, e_row.apply_symm_apply]
            simp [hi]
          · have hi : idx = e_row (Sum.inr k) := by rw [← hidx, e_row.apply_symm_apply]
            simp only [sub_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.pi_apply, Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul, vLin]
            rw [← Equiv.sum_comp e_row, Fintype.sum_sum_type]
            have h1 : ∑ l : Fin r, coeffV k (e_row (Sum.inl l)) * a (e_row (Sum.inl l)) =
                ∑ l : Fin r, Kmat k l * a (e_row (Sum.inl l)) := by
              refine Finset.sum_congr rfl fun l _ ↦ by simp [coeffV]
            have h2 : ∑ j : Fin c, coeffV k (e_row (Sum.inr j)) * a (e_row (Sum.inr j)) =
                a (e_row (Sum.inr k)) := by
              rw [Finset.sum_eq_single k]
              · simp [coeffV]
              · intro j _ hjk; simp [coeffV, hjk.symm]
              · intro hnot; exact (hnot (Finset.mem_univ k)).elim
            rw [h1, h2, hi, add_sub_cancel_left])
      continuous_toFun := LΦ_map.continuous
      continuous_invFun := LΦ_inv.continuous }
  -- Apply `ContDiffAt.toOpenPartialHomeomorph` to `Φ` and to `π₁ := (proj_inl ∘ πB)`:
  have hΦ_cd : ContDiffOn ℂ ω Φ (Metric.ball a₀ δS) :=
    (contDiffOn_pi.mpr fun l ↦
      ((contDiff_apply ℂ (fun _ : Fin d ↦ ℂ) (e_row (Sum.inl l))).sub contDiff_const).contDiffOn)
    |>.prodMk (contDiffOn_pi.mpr fun k ↦ hevS_cd (g k))
  have hΦ_has' : HasFDerivAt Φ (LΦ : (Fin d → ℂ) →L[ℂ] ((Fin r → ℂ) × (Fin c → ℂ))) a₀ := hΦ_has
  let eΦ := ContDiffAt.toOpenPartialHomeomorph Φ
    (hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδS)))
    hΦ_has' (by simp)
  have hΦ_a₀ : Φ a₀ = (0, 0) := by
    ext l
    · simp [Φ]
    · change evS (g l) a₀ = 0
      rw [hevS_a₀]
      have h0 : φS (g l) = 0 := by
        change φ (mk𝔭 (g l)) = 0
        rw [show mk𝔭 (g l) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem l), map_zero]
      exact congrArg ULift.down h0
  let π₁ : (Fin r → ℂ) → (Fin r → ℂ) :=
    fun w l ↦ πB w (e_row (Sum.inl l)) - a₀ (e_row (Sum.inl l))
  let eLM₁ : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M₁) (Matrix.toLin' M₁⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hM₁_unit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hM₁_unit, Matrix.toLin'_one])
  let LM₁ : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ) := eLM₁.toContinuousLinearEquiv
  have hπ₁_cd : ContDiffOn ℂ ω π₁ (Metric.ball b₀ δ₁) :=
    contDiffOn_pi.mpr fun l ↦
      (((contDiff_apply ℂ (fun _ : Fin d ↦ ℂ) (e_row (Sum.inl l))).comp_contDiffOn
        (hπB_cd.mono (Metric.ball_subset_ball hδ₁_le))).sub contDiffOn_const)
  have hπ₁_has : HasFDerivAt π₁ (LM₁ : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) b₀ := by
    have h1 : HasFDerivAt π₁
        (ContinuousLinearMap.pi fun l : Fin r ↦
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ)
            (e_row (Sum.inl l))).comp Lπ) b₀ :=
      hasFDerivAt_pi.mpr fun l ↦ by
        simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ)
          (e_row (Sum.inl l))).hasFDerivAt.comp b₀ hLπ_has).fun_sub
          (hasFDerivAt_const (a₀ (e_row (Sum.inl l))) b₀)
    have hEq : (ContinuousLinearMap.pi fun l : Fin r ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ)
          (e_row (Sum.inl l))).comp Lπ) = (LM₁ : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) := by
      ext u l
      have hu : u = ∑ j : Fin r, u j • Pi.single j (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, map_sum, map_smul, smul_eq_mul]
      change ∑ j : Fin r, u j * Lπ (Pi.single j 1) (e_row (Sum.inl l)) = (M₁.mulVec u) l
      simp [Matrix.mulVec, dotProduct, M₁, mul_comm]
    rwa [hEq] at h1
  let eπ₁ := ContDiffAt.toOpenPartialHomeomorph π₁
    (hπ₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)))
    hπ₁_has (by simp)
  have hπ₁_b₀ : π₁ b₀ = 0 := by
    ext l; simp [π₁, hπB_b₀]
  -- Shrink `δ` so `ball a₀ δ ⊆ eΦ.source ∩ ball a₀ δS`, and for every `a ∈ ball a₀ δ` with
  -- `(Φ a).2 = 0`, we have `(Φ a).1 ∈ eπ₁.target` and `πB (eπ₁.symm (Φ a).1) ∈ eΦ.source`!
  have hnhds_a₀ : ∀ᶠ a in 𝓝 a₀,
      a ∈ eΦ.source ∧ a ∈ Metric.ball a₀ δS ∧
      (Φ a).1 ∈ eπ₁.target ∧
      eπ₁.symm (Φ a).1 ∈ Metric.ball b₀ δ₁ ∧
      πB (eπ₁.symm (Φ a).1) ∈ eΦ.source := by
    have hΦ_cont : ContinuousAt Φ a₀ :=
      (hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδS))).continuousAt
    have h1 : ∀ᶠ a in 𝓝 a₀, a ∈ eΦ.source :=
      eΦ.open_source.mem_nhds (ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _)
    have h2 : ∀ᶠ a in 𝓝 a₀, a ∈ Metric.ball a₀ δS := Metric.ball_mem_nhds a₀ hδS
    have h0_tgt : (0 : Fin r → ℂ) ∈ eπ₁.target := by
      rw [← hπ₁_b₀]
      exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
    have h3 : ∀ᶠ a in 𝓝 a₀, (Φ a).1 ∈ eπ₁.target :=
      (continuousAt_fst.comp hΦ_cont).preimage_mem_nhds
        (eπ₁.open_target.mem_nhds (by simpa [hΦ_a₀] using h0_tgt))
    have hfst_cont : ContinuousAt (Prod.fst ∘ Φ) a₀ := continuousAt_fst.comp hΦ_cont
    have hinv_cont : ContinuousAt eπ₁.symm ((Prod.fst ∘ Φ) a₀) := by
      change ContinuousAt eπ₁.symm (Φ a₀).1
      rw [hΦ_a₀]
      exact eπ₁.continuousOn_invFun.continuousAt (eπ₁.open_target.mem_nhds h0_tgt)
    have hsymm_cont : ContinuousAt (eπ₁.symm ∘ Prod.fst ∘ Φ) a₀ := hinv_cont.comp hfst_cont
    have hsymm_a₀ : eπ₁.symm (Φ a₀).1 = b₀ := by
      rw [hΦ_a₀]; change eπ₁.symm 0 = b₀; rw [← hπ₁_b₀]
      exact eπ₁.left_inv (ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _)
    have h4 : ∀ᶠ a in 𝓝 a₀, eπ₁.symm (Φ a).1 ∈ Metric.ball b₀ δ₁ :=
      hsymm_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (by change eπ₁.symm (Φ a₀).1 ∈ _; rw [hsymm_a₀]; exact Metric.mem_ball_self hδ₁))
    have hπ_cont0 : ContinuousAt πB ((eπ₁.symm ∘ Prod.fst ∘ Φ) a₀) := by
      change ContinuousAt πB (eπ₁.symm (Φ a₀).1)
      rw [hsymm_a₀]
      exact (hπB_cd.contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδB))).continuousAt
    have h5 : ∀ᶠ a in 𝓝 a₀, πB (eπ₁.symm (Φ a).1) ∈ eΦ.source :=
      (hπ_cont0.comp hsymm_cont).preimage_mem_nhds
        (eΦ.open_source.mem_nhds (by
          change πB (eπ₁.symm (Φ a₀).1) ∈ eΦ.source
          rw [hsymm_a₀, hπB_b₀]
          exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _))
    filter_upwards [h1, h2, h3, h4, h5] with a ha1 ha2 ha3 ha4 ha5
    exact ⟨ha1, ha2, ha3, ha4, ha5⟩
  obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.mp hnhds_a₀
  let δ := min δ' δS
  have hδ : 0 < δ := lt_min hδ' hδS
  have hδ_le : δ ≤ δS := min_le_right _ _
  have hslice : ∀ a ∈ Metric.ball a₀ δ,
      (∀ f ∈ 𝔭, evS f a = 0) ↔ (∀ k : Fin c, evS (g k) a = 0) := by
    intro a ha
    refine ⟨fun hall k ↦ hall (g k) (hg_mem k), fun hgk f hf ↦ ?_⟩
    have ⟨ha_src, _, hΦ1_tgt, hw_ball, hπw_src⟩ :=
      hball' (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _))
    let w := eπ₁.symm (Φ a).1
    have hΦ_eq : Φ (πB w) = Φ a := by
      ext l
      · change π₁ w l = (Φ a).1 l
        exact congrFun (eπ₁.right_inv hΦ1_tgt) l
      · change evS (g l) (πB w) = evS (g l) a
        rw [← hπB_ev (g l) w hw_ball,
          show mk𝔭 (g l) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem l), hgk l]
        simpa using hevB_alg 0 w (Metric.ball_subset_ball hδ₁_le hw_ball)
    have ha_eq : πB w = a := eΦ.injOn hπw_src ha_src hΦ_eq
    rw [← ha_eq, ← hπB_ev f w hw_ball,
      show mk𝔭 f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    simpa using hevB_alg 0 w (Metric.ball_subset_ball hδ₁_le hw_ball)
  -- Step 8: Deduce `𝔭.height = c = d - r` using `submersive_add_relations` on each prefix `m ≤ c`!
  -- First show `𝔭.map (algebraMap S RS) = (Ideal.span (Set.range g)).map (algebraMap S RS)`:
  let J : Ideal S := Ideal.span (Set.range g)
  have hJ_le_𝔭 : J ≤ 𝔭 := by
    rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; exact hg_mem k
  have h𝔭_eq_J_RS : 𝔭.map (algebraMap S RS) = J.map (algebraMap S RS) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap]
      -- Apply `submersive_add_relations` for `m = c` to get `P_T` on `Localization.Away`,
      -- where `evT(f) = 0` near `a₀_free`, hence `f = 0` in `RT ≅ RS / J RS`!
      have hsub_c := submersive_add_relations P hdimP g G hG
        (fun k ↦ e_row (Sum.inr k)) (e_row.injective.comp Sum.inr_injective) φS
        (fun k ↦ by
          change φ (mk𝔭 (g k)) = 0
          rw [show mk𝔭 (g k) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem k), map_zero])
        (hprefix_det c le_rfl)
      obtain ⟨hφ_det_ne, hsm_T, _⟩ := hsub_c
      let mapAll : σ ⊕ Fin c → ι :=
        Sum.elim P.map (fun k ↦ splitVarP (Sum.inl (e_row (Sum.inr k))))
      let relAll : σ ⊕ Fin c → MvPolynomial ι (ULift.{u} ℂ) := Sum.elim P.relation G
      let h_det : S := MvPolynomial.aeval P.val
        (Matrix.of fun i j : σ ⊕ Fin c ↦ MvPolynomial.pderiv (mapAll i) (relAll j)).det
      let T := Localization.Away (Ideal.Quotient.mk J h_det)
      have hsm_T' : Algebra.IsStandardSmoothOfRelativeDimension (d - c) (ULift.{u} ℂ) T := hsm_T
      obtain ⟨ιT, σT, hfinσT, hfinιT, ⟨PT, hdimPT⟩⟩ := hsm_T'.out
      let : Fintype ιT := Fintype.ofFinite ιT
      let : Fintype σT := Fintype.ofFinite σT
      let φJ : (S ⧸ J) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
        Ideal.Quotient.liftₐ J φS (fun a ha ↦ by
          change φ (mk𝔭 a) = 0
          rw [show mk𝔭 a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hJ_le_𝔭 ha), map_zero])
      let φT : T →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
        IsLocalization.liftAlgHom (M := Submonoid.powers (Ideal.Quotient.mk J h_det)) (f := φJ)
          (by
            rintro ⟨_, n, rfl⟩
            change IsUnit (φJ (Ideal.Quotient.mk J h_det ^ n))
            rw [map_pow]
            exact (isUnit_iff_ne_zero.mpr hφ_det_ne).pow n)
      have hφT_mk : ∀ a : S, φT (algebraMap (S ⧸ J) T (Ideal.Quotient.mk J a)) = φS a := fun a ↦ by
        change IsLocalization.lift _ (algebraMap (S ⧸ J) T (Ideal.Quotient.mk J a)) = φS a
        rw [IsLocalization.lift_eq]
        exact Ideal.Quotient.liftₐ_apply J φS _ a
      obtain ⟨δT, _, _, evT, hδT, _, _, _, _, _, _,
        hevT_cd, hevT_0, hevT_add, hevT_mul, hevT_alg, _, _,
        _, hevT_vanish, _⟩ :=
        smooth_stalk_holomorphic_structure PT hdimPT φT
      let zT₀ : ιT → ℂ := fun a ↦ (φT (PT.val a)).down
      let aT₀ : Fin (d - c) → ℂ := ((submersiveSplitCLE PT hdimPT).symm zT₀).1
      -- Map `πT : (Fin (d - c) → ℂ) → (Fin d → ℂ)` into `V(J) ⊆ ball a₀ δ`:
      let toT : S →ₐ[ULift.{u} ℂ] T :=
        (IsScalarTower.toAlgHom (ULift.{u} ℂ) (S ⧸ J) T).comp (Ideal.Quotient.mkₐ (ULift.{u} ℂ) J)
      let πT : (Fin (d - c) → ℂ) → (Fin d → ℂ) :=
        fun w idx ↦ evT (toT (P.val (splitVarP (Sum.inl idx)))) w
      let ψT : (Fin (d - c) → ℂ) → (σ → ℂ) :=
        fun w j ↦ evT (toT (P.val (P.map j))) w
      have hπT_cd : ContDiffOn ℂ ω πT (Metric.ball aT₀ δT) := contDiffOn_pi.mpr fun _ ↦ hevT_cd _
      have hψT_cd : ContDiffOn ℂ ω ψT (Metric.ball aT₀ δT) := contDiffOn_pi.mpr fun _ ↦ hevT_cd _
      have hπT_0 : πT aT₀ = a₀ := by
        funext idx; dsimp only [πT]; rw [hevT_0]
        have h1 : φT (toT (P.val (splitVarP (Sum.inl idx)))) =
            φS (P.val (splitVarP (Sum.inl idx))) := hφT_mk _
        rw [h1]
        change z₀ (splitVarP (Sum.inl idx)) = a₀ idx
        have h2 := congrFun ((submersiveSplitCLE P hdimP).apply_symm_apply z₀)
          (splitVarP (Sum.inl idx))
        rw [← h2]
        change (submersiveSplitCLE P hdimP (a₀, b₀S)) (splitVarP (Sum.inl idx)) = a₀ idx
        simp [submersiveSplitCLE, splitVarP]
      have hψT_0 : ψT aT₀ = b₀S := by
        funext j; dsimp only [ψT]; rw [hevT_0]
        have h1 : φT (toT (P.val (P.map j))) = φS (P.val (P.map j)) := hφT_mk _
        rw [h1]
        change z₀ (P.map j) = b₀S j
        have h2 := congrFun ((submersiveSplitCLE P hdimP).apply_symm_apply z₀) (P.map j)
        rw [← h2]
        change (submersiveSplitCLE P hdimP (a₀, b₀S)) (P.map j) = b₀S j
        simp [submersiveSplitCLE]
      have hπT_cont : ContinuousAt πT aT₀ :=
        (hπT_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδT))).continuousAt
      have hψT_cont : ContinuousAt ψT aT₀ :=
        (hψT_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδT))).continuousAt
      have hnhdsT : ∀ᶠ w in 𝓝 aT₀,
          (πT w ∈ Metric.ball a₀ δ ∧ ψT w ∈ U₂S) ∧ w ∈ Metric.ball aT₀ δT := by
        have h1 : ∀ᶠ w in 𝓝 aT₀, πT w ∈ Metric.ball a₀ δ :=
          hπT_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (by rw [hπT_0]; exact Metric.mem_ball_self hδ))
        have h2 : ∀ᶠ w in 𝓝 aT₀, ψT w ∈ U₂S :=
          hψT_cont.preimage_mem_nhds (hU₂S_open.mem_nhds (by rw [hψT_0]; exact hb₀S_U₂))
        exact (h1.and h2).and (Metric.ball_mem_nhds aT₀ hδT)
      have hevT_poly : ∀ (q : MvPolynomial ι (ULift.{u} ℂ)) (w : Fin (d - c) → ℂ),
          w ∈ Metric.ball aT₀ δT →
          evT (toT (MvPolynomial.aeval P.val q)) w =
            evalMvPolyC.{u} (submersiveSplitCLE P hdimP (πT w, ψT w)) q := by
        intro q w hw
        induction q using MvPolynomial.induction_on with
        | C c0 =>
          rw [MvPolynomial.aeval_C, toT.commutes, evalMvPolyC_C]; exact hevT_alg c0 w hw
        | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add, map_add, map_add, hevT_add _ _ w hw, hp₁, hp₂]
        | mul_X p a hp =>
          rw [map_mul, MvPolynomial.aeval_X, map_mul, map_mul, evalMvPolyC_X,
            hevT_mul _ _ w hw, hp]
          congr 1
          rcases ha : splitVarP.symm a with k | j
          · have ha_eq : a = splitVarP (Sum.inl k) := by rw [← ha, splitVarP.apply_symm_apply]
            rw [ha_eq]
            change πT w k = (submersiveSplitCLE P hdimP (πT w, ψT w)) (splitVarP (Sum.inl k))
            simp [submersiveSplitCLE, splitVarP]
          · have ha_eq : a = P.map j := by
              rw [← splitSubmersiveVars_inr P hdimP j, ← ha, splitVarP.apply_symm_apply]
            rw [ha_eq]
            change ψT w j = (submersiveSplitCLE P hdimP (πT w, ψT w)) (P.map j)
            simp [submersiveSplitCLE]
      have hevT_f_zero : ∀ᶠ w in 𝓝 aT₀, evT (toT f) w = 0 := by
        filter_upwards [hnhdsT] with w ⟨⟨hπw, hψw⟩, hwT⟩
        have hπwS : πT w ∈ Metric.ball a₀ δS := Metric.ball_subset_ball hδ_le hπw
        have hψ_eq : ψT w = gS (πT w) := by
          rw [← hgS_iff (πT w) hπwS (ψT w) hψw]
          funext j
          change evalMvPolyC.{u} (submersiveSplitCLE P hdimP (πT w, ψT w)) (P.relation j) = 0
          rw [← hevT_poly (P.relation j) w hwT, P.aeval_val_relation j, map_zero]
          simpa using hevT_alg 0 w hwT
        have hevT_eq_evS : ∀ s : S, evT (toT s) w = evS s (πT w) := fun s ↦ by
          rw [← P.aeval_val_σ s, hevT_poly (P.σ s) w hwT, hψ_eq, hevS_poly (P.σ s) (πT w) hπwS]
        rw [hevT_eq_evS f]
        refine ((hslice (πT w) hπw).mpr ?_) f hf
        intro k
        rw [← hevT_eq_evS (g k)]
        have hgk0 : toT (g k) = 0 := by
          change algebraMap (S ⧸ J) T (Ideal.Quotient.mk J (g k)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show g k ∈ J from Ideal.subset_span ⟨k, rfl⟩),
            map_zero]
        rw [hgk0]
        simpa using hevT_alg 0 w hwT
      have : (RingHom.ker φT.toRingHom).IsPrime := RingHom.ker_isPrime φT.toRingHom
      let RT := Localization.AtPrime (RingHom.ker φT.toRingHom)
      have htoT_zero : algebraMap T RT (toT f) = 0 := hevT_vanish (toT f) hevT_f_zero
      -- Pull `algebraMap T RT (toT f) = 0` back to `algebraMap S RS f ∈ J.map (algebraMap S RS)`:
      rw [IsLocalization.map_eq_zero_iff (RingHom.ker φT.toRingHom).primeCompl RT] at htoT_zero
      obtain ⟨⟨yT, hyT⟩, hyT_eq⟩ := htoT_zero
      obtain ⟨⟨qJ, ⟨_, n, rfl⟩⟩, hqy⟩ :=
        IsLocalization.surj (Submonoid.powers (Ideal.Quotient.mk J h_det)) yT
      obtain ⟨sT, rfl⟩ := Ideal.Quotient.mk_surjective qJ
      have hsT_ne : φS sT ≠ 0 := by
        intro hs0
        apply hyT
        have hmul := congrArg φT hqy
        rw [map_mul] at hmul
        have hq0 : φT (algebraMap (S ⧸ J) T (Ideal.Quotient.mk J sT)) = 0 := by
          rw [hφT_mk sT, hs0]
        have hd_ne : φT (algebraMap (S ⧸ J) T (Ideal.Quotient.mk J h_det ^ n)) ≠ 0 := by
          rw [map_pow, map_pow, hφT_mk h_det]
          exact pow_ne_zero n hφ_det_ne
        rw [hq0] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right hd_ne
      have hmul0 : algebraMap (S ⧸ J) T (Ideal.Quotient.mk J (sT * f)) = 0 := by
        have h1 : algebraMap (S ⧸ J) T (Ideal.Quotient.mk J (sT * f)) =
            (yT * algebraMap (S ⧸ J) T (Ideal.Quotient.mk J h_det ^ n)) * toT f := by
          rw [hqy, map_mul, map_mul]; rfl
        rw [h1, mul_comm yT, mul_assoc, hyT_eq, mul_zero]
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk J h_det)) T] at hmul0
      obtain ⟨⟨_, m_exp, rfl⟩, hm0⟩ := hmul0
      have hprod_J : h_det ^ m_exp * (sT * f) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
        exact hm0
      have hunit_prod : IsUnit (algebraMap S RS (h_det ^ m_exp * sT)) := by
        rw [map_mul, map_pow]
        exact ((IsLocalization.map_units RS (⟨h_det, hφ_det_ne⟩ : 𝔪S.primeCompl)).pow m_exp).mul
          (IsLocalization.map_units RS (⟨sT, hsT_ne⟩ : 𝔪S.primeCompl))
      have hmem_map : algebraMap S RS (h_det ^ m_exp * sT) * algebraMap S RS f ∈
          J.map (algebraMap S RS) := by
        rw [← map_mul, mul_assoc]
        exact Ideal.mem_map_of_mem _ hprod_J
      obtain ⟨u, hu⟩ := hunit_prod
      have hf_eq : algebraMap S RS f = (u⁻¹ : RSˣ) * (algebraMap S RS (h_det ^ m_exp * sT) *
          algebraMap S RS f) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hf_eq]
      exact Ideal.mul_mem_left _ _ hmem_map
    · exact Ideal.map_mono hJ_le_𝔭
  -- Step 9: Compute `𝔭.height = c` via the strict prime chain `J_0 < J_1 < ... < J_c = 𝔭 RS`!
  let Jm : (m : ℕ) → m ≤ c → Ideal RS := fun m hm ↦
    (Ideal.span (Set.range fun j : Fin m ↦
      g ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)).map (algebraMap S RS)
  have hJm_prime : ∀ (m : ℕ) (hm : m ≤ c), (Jm m hm).IsPrime := by
    intro m hm
    let gM : Fin m → S := fun j ↦ g ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    let GM : Fin m → MvPolynomial ι (ULift.{u} ℂ) := fun j ↦ G ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    let idxM : Fin m → Fin d := fun j ↦ e_row (Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
    have hidxM : Function.Injective idxM := fun j₁ j₂ h ↦ by
      have h1 : (⟨j₁.val, lt_of_lt_of_le j₁.isLt hm⟩ : Fin c) =
          ⟨j₂.val, lt_of_lt_of_le j₂.isLt hm⟩ := Sum.inr.inj (e_row.injective h)
      exact Fin.ext (congrArg (Fin.val (n := c)) h1)
    have hsub := submersive_add_relations P hdimP gM GM (fun j ↦ hG _) idxM hidxM φS
      (fun j ↦ by
        change φ (mk𝔭 (gM j)) = 0
        rw [show mk𝔭 (gM j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem _), map_zero])
      (hprefix_det m hm)
    exact hsub.2.2
  have hJm_strict : ∀ (m : ℕ) (hm : m + 1 ≤ c), Jm m (Nat.le_of_succ_le hm) < Jm (m + 1) hm := by
    intro m hm
    let emb : Fin m → Fin c := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩
    have hle : Jm m (Nat.le_of_succ_le hm) ≤ Jm (m + 1) hm := by
      refine Ideal.map_mono (Ideal.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, rfl⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hgm_in : algebraMap S RS (g ⟨m, hm⟩) ∈ Jm m (Nat.le_of_succ_le hm) := by
      rw [heq]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩)
    rw [IsLocalization.mem_map_algebraMap_iff 𝔪S.primeCompl RS] at hgm_in
    obtain ⟨⟨⟨x, hx_span⟩, ⟨t, ht⟩⟩, hxt⟩ := hgm_in
    have hx_ev : ∃ (coeff : Fin m → S), x = ∑ j : Fin m, coeff j * g (emb j) := by
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁, h₂]⟩)
        (fun a _ _ ⟨c₁, h₁⟩ ↦ ⟨fun j ↦ a * c₁ j, by
          simp only [smul_eq_mul, h₁, Finset.mul_sum, mul_assoc]⟩) hx_span
      rcases hy with ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by
        rw [Finset.sum_eq_single j]
        · simp [emb]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim⟩
    obtain ⟨coeff, rfl⟩ := hx_ev
    let sumG : S := ∑ j : Fin m, coeff j * g (emb j)
    let diffG : S := t * g ⟨m, hm⟩ - sumG
    have hdiff_zero : algebraMap S RS diffG = 0 := by
      dsimp only [diffG, sumG]
      rw [map_sub, map_mul, mul_comm, ← hxt, sub_self]
    rw [IsLocalization.map_eq_zero_iff 𝔪S.primeCompl RS] at hdiff_zero
    obtain ⟨⟨u, hu⟩, hu_eq⟩ := hdiff_zero
    have hev_lin : ∀ a ∈ Metric.ball a₀ δS, evS (u * diffG) a = 0 := fun a ha ↦ by
      rw [hu_eq]
      simpa using hevS_alg 0 a ha
    have hhas0 : HasFDerivAt (evS (u * diffG)) 0 a₀ :=
      (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) a₀).congr_of_eventuallyEq (by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha; exact hev_lin a ha)
    have hhas_calc : HasFDerivAt (evS (u * diffG))
        ((φS u).down • ((φS t).down • vLin ⟨m, hm⟩ -
          ∑ j : Fin m, (φS (coeff j)).down • vLin (emb j))) a₀ := by
      have hgk0 : ∀ k : Fin c, evS (g k) a₀ = 0 := fun k ↦ by
        rw [hevS_a₀]
        have h0 : φS (g k) = 0 := by
          change φ (mk𝔭 (g k)) = 0
          rw [show mk𝔭 (g k) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem k), map_zero]
        exact congrArg ULift.down h0
      have hterm : ∀ (s : S) (k : Fin c),
          HasFDerivAt (evS (s * g k)) ((φS s).down • vLin k) a₀ := fun s k ↦ by
        have hev : evS (s * g k) =ᶠ[𝓝 a₀] fun a ↦ evS s a * evS (g k) a := by
          filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha; exact hevS_mul s (g k) a ha
        have hs_has : HasFDerivAt (evS s) (fderiv ℂ (evS s) a₀) a₀ :=
          ((hevS_cd s).contDiffAt (Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self hδS))).differentiableAt (by simp) |>.hasFDerivAt
        have hpr := hs_has.mul (hg_has k)
        rw [hgk0 k, hevS_a₀, zero_smul, add_zero] at hpr
        exact hpr.congr_of_eventuallyEq hev
      have hsum_ev : ∀ (F : Finset (Fin m)) (f : Fin m → S) (a : Fin d → ℂ),
          a ∈ Metric.ball a₀ δS → evS (∑ j ∈ F, f j) a = ∑ j ∈ F, evS (f j) a := by
        intro F f a ha
        induction F using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; simpa using hevS_alg 0 a ha
        | insert x F hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hevS_add _ _ a ha, ih]
      have hsum_has : HasFDerivAt (evS sumG)
          (∑ j : Fin m, (φS (coeff j)).down • vLin (emb j)) a₀ := by
        have h1 : HasFDerivAt (fun a ↦ ∑ j : Fin m, evS (coeff j * g (emb j)) a)
            (∑ j : Fin m, (φS (coeff j)).down • vLin (emb j)) a₀ :=
          HasFDerivAt.fun_sum fun j _ ↦ hterm (coeff j) (emb j)
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
        exact hsum_ev Finset.univ _ a ha
      have hsub_has : HasFDerivAt (evS diffG)
          ((φS t).down • vLin ⟨m, hm⟩ -
            ∑ j : Fin m, (φS (coeff j)).down • vLin (emb j)) a₀ := by
        have hev : evS diffG =ᶠ[𝓝 a₀] fun a ↦ evS (t * g ⟨m, hm⟩) a - evS sumG a := by
          filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha
          have h2 := hevS_add diffG sumG a ha
          rw [show diffG + sumG = t * g ⟨m, hm⟩ from sub_add_cancel _ _] at h2
          exact eq_sub_of_add_eq h2.symm
        exact ((hterm t ⟨m, hm⟩).fun_sub hsum_has).congr_of_eventuallyEq hev
      have hsub0 : evS diffG a₀ = 0 := by
        rw [hevS_a₀]
        have h0 : φS diffG = 0 := by
          dsimp only [diffG, sumG]
          rw [map_sub, map_mul, map_sum]
          have hg0 : ∀ k : Fin c, φS (g k) = 0 := fun k ↦ by
            change φ (mk𝔭 (g k)) = 0
            rw [show mk𝔭 (g k) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem k), map_zero]
          simp [hg0]
        exact congrArg ULift.down h0
      have hu_has : HasFDerivAt (evS u) (fderiv ℂ (evS u) a₀) a₀ :=
        ((hevS_cd u).contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hδS))).differentiableAt (by simp) |>.hasFDerivAt
      have hev_u : evS (u * diffG) =ᶠ[𝓝 a₀] fun a ↦ evS u a * evS diffG a := by
        filter_upwards [Metric.ball_mem_nhds a₀ hδS] with a ha; exact hevS_mul _ _ a ha
      have hpr := hu_has.mul hsub_has
      rw [hsub0, hevS_a₀, zero_smul, add_zero] at hpr
      exact hpr.congr_of_eventuallyEq hev_u
    have heq_f := hhas_calc.unique hhas0
    have heval := congrArg (fun f ↦ f (Pi.single (e_row (Sum.inr ⟨m, hm⟩)) (1 : ℂ))) heq_f
    have hv_apply : ∀ (k₁ k₂ : Fin c),
        vLin k₁ (Pi.single (e_row (Sum.inr k₂)) (1 : ℂ)) = if k₁ = k₂ then 1 else 0 := by
      intro k₁ k₂
      simp only [vLin, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (e_row (Sum.inr k₂))]
      · simp [coeffV]
      · intro idx _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp only [smul_apply, sub_apply,
      FunLike.coe_sum, Finset.sum_apply, zero_apply,
      hv_apply, smul_eq_mul] at heval
    have hsum0 : ∑ j : Fin m, (φS (coeff j)).down *
        (if emb j = ⟨m, hm⟩ then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : emb j ≠ ⟨m, hm⟩ := fun h ↦ (Nat.ne_of_lt j.isLt) (congrArg Fin.val h)
      simp [hne]
    simp only [↓reduceIte, mul_one, hsum0, sub_zero] at heval
    have hu_ne : (φS u).down ≠ 0 := fun h ↦ hu (ULift.ext h)
    have ht_ne : (φS t).down ≠ 0 := fun h ↦ ht (ULift.ext h)
    exact mul_ne_zero hu_ne ht_ne heval
  have hge_c : ∀ (m : ℕ) (hm : m ≤ c), (m : ℕ∞) ≤ (Jm m hm).height := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have : (Jm m (Nat.le_of_succ_le hm)).IsPrime := hJm_prime m (Nat.le_of_succ_le hm)
      have : (Jm (m + 1) hm).IsPrime := hJm_prime (m + 1) hm
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (hJm_strict m hm)
      have h2 := ih (Nat.le_of_succ_le hm)
      calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by simp
        _ ≤ (Jm m (Nat.le_of_succ_le hm)).height + 1 := by gcongr
        _ ≤ (Jm (m + 1) hm).height := h1
  have hJc_eq : Jm c le_rfl = 𝔭.map (algebraMap S RS) := by
    rw [h𝔭_eq_J_RS]
  have hheight_ge : (c : ℕ∞) ≤ (𝔭.map (algebraMap S RS)).height := by
    rw [← hJc_eq]
    exact hge_c c le_rfl
  have hheight_le : (𝔭.map (algebraMap S RS)).height ≤ c := by
    have : IsNoetherianRing S :=
      have : Algebra.FiniteType (ULift.{u} ℂ) S := P.toPresentation.finiteType
      Algebra.FiniteType.isNoetherianRing (ULift.{u} ℂ) S
    have : IsNoetherianRing RS := IsLocalization.isNoetherianRing 𝔪S.primeCompl RS inferInstance
    have hne_top : 𝔭.map (algebraMap S RS) ≠ ⊤ := by
      rw [← hJc_eq]
      exact (hJm_prime c le_rfl).ne_top
    have hkrull := Ideal.height_le_spanRank_toENat (𝔭.map (algebraMap S RS)) hne_top
    have hspan_le : (𝔭.map (algebraMap S RS)).spanRank ≤ (c : Cardinal) := by
      rw [h𝔭_eq_J_RS, show J.map (algebraMap S RS) =
          Ideal.span (Set.range fun k : Fin c ↦ algebraMap S RS (g k)) from by
        dsimp only [J]
        rw [Ideal.map_span, ← Set.range_comp]; rfl]
      exact (Submodule.spanRank_span_le_card _).trans
        (by simpa using Cardinal.mk_range_le_lift (f := fun k : Fin c ↦ algebraMap S RS (g k)))
    calc (𝔭.map (algebraMap S RS)).height
        ≤ (𝔭.map (algebraMap S RS)).spanRank.toENat := hkrull
      _ ≤ (c : Cardinal).toENat := OrderHomClass.mono Cardinal.toENat hspan_le
      _ = (c : ℕ∞) := by simp
  have h𝔭_le_𝔪S : 𝔭 ≤ 𝔪S := fun a ha ↦ by
    change φ (mk𝔭 a) = 0
    rw [show mk𝔭 a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have h𝔭_disj : Disjoint (𝔪S.primeCompl : Set S) (𝔭 : Set S) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ ha (h𝔭_le_𝔪S hb)
  have h𝔭_height : 𝔭.height = (c : ℕ∞) := by
    rw [← IsLocalization.height_map_of_disjoint (M := 𝔪S.primeCompl) (S := RS) 𝔭 h𝔭_disj]
    exact le_antisymm hheight_le hheight_ge
  refine ⟨hrd, h𝔭_height, δ, U₂S, gS, evS, e_row, g, LΦ, hδ, hU₂S_open, hb₀S_U₂, hgS_a₀,
    hgS_cd.mono (Metric.ball_subset_ball hδ_le),
    fun a ha ↦ hgS_in a (Metric.ball_subset_ball hδ_le ha),
    fun a ha v hv ↦ hgS_iff a (Metric.ball_subset_ball hδ_le ha) v hv,
    fun s ↦ (hevS_cd s).mono (Metric.ball_subset_ball hδ_le),
    fun q a ha ↦ hevS_poly q a (Metric.ball_subset_ball hδ_le ha),
    hg_mem, hΦ_has', hslice⟩

-- === SECTION 2C: Exact Dimension Theorem (`r = d - p`) and Holomorphic Submanifold Charts ===

/-- On any affine open `U` containing `η`, the vanishing ideal sheaf `(subvarietyIdeal η).ideal U`
equals the prime ideal `U.property.primeIdealOf ⟨η, hη⟩`. -/
lemma subvarietyIdeal_ideal_eq_primeIdealOf {X : Scheme.{u}} (η : X) (U : X.affineOpens)
    (hη : η ∈ U.val) :
    (subvarietyIdeal η).ideal U = (U.property.primeIdealOf ⟨η, hη⟩).asIdeal := by
  ext f
  change f ∈ (Scheme.IdealSheafData.vanishingIdeal (subvarietyClosed η)).ideal U ↔ _
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  simp only [PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro h
    refine h (U.property.primeIdealOf ⟨η, hη⟩) ?_
    change U.property.fromSpec (U.property.primeIdealOf ⟨η, hη⟩) ∈ closure {η}
    rw [U.property.fromSpec_primeIdealOf]
    exact subset_closure (Set.mem_singleton η)
  · intro hf q hq
    have hq_cl : U.property.fromSpec q ∈ closure {η} := hq
    have hspecX : U.property.fromSpec (U.property.primeIdealOf ⟨η, hη⟩) ⤳
        U.property.fromSpec q := by
      rw [U.property.fromSpec_primeIdealOf]
      exact specializes_iff_mem_closure.mpr hq_cl
    have hspecS : U.property.primeIdealOf ⟨η, hη⟩ ⤳ q := by
      have : IsOpenImmersion U.property.fromSpec :=
        inferInstanceAs (IsOpenImmersion (U.property.isoSpec.inv ≫ U.val.ι))
      exact (U.property.fromSpec.isOpenEmbedding.isInducing.specializes_iff).mp hspecX
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hspecS hf

/-- On any affine open `U` containing `η`, `((subvarietyIdeal η).ideal U).height = coheight η`. -/
lemma subvarietyIdeal_height_eq_coheight {X : Scheme.{u}} (η : X) (U : X.affineOpens)
    (hη : η ∈ U.val) :
    ((subvarietyIdeal η).ideal U).height = Order.coheight η := by
  rw [subvarietyIdeal_ideal_eq_primeIdealOf η U hη]
  have : IsOpenImmersion U.property.fromSpec :=
    inferInstanceAs (IsOpenImmersion (U.property.isoSpec.inv ≫ U.val.ι))
  let q : Spec Γ(X, U.val) := U.property.primeIdealOf ⟨η, hη⟩
  have h0 := idealHeight_eq_coheight Γ(X, U.val) q
  have h1 := coheight_eq_of_isOpenImmersion (x := q) U.property.fromSpec
  rw [h0, ← h1]
  change Order.coheight (U.property.fromSpec (U.property.primeIdealOf ⟨η, hη⟩)) = Order.coheight η
  rw [U.property.fromSpec_primeIdealOf]

/-- General holomorphic transition compatibility between ANY two `SmoothProjectiveChartData` for
the same projective embedding `e`. -/
lemma smoothProjectiveChartData_transition_contDiffOn {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    {e : ProjectiveEmbedding toSpecC} {x₁ x₂ : ComplexPoints toSpecC}
    (C₁ : SmoothProjectiveChartData d e x₁) (C₂ : SmoothProjectiveChartData d e x₂) :
    ContDiffOn ℂ ω (C₁.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph)
      (C₁.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph).source := by
  let N := e.ambientDim
  let ch₁ := projSpaceOpenChart.{u} N C₁.datum.chartIdx
  let ch₂ := projSpaceOpenChart.{u} N C₂.datum.chartIdx
  let e_map := ComplexPoints.map e.hom e.comm
  let tr : (Fin N → ℂ) → (Fin N → ℂ) := ch₁.symm.trans ch₂
  let g₁ : (Fin d → ℂ) → (Fin N → ℂ) :=
    fun w ↦ C₁.datum.Q (C₁.datum.splitCLE (w, C₁.ψ w))
  let g₂ : (Fin N → ℂ) → (Fin d → ℂ) :=
    fun v ↦ (C₂.datum.splitCLE.symm (C₂.datum.R v)).1
  have hopen := (C₁.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph).open_source
  intro w hw
  have hw₁ : w ∈ C₁.U₁ := hw.1
  let y : ComplexPoints toSpecC := C₁.toOpenPartialHomeomorph.symm w
  have hy₂ : y ∈ C₂.chartSource := hw.2
  have hy₁ : y ∈ C₁.chartSource := C₁.toOpenPartialHomeomorph.map_target hw₁
  have hch₁_mem : e_map y ∈ ch₁.source := ((C₁.datum.mem_U₀_iff y).mp hy₁.1).1
  have hch₂_mem : e_map y ∈ ch₂.source := ((C₂.datum.mem_U₀_iff y).mp hy₂.1).1
  have hg₁_eq : g₁ w = ch₁ (e_map y) := (C₁.chart_symm_eq_Q hw₁).symm
  have htr_src : g₁ w ∈ (ch₁.symm.trans ch₂).source := by
    refine ⟨Set.mem_univ _, ?_⟩
    change ch₁.symm (g₁ w) ∈ ch₂.source
    rw [hg₁_eq, ch₁.left_inv hch₁_mem]
    exact hch₂_mem
  have htr_eq : tr (g₁ w) = ch₂ (e_map y) := by
    change ch₂ (ch₁.symm (g₁ w)) = ch₂ (e_map y)
    rw [hg₁_eq, ch₁.left_inv hch₁_mem]
  have hH₂_ne : evalMvPolyC.{u} (tr (g₁ w)) C₂.datum.H ≠ 0 := by
    rw [htr_eq]
    exact ((C₂.datum.mem_U₀_iff y).mp hy₂.1).2
  have hg₁_cd : ContDiffAt ℂ ω g₁ w :=
    C₁.datum.contDiff_Q.contDiffAt.comp w <|
      C₁.datum.splitCLE.contDiff.contDiffAt.comp w <|
        contDiffAt_id.prodMk (C₁.hψ_contDiff.contDiffAt (C₁.hU₁_open.mem_nhds hw₁))
  have htr_cd : ContDiffAt ℂ ω tr (g₁ w) :=
    (projSpaceOpenChart_transition_contDiffOn.{u}
      C₁.datum.chartIdx C₂.datum.chartIdx).contDiffAt
      ((ch₁.symm.trans ch₂).open_source.mem_nhds htr_src)
  have hg₂_cd : ContDiffAt ℂ ω g₂ (tr (g₁ w)) :=
    contDiffAt_fst.comp _ <|
      C₂.datum.splitCLE.symm.contDiff.contDiffAt.comp _ <|
        C₂.datum.contDiffOn_R.contDiffAt (C₂.datum.isOpen_evalH_ne_zero.mem_nhds hH₂_ne)
  have hcomp_cd : ContDiffAt ℂ ω (g₂ ∘ tr ∘ g₁) w :=
    hg₂_cd.comp w (htr_cd.comp w hg₁_cd)
  have hev : (fun t ↦ (C₁.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph) t) =ᶠ[𝓝 w]
      (g₂ ∘ tr ∘ g₁) := by
    filter_upwards [hopen.mem_nhds hw] with t ht
    have ht₁ : t ∈ C₁.U₁ := ht.1
    have hty₁ : C₁.toOpenPartialHomeomorph.symm t ∈ C₁.chartSource :=
      C₁.toOpenPartialHomeomorph.map_target ht₁
    have hch₁_t : e_map (C₁.toOpenPartialHomeomorph.symm t) ∈ ch₁.source :=
      ((C₁.datum.mem_U₀_iff _).mp hty₁.1).1
    have hg₁_t : g₁ t = ch₁ (e_map (C₁.toOpenPartialHomeomorph.symm t)) :=
      (C₁.chart_symm_eq_Q ht₁).symm
    change g₂ (ch₂ (e_map (C₁.toOpenPartialHomeomorph.symm t))) = g₂ (ch₂ (ch₁.symm (g₁ t)))
    rw [hg₁_t, ch₁.left_inv hch₁_t]
  exact (hcomp_cd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Holomorphic Submanifold Chart** around a smooth point `z ∈ Z_reg(ℂ)` of an irreducible
subvariety `Z = closure {η}` of codimension `p` in a smooth projective `d`-dimensional variety:
provides a biholomorphic `OpenPartialHomeomorph` onto a product of open Euclidean balls
`B₁ × B₂ ⊆ ℂ^{d-p} × ℂ^p` sending `z` to `(0, 0)`, avoiding `Z_sing(ℂ)`, and slicing `Z(ℂ)`
precisely as `B₁ × {0}`. -/
structure HolomorphicSubmanifoldChart {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (z : ComplexPoints toSpecC) where
  toOpenPartialHomeomorph :
    OpenPartialHomeomorph (ComplexPoints toSpecC) ((Fin (d - p) → ℂ) × (Fin p → ℂ))
  r₁ : ℝ
  r₂ : ℝ
  hr₁ : 0 < r₁
  hr₂ : 0 < r₂
  target_eq : toOpenPartialHomeomorph.target =
    Metric.ball (0 : Fin (d - p) → ℂ) r₁ ×ˢ Metric.ball (0 : Fin p → ℂ) r₂
  mem_source : z ∈ toOpenPartialHomeomorph.source
  map_base : toOpenPartialHomeomorph z = (0, 0)
  disjoint_sing :
    Disjoint toOpenPartialHomeomorph.source (subvarietySingComplexPoints (toSpecC := toSpecC) η)
  mem_subvariety_iff : ∀ y ∈ toOpenPartialHomeomorph.source,
    y ∈ subvarietyComplexPoints toSpecC η ↔ (toOpenPartialHomeomorph y).2 = 0
  contMDiffOn_toFun :
    @ContMDiffOn ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ))
      (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
      ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _ _ ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _
      (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) _ _ _
      ω toOpenPartialHomeomorph toOpenPartialHomeomorph.source
  contMDiffOn_invFun :
    @ContMDiffOn ℂ _ ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _ _ ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _
      (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) _ _ _
      (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ))
      (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
      ω toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target

/-- Helper: Build a `SmoothProjectiveAffineDatum d e x` on a principal open `U₂ = X.basicOpen h_sec`
of `W = e⁻¹(D₊(X_i))` whenever `sectionComplexAlg toSpecC U₂` is standard smooth of relative
dimension `d`. -/
private def smoothProjectiveAffineDatumOfBasicOpen {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    (e : ProjectiveEmbedding toSpecC) (x : ComplexPoints toSpecC)
    (i : Fin (e.ambientDim + 1)) (h_sec : Γ(X, e.hom ⁻¹ᵁ projBasicOpen.{u} e.ambientDim i))
    (hxU₂ : x.toSchemePoint ∈ X.basicOpen h_sec)
    (hsmU₂ : @Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, X.basicOpen h_sec)
      _ _ (sectionComplexAlg toSpecC (X.basicOpen h_sec))) :
    SmoothProjectiveAffineDatum d e x := by
  classical
  let N := e.ambientDim
  let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
  let W : X.Opens := e.hom ⁻¹ᵁ Ui
  have hW_aff : IsAffineOpen W := hUi_aff.preimage e.hom
  let U₀ : X.Opens := X.basicOpen h_sec
  have hU₀_aff : IsAffineOpen U₀ := hW_aff.basicOpen h_sec
  have hU₀_le_W : U₀ ≤ W := X.basicOpen_le h_sec
  letI : Algebra (ULift.{u} ℂ) Γ(X, U₀) := sectionComplexAlg toSpecC U₀
  have hpresEx := hsmU₂.out
  let ι : Type := hpresEx.choose
  let σ : Type := hpresEx.choose_spec.choose
  letI : Finite σ := hpresEx.choose_spec.choose_spec.choose
  letI : Finite ι := hpresEx.choose_spec.choose_spec.choose_spec.choose
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype σ := Fintype.ofFinite σ
  let P : Algebra.SubmersivePresentation (ULift.{u} ℂ) Γ(X, U₀) ι σ :=
    hpresEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hdim : P.dimension = d :=
    hpresEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
    (mem_projGrading_X N i) Nat.zero_lt_one
  let ρW : HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) →+* Γ(X, W) :=
    (eUi.hom ≫ e.hom.app Ui).hom
  let πW : MvPolynomial (Fin N) (ULift.{u} ℂ) →+* Γ(X, W) :=
    ρW.comp (polyNToAwayEquiv.{u} N i).toRingHom
  have hπW_surj : Function.Surjective πW :=
    ((e.hom.app_surjective Ui hUi_aff).comp (ConcreteCategory.bijective_of_isIso eUi.hom).2).comp
      (polyNToAwayEquiv.{u} N i).surjective
  let res : Γ(X, W) →+* Γ(X, U₀) := (X.presheaf.map (homOfLE hU₀_le_W).op).hom
  have hH_ex := hπW_surj h_sec
  let H : MvPolynomial (Fin N) (ULift.{u} ℂ) := hH_ex.choose
  have hH : πW H = h_sec := hH_ex.choose_spec
  let Qpoly : Fin N → MvPolynomial ι (ULift.{u} ℂ) :=
    fun k ↦ P.σ (res (πW (MvPolynomial.X k)))
  haveI : IsLocalization.Away h_sec Γ(X, U₀) := hW_aff.isLocalization_basicOpen h_sec
  have hfrac : ∀ a : ι, ∃ (b : Γ(X, W)) (m : ℕ),
      P.val a * res (h_sec ^ m) = res b := by
    intro a
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hspec⟩ :=
      IsLocalization.surj (Submonoid.powers h_sec) (P.val a)
    exact ⟨b, m, hspec⟩
  let Rexp : ι → ℕ := fun a ↦ (hfrac a).choose_spec.choose
  let Rnum : ι → MvPolynomial (Fin N) (ULift.{u} ℂ) :=
    fun a ↦ (hπW_surj (hfrac a).choose).choose
  have hRspec : ∀ a : ι,
      P.val a * res (πW (H ^ Rexp a)) = res (πW (Rnum a)) := by
    intro a
    rw [map_pow, hH, (hπW_surj (hfrac a).choose).choose_spec]
    exact (hfrac a).choose_spec.choose_spec
  have hπW_eval : ∀ (y : ComplexPoints toSpecC) (hyW : y.toSchemePoint ∈ W)
      (p : MvPolynomial (Fin N) (ULift.{u} ℂ)),
      (complexPointEval y W hyW (πW p)).down =
        evalMvPolyC.{u}
          (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y)) p := by
    intro y hyW p
    have hyW' : y.toSchemePoint ∈ e.hom ⁻¹ᵁ projBasicOpen.{u} N i := hyW
    have hyW'' : (ComplexPoints.map e.hom e.comm y).toSchemePoint ∈
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := hyW
    have hhom : ULift.ringEquiv.toRingHom.comp ((complexPointEval y W hyW).comp πW) =
        evalMvPolyC.{u} (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, evalMvPolyC_C]
        change (complexPointEval y W hyW
          (ρW (polyNToAwayEquiv.{u} N i (MvPolynomial.C c)))).down = c.down
        rw [polyNToAwayEquiv_C, ← complexPointEval_pullback_projChart y N i e.hom e.comm hyW']
        change (projPointChartRingHom (ComplexPoints.map e.hom e.comm y) i hyW''
          (complexToAwayHom.{u} N i c)).down = c.down
        dsimp only [complexToAwayHom, RingHom.coe_comp, Function.comp_apply]
        rw [projPointChartRingHom_fromZero]
        change ((degZeroRingEquiv.{u} N).symm (degZeroRingEquiv.{u} N c)).down = c.down
        rw [(degZeroRingEquiv.{u} N).symm_apply_apply]
      · intro k
        simp only [RingHom.coe_comp, Function.comp_apply, evalMvPolyC_X]
        change (complexPointEval y W hyW
          (ρW (polyNToAwayEquiv.{u} N i (MvPolynomial.X k)))).down =
          projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y) k
        rw [polyNToAwayEquiv_X, ← complexPointEval_pullback_projChart y N i e.hom e.comm hyW']
        have hy_src : ComplexPoints.map e.hom e.comm y ∈ projChartSet.{u} N i := hyW''
        change (projPointChartRingHom (ComplexPoints.map e.hom e.comm y) i hyW''
          (coordRatio.{u} N i (i.succAbove k))).down =
          projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y) k
        rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
        rfl
    exact RingHom.congr_fun hhom p
  refine
    { chartIdx := i
      U₀ := U₀
      hU₀_aff := hU₀_aff
      hU₀_le_W := hU₀_le_W
      hxU₀ := hxU₂
      ι := ι
      σ := σ
      pres := P
      hdim := hdim
      H := H
      Qpoly := Qpoly
      Rnum := Rnum
      Rexp := Rexp
      mem_U₀_iff := fun y ↦ ?_
      chart_eq_Q := fun y hy k ↦ ?_
      coord_eq_R := fun y hy a ↦ ?_ }
  · constructor
    · intro hyU₀
      have hyW : y.toSchemePoint ∈ W := hU₀_le_W hyU₀
      refine ⟨hyW, ?_⟩
      rw [← hπW_eval y hyW H, hH]
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero y hyW h_sec).mp hyU₀
      exact fun h0 ↦ hne (ULift.ext h0)
    · rintro ⟨hyW, hHne⟩
      rw [mem_basicOpen_iff_complexPointEval_ne_zero y hyW h_sec]
      intro h0; apply hHne; rw [← hπW_eval y hyW H, hH, h0]; rfl
  · have hyW : y.toSchemePoint ∈ W := hU₀_le_W hy
    have h1 : evalMvPolyC.{u} (fun a ↦ (complexPointEval y U₀ hy (P.val a)).down) (Qpoly k) =
        (complexPointEval y U₀ hy (res (πW (MvPolynomial.X k)))).down := by
      rw [show (fun a ↦ (complexPointEval y U₀ hy (P.val a)).down) =
            fun a ↦ (complexPointEvalAlgHom y U₀ hy (P.val a)).down from rfl,
        evalMvPolyC_of_algHom P (complexPointEvalAlgHom y U₀ hy)]
      change (complexPointEval y U₀ hy (MvPolynomial.aeval P.val (P.σ _))).down = _
      rw [P.aeval_val_σ]
    rw [h1, complexPointEval_res y hU₀_le_W hy, hπW_eval y hyW (MvPolynomial.X k), evalMvPolyC_X]
  · have hyW : y.toSchemePoint ∈ W := hU₀_le_W hy
    have hHne : evalMvPolyC.{u}
        (projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y)) H ≠ 0 := by
      rw [← hπW_eval y hyW H, hH]
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero y hyW h_sec).mp hy
      exact fun h0 ↦ hne (ULift.ext h0)
    have hev := congrArg (fun t ↦ (complexPointEval y U₀ hy t).down) (hRspec a)
    dsimp only [res] at hev
    simp only [map_mul, complexPointEval_res y hU₀_le_W hy] at hev
    change (complexPointEval y U₀ hy (P.val a)).down *
        (complexPointEval y W hyW (πW (H ^ Rexp a))).down =
      (complexPointEval y W hyW (πW (Rnum a))).down at hev
    rw [hπW_eval y hyW (H ^ Rexp a), hπW_eval y hyW (Rnum a), map_pow] at hev
    exact eq_div_of_mul_eq (pow_ne_zero (Rexp a) hHne) hev

private lemma scheme_appLE_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ =
      (f ≫ g).appLE U W (e₂.trans (fun _ hx ↦ e₁ hx)) := by
  rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
    Scheme.Hom.appLE, ← Category.assoc, ← Scheme.Hom.comp_app]
  rfl

/-- Core local complete intersection & codimension identity at ANY `ℂ`-point `z ∈ Z_reg(ℂ)` lying
in a standard-smooth affine open `V_Z` of `subvarietyScheme η` of relative dimension `r`:
proves `r ≤ d`, `Order.coheight η = ((d - r : ℕ) : ℕ∞)`, and constructs a
`HolomorphicSubmanifoldChart d (d - r) toSpecC η z`. -/
private lemma subvariety_local_codim_and_chart_at {X : Scheme.{u}} {d r : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC]
    (η : X) (z : ComplexPoints toSpecC)
    (hz_reg : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (V_Z : (subvarietyScheme η).Opens) (hVZ_aff : IsAffineOpen V_Z)
    (zZ : subvarietyScheme η) (hzZ_eq : subvarietyIncl η zZ = z.toSchemePoint)
    (hzZ_VZ : zZ ∈ V_Z)
    (hsmVZ : RingHom.IsStandardSmoothOfRelativeDimension r
      ((subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial)).hom) :
    r ≤ d ∧ Order.coheight η = ((d - r : ℕ) : ℕ∞) ∧
      Nonempty (HolomorphicSubmanifoldChart d (d - r) toSpecC η z) := by
  classical
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let D₀ := smoothProjectiveAffineDatum d e z
  let N := e.ambientDim
  let i := D₀.chartIdx
  let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
  let W : X.Opens := e.hom ⁻¹ᵁ Ui
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
  have hW_aff : IsAffineOpen W := hUi_aff.preimage e.hom
  let U₀Z : (subvarietyScheme η).Opens := subvarietyIncl η ⁻¹ᵁ D₀.U₀
  have hU₀Z_aff : IsAffineOpen U₀Z := D₀.hU₀_aff.preimage (subvarietyIncl η)
  have hzZ_U₀Z : zZ ∈ U₀Z := by
    change subvarietyIncl η zZ ∈ D₀.U₀
    rw [hzZ_eq]; exact D₀.hxU₀
  -- Step 1: Shrink `U₀Z ⊓ V_Z` to a common principal open `W_Z = Z.basicOpen f₁ = Z.basicOpen f₂`.
  obtain ⟨f₁, f₂, hW_Z_eq, hzZ_WZ⟩ :=
    exists_basicOpen_le_affine_inter hU₀Z_aff hVZ_aff zZ ⟨hzZ_U₀Z, hzZ_VZ⟩
  -- Lift `f₁ ∈ Γ(Z, U₀Z)` to `f_X ∈ Γ(X, D₀.U₀)` via closed immersion surjectivity.
  obtain ⟨f_X, hf_X⟩ := (subvarietyIdeal η).subschemeι_app_surjective ⟨D₀.U₀, D₀.hU₀_aff⟩ f₁
  let U₁ : X.Opens := X.basicOpen f_X
  have hU₁_aff : IsAffineOpen U₁ := D₀.hU₀_aff.basicOpen f_X
  have hU₁_le_U₀ : U₁ ≤ D₀.U₀ := X.basicOpen_le f_X
  have hU₁_pre : subvarietyIncl η ⁻¹ᵁ U₁ = (subvarietyScheme η).basicOpen f₁ := by
    change subvarietyIncl η ⁻¹ᵁ X.basicOpen f_X = _
    rw [Scheme.preimage_basicOpen, hf_X]
  have hz_U₁ : z.toSchemePoint ∈ U₁ := by
    rw [← hzZ_eq]
    change zZ ∈ subvarietyIncl η ⁻¹ᵁ U₁
    rw [hU₁_pre]; exact hzZ_WZ
  -- Step 2: Shrink `U₁ ⊓ W` to `U₂ = X.basicOpen a₁ = X.basicOpen a₂` so `U₂` is principal in BOTH!
  obtain ⟨a₁, a₂, hU₂_eq, hz_U₂⟩ :=
    exists_basicOpen_le_affine_inter hU₁_aff hW_aff z.toSchemePoint ⟨hz_U₁, D₀.hU₀_le_W D₀.hxU₀⟩
  let U₂ : X.Opens := X.basicOpen a₂
  have hU₂_eq' : U₂ = X.basicOpen a₁ := hU₂_eq.symm
  have hz_U₂' : z.toSchemePoint ∈ U₂ := hU₂_eq' ▸ hz_U₂
  have hU₂_aff : IsAffineOpen U₂ := hW_aff.basicOpen a₂
  have hU₂_le_U₁ : U₂ ≤ U₁ := hU₂_eq' ▸ X.basicOpen_le a₁
  have hU₂_le_U₀ : U₂ ≤ D₀.U₀ := hU₂_le_U₁.trans hU₁_le_U₀
  -- Step 3: `Γ(X, U₂)` is `IsStandardSmoothOfRelativeDimension d` over `ULift ℂ`.
  have hsm_U₀ :
      @Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, D₀.U₀) _ _
        (sectionComplexAlg toSpecC D₀.U₀) := by
    let : Algebra (ULift.{u} ℂ) Γ(X, D₀.U₀) := sectionComplexAlg toSpecC D₀.U₀
    exact ⟨⟨D₀.ι, D₀.σ, inferInstance, inferInstance, D₀.pres, D₀.hdim⟩⟩
  have hsm_U₁_res : RingHom.IsStandardSmoothOfRelativeDimension 0
      (X.presheaf.map (homOfLE hU₁_le_U₀).op).hom := by
    let : Algebra Γ(X, D₀.U₀) Γ(X, U₁) := (X.presheaf.map (homOfLE hU₁_le_U₀).op).hom.toAlgebra
    have : IsLocalization.Away f_X Γ(X, U₁) := D₀.hU₀_aff.isLocalization_basicOpen f_X
    exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway f_X
  have hsm_U₂_res : RingHom.IsStandardSmoothOfRelativeDimension 0
      (X.presheaf.map (homOfLE hU₂_le_U₁).op).hom := by
    let : Algebra Γ(X, U₁) Γ(X, U₂) := (X.presheaf.map (homOfLE hU₂_le_U₁).op).hom.toAlgebra
    have : IsLocalization.Away a₁ Γ(X, U₂) :=
      hU₁_aff.isLocalization_of_eq_basicOpen a₁ (homOfLE hU₂_le_U₁) hU₂_eq'
    exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway a₁
  have hsm_U₂_top :
      @Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, U₂) _ _
        (sectionComplexAlg toSpecC U₂) := by
    let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    have hcomp1 : (sectionComplexAlg toSpecC U₂).algebraMap =
        (X.presheaf.map (homOfLE hU₂_le_U₁).op).hom.comp
          ((X.presheaf.map (homOfLE hU₁_le_U₀).op).hom.comp
            (sectionComplexAlg toSpecC D₀.U₀).algebraMap) := by
      ext c
      change (eTop.inv ≫ toSpecC.appLE ⊤ U₂ (fun _ _ ↦ trivial)).hom c = _
      simp only [RingHom.comp_apply]
      have h1 : toSpecC.appLE ⊤ U₂ (fun _ _ ↦ trivial) =
          toSpecC.appLE ⊤ D₀.U₀ (fun _ _ ↦ trivial) ≫
            X.presheaf.map (homOfLE hU₁_le_U₀).op ≫ X.presheaf.map (homOfLE hU₂_le_U₁).op := by
        dsimp only [Scheme.Hom.appLE]
        simp only [Category.assoc, ← Functor.map_comp]
        rfl
      rw [h1, ← Category.assoc, ← Category.assoc]
      rfl
    change RingHom.IsStandardSmoothOfRelativeDimension d (sectionComplexAlg toSpecC U₂).algebraMap
    rw [hcomp1]
    have hsm0 : RingHom.IsStandardSmoothOfRelativeDimension d
        (sectionComplexAlg toSpecC D₀.U₀).algebraMap := hsm_U₀
    have hsm1 : RingHom.IsStandardSmoothOfRelativeDimension (0 + d)
        ((X.presheaf.map (homOfLE hU₁_le_U₀).op).hom.comp
          (sectionComplexAlg toSpecC D₀.U₀).algebraMap) := hsm_U₁_res.comp hsm0
    simpa only [zero_add] using hsm_U₂_res.comp hsm1
  -- Step 4: Build `D₂ : SmoothProjectiveAffineDatum d e z` on `U₂`!
  let D₂ : SmoothProjectiveAffineDatum d e z :=
    smoothProjectiveAffineDatumOfBasicOpen e z i a₂ hz_U₂' hsm_U₂_top
  -- Step 5: Show `Γ(X, U₂) ⧸ 𝔭` is `IsStandardSmoothOfRelativeDimension r` over `ULift ℂ`!
  let : Algebra (ULift.{u} ℂ) Γ(X, U₂) := sectionComplexAlg toSpecC U₂
  let 𝔭 : Ideal Γ(X, U₂) := (subvarietyIdeal η).ideal ⟨U₂, hU₂_aff⟩
  have hη_U₂ : η ∈ U₂ := by
    have hz_cl : z.toSchemePoint ∈ closure {η} := by
      have := hz_reg.1
      rwa [subvarietyComplexPoints_eq_preimage] at this
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz_cl U₂ U₂.isOpen hz_U₂'
    rw [Set.mem_singleton_iff] at hw2
    exact hw2 ▸ hw1
  have h𝔭_eq : 𝔭 = (hU₂_aff.primeIdealOf ⟨η, hη_U₂⟩).asIdeal :=
    subvarietyIdeal_ideal_eq_primeIdealOf η ⟨U₂, hU₂_aff⟩ hη_U₂
  have h𝔭_prime : 𝔭.IsPrime := by
    rw [h𝔭_eq]; exact (hU₂_aff.primeIdealOf ⟨η, hη_U₂⟩).isPrime
  have h𝔭_height_eq : 𝔭.height = Order.coheight η :=
    subvarietyIdeal_height_eq_coheight η ⟨U₂, hU₂_aff⟩ hη_U₂
  -- `U₂Z := subvarietyIncl η ⁻¹ᵁ U₂` is a principal open of `W_Z = Z.basicOpen f₂ ≤ V_Z`.
  let U₂Z : (subvarietyScheme η).Opens := subvarietyIncl η ⁻¹ᵁ U₂
  let W_Z : (subvarietyScheme η).Opens := (subvarietyScheme η).basicOpen f₂
  have hU₁Z_eq : subvarietyIncl η ⁻¹ᵁ U₁ = W_Z := hU₁_pre.trans hW_Z_eq
  have hU₂Z_le_U₁Z : U₂Z ≤ subvarietyIncl η ⁻¹ᵁ U₁ :=
    fun _ hx ↦ hU₂_le_U₁ hx
  have hU₂Z_le_WZ : U₂Z ≤ W_Z := hU₁Z_eq ▸ hU₂Z_le_U₁Z
  have hWZ_le_VZ : W_Z ≤ V_Z := (subvarietyScheme η).basicOpen_le f₂
  have hU₂Z_le_VZ : U₂Z ≤ V_Z := hU₂Z_le_WZ.trans hWZ_le_VZ
  have hWZ_aff : IsAffineOpen W_Z := hVZ_aff.basicOpen f₂
  have hU₁Z_aff : IsAffineOpen (subvarietyIncl η ⁻¹ᵁ U₁) := hU₁Z_eq.symm ▸ hWZ_aff
  let a₁Z : Γ(subvarietyScheme η, subvarietyIncl η ⁻¹ᵁ U₁) := (subvarietyIncl η).app U₁ a₁
  have hU₂Z_eq_basic : U₂Z = (subvarietyScheme η).basicOpen a₁Z := by
    change subvarietyIncl η ⁻¹ᵁ U₂ = _
    rw [hU₂_eq', Scheme.preimage_basicOpen]
  have hsm_WZ_res : RingHom.IsStandardSmoothOfRelativeDimension 0
      ((subvarietyScheme η).presheaf.map (homOfLE hWZ_le_VZ).op).hom := by
    let : Algebra Γ(subvarietyScheme η, V_Z) Γ(subvarietyScheme η, W_Z) :=
      ((subvarietyScheme η).presheaf.map (homOfLE hWZ_le_VZ).op).hom.toAlgebra
    have : IsLocalization.Away f₂ Γ(subvarietyScheme η, W_Z) :=
      hVZ_aff.isLocalization_basicOpen f₂
    exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway f₂
  have hsm_U₂Z_res : RingHom.IsStandardSmoothOfRelativeDimension 0
      ((subvarietyScheme η).presheaf.map (homOfLE hU₂Z_le_U₁Z).op).hom := by
    let : Algebra Γ(subvarietyScheme η, subvarietyIncl η ⁻¹ᵁ U₁) Γ(subvarietyScheme η, U₂Z) :=
      ((subvarietyScheme η).presheaf.map (homOfLE hU₂Z_le_U₁Z).op).hom.toAlgebra
    have : IsLocalization.Away a₁Z Γ(subvarietyScheme η, U₂Z) :=
      hU₁Z_aff.isLocalization_of_eq_basicOpen a₁Z (homOfLE hU₂Z_le_U₁Z) hU₂Z_eq_basic
    exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway a₁Z
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  have hsm_U₂Z_top : RingHom.IsStandardSmoothOfRelativeDimension r
      ((subvarietyToSpecC toSpecC η).appLE ⊤ U₂Z (fun _ _ ↦ trivial)).hom := by
    have hfac1 : (subvarietyToSpecC toSpecC η).appLE ⊤ W_Z (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial) ≫
          (subvarietyScheme η).presheaf.map (homOfLE hWZ_le_VZ).op := by
      dsimp only [Scheme.Hom.appLE]; simp only [Category.assoc, ← Functor.map_comp]; rfl
    have hsm_WZ : RingHom.IsStandardSmoothOfRelativeDimension r
        ((subvarietyToSpecC toSpecC η).appLE ⊤ W_Z (fun _ _ ↦ trivial)).hom := by
      rw [hfac1, CommRingCat.hom_comp, ← zero_add r]
      exact hsm_WZ_res.comp hsmVZ
    have hsm_U₁Z : RingHom.IsStandardSmoothOfRelativeDimension r
        ((subvarietyToSpecC toSpecC η).appLE ⊤ (subvarietyIncl η ⁻¹ᵁ U₁)
          (fun _ _ ↦ trivial)).hom := by
      revert hsm_WZ
      rw [← hU₁Z_eq]
      exact id
    have hfac2 : (subvarietyToSpecC toSpecC η).appLE ⊤ U₂Z (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecC η).appLE ⊤ (subvarietyIncl η ⁻¹ᵁ U₁) (fun _ _ ↦ trivial) ≫
          (subvarietyScheme η).presheaf.map (homOfLE hU₂Z_le_U₁Z).op := by
      dsimp only [Scheme.Hom.appLE]; simp only [Category.assoc, ← Functor.map_comp]; rfl
    rw [hfac2, CommRingCat.hom_comp, ← zero_add r]
    exact hsm_U₂Z_res.comp hsm_U₁Z
  -- Transfer `IsStandardSmoothOfRelativeDimension r` via `subschemeObjIso`.
  let isoQ := (subvarietyIdeal η).subschemeObjIso ⟨U₂, hU₂_aff⟩
  have hquot_alg : (algebraMap (ULift.{u} ℂ) (Γ(X, U₂) ⧸ 𝔭)) =
      isoQ.hom.hom.comp
        ((eTop.inv ≫ (subvarietyToSpecC toSpecC η).appLE ⊤ U₂Z (fun _ _ ↦ trivial)).hom) := by
    ext c
    change Ideal.Quotient.mk 𝔭 ((eTop.inv ≫ toSpecC.appLE ⊤ U₂ (fun _ _ ↦ trivial)).hom c) = _
    have hcomp_app : (subvarietyToSpecC toSpecC η).appLE ⊤ U₂Z (fun _ _ ↦ trivial) =
        toSpecC.appLE ⊤ U₂ (fun _ _ ↦ trivial) ≫ (subvarietyIncl η).app U₂ := by
      rw [← (subvarietyIncl η).appLE_eq_app]
      exact (scheme_appLE_comp (subvarietyIncl η) toSpecC ⊤ U₂ U₂Z (fun _ _ ↦ trivial) le_rfl).symm
    have hsub_app : (subvarietyIncl η).app U₂ =
        CommRingCat.ofHom (Ideal.Quotient.mk 𝔭) ≫ isoQ.inv :=
      (subvarietyIdeal η).subschemeι_app ⟨U₂, hU₂_aff⟩
    rw [hcomp_app, hsub_app]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    change Ideal.Quotient.mk 𝔭 _ = (isoQ.inv ≫ isoQ.hom).hom (Ideal.Quotient.mk 𝔭 _)
    rw [isoQ.inv_hom_id]
    rfl
  have hsm_quot : Algebra.IsStandardSmoothOfRelativeDimension r (ULift.{u} ℂ) (Γ(X, U₂) ⧸ 𝔭) := by
    change RingHom.IsStandardSmoothOfRelativeDimension r
      (algebraMap (ULift.{u} ℂ) (Γ(X, U₂) ⧸ 𝔭))
    rw [hquot_alg]
    have h1 : RingHom.IsStandardSmoothOfRelativeDimension r
        ((eTop.inv ≫ (subvarietyToSpecC toSpecC η).appLE ⊤ U₂Z (fun _ _ ↦ trivial)).hom) := by
      rw [CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
        eTop.symm.commRingCatIsoToRingEquiv hsm_U₂Z_top
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      isoQ.commRingCatIsoToRingEquiv h1
  -- Extract a finite `SubmersivePresentation` `Q` of `Γ(X, U₂) ⧸ 𝔭` of dimension `r`.
  obtain ⟨ι', σ', _, _, Q, hdimQ⟩ := hsm_quot.out
  -- Step 6: Lift `complexPointEvalAlgHom z U₂ hz_U₂'` to `φ : Γ(X, U₂) ⧸ 𝔭 →ₐ[ULift ℂ] ULift ℂ`!
  let φS : Γ(X, U₂) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := complexPointEvalAlgHom z U₂ hz_U₂'
  have h𝔭_le_ker : ∀ f ∈ 𝔭, φS f = 0 := by
    intro f hf
    rw [h𝔭_eq] at hf
    have hz_cl : z.toSchemePoint ∈ closure {η} := by
      have := hz_reg.1
      rwa [subvarietyComplexPoints_eq_preimage] at this
    have hspecX : η ⤳ z.toSchemePoint := specializes_iff_mem_closure.mpr hz_cl
    have hspecU : (⟨η, hη_U₂⟩ : U₂) ⤳ ⟨z.toSchemePoint, hz_U₂'⟩ :=
      (U₂.ι.isOpenEmbedding.isInducing.specializes_iff).mp hspecX
    have hspecS :
        hU₂_aff.primeIdealOf ⟨η, hη_U₂⟩ ⤳ hU₂_aff.primeIdealOf ⟨z.toSchemePoint, hz_U₂'⟩ :=
      hspecU.map hU₂_aff.isoSpec.hom.continuous
    have hf_z : f ∈ (hU₂_aff.primeIdealOf ⟨z.toSchemePoint, hz_U₂'⟩).asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr hspecS hf
    by_contra hne
    have hmem : z.toSchemePoint ∈ X.basicOpen f :=
      (mem_basicOpen_iff_complexPointEval_ne_zero z hz_U₂' f).mpr hne
    have hnot : f ∉ (hU₂_aff.primeIdealOf ⟨z.toSchemePoint, hz_U₂'⟩).asIdeal :=
      (hU₂_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨z.toSchemePoint, hz_U₂'⟩ f).mp hmem
    exact hnot hf_z
  let φ : Γ(X, U₂) ⧸ 𝔭 →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := Ideal.Quotient.liftₐ 𝔭 φS h𝔭_le_ker
  -- Step 7: Apply `smooth_subvariety_local_complete_intersection`!
  let : Algebra (ULift.{u} ℂ) Γ(X, D₂.U₀) := sectionComplexAlg toSpecC D₂.U₀
  obtain ⟨hrd, h𝔭_height, δ, U₂S, gS, evS, e_row, g, LΦ, hδ, hU₂S_open, hb₀S_U₂, hgS_a₀,
    hgS_cd, hgS_in, hgS_iff, hevS_cd, hevS_poly, hg_mem, hΦ_has', hslice⟩ :=
    smooth_subvariety_local_complete_intersection (h𝔭_prime := h𝔭_prime)
      D₂.pres D₂.hdim 𝔭 Q hdimQ φ
  have hcoheight_eq : Order.coheight η = ((d - r : ℕ) : ℕ∞) :=
    h𝔭_height_eq.symm.trans h𝔭_height
  refine ⟨hrd, hcoheight_eq, ?_⟩
  -- Step 8: Build `HolomorphicSubmanifoldChart d (d - r) toSpecC η z`!
  let p := d - r
  have hr_eq : d - p = r := Nat.sub_sub_self hrd
  let a₀ : Fin d → ℂ := (D₂.splitCLE.symm (D₂.coord z D₂.hxU₀)).1
  have hb₀S_eq : (D₂.splitCLE.symm (D₂.coord z D₂.hxU₀)).2 =
      ((submersiveSplitCLE D₂.pres D₂.hdim).symm
        (fun a ↦ ((φ.comp (Ideal.Quotient.mkₐ (ULift.{u} ℂ) 𝔭)) (D₂.pres.val a)).down)).2 := rfl
  let C₂ : SmoothProjectiveChartData d e z :=
    { datum := D₂
      U₁ := Metric.ball a₀ δ
      U₂ := U₂S
      ψ := gS
      hU₁_open := Metric.isOpen_ball
      hu₀_mem := Metric.mem_ball_self hδ
      hU₂_open := hU₂S_open
      hv₀_mem := hb₀S_U₂
      hψ_base := hgS_a₀
      hψ_contDiff := hgS_cd
      hψ_mapsTo := hgS_in
      hψ_iff := hgS_iff }
  let Φ : (Fin d → ℂ) → (Fin r → ℂ) × (Fin p → ℂ) :=
    fun a ↦ (fun j ↦ a (e_row (Sum.inl j)) - a₀ (e_row (Sum.inl j)), fun k ↦ evS (g k) a)
  have hΦ_cd : ContDiffOn ℂ ω Φ (Metric.ball a₀ δ) := by
    refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun j ↦ ?_)
      (contDiffOn_pi.mpr fun k ↦ hevS_cd (g k))
    exact ((contDiff_apply ℂ (fun _ : Fin d ↦ ℂ) (e_row (Sum.inl j))).sub contDiff_const).contDiffOn
  have hΦ_at : ContDiffAt ℂ ω Φ a₀ :=
    hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  let eΦ : OpenPartialHomeomorph (Fin d → ℂ) ((Fin r → ℂ) × (Fin p → ℂ)) :=
    hΦ_at.toOpenPartialHomeomorph Φ hΦ_has' (by simp)
  -- Reindex `Fin r ≃ Fin (d - p)` via `finCongr hr_eq.symm`.
  let eFin : (Fin r → ℂ) ≃L[ℂ] (Fin (d - p) → ℂ) :=
    { toLinearEquiv := LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) (finCongr hr_eq.symm)
      continuous_toFun := continuous_pi fun j ↦ continuous_apply _
      continuous_invFun := continuous_pi fun j ↦ continuous_apply _ }
  let eIdx : ((Fin r → ℂ) × (Fin p → ℂ)) ≃L[ℂ] ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
    eFin.prodCongr (ContinuousLinearEquiv.refl ℂ (Fin p → ℂ))
  let eTot : OpenPartialHomeomorph (ComplexPoints toSpecC) ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
    (C₂.toOpenPartialHomeomorph.trans eΦ).trans eIdx.toHomeomorph.toOpenPartialHomeomorph
  have hz_eTot_src : z ∈ eTot.source := by
    refine ⟨⟨C₂.mem_chartSource_self, ?_⟩, Set.mem_univ _⟩
    have hCz : C₂.toOpenPartialHomeomorph z = a₀ := by
      change (D₂.splitCLE.symm (D₂.R (projSpaceOpenChart.{u} e.ambientDim D₂.chartIdx
        (ComplexPoints.map e.hom e.comm z)))).1 = a₀
      rw [← D₂.coord_eq_R_chart z D₂.hxU₀]
    change C₂.toOpenPartialHomeomorph z ∈ eΦ.source
    rw [hCz]
    exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hΦ_a₀ : Φ a₀ = (0, 0) := by
    ext l
    · change a₀ (e_row (Sum.inl l)) - a₀ (e_row (Sum.inl l)) = 0; exact sub_self _
    · change evS (g l) a₀ = 0
      have h1 := hevS_poly (D₂.pres.σ (g l)) a₀ (Metric.mem_ball_self hδ)
      have hσl : MvPolynomial.aeval D₂.pres.val (D₂.pres.σ (g l)) = g l :=
        D₂.pres.aeval_val_σ (g l)
      rw [hσl] at h1
      rw [h1]
      have hgS_eq : gS a₀ = (D₂.splitCLE.symm (D₂.coord z D₂.hxU₀)).2 := hgS_a₀
      change evalMvPolyC.{u} (D₂.splitCLE (a₀, gS a₀)) (D₂.pres.σ (g l)) = 0
      rw [hgS_eq, D₂.splitCLE.apply_symm_apply]
      have h2 : evalMvPolyC.{u} (D₂.coord z D₂.hxU₀) (D₂.pres.σ (g l)) =
          (φS (MvPolynomial.aeval D₂.pres.val (D₂.pres.σ (g l)))).down :=
        evalMvPolyC_of_algHom D₂.pres φS (D₂.pres.σ (g l))
      rw [h2, hσl, h𝔭_le_ker (g l) (hg_mem l)]; rfl
  have heTot_z : eTot z = (0, 0) := by
    have hCz : C₂.toOpenPartialHomeomorph z = a₀ := by
      change (D₂.splitCLE.symm (D₂.R (projSpaceOpenChart.{u} e.ambientDim D₂.chartIdx
        (ComplexPoints.map e.hom e.comm z)))).1 = a₀
      rw [← D₂.coord_eq_R_chart z D₂.hxU₀]
    change eIdx (eΦ (C₂.toOpenPartialHomeomorph z)) = (0, 0)
    rw [hCz]
    change eIdx (Φ a₀) = (0, 0)
    rw [hΦ_a₀]
    exact map_zero eIdx
  -- Local `C^ω` inverse neighborhood for `eΦ.symm` around `Φ a₀ = (0, 0)`.
  have hΦ_inv_at : ContDiffAt ℂ ω eΦ.symm (0, 0) := by
    have h1 : ContDiffAt ℂ ω eΦ.symm (Φ a₀) := hΦ_at.to_localInverse hΦ_has' (by simp)
    rwa [hΦ_a₀] at h1
  obtain ⟨U_cd, hU_cd_nhds, hU_cd_on⟩ :=
    hΦ_inv_at.contDiffOn (le_rfl : (ω : WithTop ℕ∞) ≤ ω) (by simp)
  obtain ⟨T_cd, hT_cd_sub, hT_cd_open, h0_T_cd⟩ := mem_nhds_iff.mp hU_cd_nhds
  -- Shrink `eTot` around `z` to avoid `Z_sing(ℂ)` with target `ball 0 r_ball ×ˢ ball 0 r_ball`.
  let W_good : Set (ComplexPoints toSpecC) :=
    eTot.source ∩ (subvarietySingComplexPoints (toSpecC := toSpecC) η)ᶜ
  have hW_good_open : IsOpen W_good :=
    eTot.open_source.inter
      (isClosed_subvarietySingComplexPoints (toSpecC := toSpecC) η).isOpen_compl
  have hz_W_good : z ∈ W_good := ⟨hz_eTot_src, hz_reg.2⟩
  let T_good : Set ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
    (eTot.target ∩ eTot.symm ⁻¹' W_good) ∩ (eIdx.symm ⁻¹' T_cd)
  have hT_good_open : IsOpen T_good :=
    (eTot.continuousOn_invFun.isOpen_inter_preimage eTot.open_target hW_good_open).inter
      (hT_cd_open.preimage eIdx.symm.continuous)
  have h0_T_good : ((0 : Fin (d - p) → ℂ), (0 : Fin p → ℂ)) ∈ T_good := by
    refine ⟨?_, ?_⟩
    · rw [← heTot_z]
      refine ⟨eTot.map_source hz_eTot_src, ?_⟩
      change eTot.symm (eTot z) ∈ W_good
      rw [eTot.left_inv hz_eTot_src]
      exact hz_W_good
    · change eIdx.symm 0 ∈ T_cd
      rw [map_zero]
      exact h0_T_cd
  obtain ⟨r_ball, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hT_good_open (0, 0) h0_T_good
  have hprod_sub : Metric.ball (0 : Fin (d - p) → ℂ) r_ball ×ˢ
      Metric.ball (0 : Fin p → ℂ) r_ball ⊆ T_good := by
    intro w hw
    apply hr_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hw.1, Metric.mem_ball.mp hw.2⟩
  let B_tgt : Set ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
    Metric.ball (0 : Fin (d - p) → ℂ) r_ball ×ˢ Metric.ball (0 : Fin p → ℂ) r_ball
  have hB_open : IsOpen B_tgt := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_sub_tgt : B_tgt ⊆ eTot.target :=
    hprod_sub.trans (Set.inter_subset_left.trans Set.inter_subset_left)
  let eChart : OpenPartialHomeomorph (ComplexPoints toSpecC) ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
    eTot.restrOpen (eTot.symm '' B_tgt)
      (by
        have hEq : eTot.symm '' B_tgt = eTot.source ∩ eTot ⁻¹' B_tgt := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            have hw_t := hB_sub_tgt hw
            exact ⟨eTot.map_target hw_t,
              by change eTot (eTot.symm w) ∈ B_tgt; rw [eTot.right_inv hw_t]; exact hw⟩
          · rintro ⟨hys, hyB⟩
            exact ⟨eTot y, hyB, eTot.left_inv hys⟩
        rw [hEq]
        exact eTot.continuousOn_toFun.isOpen_inter_preimage eTot.open_source hB_open)
  have heChart_src : eChart.source = eTot.symm '' B_tgt := by
    change eTot.source ∩ (eTot.symm '' B_tgt) = eTot.symm '' B_tgt
    exact Set.inter_eq_right.mpr (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ eTot.map_target (hB_sub_tgt hw))
  have heChart_tgt : eChart.target = B_tgt := by
    change eTot.target ∩ eTot.symm ⁻¹' (eTot.symm '' B_tgt) = B_tgt
    ext w; constructor
    · rintro ⟨hwt, ⟨w', hw', hww'⟩⟩
      have heq := congrArg eTot hww'
      rw [eTot.right_inv (hB_sub_tgt hw'), eTot.right_inv hwt] at heq
      exact heq ▸ hw'
    · intro hw
      exact ⟨hB_sub_tgt hw, ⟨w, hw, rfl⟩⟩
  have hz_eChart_src : z ∈ eChart.source := by
    rw [heChart_src]
    exact ⟨(0, 0), ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩,
      by rw [← heTot_z, eTot.left_inv hz_eTot_src]⟩
  have hdisj : Disjoint eChart.source (subvarietySingComplexPoints (toSpecC := toSpecC) η) := by
    rw [Set.disjoint_left, heChart_src]
    rintro _ ⟨w, hw, rfl⟩
    exact (hprod_sub hw).1.2.2
  -- Show `y ∈ subvarietyComplexPoints toSpecC η ↔ (eChart y).2 = 0` on `eChart.source`!
  have hmem_iff : ∀ y ∈ eChart.source,
      y ∈ subvarietyComplexPoints toSpecC η ↔ (eChart y).2 = 0 := by
    intro y hy
    have hy_eTot : y ∈ eTot.source := hy.1
    have hy_C₂ : y ∈ C₂.chartSource := hy_eTot.1.1
    have hy_U₂ : y.toSchemePoint ∈ U₂ := hy_C₂.1
    let a := C₂.toOpenPartialHomeomorph y
    have ha_ball : a ∈ Metric.ball a₀ δ := C₂.toOpenPartialHomeomorph.map_source hy_C₂
    have heChart_y_snd : (eChart y).2 = fun k ↦ evS (g k) a := rfl
    have hev_y : ∀ s : Γ(X, U₂), evS s a = (complexPointEval y U₂ hy_U₂ s).down := by
      intro s
      let s' : Γ(X, D₂.U₀) := s
      have h1 := hevS_poly (D₂.pres.σ s') a ha_ball
      have hσs : MvPolynomial.aeval D₂.pres.val (D₂.pres.σ s') = s' := D₂.pres.aeval_val_σ s'
      rw [hσs] at h1
      rw [h1]
      change evalMvPolyC.{u} (D₂.splitCLE (a, gS a)) (D₂.pres.σ s') = _
      have hcoord_eq : D₂.splitCLE (a, gS a) = D₂.coord y hy_U₂ := by
        have hsy := C₂.coord_symm ha_ball
        have hly : C₂.toOpenPartialHomeomorph.symm a = y :=
          C₂.toOpenPartialHomeomorph.left_inv hy_C₂
        have hcongr : ∀ {x₁ x₂ : ComplexPoints toSpecC} (h : x₁ = x₂)
            (h₁ : x₁.toSchemePoint ∈ D₂.U₀) (h₂ : x₂.toSchemePoint ∈ D₂.U₀),
            D₂.coord x₁ h₁ = D₂.coord x₂ h₂ := by rintro _ _ rfl _ _; rfl
        exact hsy.symm.trans (hcongr hly _ hy_U₂)
      rw [hcoord_eq]
      have h2 : evalMvPolyC.{u} (D₂.coord y hy_U₂) (D₂.pres.σ s') =
          (complexPointEvalAlgHom y D₂.U₀ hy_U₂
            (MvPolynomial.aeval D₂.pres.val (D₂.pres.σ s'))).down :=
        evalMvPolyC_of_algHom D₂.pres (complexPointEvalAlgHom y D₂.U₀ hy_U₂) (D₂.pres.σ s')
      rw [h2, hσs]; rfl
    have hZ_iff_𝔭 : y ∈ subvarietyComplexPoints toSpecC η ↔ ∀ s ∈ 𝔭, evS s a = 0 := by
      rw [subvarietyComplexPoints_eq_preimage]
      change y.toSchemePoint ∈ closure {η} ↔ _
      constructor
      · intro hycl s hs
        rw [hev_y s]
        rw [h𝔭_eq] at hs
        have hspecU : (⟨η, hη_U₂⟩ : U₂) ⤳ ⟨y.toSchemePoint, hy_U₂⟩ :=
          (U₂.ι.isOpenEmbedding.isInducing.specializes_iff).mp
            (specializes_iff_mem_closure.mpr hycl)
        have hs_y : s ∈ (hU₂_aff.primeIdealOf ⟨y.toSchemePoint, hy_U₂⟩).asIdeal :=
          (PrimeSpectrum.le_iff_specializes _ _).mpr
            (hspecU.map hU₂_aff.isoSpec.hom.continuous) hs
        by_contra hne
        have hmem := (mem_basicOpen_iff_complexPointEval_ne_zero y hy_U₂ s).mpr
          (fun h0 ↦ hne (congrArg ULift.down h0))
        exact (hU₂_aff.mem_basicOpen_iff_notMem_primeIdealOf
          ⟨y.toSchemePoint, hy_U₂⟩ s).mp hmem hs_y
      · intro hall
        have hle : (hU₂_aff.primeIdealOf ⟨η, hη_U₂⟩).asIdeal ≤
            (hU₂_aff.primeIdealOf ⟨y.toSchemePoint, hy_U₂⟩).asIdeal := by
          intro s hs
          have h0 : complexPointEval y U₂ hy_U₂ s = 0 :=
            ULift.ext (by rw [← hev_y s]; exact hall s (h𝔭_eq ▸ hs))
          by_contra hnot
          have hmem := (hU₂_aff.mem_basicOpen_iff_notMem_primeIdealOf
            ⟨y.toSchemePoint, hy_U₂⟩ s).mpr hnot
          exact (mem_basicOpen_iff_complexPointEval_ne_zero y hy_U₂ s).mp hmem h0
        have hspecS : hU₂_aff.primeIdealOf ⟨η, hη_U₂⟩ ⤳
            hU₂_aff.primeIdealOf ⟨y.toSchemePoint, hy_U₂⟩ :=
          (PrimeSpectrum.le_iff_specializes _ _).mp hle
        have hspecU : (⟨η, hη_U₂⟩ : U₂) ⤳ ⟨y.toSchemePoint, hy_U₂⟩ := by
          have h1 := hspecS.map hU₂_aff.isoSpec.inv.continuous
          change hU₂_aff.isoSpec.inv (hU₂_aff.isoSpec.hom ⟨η, hη_U₂⟩) ⤳
            hU₂_aff.isoSpec.inv (hU₂_aff.isoSpec.hom ⟨y.toSchemePoint, hy_U₂⟩) at h1
          have hinv : ∀ w : U₂, hU₂_aff.isoSpec.inv (hU₂_aff.isoSpec.hom w) = w := fun w ↦ by
            change (hU₂_aff.isoSpec.hom ≫ hU₂_aff.isoSpec.inv).base w = w
            rw [hU₂_aff.isoSpec.hom_inv_id]; rfl
          rwa [hinv, hinv] at h1
        exact specializes_iff_mem_closure.mp (hspecU.map U₂.ι.continuous)
    exact hZ_iff_𝔭.trans ((hslice a ha_ball).trans (by rw [heChart_y_snd, funext_iff]; rfl))
  -- Step 9: Holomorphicity (`ContMDiffOn ℂ ω`) of `eChart` and `eChart.symm`!
  let : ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecC) := smoothProjectiveChartedSpace d toSpecC
  have hto_mdiff :
      @ContMDiffOn ℂ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ))
        (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
        ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _ _ ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _
        (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) _ _ _
        ω eChart eChart.source := by
    intro y hy
    rw [contMDiffWithinAt_iff]
    refine ⟨(eChart.continuousOn_toFun y hy), ?_⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id]
    let Cy := smoothProjectiveChartData d e y
    have hy_C₂ : y ∈ C₂.chartSource := hy.1.1.1
    have hy_Cy : y ∈ Cy.chartSource := Cy.mem_chartSource_self
    let u_y := Cy.toOpenPartialHomeomorph y
    have hu_tr : u_y ∈ (Cy.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph).source :=
      ⟨Cy.toOpenPartialHomeomorph.map_source hy_Cy, by
        change Cy.toOpenPartialHomeomorph.symm u_y ∈ C₂.chartSource
        rw [Cy.toOpenPartialHomeomorph.left_inv hy_Cy]
        exact hy_C₂⟩
    have htr_at : ContDiffAt ℂ ω (Cy.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph)
        u_y :=
      (smoothProjectiveChartData_transition_contDiffOn Cy C₂).contDiffAt
        ((Cy.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph).open_source.mem_nhds
          hu_tr)
    have ha_ball : C₂.toOpenPartialHomeomorph y ∈ Metric.ball a₀ δ :=
      C₂.toOpenPartialHomeomorph.map_source hy_C₂
    have hΦ_at_y : ContDiffAt ℂ ω (eIdx ∘ Φ)
        ((Cy.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph) u_y) := by
      have hval : (Cy.toOpenPartialHomeomorph.symm.trans C₂.toOpenPartialHomeomorph) u_y =
          C₂.toOpenPartialHomeomorph y := by
        change C₂.toOpenPartialHomeomorph (Cy.toOpenPartialHomeomorph.symm u_y) = _
        rw [Cy.toOpenPartialHomeomorph.left_inv hy_Cy]
      rw [hval]
      exact eIdx.contDiff.contDiffAt.comp _
        (hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ha_ball))
    have hcomp := hΦ_at_y.comp u_y htr_at
    exact hcomp.contDiffWithinAt
  have hinv_mdiff :
      @ContMDiffOn ℂ _ ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _ _ ((Fin (d - p) → ℂ) × (Fin p → ℂ)) _
        (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) _ _ _
        (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℂ, Fin d → ℂ))
        (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
        ω eChart.symm eChart.target := by
    intro w hw
    rw [contMDiffWithinAt_iff]
    refine ⟨(eChart.continuousOn_invFun w hw), ?_⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id]
    let y := eChart.symm w
    let Cy := smoothProjectiveChartData d e y
    have hw_B : w ∈ B_tgt := heChart_tgt ▸ hw
    have hw_Tcd : eIdx.symm w ∈ T_cd := (hprod_sub hw_B).2
    have hinv_Φ : ContDiffAt ℂ ω (eΦ.symm ∘ eIdx.symm) w :=
      ((hU_cd_on.mono hT_cd_sub).contDiffAt (hT_cd_open.mem_nhds hw_Tcd)).comp w
        eIdx.symm.contDiff.contDiffAt
    have hy_C₂ : y ∈ C₂.chartSource := (eChart.map_target hw).1.1.1
    have hy_Cy : y ∈ Cy.chartSource := Cy.mem_chartSource_self
    have ha_tr : eΦ.symm (eIdx.symm w) ∈
        (C₂.toOpenPartialHomeomorph.symm.trans Cy.toOpenPartialHomeomorph).source := by
      have hw_eTot : w ∈ eTot.target := hB_sub_tgt hw_B
      have ha_eq : eΦ.symm (eIdx.symm w) = C₂.toOpenPartialHomeomorph y := by
        have h1 : C₂.toOpenPartialHomeomorph (eTot.symm w) = eΦ.symm (eIdx.symm w) := by
          change C₂.toOpenPartialHomeomorph
            (C₂.toOpenPartialHomeomorph.symm (eΦ.symm (eIdx.symm w))) = _
          exact C₂.toOpenPartialHomeomorph.right_inv hw_eTot.2.2
        exact h1.symm
      rw [ha_eq]
      exact ⟨C₂.toOpenPartialHomeomorph.map_source hy_C₂, by
        change C₂.toOpenPartialHomeomorph.symm (C₂.toOpenPartialHomeomorph y) ∈ Cy.chartSource
        rw [C₂.toOpenPartialHomeomorph.left_inv hy_C₂]
        exact hy_Cy⟩
    have htr_at : ContDiffAt ℂ ω (C₂.toOpenPartialHomeomorph.symm.trans Cy.toOpenPartialHomeomorph)
        (eΦ.symm (eIdx.symm w)) :=
      (smoothProjectiveChartData_transition_contDiffOn C₂ Cy).contDiffAt
        ((C₂.toOpenPartialHomeomorph.symm.trans Cy.toOpenPartialHomeomorph).open_source.mem_nhds
          ha_tr)
    have hcomp := htr_at.comp w hinv_Φ
    exact hcomp.contDiffWithinAt
  exact ⟨{
    toOpenPartialHomeomorph := eChart
    r₁ := r_ball
    r₂ := r_ball
    hr₁ := hr_pos
    hr₂ := hr_pos
    target_eq := heChart_tgt
    mem_source := hz_eChart_src
    map_base := heTot_z
    disjoint_sing := hdisj
    mem_subvariety_iff := hmem_iff
    contMDiffOn_toFun := hto_mdiff
    contMDiffOn_invFun := hinv_mdiff
  }⟩

/-- Every point `w : subvarietySmoothLocus η` admits a standard-smooth affine neighborhood `V_Z` of
some relative dimension `r ≤ d` with `Order.coheight η = ((d - r : ℕ) : ℕ∞)`. -/
private lemma exists_smooth_nbhd_codim_subvariety {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X)
    (w : subvarietySmoothLocus (toSpecC := toSpecC) η) :
    ∃ (r : ℕ) (V_Z : (subvarietyScheme η).Opens) (_ : IsAffineOpen V_Z),
      w.val ∈ V_Z ∧ V_Z ≤ subvarietySmoothLocus (toSpecC := toSpecC) η ∧
      RingHom.IsStandardSmoothOfRelativeDimension r
        ((subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial)).hom ∧
      r ≤ d ∧ Order.coheight η = ((d - r : ℕ) : ℕ∞) := by
  let Zreg := subvarietySmoothLocus (toSpecC := toSpecC) η
  let fReg : Zreg.toScheme ⟶ SpecComplex.{u} := Zreg.ι ≫ subvarietyToSpecC toSpecC η
  have : Smooth fReg := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ x.property⟩
  obtain ⟨S_open, _, V_reg, hV_reg_aff, hw_V, hVS, hsm_V⟩ :=
    Smooth.exists_isStandardSmooth (f := fReg) w
  have hS_top : S_open = ⊤ := by
    ext p
    obtain rfl : p = fReg.base w := Subsingleton.elim _ _
    exact ⟨fun _ ↦ trivial, fun _ ↦ hVS hw_V⟩
  have hsm_V_top : RingHom.IsStandardSmooth (fReg.appLE ⊤ V_reg (fun _ _ ↦ trivial)).hom := by
    revert hVS hsm_V; rw [hS_top]; intro _ h; exact h
  -- Extract the relative dimension `r : ℕ` from `RingHom.IsStandardSmooth`.
  let : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Zreg.toScheme, V_reg) :=
    (fReg.appLE ⊤ V_reg (fun _ _ ↦ trivial)).hom.toAlgebra
  have hstd : Algebra.IsStandardSmooth Γ(SpecComplex.{u}, ⊤) Γ(Zreg.toScheme, V_reg) := hsm_V_top
  obtain ⟨ι, σ, hfinσ, hfinι, ⟨P⟩⟩ := hstd.out
  let r : ℕ := P.dimension
  have hsm_V_r : RingHom.IsStandardSmoothOfRelativeDimension r
      (fReg.appLE ⊤ V_reg (fun _ _ ↦ trivial)).hom :=
    ⟨⟨ι, σ, hfinσ, hfinι, P, rfl⟩⟩
  -- Push `V_reg` along the open immersion `Zreg.ι` to an affine open `V_Z ≤ Zreg` of `Z`.
  let V_Z : (subvarietyScheme η).Opens := Zreg.ι ''ᵁ V_reg
  have hVZ_le : V_Z ≤ Zreg := by
    rintro _ ⟨y, _, rfl⟩; exact y.property
  have hVZ_aff : IsAffineOpen V_Z := hV_reg_aff.image_of_isOpenImmersion Zreg.ι
  have hw_VZ : w.val ∈ V_Z := ⟨w, hw_V, rfl⟩
  have hpre_VZ : Zreg.ι ⁻¹ᵁ V_Z = V_reg := by
    ext y
    change Zreg.ι y ∈ V_Z ↔ y ∈ V_reg
    exact ⟨fun ⟨y', hy', heq⟩ ↦ (Zreg.ι.isOpenEmbedding.injective heq) ▸ hy',
      fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hsm_VZ : RingHom.IsStandardSmoothOfRelativeDimension r
      ((subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial)).hom := by
    have hiso : IsIso (Zreg.ι.appLE V_Z V_reg (by rw [hpre_VZ])) := by
      have h1 : Zreg.ι.appLE V_Z V_reg (by rw [hpre_VZ]) =
          Zreg.ι.app V_Z ≫ Zreg.toScheme.presheaf.map (eqToHom hpre_VZ.symm).op := rfl
      rw [h1]
      have : IsIso (Zreg.ι.app V_Z) := by
        have hle : V_Z ≤ Zreg.ι.opensRange := by
          rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
        exact Zreg.ι.isIso_app V_Z hle
      infer_instance
    have hfac : fReg.appLE ⊤ V_reg (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial) ≫
          Zreg.ι.appLE V_Z V_reg hpre_VZ.ge :=
      (scheme_appLE_comp Zreg.ι (subvarietyToSpecC toSpecC η) ⊤ V_Z V_reg
        (fun _ _ ↦ trivial) hpre_VZ.ge).symm
    let isoApp := asIso (Zreg.ι.appLE V_Z V_reg hpre_VZ.ge)
    have heq_hom : ((subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial)).hom =
        isoApp.inv.hom.comp (fReg.appLE ⊤ V_reg (fun _ _ ↦ trivial)).hom := by
      have h1 : (subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial) =
          fReg.appLE ⊤ V_reg (fun _ _ ↦ trivial) ≫ isoApp.inv := by
        rw [hfac, Category.assoc]
        change _ = _ ≫ isoApp.hom ≫ isoApp.inv
        rw [isoApp.hom_inv_id, Category.comp_id]
      rw [h1, CommRingCat.hom_comp]
    rw [heq_hom]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      isoApp.symm.commRingCatIsoToRingEquiv hsm_V_r
  -- `V_Z` is nonempty and smooth of relative dimension `r`, so it has a `ℂ`-point `z_V`!
  let toSpecV : V_Z.toScheme ⟶ SpecComplex.{u} := V_Z.ι ≫ subvarietyToSpecC toSpecC η
  have : Nonempty V_Z.toScheme := ⟨⟨w.val, hw_VZ⟩⟩
  have : IsAffine V_Z.toScheme := hVZ_aff
  have : SmoothOfRelativeDimension r toSpecV := by
    refine ⟨fun x ↦ ?_⟩
    refine ⟨⊤, isAffineOpen_top _, ⊤, isAffineOpen_top V_Z.toScheme, trivial,
      fun _ _ ↦ trivial, ?_⟩
    have hisoV : IsIso (V_Z.ι.appLE V_Z ⊤ (fun y _ ↦ y.property)) := by
      have hpre_top : V_Z.ι ⁻¹ᵁ V_Z = ⊤ := by
        ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ y.property⟩
      have : V_Z.ι.appLE V_Z ⊤ (fun y _ ↦ y.property) =
          V_Z.ι.app V_Z ≫ V_Z.toScheme.presheaf.map (eqToHom hpre_top.symm).op := rfl
      rw [this]
      have : IsIso (V_Z.ι.app V_Z) :=
        V_Z.ι.isIso_app V_Z (by rintro y hy; exact ⟨⟨y, hy⟩, rfl⟩)
      infer_instance
    let isoV := asIso (V_Z.ι.appLE V_Z ⊤ (fun y _ ↦ y.property))
    have hfac : toSpecV.appLE ⊤ ⊤ (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial) ≫ isoV.hom :=
      (scheme_appLE_comp V_Z.ι (subvarietyToSpecC toSpecC η) ⊤ V_Z ⊤
        (fun _ _ ↦ trivial) (fun y _ ↦ y.property)).symm
    rw [hfac, CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      isoV.commRingCatIsoToRingEquiv hsm_VZ
  obtain ⟨zV⟩ := nonempty_complexPoints_of_smooth toSpecV (d := r)
  let zX : ComplexPoints toSpecC :=
    ComplexPoints.map (V_Z.ι ≫ subvarietyIncl η) (by rw [Category.assoc]; rfl) zV
  let zZ : subvarietyScheme η := V_Z.ι zV.toSchemePoint
  have hzZ_VZ : zZ ∈ V_Z := zV.toSchemePoint.property
  have hzZ_eq : subvarietyIncl η zZ = zX.toSchemePoint := rfl
  have hzX_reg : zX ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := by
    refine ⟨?_, ?_⟩
    · rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage, ← hzZ_eq, ← range_subvarietyIncl η]
      exact Set.mem_range_self zZ
    · rintro ⟨z', hz'not, hz'eq⟩
      have heq : z' = zZ := (subvarietyIncl η).isClosedEmbedding.injective (hz'eq.trans hzZ_eq.symm)
      subst heq
      exact hz'not (hVZ_le hzZ_VZ)
  obtain ⟨hrd, hcoh, _⟩ := subvariety_local_codim_and_chart_at (d := d) η zX hzX_reg V_Z hVZ_aff zZ
    hzZ_eq hzZ_VZ hsm_VZ
  exact ⟨r, V_Z, hVZ_aff, hw_VZ, hVZ_le, hsm_VZ, hrd, hcoh⟩

/-- **Universal Codimension Bound (`Order.coheight η ≤ d`)**:
In ANY smooth projective `d`-dimensional complex variety `X / Spec ℂ`, every scheme point `η : X`
satisfies `Order.coheight η ≤ d` (in particular, `Order.coheight η ≠ ⊤`). -/
theorem coheight_le_dim_of_smooth {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) :
    Order.coheight η ≤ (d : ℕ∞) := by
  let w : subvarietySmoothLocus (toSpecC := toSpecC) η :=
    ⟨genericPoint (subvarietyScheme η),
      genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecC) η⟩
  obtain ⟨r, _, _, _, _, _, _, hcoh⟩ :=
    exists_smooth_nbhd_codim_subvariety (d := d) (toSpecC := toSpecC) η w
  rw [hcoh]
  exact WithTop.coe_le_coe.mpr (Nat.sub_le d r)

/-- **Exact Dimension Theorem for the Smooth Locus `Z_reg` (`dim Z_reg = d - p`)**:
For ANY point `η : X` of a smooth projective `d`-dimensional variety with `Order.coheight η = p`:
1. `p ≤ d`,
2. The open smooth locus `Z_reg := subvarietySmoothLocus η` is smooth of exact relative
   dimension `d - p` over `Spec ℂ`,
3. Every point `x ∈ subvarietySingSet η` has `p + 1 ≤ Order.coheight x`. -/
theorem subvariety_smoothLocus_relativeDimension {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    p ≤ d ∧
    SmoothOfRelativeDimension (d - p)
      ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyToSpecC toSpecC η) ∧
    (∀ x ∈ subvarietySingSet (toSpecC := toSpecC) η, ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight x) := by
  let Zreg := subvarietySmoothLocus (toSpecC := toSpecC) η
  have hpd : p ≤ d := by
    have hle := coheight_le_dim_of_smooth (d := d) (toSpecC := toSpecC) η
    rw [hη] at hle
    exact WithTop.coe_le_coe.mp hle
  refine ⟨hpd, ⟨fun w ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨r, V_Z, hVZ_aff, hw_VZ, hVZ_le, hsm_VZ, hrd, hcoh⟩ :=
      exists_smooth_nbhd_codim_subvariety (d := d) (toSpecC := toSpecC) η w
    have hr_eq : r = d - p := by
      rw [hη] at hcoh
      have hp_eq : p = d - r := WithTop.coe_inj.mp hcoh
      omega
    subst hr_eq
    let V_reg : Zreg.toScheme.Opens := Zreg.ι ⁻¹ᵁ V_Z
    have hV_reg_aff : IsAffineOpen V_reg := by
      have himg : Zreg.ι ''ᵁ V_reg = V_Z := by
        ext y; constructor
        · rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy
        · intro hy; exact ⟨⟨y, hVZ_le hy⟩, hy, rfl⟩
      rw [← himg] at hVZ_aff
      exact (Zreg.ι.isAffineOpen_iff_of_isOpenImmersion (U := V_reg)).mp hVZ_aff
    refine ⟨⊤, isAffineOpen_top _, V_reg, hV_reg_aff, hw_VZ, fun _ _ ↦ trivial, ?_⟩
    have hle_ran : V_Z ≤ Zreg.ι.opensRange := fun y hy ↦ ⟨⟨y, hVZ_le hy⟩, rfl⟩
    have : IsIso (Zreg.ι.app V_Z) := Zreg.ι.isIso_app V_Z hle_ran
    let isoApp := asIso (Zreg.ι.app V_Z)
    have hfac : (Zreg.ι ≫ subvarietyToSpecC toSpecC η).appLE ⊤ V_reg (fun _ _ ↦ trivial) =
        (subvarietyToSpecC toSpecC η).appLE ⊤ V_Z (fun _ _ ↦ trivial) ≫ isoApp.hom := by
      change _ = _ ≫ Zreg.ι.app V_Z
      rw [← Zreg.ι.appLE_eq_app]
      exact (scheme_appLE_comp Zreg.ι (subvarietyToSpecC toSpecC η) ⊤ V_Z V_reg
        (fun _ _ ↦ trivial) le_rfl).symm
    rw [hfac, CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      isoApp.commRingCatIsoToRingEquiv hsm_VZ
  · have hlt := coheight_lt_of_mem_subvarietySingSet (toSpecC := toSpecC)
      (by rw [hη]; exact ENat.natCast_ne_top p) hx
    rw [hη] at hlt
    exact Order.add_one_le_of_lt hlt

/-- **Existence of Holomorphic Submanifold Charts on `Z_reg(ℂ)`**:
At EVERY smooth complex point `z ∈ subvarietySmoothComplexPoints η` of an irreducible subvariety
`closure {η}` of codimension `p` (`Order.coheight η = p`), there exists a
`HolomorphicSubmanifoldChart d p toSpecC η z`! -/
theorem exists_holomorphicSubmanifoldChart_subvariety {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (z : ComplexPoints toSpecC)
    (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η) :
    Nonempty (HolomorphicSubmanifoldChart d p toSpecC η z) := by
  have hz_cl : z.toSchemePoint ∈ Set.range (subvarietyIncl η) := by
    rw [range_subvarietyIncl]
    have := hz.1
    rwa [subvarietyComplexPoints_eq_preimage] at this
  obtain ⟨zZ, hzZ_eq⟩ := hz_cl
  have hzZ_reg : zZ ∈ subvarietySmoothLocus (toSpecC := toSpecC) η := by
    by_contra hnot
    exact hz.2 ⟨zZ, hnot, hzZ_eq⟩
  obtain ⟨r, V_Z, hVZ_aff, hzZ_VZ, _, hsm_VZ, hrd, hcoh⟩ :=
    exists_smooth_nbhd_codim_subvariety (d := d) (toSpecC := toSpecC) η ⟨zZ, hzZ_reg⟩
  have hp_eq : p = d - r := by
    rw [hη] at hcoh
    exact WithTop.coe_inj.mp hcoh
  subst hp_eq
  exact (subvariety_local_codim_and_chart_at η z hz V_Z hVZ_aff zZ hzZ_eq hzZ_VZ hsm_VZ).2.2

end ExactCodimensionAndCharts

-- === SECTION 3: Finite Smooth Complex Submanifold Stratification ===

section SmoothStratification

/-- **Finite Smooth Complex Submanifold Stratification** of a Zariski-closed subset `Y ⊆ X` of
codimension `≥ c`: a finite filtration `∅ = Y_0 ⊆ Y_1 ⊆ ... ⊆ Y_k = Y` by Zariski-closed subsets
such that each difference `Y_{i+1} \ Y_i` is a smooth locally closed subvariety of pure
codimension `p_i ≥ c`, sliced out of `closure {η_i}` away from `subvarietySingSet η_i ⊆ Y_i`. -/
structure SmoothStratification {X : Scheme.{u}} (d c : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (Y : Set X) where
  length : ℕ
  closed : Fin (length + 1) → Set X
  isClosed_closed : ∀ i, IsClosed (closed i)
  closed_zero : closed 0 = ∅
  closed_last : closed (Fin.last length) = Y
  mono : ∀ i : Fin length, closed i.castSucc ⊆ closed i.succ
  stratumPoint : Fin length → X
  stratumCodim : Fin length → ℕ
  codim_ge : ∀ i : Fin length, c ≤ stratumCodim i
  coheight_eq : ∀ i : Fin length, Order.coheight (stratumPoint i) = (stratumCodim i : ℕ∞)
  closed_succ_eq : ∀ i : Fin length,
    closed i.succ = closed i.castSucc ∪ closure {stratumPoint i}
  sing_subset : ∀ i : Fin length,
    subvarietySingSet (toSpecC := toSpecC) (stratumPoint i) ⊆ closed i.castSucc

/-- Every Zariski-closed subset `Y ⊆ X` whose points all have `Order.coheight ≥ c` admits a
`SmoothStratification d c toSpecC Y` (via Noetherian induction on `Closeds X`). -/
theorem exists_smoothStratification_of_codim_ge {X : Scheme.{u}} {d c : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (Y : Set X) (hY_closed : IsClosed Y)
    (hY_codim : ∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y) :
    Nonempty (SmoothStratification d c toSpecC Y) := by
  classical
  have : IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian toSpecC
      isCompact_univ := (compactSpace_of_isProperToSpecC toSpecC).isCompact_univ }
  have : TopologicalSpace.NoetherianSpace X := inferInstance
  -- Strong induction on `K : TopologicalSpace.Closeds X` using `WellFoundedLT (Closeds X)`.
  have hind : ∀ (K : TopologicalSpace.Closeds X),
      (∀ y ∈ (K : Set X), (c : ℕ∞) ≤ Order.coheight y) →
      Nonempty (SmoothStratification d c toSpecC (K : Set X)) := by
    intro K
    induction K using WellFoundedLT.induction with
    | ind K ih =>
    intro hK_codim
    by_cases hK_empty : (K : Set X) = ∅
    · exact ⟨{
        length := 0
        closed := fun _ ↦ ∅
        isClosed_closed := fun _ ↦ isClosed_empty
        closed_zero := rfl
        closed_last := hK_empty.symm
        mono := fun i ↦ i.elim0
        stratumPoint := fun i ↦ i.elim0
        stratumCodim := fun i ↦ i.elim0
        codim_ge := fun i ↦ i.elim0
        coheight_eq := fun i ↦ i.elim0
        closed_succ_eq := fun i ↦ i.elim0
        sing_subset := fun i ↦ i.elim0
      }⟩
    · obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hK_empty
      have : TopologicalSpace.NoetherianSpace ↥(K : Set X) := inferInstance
      let C : Set ↥(K : Set X) := irreducibleComponent (⟨y₀, hy₀⟩ : ↥(K : Set X))
      have hC_mem : C ∈ irreducibleComponents ↥(K : Set X) :=
        irreducibleComponent_mem_irreducibleComponents (⟨y₀, hy₀⟩ : ↥(K : Set X))
      have hC_irr : IsIrreducible C := isIrreducible_irreducibleComponent
      have hC_closed_sub : IsClosed C := isClosed_irreducibleComponent
      let CX : Set X := Subtype.val '' C
      have hCX_irr : IsIrreducible CX := hC_irr.image Subtype.val continuous_subtypeVal.continuousOn
      have hCX_closed : IsClosed CX :=
        K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap C hC_closed_sub
      have hCX_sub_K : CX ⊆ (K : Set X) := by
        rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy
      obtain ⟨η, hη_gen⟩ := QuasiSober.sober hCX_irr hCX_closed
      have hCX_eq_cl : CX = closure {η} := hη_gen.symm
      have hη_K : η ∈ (K : Set X) := hCX_sub_K (hCX_eq_cl ▸ subset_closure (Set.mem_singleton η))
      have hη_le_d : Order.coheight η ≤ (d : ℕ∞) :=
        coheight_le_dim_of_smooth (d := d) (toSpecC := toSpecC) η
      have hη_ne_top : Order.coheight η ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hη_le_d
      obtain ⟨p, hp_eq⟩ := ENat.ne_top_iff_exists.mp hη_ne_top
      have hη_coh : Order.coheight η = (p : ℕ∞) := hp_eq.symm
      have hc_le_p : c ≤ p := by
        have h1 := hK_codim η hη_K
        rw [hη_coh] at h1
        exact WithTop.coe_le_coe.mp h1
      -- Peel off `C`: form `K' := Z_sing(η) ∪ ⋃_{D ≠ C} D`.
      let restSet : Set (Set X) :=
        (fun D : Set ↥(K : Set X) ↦ Subtype.val '' D) ''
          (irreducibleComponents ↥(K : Set X) \ {C})
      have hrest_fin : restSet.Finite :=
        (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff).image _
      have hrest_closed : IsClosed (⋃₀ restSet) := by
        refine hrest_fin.isClosed_sUnion fun S hS ↦ ?_
        rcases hS with ⟨D, ⟨hD_mem, _⟩, rfl⟩
        exact K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap D
          (isClosed_of_mem_irreducibleComponents D hD_mem)
      let K'set : Set X := subvarietySingSet (toSpecC := toSpecC) η ∪ ⋃₀ restSet
      have hK'_closed : IsClosed K'set :=
        (isClosed_subvarietySingSet (toSpecC := toSpecC) η).union hrest_closed
      let K' : TopologicalSpace.Closeds X := ⟨K'set, hK'_closed⟩
      have hK'_sub_K : (K' : Set X) ⊆ (K : Set X) := by
        intro x hx
        rcases hx with hx_sing | ⟨S, ⟨D, _, rfl⟩, ⟨⟨y, hy⟩, _, rfl⟩⟩
        · exact hCX_sub_K
            (hCX_eq_cl ▸ subvarietySingSet_subset_closure (toSpecC := toSpecC) η hx_sing)
        · exact hy
      have hη_not_K' : η ∉ (K' : Set X) := by
        rintro (h1 | ⟨S, ⟨D, ⟨hD_mem, hD_ne⟩, rfl⟩, ⟨⟨y, hy⟩, hyD, hy_eq⟩⟩)
        · exact notMem_subvarietySingSet_self (toSpecC := toSpecC) η h1
        · have hη_in_D : η ∈ Subtype.val '' D := ⟨⟨y, hy⟩, hyD, hy_eq⟩
          have hDX_closed : IsClosed (Subtype.val '' D) :=
            K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap D
              (isClosed_of_mem_irreducibleComponents D hD_mem)
          have hcl_sub : closure {η} ⊆ Subtype.val '' D :=
            closure_minimal (Set.singleton_subset_iff.mpr hη_in_D) hDX_closed
          have hC_sub_D : C ⊆ D := by
            intro z hz
            have hzX : z.val ∈ Subtype.val '' D := hcl_sub (hCX_eq_cl ▸ ⟨z, hz, rfl⟩)
            rcases hzX with ⟨z', hz'D, hz'eq⟩
            exact Subtype.ext hz'eq ▸ hz'D
          have hCD : C = D := hC_mem.eq_of_le hD_mem.1 hC_sub_D
          exact hD_ne hCD.symm
      have hK'_lt_K : K' < K :=
        lt_of_le_of_ne hK'_sub_K (fun heq ↦ hη_not_K' (heq.symm ▸ hη_K))
      have hK_eq_union : (K : Set X) = (K' : Set X) ∪ closure {η} := by
        ext x; constructor
        · intro hx
          have hx_comp := mem_irreducibleComponent (x := (⟨x, hx⟩ : ↥(K : Set X)))
          let Dx := irreducibleComponent (⟨x, hx⟩ : ↥(K : Set X))
          by_cases hDx : Dx = C
          · right; rw [← hCX_eq_cl]; exact ⟨⟨x, hx⟩, hDx ▸ hx_comp, rfl⟩
          · left; right
            refine ⟨Subtype.val '' Dx,
              ⟨Dx, ⟨irreducibleComponent_mem_irreducibleComponents _, hDx⟩, rfl⟩,
              ⟨⟨x, hx⟩, hx_comp, rfl⟩⟩
        · rintro (hx' | hxcl)
          · exact hK'_sub_K hx'
          · exact hCX_sub_K (hCX_eq_cl ▸ hxcl)
      obtain ⟨S'⟩ := ih K' hK'_lt_K (fun y hy ↦ hK_codim y (hK'_sub_K hy))
      -- Append the top stratum `η` to `S'`!
      let closedNew : Fin (S'.length + 1 + 1) → Set X :=
        Fin.snoc (α := fun _ ↦ Set X) S'.closed (K : Set X)
      let ptNew : Fin (S'.length + 1) → X :=
        Fin.snoc (α := fun _ ↦ X) S'.stratumPoint η
      let codimNew : Fin (S'.length + 1) → ℕ :=
        Fin.snoc (α := fun _ ↦ ℕ) S'.stratumCodim p
      exact ⟨{
        length := S'.length + 1
        closed := closedNew
        isClosed_closed := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [closedNew, K.isClosed]
          · simpa [closedNew] using S'.isClosed_closed j
        closed_zero := by
          have h0 : (0 : Fin (S'.length + 1 + 1)) = (0 : Fin (S'.length + 1)).castSucc := rfl
          rw [h0]; dsimp only [closedNew]; rw [Fin.snoc_castSucc]; exact S'.closed_zero
        closed_last := by simp [closedNew]
        mono := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · dsimp only [closedNew]
            have hl : (Fin.last S'.length).succ = Fin.last (S'.length + 1) := rfl
            rw [hl, Fin.snoc_castSucc, Fin.snoc_last, S'.closed_last]
            exact hK'_sub_K
          · dsimp only [closedNew]
            rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact S'.mono j
        stratumPoint := ptNew
        stratumCodim := codimNew
        codim_ge := fun i ↦ Fin.lastCases (by simp [codimNew, hc_le_p])
          (fun j ↦ by simp [codimNew, S'.codim_ge j]) i
        coheight_eq := fun i ↦ Fin.lastCases (by simp [ptNew, codimNew, hη_coh])
          (fun j ↦ by simp [ptNew, codimNew, S'.coheight_eq j]) i
        closed_succ_eq := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · dsimp only [closedNew, ptNew]
            have hl : (Fin.last S'.length).succ = Fin.last (S'.length + 1) := rfl
            rw [hl, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last, S'.closed_last]
            exact hK_eq_union
          · dsimp only [closedNew, ptNew]
            rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact S'.closed_succ_eq j
        sing_subset := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · dsimp only [closedNew, ptNew]
            rw [Fin.snoc_last, Fin.snoc_castSucc, S'.closed_last]
            exact Set.subset_union_left
          · dsimp only [closedNew, ptNew]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact S'.sing_subset j
      }⟩
  exact hind ⟨Y, hY_closed⟩ hY_codim

end SmoothStratification

-- === SECTION 4: Global Plurisubharmonic Defining Function (φ_Y) ===

section GlobalPshDefining

/-- **1D Complex Laplacian Identity for `log (∑ |h_ℓ(t)|²)`**:
For ANY finite family of holomorphic functions `h : Fin m → ℂ → ℂ` at `0` with
`S := ∑ ℓ, Complex.normSq (h ℓ 0) > 0`, let `u(x) := log(∑ |h ℓ x|²)` (`x : ℝ`) and
`v(y) := log(∑ |h ℓ (i y)|²)` (`y : ℝ`). Then:
`(1 / 4) * (u''(0) + v''(0)) = ((∑ |h ℓ 0|²) * (∑ |h' ℓ 0|²) - |⟨h' 0, h 0⟩|²) / S² ≥ 0`! -/
theorem laplacian_log_sum_normSq_holomorphic {m : ℕ} (h : Fin m → ℂ → ℂ)
    (hh : ∀ ℓ, ContDiffAt ℂ ω (h ℓ) 0)
    (hpos : 0 < ∑ ℓ : Fin m, Complex.normSq (h ℓ 0)) :
    let g : ℂ → ℝ := fun t ↦ ∑ ℓ : Fin m, Complex.normSq (h ℓ t)
    let u : ℝ → ℝ := fun x ↦ Real.log (g (x : ℂ))
    let v : ℝ → ℝ := fun y ↦ Real.log (g ((y : ℂ) * Complex.I))
    (1 / 4 : ℝ) * (deriv (deriv u) 0 + deriv (deriv v) 0) =
      ((∑ ℓ : Fin m, Complex.normSq (h ℓ 0)) *
          (∑ ℓ : Fin m, Complex.normSq (deriv (h ℓ) 0)) -
        Complex.normSq (stdHermitianInner (fun ℓ ↦ deriv (h ℓ) 0) (fun ℓ ↦ h ℓ 0))) /
        (∑ ℓ : Fin m, Complex.normSq (h ℓ 0)) ^ 2 ∧
    0 ≤ (1 / 4 : ℝ) * (deriv (deriv u) 0 + deriv (deriv v) 0) := by
  intro g u v
  -- Helper: compute 1st and 2nd real derivatives of `t ↦ |f(c * t)|²` for holomorphic `f`.
  have hreal_dir : ∀ (c : ℂ) (hc : Complex.normSq c = 1),
      let G : ℝ → ℝ := fun s ↦ g ((s : ℂ) * c)
      HasDerivAt G (2 * (∑ ℓ : Fin m, star (h ℓ 0) * (c * deriv (h ℓ) 0)).re) 0 ∧
      HasDerivAt (deriv G)
        (2 * ∑ ℓ : Fin m, Complex.normSq (deriv (h ℓ) 0) +
          2 * (∑ ℓ : Fin m, star (h ℓ 0) * (c ^ 2 * deriv (deriv (h ℓ)) 0)).re) 0 := by
    intro c hc G
    -- First compute `deriv` of `s ↦ Complex.normSq (h ℓ (s * c))` near `0`!
    have hterm : ∀ ℓ : Fin m,
        (∀ᶠ s : ℝ in 𝓝 0,
          HasDerivAt (fun r : ℝ ↦ Complex.normSq (h ℓ ((r : ℂ) * c)))
            (2 * (star (h ℓ ((s : ℂ) * c)) * (c * deriv (h ℓ) ((s : ℂ) * c))).re) s) ∧
        HasDerivAt
          (fun s : ℝ ↦ 2 * (star (h ℓ ((s : ℂ) * c)) * (c * deriv (h ℓ) ((s : ℂ) * c))).re)
          (2 * Complex.normSq (deriv (h ℓ) 0) +
            2 * (star (h ℓ 0) * (c ^ 2 * deriv (deriv (h ℓ)) 0)).re) 0 := by
      intro ℓ
      have hcd1 : ∀ᶠ z : ℂ in 𝓝 0, ContDiffAt ℂ ω (h ℓ) z := (hh ℓ).eventually (by simp)
      have hmap : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * c) 0 :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      have hcd_s : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℂ ω (h ℓ) ((s : ℂ) * c) := by
        have h0 : ((0 : ℝ) : ℂ) * c = 0 := by simp
        rw [← h0] at hcd1
        exact hmap.eventually hcd1
      have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (r : ℂ) * c) c s := fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        simpa using h1.mul_const c
      have hcomp_deriv : ∀ s : ℝ, ContDiffAt ℂ ω (h ℓ) ((s : ℂ) * c) →
          HasDerivAt (fun r : ℝ ↦ h ℓ ((r : ℂ) * c)) (c * deriv (h ℓ) ((s : ℂ) * c)) s := by
        intro s hs
        have hd : HasDerivAt (h ℓ) (deriv (h ℓ) ((s : ℂ) * c)) ((s : ℂ) * c) :=
          (hs.differentiableAt (by simp)).hasDerivAt
        have hcomp := hd.scomp s (hlin s)
        simpa only [Function.comp_def, smul_eq_mul] using hcomp
      have h1 : ∀ᶠ s : ℝ in 𝓝 0,
          HasDerivAt (fun r : ℝ ↦ Complex.normSq (h ℓ ((r : ℂ) * c)))
            (2 * (star (h ℓ ((s : ℂ) * c)) * (c * deriv (h ℓ) ((s : ℂ) * c))).re) s := by
        filter_upwards [hcd_s] with s hs
        have hf := hcomp_deriv s hs
        have hre : HasDerivAt (fun r : ℝ ↦ (h ℓ ((r : ℂ) * c)).re)
            (c * deriv (h ℓ) ((s : ℂ) * c)).re s :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
        have him : HasDerivAt (fun r : ℝ ↦ (h ℓ ((r : ℂ) * c)).im)
            (c * deriv (h ℓ) ((s : ℂ) * c)).im s :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
        have hsq := (hre.mul hre).add (him.mul him)
        convert hsq using 1
        · funext r; exact Complex.normSq_apply _
        · simp [Complex.mul_re]; ring
      refine ⟨h1, ?_⟩
      -- Second derivative at `0`: differentiate `2 * Re(conj(h ℓ (s c)) * c * h' ℓ (s c))`.
      have h0c : ((0 : ℝ) : ℂ) * c = 0 := by simp
      have hf0 : HasDerivAt (fun r : ℝ ↦ h ℓ ((r : ℂ) * c)) (c * deriv (h ℓ) 0) 0 := by
        simpa [h0c] using hcomp_deriv 0 (by simpa [h0c] using hh ℓ)
      have hfd_cd : ContDiffAt ℂ ω (deriv (h ℓ)) 0 := by
        obtain ⟨U, hU_nhds, hU_on⟩ := (hh ℓ).contDiffOn (le_rfl : (ω : WithTop ℕ∞) ≤ ω) (by simp)
        obtain ⟨V, hVU, hV_open, h0V⟩ := mem_nhds_iff.mp hU_nhds
        exact ((hU_on.mono hVU).deriv_of_isOpen hV_open (by simp)).contDiffAt
          (hV_open.mem_nhds h0V)
      have hfd0 : HasDerivAt (fun r : ℝ ↦ deriv (h ℓ) ((r : ℂ) * c))
          (c * deriv (deriv (h ℓ)) 0) 0 := by
        have hd : HasDerivAt (deriv (h ℓ)) (deriv (deriv (h ℓ)) 0) 0 :=
          (hfd_cd.differentiableAt (by simp)).hasDerivAt
        have hd' : HasDerivAt (deriv (h ℓ)) (deriv (deriv (h ℓ)) 0) (((0 : ℝ) : ℂ) * c) := by
          rwa [h0c]
        have hcomp := hd'.scomp (0 : ℝ) (hlin 0)
        simpa only [Function.comp_def, smul_eq_mul] using hcomp
      have hconj0 : HasDerivAt (fun r : ℝ ↦ star (h ℓ ((r : ℂ) * c)))
          (star (c * deriv (h ℓ) 0)) 0 :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf0
      have hprod0 := hconj0.mul (hfd0.const_mul c)
      have hre0 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hprod0).const_mul (2 : ℝ)
      refine hre0.congr_deriv ?_
      simp only [Complex.ofReal_zero, zero_mul, Complex.reCLM_apply]
      have hnorm : (star (c * deriv (h ℓ) 0) * (c * deriv (h ℓ) 0)).re =
          Complex.normSq (deriv (h ℓ) 0) := by
        rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re,
          map_mul, hc, one_mul]
      have hring : star (h ℓ 0) * (c * (c * deriv (deriv (h ℓ)) 0)) =
          star (h ℓ 0) * (c ^ 2 * deriv (deriv (h ℓ)) 0) := by ring
      rw [Complex.add_re, hnorm, hring]
      ring
    have hG_ev : ∀ᶠ s : ℝ in 𝓝 0,
        HasDerivAt G (2 * (∑ ℓ : Fin m, star (h ℓ ((s : ℂ) * c)) *
          (c * deriv (h ℓ) ((s : ℂ) * c))).re) s := by
      have hall : ∀ᶠ s : ℝ in 𝓝 0, ∀ ℓ : Fin m,
          HasDerivAt (fun r : ℝ ↦ Complex.normSq (h ℓ ((r : ℂ) * c)))
            (2 * (star (h ℓ ((s : ℂ) * c)) * (c * deriv (h ℓ) ((s : ℂ) * c))).re) s :=
        eventually_all.mpr fun ℓ ↦ (hterm ℓ).1
      filter_upwards [hall] with s hs
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ ↦ hs ℓ
      convert hsum using 1
      rw [← Finset.mul_sum, ← Complex.re_sum]
    have hG0 : HasDerivAt G (2 * (∑ ℓ : Fin m, star (h ℓ 0) * (c * deriv (h ℓ) 0)).re) 0 := by
      simpa using hG_ev.self_of_nhds
    have hdG_eq : deriv G =ᶠ[𝓝 0]
        fun s ↦ ∑ ℓ : Fin m, 2 * (star (h ℓ ((s : ℂ) * c)) *
          (c * deriv (h ℓ) ((s : ℂ) * c))).re := by
      filter_upwards [hG_ev] with s hs
      rw [hs.deriv, Complex.re_sum, Finset.mul_sum]
    have hdG0 : HasDerivAt (deriv G)
        (2 * ∑ ℓ : Fin m, Complex.normSq (deriv (h ℓ) 0) +
          2 * (∑ ℓ : Fin m, star (h ℓ 0) * (c ^ 2 * deriv (deriv (h ℓ)) 0)).re) 0 := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ ↦ (hterm ℓ).2
      refine hsum.congr_of_eventuallyEq hdG_eq |>.congr_deriv ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Complex.re_sum]
    exact ⟨hG0, hdG0⟩
  -- Helper: `(log G)''(0) = (G(0) * G''(0) - (G'(0))²) / G(0)²` for any `G` with `G 0 > 0`.
  have hlog_dd : ∀ (G : ℝ → ℝ) (g1 g2 : ℝ), G 0 = g 0 →
      (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ G s) →
      HasDerivAt G g1 0 → HasDerivAt (deriv G) g2 0 →
      deriv (deriv (fun s ↦ Real.log (G s))) 0 = (g 0 * g2 - g1 ^ 2) / (g 0) ^ 2 := by
    intro G g1 g2 hG0 hdiff_ev hG1 hG2
    have hG_pos_ev : ∀ᶠ s in 𝓝 0, G s ≠ 0 :=
      (hG1.continuousAt.eventually (isOpen_ne.mem_nhds (by rw [hG0]; exact ne_of_gt hpos)))
    have hdlog_ev : deriv (fun s ↦ Real.log (G s)) =ᶠ[𝓝 0] fun s ↦ deriv G s / G s := by
      filter_upwards [hdiff_ev, hG_pos_ev] with s hds hGs
      exact (hds.hasDerivAt.log hGs).deriv
    have hdiv : HasDerivAt (fun s ↦ deriv G s / G s)
        ((g2 * G 0 - deriv G 0 * g1) / (G 0) ^ 2) 0 :=
      hG2.div hG1 (by rw [hG0]; exact ne_of_gt hpos)
    rw [Filter.EventuallyEq.deriv_eq hdlog_ev, hdiv.deriv, hG0, hG1.deriv]
    ring
  -- Apply `hreal_dir` to `c = 1` and `c = Complex.I`!
  have h1 := hreal_dir 1 (by simp)
  have hI := hreal_dir Complex.I (by simp)
  have hdiff_ev : ∀ (c : ℂ), ∀ᶠ s : ℝ in 𝓝 0,
      DifferentiableAt ℝ (fun r : ℝ ↦ g ((r : ℂ) * c)) s := by
    intro c
    have hall : ∀ᶠ s : ℝ in 𝓝 0, ∀ ℓ : Fin m, ContDiffAt ℂ ω (h ℓ) ((s : ℂ) * c) :=
      eventually_all.mpr fun ℓ ↦
        ((Complex.continuous_ofReal.mul continuous_const).continuousAt).eventually
          (by simpa using (hh ℓ).eventually (by simp))
    filter_upwards [hall] with s hs
    refine DifferentiableAt.fun_sum fun ℓ _ ↦ ?_
    have hd : DifferentiableAt ℝ (fun r : ℝ ↦ h ℓ ((r : ℂ) * c)) s :=
      ((hs ℓ).differentiableAt (by simp)).restrictScalars ℝ |>.comp s
        (Complex.ofRealCLM.differentiableAt.mul (differentiableAt_const c))
    have hre := Complex.reCLM.differentiableAt.comp s hd
    have him := Complex.imCLM.differentiableAt.comp s hd
    have heq : (fun r : ℝ ↦ Complex.normSq (h ℓ ((r : ℂ) * c))) =
        fun r : ℝ ↦ (h ℓ ((r : ℂ) * c)).re * (h ℓ ((r : ℂ) * c)).re +
          (h ℓ ((r : ℂ) * c)).im * (h ℓ ((r : ℂ) * c)).im := by
      funext r; exact Complex.normSq_apply _
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  have hu_eq : u = fun x : ℝ ↦ Real.log (g ((x : ℂ) * 1)) := by funext x; simp [u]
  have hu_dd := hlog_dd (fun x : ℝ ↦ g ((x : ℂ) * 1)) _ _ (by simp) (hdiff_ev 1) h1.1 h1.2
  have hv_dd := hlog_dd (fun y : ℝ ↦ g ((y : ℂ) * Complex.I)) _ _ (by simp)
    (hdiff_ev Complex.I) hI.1 hI.2
  rw [← hu_eq] at hu_dd
  let A : ℂ := ∑ ℓ : Fin m, star (h ℓ 0) * deriv (h ℓ) 0
  let B : ℂ := ∑ ℓ : Fin m, star (h ℓ 0) * deriv (deriv (h ℓ)) 0
  have h1_re : (∑ ℓ : Fin m, star (h ℓ 0) * ((1 : ℂ) * deriv (h ℓ) 0)).re = A.re := by
    simp [A]
  have hI_re : (∑ ℓ : Fin m, star (h ℓ 0) * (Complex.I * deriv (h ℓ) 0)).re = -A.im := by
    have hsum : ∑ ℓ : Fin m, star (h ℓ 0) * (Complex.I * deriv (h ℓ) 0) = Complex.I * A := by
      dsimp only [A]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; simp
  have h1_B : (∑ ℓ : Fin m, star (h ℓ 0) * ((1 : ℂ) ^ 2 * deriv (deriv (h ℓ)) 0)).re = B.re := by
    simp [B]
  have hI_B : (∑ ℓ : Fin m, star (h ℓ 0) * (Complex.I ^ 2 * deriv (deriv (h ℓ)) 0)).re = -B.re := by
    have hsum : ∑ ℓ : Fin m, star (h ℓ 0) * (Complex.I ^ 2 * deriv (deriv (h ℓ)) 0) = -B := by
      dsimp only [B]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.I_sq]; ring
    rw [hsum, Complex.neg_re]
  have hA_normSq : A.re ^ 2 + A.im ^ 2 =
      Complex.normSq (stdHermitianInner (fun ℓ ↦ deriv (h ℓ) 0) (fun ℓ ↦ h ℓ 0)) := by
    have hconj : stdHermitianInner (fun ℓ ↦ deriv (h ℓ) 0) (fun ℓ ↦ h ℓ 0) = star A :=
      (stdHermitianInner_conj_symm (fun ℓ ↦ h ℓ 0) (fun ℓ ↦ deriv (h ℓ) 0)).symm
    rw [hconj, Complex.star_def, Complex.normSq_conj, Complex.normSq_apply]; ring
  have hformula : (1 / 4 : ℝ) * (deriv (deriv u) 0 + deriv (deriv v) 0) =
      ((∑ ℓ : Fin m, Complex.normSq (h ℓ 0)) *
          (∑ ℓ : Fin m, Complex.normSq (deriv (h ℓ) 0)) -
        Complex.normSq (stdHermitianInner (fun ℓ ↦ deriv (h ℓ) 0) (fun ℓ ↦ h ℓ 0))) /
        (∑ ℓ : Fin m, Complex.normSq (h ℓ 0)) ^ 2 := by
    rw [hu_dd, hv_dd, h1_re, hI_re, h1_B, hI_B, ← hA_normSq]
    dsimp only [g]
    ring
  refine ⟨hformula, ?_⟩
  rw [hformula]
  refine div_nonneg ?_ (sq_nonneg _)
  have hlag := complex_lagrange_identity (fun ℓ ↦ h ℓ 0) (fun ℓ ↦ deriv (h ℓ) 0)
  have hsum_nonneg : 0 ≤ ∑ j : Fin m, ∑ k : Fin m,
      Complex.normSq (h j 0 * deriv (h k) 0 - h k 0 * deriv (h j) 0) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

/-- **Global Plurisubharmonic Defining Function (`φ_Y`)** for a Zariski-closed subset `Y ⊆ X`:
constructed from same-degree `D ≥ 1` homogeneous polynomials cutting out `e(Y) ⊆ ℙ^N_ℂ`,
globally `C^∞`, nonnegative, vanishing precisely on `Y(ℂ)`, and satisfying the exact Levi-form
lower bound `i ∂∂̄(log φ) ≥ -D · ω_FS` along every holomorphic curve! -/
structure GlobalPshDefiningFunction {X : Scheme.{u}} {d : ℕ}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (Y : Set X) where
  embedding : ProjectiveEmbedding toSpecC
  ambientDeg : ℕ
  ambientDeg_pos : 1 ≤ ambientDeg
  numCount : ℕ
  numPoly : Fin numCount → ProjRing.{u} embedding.ambientDim
  numPoly_homog : ∀ ℓ, numPoly ℓ ∈ projGrading.{u} embedding.ambientDim ambientDeg
  toFun : ComplexPoints toSpecC → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  eq_zero_iff : ∀ x, toFun x = 0 ↔ x.toSchemePoint ∈ Y
  chart_formula : ∀ (i : Fin (embedding.ambientDim + 1)) (x : ComplexPoints toSpecC)
      (_hx : (ComplexPoints.map embedding.hom embedding.comm x).toSchemePoint ∈
        projBasicOpen.{u} embedding.ambientDim i),
      let z := projSpaceOpenChart.{u} embedding.ambientDim i
        (ComplexPoints.map embedding.hom embedding.comm x)
      toFun x =
        (∑ ℓ : Fin numCount,
          Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) z) (numPoly ℓ))) /
        (1 + ∑ k : Fin embedding.ambientDim, Complex.normSq (z k)) ^ ambientDeg
  contMDiff_toFun :
    @ContMDiff ℝ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℝ, Fin d → ℂ))
      (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
      ℝ _ _ ℝ _ (𝓘(ℝ, ℝ)) ℝ _ _ ∞ toFun
  levi_lower_bound :
    ∀ (i : Fin (embedding.ambientDim + 1)) (F : ℂ → (Fin embedding.ambientDim → ℂ)),
      ContDiffAt ℂ ω F 0 →
      (0 < ∑ ℓ : Fin numCount,
        Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) (F 0)) (numPoly ℓ))) →
      let φc : (Fin embedding.ambientDim → ℂ) → ℝ := fun z ↦
        (∑ ℓ : Fin numCount,
          Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) z) (numPoly ℓ))) /
        (1 + ∑ k : Fin embedding.ambientDim, Complex.normSq (z k)) ^ ambientDeg
      let u : ℝ → ℝ := fun x ↦ Real.log (φc (F (x : ℂ)))
      let v : ℝ → ℝ := fun y ↦ Real.log (φc (F ((y : ℂ) * Complex.I)))
      0 ≤ (1 / 4 : ℝ) * (deriv (deriv u) 0 + deriv (deriv v) 0) +
        (ambientDeg : ℝ) * (fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re

/-- **Existence of a Global Plurisubharmonic Defining Function** for ANY Zariski-closed `Y ⊆ X`. -/
theorem exists_global_psh_defining_function {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC]
    (Y : Set X) (hY : IsClosed Y) :
    Nonempty (GlobalPshDefiningFunction (d := d) toSpecC Y) := by
  classical
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let N := e.ambientDim
  let YP : Set (ProjectiveSpectrum (projGrading.{u} N)) := e.hom '' Y
  have hYP_closed : IsClosed YP := e.hom.isClosedEmbedding.isClosedMap Y hY
  let I : HomogeneousIdeal (projGrading.{u} N) :=
    ProjectiveSpectrum.vanishingIdeal (𝒜 := projGrading.{u} N) YP
  have hYP_zero : ProjectiveSpectrum.zeroLocus (projGrading.{u} N) (I : Set (ProjRing.{u} N)) =
      YP := by
    rw [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure (projGrading.{u} N) YP,
      hYP_closed.closure_eq]
  -- Extract finitely many homogeneous generators of `I.toIdeal` (since `ProjRing N` is Noetherian).
  have : IsNoetherianRing (ProjRing.{u} N) := MvPolynomial.isNoetherianRing
  obtain ⟨Sfin, hSfin_span⟩ := IsNoetherian.noetherian I.toIdeal
  -- Decompose each generator in `Sfin` into its homogeneous components.
  let compList : List (Σ k : ℕ, { p : ProjRing.{u} N // p ∈ projGrading.{u} N k ∧ p ∈ I }) :=
    Sfin.attach.toList.flatMap fun (f : { p : ProjRing.{u} N // p ∈ Sfin }) ↦
      have hfI : f.val ∈ I := by
        rw [← HomogeneousIdeal.mem_iff, ← hSfin_span]
        exact Ideal.subset_span f.property
      ((DirectSum.decompose (projGrading.{u} N) f.val).support.toList).map fun k ↦
        ⟨k, ⟨(DirectSum.decompose (projGrading.{u} N) f.val k).val,
          (DirectSum.decompose (projGrading.{u} N) f.val k).property,
          I.isHomogeneous k hfI⟩⟩
  let m := compList.length
  let deg : Fin m → ℕ := fun j ↦ (compList.get j).1
  let hgen : Fin m → ProjRing.{u} N := fun j ↦ (compList.get j).2.val
  have hhgen_hom : ∀ j, hgen j ∈ projGrading.{u} N (deg j) := fun j ↦ (compList.get j).2.property.1
  have hhgen_mem : ∀ j, hgen j ∈ I := fun j ↦ (compList.get j).2.property.2
  have hspan_hgen : Ideal.span (Set.range hgen) = I.toIdeal := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hhgen_mem j
    · rw [← hSfin_span, Ideal.span_le]
      intro f hf
      have hdecomp : f = ∑ k ∈ (DirectSum.decompose (projGrading.{u} N) f).support,
          (DirectSum.decompose (projGrading.{u} N) f k).val :=
        (DirectSum.sum_support_decompose (projGrading.{u} N) f).symm
      rw [hdecomp]
      refine Ideal.sum_mem _ fun k hk ↦ Ideal.subset_span ?_
      have hfI : f ∈ I := by
        rw [← HomogeneousIdeal.mem_iff, ← hSfin_span]; exact Ideal.subset_span hf
      have hmem_list : ⟨k, ⟨(DirectSum.decompose (projGrading.{u} N) f k).val,
          (DirectSum.decompose (projGrading.{u} N) f k).property,
          I.isHomogeneous k hfI⟩⟩ ∈ compList := by
        dsimp only [compList]
        rw [List.mem_flatMap]
        refine ⟨⟨f, hf⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
        rw [List.mem_map]
        exact ⟨k, Finset.mem_toList.mpr hk, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem_list
      exact ⟨j, congrArg (fun x ↦ x.2.val) hj⟩
  -- Equal-degree homogenization to `D := max 1 (Finset.univ.sup deg)`!
  let D : ℕ := max 1 (Finset.univ.sup deg)
  have hD_pos : 1 ≤ D := le_max_left _ _
  have hdeg_le : ∀ j : Fin m, deg j ≤ D := fun j ↦
    (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  let idxEquiv : Fin (m * (N + 1)) ≃ Fin m × Fin (N + 1) := finProdFinEquiv.symm
  let g : Fin (m * (N + 1)) → ProjRing.{u} N := fun ℓ ↦
    let ja := idxEquiv ℓ
    hgen ja.1 * (MvPolynomial.X ja.2) ^ (D - deg ja.1)
  have hg_hom : ∀ ℓ, g ℓ ∈ projGrading.{u} N D := by
    intro ℓ
    let ja := idxEquiv ℓ
    have h1 := hhgen_hom ja.1
    have h2 : (MvPolynomial.X ja.2 : ProjRing.{u} N) ^ (D - deg ja.1) ∈
        projGrading.{u} N (D - deg ja.1) := by
      simpa using SetLike.pow_mem_graded (D - deg ja.1) (mem_projGrading_X N ja.2)
    have hmul := SetLike.mul_mem_graded h1 h2
    rwa [Nat.add_sub_of_le (hdeg_le ja.1)] at hmul
  -- Homogeneity of `evalMvPolyC` on `projGrading N k`.
  have heval_scale : ∀ (p : ProjRing.{u} N) (k : ℕ), p ∈ projGrading.{u} N k →
      ∀ (c : ℂ) (Z : Fin (N + 1) → ℂ),
      evalMvPolyC.{u} (c • Z) p = c ^ k * evalMvPolyC.{u} Z p := by
    intro p k hp c Z
    have hhom : p.IsHomogeneous k := hp
    dsimp only [evalMvPolyC]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun mon hmon ↦ ?_
    have hdeg_d : ∑ a : Fin (N + 1), mon a = k := by
      have h1 : ∑ a ∈ mon.support, mon a = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (Finsupp.mem_support_iff.mp hmon)
      rw [← h1]
      exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
        Finsupp.notMem_support_iff.mp ha).symm
    have hprod : ∏ a : Fin (N + 1), (c • Z) a ^ mon a =
        c ^ k * ∏ a : Fin (N + 1), Z a ^ mon a := by
      calc ∏ a : Fin (N + 1), (c • Z) a ^ mon a
          = ∏ a : Fin (N + 1), (c ^ mon a * Z a ^ mon a) :=
            Finset.prod_congr rfl fun a _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_pow]
        _ = (∏ a : Fin (N + 1), c ^ mon a) * ∏ a : Fin (N + 1), Z a ^ mon a :=
            Finset.prod_mul_distrib
        _ = c ^ (∑ a : Fin (N + 1), mon a) * ∏ a : Fin (N + 1), Z a ^ mon a := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = c ^ k * ∏ a : Fin (N + 1), Z a ^ mon a := by rw [hdeg_d]
    rw [hprod]; ring
  -- Define `Φ_homog (Z) := (∑ |g_ℓ(Z)|²) / (∑ |Z_a|²)^D`, invariant under `Z ↦ c • Z`!
  let Φ_homog : (Fin (N + 1) → ℂ) → ℝ := fun Z ↦
    (∑ ℓ : Fin (m * (N + 1)), Complex.normSq (evalMvPolyC.{u} Z (g ℓ))) /
      (∑ a : Fin (N + 1), Complex.normSq (Z a)) ^ D
  have hΦ_scale : ∀ {c : ℂ} (hc : c ≠ 0) (Z : Fin (N + 1) → ℂ),
      Φ_homog (c • Z) = Φ_homog Z := by
    intro c hc Z
    dsimp only [Φ_homog]
    have hnum : ∑ ℓ : Fin (m * (N + 1)), Complex.normSq (evalMvPolyC.{u} (c • Z) (g ℓ)) =
        (Complex.normSq c) ^ D *
          ∑ ℓ : Fin (m * (N + 1)), Complex.normSq (evalMvPolyC.{u} Z (g ℓ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [heval_scale (g ℓ) D (hg_hom ℓ) c Z, map_mul, map_pow]
    have hden : (∑ a : Fin (N + 1), Complex.normSq ((c • Z) a)) ^ D =
        (Complex.normSq c) ^ D * (∑ a : Fin (N + 1), Complex.normSq (Z a)) ^ D := by
      rw [← mul_pow, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero D (Complex.normSq_pos.mpr hc).ne')]
  -- Define `φ : ComplexPoints toSpecC → ℝ` via `projComplexPointsToCPN`!
  let φP : Projectivization ℂ (Fin (N + 1) → ℂ) → ℝ :=
    Projectivization.lift (fun v ↦ Φ_homog v.val) (fun a b t h ↦ by
      have ht : t ≠ 0 := by
        intro h0; subst h0; rw [zero_smul] at h; exact a.property h
      rw [h, hΦ_scale ht])
  let φ : ComplexPoints toSpecC → ℝ :=
    fun x ↦ φP (projComplexPointsToCPN N (ComplexPoints.map e.hom e.comm x))
  have hφ_nonneg : ∀ x, 0 ≤ φ x := by
    intro x
    let q := projComplexPointsToCPN N (ComplexPoints.map e.hom e.comm x)
    change 0 ≤ φP q
    rw [← Projectivization.mk_rep q]
    change 0 ≤ Φ_homog q.rep
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) D)
  -- Chart formula on every standard affine chart `D₊(X_i)`!
  have hchart_formula : ∀ (i : Fin (N + 1)) (x : ComplexPoints toSpecC)
      (hx : (ComplexPoints.map e.hom e.comm x).toSchemePoint ∈ projBasicOpen.{u} N i),
      let z := projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x)
      φ x =
        (∑ ℓ : Fin (m * (N + 1)),
          Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) z) (g ℓ))) /
        (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ D := by
    intro i x hx z
    let yP := ComplexPoints.map e.hom e.comm x
    have hyP_vec : projComplexPointsToCPN N yP =
        Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (by
          intro h0; have := congrFun h0 i; simp at this) := by
      have h1 := projComplexPointsToCPN_eq_mk_chartVec yP i hx
      rw [h1]
      congr 1; funext j
      refine Fin.succAboveCases i ?_ ?_ j
      · change projPointChartVec yP i hx i = Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z i
        rw [projPointChartVec_self yP i hx, Fin.insertNth_apply_same]
      · intro k
        rw [Fin.insertNth_apply_succAbove]
        have hy_src : yP ∈ projChartSet.{u} N i := hx
        dsimp only [z]
        rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
        rfl
    dsimp only [φ]
    rw [hyP_vec]
    change Φ_homog (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) = _
    dsimp only [Φ_homog]
    congr 2
    rw [Fin.sum_univ_succAbove _ i]
    simp
  -- Zero locus characterization: `φ x = 0 ↔ x.toSchemePoint ∈ Y`!
  have hzero_iff : ∀ x : ComplexPoints toSpecC, φ x = 0 ↔ x.toSchemePoint ∈ Y := by
    intro x
    let yP := ComplexPoints.map e.hom e.comm x
    obtain ⟨i, hi⟩ := exists_chart_projComplexPoint yP
    let z := projSpaceOpenChart.{u} N i yP
    let Z : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z
    have hZ_ne : Z ≠ 0 := fun h0 ↦ by have := congrFun h0 i; simp [Z] at this
    have hden_pos : 0 < (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ D := by
      have hsum : 0 ≤ ∑ k : Fin N, Complex.normSq (z k) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      exact pow_pos (by linarith) D
    have hφ_eq := hchart_formula i x hi
    have hyP_cpn : yP = cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ Z hZ_ne) := by
      apply (projComplexPointsEquiv.{u} N).injective
      change projComplexPointsToCPN N yP =
        (projComplexPointsEquiv.{u} N) ((projComplexPointsEquiv.{u} N).symm
          (Projectivization.mk ℂ Z hZ_ne))
      rw [(projComplexPointsEquiv.{u} N).apply_symm_apply]
      have h1 := projComplexPointsToCPN_eq_mk_chartVec yP i hi
      rw [h1]; congr 1; funext j
      refine Fin.succAboveCases i ?_ ?_ j
      · rw [projPointChartVec_self yP i hi]; simp [Z]
      · intro k
        simp only [Z, Fin.insertNth_apply_succAbove]
        have hy_src : yP ∈ projChartSet.{u} N i := hi
        dsimp only [z]
        rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
        rfl
    have heval_eq : ∀ p : ProjRing.{u} N,
        evalProjRing.{u} Z p = ULift.up (evalMvPolyC.{u} Z p) := by
      intro p
      apply ULift.ext
      change (MvPolynomial.eval₂Hom (RingHom.id (ULift.{u} ℂ)) (fun a ↦ ULift.up (Z a)) p).down =
        evalMvPolyC.{u} Z p
      have hhom : ULift.ringEquiv.toRingHom.comp
          (MvPolynomial.eval₂Hom (RingHom.id (ULift.{u} ℂ)) (fun a ↦ ULift.up (Z a))) =
          evalMvPolyC.{u} Z := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evalMvPolyC]
        · intro a; simp [evalMvPolyC, MvPolynomial.eval₂Hom_X']; rfl
      exact RingHom.congr_fun hhom p
    let yS : ProjectiveSpectrum (projGrading.{u} N) := yP.toSchemePoint
    have hY_iff : x.toSchemePoint ∈ Y ↔ yS ∈ YP := by
      constructor
      · intro hxY; exact ⟨x.toSchemePoint, hxY, rfl⟩
      · rintro ⟨w, hwY, hweq⟩
        have : IsClosedImmersion e.hom := e.isClosedImmersion
        have hw : w = x.toSchemePoint := e.hom.isClosedEmbedding.injective hweq
        exact hw ▸ hwY
    have hφ_eq' : φ x =
        (∑ ℓ : Fin (m * (N + 1)), Complex.normSq (evalMvPolyC.{u} Z (g ℓ))) /
        (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ D := hφ_eq
    rw [hY_iff, ← hYP_zero, ProjectiveSpectrum.mem_zeroLocus, hφ_eq', div_eq_zero_iff]
    simp only [hden_pos.ne', or_false]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)]
    constructor
    · intro hall f hfI
      have hf_span : f ∈ Ideal.span (Set.range hgen) := hspan_hgen.symm ▸ hfI
      have hhgen_in : ∀ j : Fin m, hgen j ∈ yP.toSchemePoint.asHomogeneousIdeal := by
        intro j
        rw [hyP_cpn, mem_toSchemePoint_cpnToProj_iff Z hZ_ne (hhgen_hom j), heval_eq]
        apply ULift.ext
        have h0 := hall (idxEquiv.symm (j, i)) (Finset.mem_univ _)
        rw [Complex.normSq_eq_zero] at h0
        dsimp only [g] at h0
        rw [idxEquiv.apply_symm_apply, map_mul, map_pow, evalMvPolyC_X] at h0
        have hZi : Z i = 1 := Fin.insertNth_apply_same (α := fun _ ↦ ℂ) i 1 z
        rw [hZi, one_pow, mul_one] at h0
        exact h0
      have hle : Ideal.span (Set.range hgen) ≤ yP.toSchemePoint.asHomogeneousIdeal.toIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hhgen_in j
      exact hle hf_span
    · intro hall ℓ _
      rw [Complex.normSq_eq_zero]
      let ja := idxEquiv ℓ
      have hmem : hgen ja.1 ∈ yP.toSchemePoint.asHomogeneousIdeal :=
        hall (hhgen_mem ja.1)
      rw [hyP_cpn, mem_toSchemePoint_cpnToProj_iff Z hZ_ne (hhgen_hom ja.1), heval_eq] at hmem
      have h0 : evalMvPolyC.{u} Z (hgen ja.1) = 0 := congrArg ULift.down hmem
      dsimp only [g]
      rw [map_mul, h0, zero_mul]
  -- Global `C^∞` smoothness of `φ`!
  have hcontMDiff :
      @ContMDiff ℝ _ (Fin d → ℂ) _ _ (Fin d → ℂ) _ (𝓘(ℝ, Fin d → ℂ))
        (ComplexPoints toSpecC) _ (smoothProjectiveChartedSpace d toSpecC)
        ℝ _ _ ℝ _ (𝓘(ℝ, ℝ)) ℝ _ _ ∞ φ := by
    let : ChartedSpace (Fin d → ℂ) (ComplexPoints toSpecC) := smoothProjectiveChartedSpace d toSpecC
    let : ChartedSpace (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) :=
      instChartedSpaceProjSpaceComplexPoints.{u} N
    have he_holo := contMDiff_map_to_projSpace (d := d) (N := N) e e.hom e.comm
    intro x₀
    let y₀ := ComplexPoints.map e.hom e.comm x₀
    let i : Fin (N + 1) := (exists_chart_projComplexPoint y₀).choose
    have hi : y₀.toSchemePoint ∈ projBasicOpen.{u} N i :=
      (exists_chart_projComplexPoint y₀).choose_spec
    let φ_chart : (Fin N → ℂ) → ℝ := fun z ↦
      (∑ ℓ : Fin (m * (N + 1)),
        Complex.normSq (evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ))) /
      (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ D
    have hφ_chart_cd : ContDiff ℝ ∞ φ_chart := by
      have hnum : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦
          ∑ ℓ : Fin (m * (N + 1)),
            Complex.normSq (evalMvPolyC.{u}
              (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ))) := by
        refine ContDiff.sum fun ℓ _ ↦ ?_
        have hins : ContDiff ℂ ∞
            (fun z : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) := by
          rw [contDiff_pi]
          intro a
          refine Fin.succAboveCases i ?_ ?_ a
          · simpa using (contDiff_const : ContDiff ℂ ∞ fun _ : Fin N → ℂ ↦ (1 : ℂ))
          · intro k; simpa using contDiff_apply ℂ (fun _ : Fin N ↦ ℂ) k
        have hpoly : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦
            evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ)) :=
          ((contDiff_evalMvPolyC (g ℓ)).of_le le_top |>.comp hins).restrict_scalars ℝ
        have hre := Complex.reCLM.contDiff.comp hpoly
        have him := Complex.imCLM.contDiff.comp hpoly
        have heq : (fun z : Fin N → ℂ ↦
            Complex.normSq (evalMvPolyC.{u}
              (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ))) =
            fun z ↦ (evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ)).re *
              (evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ)).re +
              (evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ)).im *
              (evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z) (g ℓ)).im := by
          funext z; exact Complex.normSq_apply _
        rw [heq]; exact (hre.mul hre).add (him.mul him)
      have hden : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦
          (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ D) := by
        refine (contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)).pow D
        have hk : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦ z k) :=
          (contDiff_apply ℂ (fun _ : Fin N ↦ ℂ) k).restrict_scalars ℝ
        have hre := Complex.reCLM.contDiff.comp hk
        have him := Complex.imCLM.contDiff.comp hk
        have heq : (fun z : Fin N → ℂ ↦ Complex.normSq (z k)) =
            fun z ↦ (z k).re * (z k).re + (z k).im * (z k).im := by
          funext z; exact Complex.normSq_apply _
        rw [heq]; exact (hre.mul hre).add (him.mul him)
      refine hnum.div hden fun z ↦ ne_of_gt (pow_pos ?_ D)
      have hsum : 0 ≤ ∑ k : Fin N, Complex.normSq (z k) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      linarith
    -- Use `contMDiffAt_iff` directly via the holomorphic local expression of `e` at `x₀`!
    have he_diff := (contMDiffAt_iff.mp (he_holo x₀))
    have hch_at : ContDiffAt ℂ ω
        (projSpaceOpenChart.{u} N i ∘ ComplexPoints.map e.hom e.comm ∘
          (chartAt (Fin d → ℂ) x₀).symm) (chartAt (Fin d → ℂ) x₀ x₀) := by
      have h1 := he_diff.2
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id,
        contDiffWithinAt_univ] at h1
      exact h1
    have hch_real : ContDiffAt ℝ ∞
        (projSpaceOpenChart.{u} N i ∘ ComplexPoints.map e.hom e.comm ∘
          (chartAt (Fin d → ℂ) x₀).symm) (chartAt (Fin d → ℂ) x₀ x₀) :=
      (hch_at.of_le le_top).restrict_scalars ℝ
    have hcomp_real : ContDiffAt ℝ ∞
        (φ_chart ∘ projSpaceOpenChart.{u} N i ∘ ComplexPoints.map e.hom e.comm ∘
          (chartAt (Fin d → ℂ) x₀).symm) (chartAt (Fin d → ℂ) x₀ x₀) :=
      hφ_chart_cd.contDiffAt.comp _ hch_real
    have hev_chart :
        (φ ∘ (chartAt (Fin d → ℂ) x₀).symm) =ᶠ[𝓝 (chartAt (Fin d → ℂ) x₀ x₀)]
        (φ_chart ∘ projSpaceOpenChart.{u} N i ∘ ComplexPoints.map e.hom e.comm ∘
          (chartAt (Fin d → ℂ) x₀).symm) := by
      have hopen_x : IsOpen ((ComplexPoints.map e.hom e.comm) ⁻¹'
          (projSpaceOpenChart.{u} N i).source) :=
        (projSpaceOpenChart.{u} N i).open_source.preimage
          (continuous_map_of_isProjective e.hom e.comm)
      have hcont_symm : ContinuousAt (chartAt (Fin d → ℂ) x₀).symm (chartAt (Fin d → ℂ) x₀ x₀) :=
        (chartAt (Fin d → ℂ) x₀).continuousOn_invFun.continuousAt
          ((chartAt (Fin d → ℂ) x₀).open_target.mem_nhds
            ((chartAt (Fin d → ℂ) x₀).map_source (mem_chart_source _ x₀)))
      have hmem : (chartAt (Fin d → ℂ) x₀).symm (chartAt (Fin d → ℂ) x₀ x₀) ∈
          (ComplexPoints.map e.hom e.comm) ⁻¹' (projSpaceOpenChart.{u} N i).source := by
        rw [(chartAt (Fin d → ℂ) x₀).left_inv (mem_chart_source _ x₀)]
        exact hi
      filter_upwards [hcont_symm.preimage_mem_nhds (hopen_x.mem_nhds hmem)] with w hw
      exact hchart_formula i ((chartAt (Fin d → ℂ) x₀).symm w) hw
    have hφ_cont : ContinuousAt φ x₀ := by
      have hcont_chart : ContinuousAt (chartAt (Fin d → ℂ) x₀) x₀ :=
        (chartAt (Fin d → ℂ) x₀).continuousOn_toFun.continuousAt
          ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (mem_chart_source _ x₀))
      have hcomp_cont : ContinuousAt (φ ∘ (chartAt (Fin d → ℂ) x₀).symm)
          (chartAt (Fin d → ℂ) x₀ x₀) :=
        (hcomp_real.congr_of_eventuallyEq hev_chart).continuousAt
      have hev_x : φ =ᶠ[𝓝 x₀] (φ ∘ (chartAt (Fin d → ℂ) x₀).symm ∘ chartAt (Fin d → ℂ) x₀) := by
        filter_upwards [(chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)]
          with x hx
        simp [(chartAt (Fin d → ℂ) x₀).left_inv hx]
      exact (hcomp_cont.comp hcont_chart).congr_of_eventuallyEq hev_x
    rw [contMDiffAt_iff]
    refine ⟨hφ_cont, ?_⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, Function.id_comp, Function.comp_id,
      contDiffWithinAt_univ]
    exact hcomp_real.congr_of_eventuallyEq hev_chart
  -- Exact Levi-form lower bound via `laplacian_log_sum_normSq_holomorphic`!
  have hlevi :
      ∀ (i : Fin (N + 1)) (F : ℂ → (Fin N → ℂ)),
        ContDiffAt ℂ ω F 0 →
        (0 < ∑ ℓ : Fin (m * (N + 1)),
          Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) (F 0)) (g ℓ))) →
        let φc : (Fin N → ℂ) → ℝ := fun z ↦
          (∑ ℓ : Fin (m * (N + 1)),
            Complex.normSq (evalMvPolyC.{u} (Fin.insertNth i (1 : ℂ) z) (g ℓ))) /
          (1 + ∑ k : Fin N, Complex.normSq (z k)) ^ D
        let u : ℝ → ℝ := fun x ↦ Real.log (φc (F (x : ℂ)))
        let v : ℝ → ℝ := fun y ↦ Real.log (φc (F ((y : ℂ) * Complex.I)))
        0 ≤ (1 / 4 : ℝ) * (deriv (deriv u) 0 + deriv (deriv v) 0) +
          (D : ℝ) * (fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re := by
    intro i F hF hnum_pos φc u v
    let hNum : Fin (m * (N + 1)) → ℂ → ℂ := fun ℓ t ↦
      evalMvPolyC.{u} (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) (F t)) (g ℓ)
    let hDen : Fin (N + 1) → ℂ → ℂ := fun a t ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) (F t)) a
    have hins_cd : ContDiffAt ℂ ω
        (fun t ↦ Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) (F t)) 0 := by
      rw [contDiffAt_pi]
      intro a
      refine Fin.succAboveCases i ?_ ?_ a
      · simpa using (contDiffAt_const : ContDiffAt ℂ ω (fun _ : ℂ ↦ (1 : ℂ)) 0)
      · intro k; simpa using (contDiffAt_pi.mp hF k)
    have hhNum : ∀ ℓ, ContDiffAt ℂ ω (hNum ℓ) 0 := fun ℓ ↦
      (contDiff_evalMvPolyC (g ℓ)).contDiffAt.comp 0 hins_cd
    have hhDen : ∀ a, ContDiffAt ℂ ω (hDen a) 0 := fun a ↦ contDiffAt_pi.mp hins_cd a
    have hden_pos : 0 < ∑ a : Fin (N + 1), Complex.normSq (hDen a 0) := by
      rw [Fin.sum_univ_succAbove _ i]
      have h1 : Complex.normSq (hDen i 0) = 1 := by simp [hDen]
      have h2 : 0 ≤ ∑ k : Fin N, Complex.normSq (hDen (i.succAbove k) 0) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      linarith
    have hLNum := laplacian_log_sum_normSq_holomorphic hNum hhNum hnum_pos
    have hLDen := laplacian_log_sum_normSq_holomorphic hDen hhDen hden_pos
    -- Show `u =ᶠ[𝓝 0] uNum - D * uDen` and `v =ᶠ[𝓝 0] vNum - D * vDen`!
    let gNum : ℂ → ℝ := fun t ↦ ∑ ℓ : Fin (m * (N + 1)), Complex.normSq (hNum ℓ t)
    let gDen : ℂ → ℝ := fun t ↦ ∑ a : Fin (N + 1), Complex.normSq (hDen a t)
    have hgDen_eq : ∀ t : ℂ, gDen t = 1 + ∑ k : Fin N, Complex.normSq (F t k) := fun t ↦ by
      dsimp only [gDen, hDen]; rw [Fin.sum_univ_succAbove _ i]; simp
    have hφc_eq : ∀ t : ℂ, φc (F t) = gNum t / (gDen t) ^ D := fun t ↦ by
      dsimp only [φc, gNum, hNum]; rw [hgDen_eq t]
    have hgNum_pos_ev : ∀ᶠ t : ℂ in 𝓝 0, 0 < gNum t := by
      have hcd_g : ContDiffAt ℝ ∞ gNum 0 := by
        refine ContDiffAt.sum fun ℓ _ ↦ ?_
        have hf : ContDiffAt ℝ ∞ (hNum ℓ) 0 := ((hhNum ℓ).of_le le_top).restrict_scalars ℝ
        have hre := Complex.reCLM.contDiff.contDiffAt.comp 0 hf
        have him := Complex.imCLM.contDiff.contDiffAt.comp 0 hf
        have heq : (fun t : ℂ ↦ Complex.normSq (hNum ℓ t)) =
            fun t : ℂ ↦ (hNum ℓ t).re * (hNum ℓ t).re + (hNum ℓ t).im * (hNum ℓ t).im := by
          funext t; exact Complex.normSq_apply _
        rw [heq]; exact (hre.mul hre).add (him.mul him)
      exact hcd_g.continuousAt.eventually (isOpen_Ioi.mem_nhds hnum_pos)
    have hsplit : ∀ (c : ℂ),
        (fun s : ℝ ↦ Real.log (φc (F ((s : ℂ) * c)))) =ᶠ[𝓝 0]
        fun s : ℝ ↦ Real.log (gNum ((s : ℂ) * c)) - (D : ℝ) * Real.log (gDen ((s : ℂ) * c)) := by
      intro c
      have hcont : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * c) 0 :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 < gNum ((s : ℂ) * c) :=
        hcont.eventually (by simpa using hgNum_pos_ev)
      filter_upwards [hev] with s hs
      have hgd : 0 < gDen ((s : ℂ) * c) := by
        rw [hgDen_eq]
        have hsum : 0 ≤ ∑ k : Fin N, Complex.normSq (F ((s : ℂ) * c) k) :=
          Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
        linarith
      rw [hφc_eq, Real.log_div hs.ne' (pow_pos hgd D).ne', Real.log_pow]
    have hdd_sub : ∀ (c : ℂ),
        deriv (deriv (fun s : ℝ ↦ Real.log (φc (F ((s : ℂ) * c))))) 0 =
        deriv (deriv (fun s : ℝ ↦ Real.log (gNum ((s : ℂ) * c)))) 0 -
          (D : ℝ) * deriv (deriv (fun s : ℝ ↦ Real.log (gDen ((s : ℂ) * c)))) 0 := by
      intro c
      have h0c : ((0 : ℝ) : ℂ) * c = 0 := by simp
      have hcd_map : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (s : ℂ) * c) 0 :=
        (Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt
      have hcd_gNum : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.log (gNum ((s : ℂ) * c))) 0 := by
        have hg : ContDiffAt ℝ ∞ (fun s : ℝ ↦ gNum ((s : ℂ) * c)) 0 := by
          refine ContDiffAt.sum fun ℓ _ ↦ ?_
          have hhℓ : ContDiffAt ℝ ∞ (hNum ℓ) (((0 : ℝ) : ℂ) * c) := by
            rw [h0c]; exact ((hhNum ℓ).of_le le_top).restrict_scalars ℝ
          have hf := hhℓ.comp (0 : ℝ) hcd_map
          have hre := Complex.reCLM.contDiff.contDiffAt.comp 0 hf
          have him := Complex.imCLM.contDiff.contDiffAt.comp 0 hf
          have heq : (fun s : ℝ ↦ Complex.normSq (hNum ℓ ((s : ℂ) * c))) =
              fun s : ℝ ↦ (hNum ℓ ((s : ℂ) * c)).re * (hNum ℓ ((s : ℂ) * c)).re +
                (hNum ℓ ((s : ℂ) * c)).im * (hNum ℓ ((s : ℂ) * c)).im := by
            funext s; exact Complex.normSq_apply _
          rw [heq]; exact (hre.mul hre).add (him.mul him)
        exact hg.log (by simpa using hnum_pos.ne')
      have hcd_gDen : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.log (gDen ((s : ℂ) * c))) 0 := by
        have hg : ContDiffAt ℝ ∞ (fun s : ℝ ↦ gDen ((s : ℂ) * c)) 0 := by
          refine ContDiffAt.sum fun a _ ↦ ?_
          have hha : ContDiffAt ℝ ∞ (hDen a) (((0 : ℝ) : ℂ) * c) := by
            rw [h0c]; exact ((hhDen a).of_le le_top).restrict_scalars ℝ
          have hf := hha.comp (0 : ℝ) hcd_map
          have hre := Complex.reCLM.contDiff.contDiffAt.comp 0 hf
          have him := Complex.imCLM.contDiff.contDiffAt.comp 0 hf
          have heq : (fun s : ℝ ↦ Complex.normSq (hDen a ((s : ℂ) * c))) =
              fun s : ℝ ↦ (hDen a ((s : ℂ) * c)).re * (hDen a ((s : ℂ) * c)).re +
                (hDen a ((s : ℂ) * c)).im * (hDen a ((s : ℂ) * c)).im := by
            funext s; exact Complex.normSq_apply _
          rw [heq]; exact (hre.mul hre).add (him.mul him)
        exact hg.log (by simpa using hden_pos.ne')
      obtain ⟨U1, hU1_nhds, hU1_on⟩ :=
        hcd_gNum.contDiffOn (m := (2 : WithTop ℕ∞)) (by norm_cast) (by simp)
      obtain ⟨V1, hV1U, hV1_open, h0V1⟩ := mem_nhds_iff.mp hU1_nhds
      obtain ⟨U2, hU2_nhds, hU2_on⟩ :=
        hcd_gDen.contDiffOn (m := (2 : WithTop ℕ∞)) (by norm_cast) (by simp)
      obtain ⟨V2, hV2U, hV2_open, h0V2⟩ := mem_nhds_iff.mp hU2_nhds
      have h1_ev : deriv (fun s : ℝ ↦ Real.log (φc (F ((s : ℂ) * c)))) =ᶠ[𝓝 0]
          fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.log (gNum ((r : ℂ) * c))) s -
            (D : ℝ) * deriv (fun r : ℝ ↦ Real.log (gDen ((r : ℂ) * c))) s := by
        filter_upwards [(hsplit c).eventuallyEq_nhds, hV1_open.mem_nhds h0V1,
          hV2_open.mem_nhds h0V2] with s hs hs1 hs2
        have hd1s : DifferentiableAt ℝ (fun r : ℝ ↦ Real.log (gNum ((r : ℂ) * c))) s :=
          ((hU1_on.mono hV1U).contDiffAt (hV1_open.mem_nhds hs1)).differentiableAt (by simp)
        have hd2s : DifferentiableAt ℝ (fun r : ℝ ↦ Real.log (gDen ((r : ℂ) * c))) s :=
          ((hU2_on.mono hV2U).contDiffAt (hV2_open.mem_nhds hs2)).differentiableAt (by simp)
        rw [Filter.EventuallyEq.deriv_eq hs]
        exact (hd1s.hasDerivAt.sub (hd2s.hasDerivAt.const_mul (D : ℝ))).deriv
      rw [Filter.EventuallyEq.deriv_eq h1_ev]
      have hd1' : DifferentiableAt ℝ (deriv (fun r : ℝ ↦ Real.log (gNum ((r : ℂ) * c)))) 0 :=
        (((hU1_on.mono hV1U).deriv_of_isOpen hV1_open (m := (1 : WithTop ℕ∞))
          (by norm_cast)).contDiffAt (hV1_open.mem_nhds h0V1)).differentiableAt (by simp)
      have hd2' : DifferentiableAt ℝ (deriv (fun r : ℝ ↦ Real.log (gDen ((r : ℂ) * c)))) 0 :=
        (((hU2_on.mono hV2U).deriv_of_isOpen hV2_open (m := (1 : WithTop ℕ∞))
          (by norm_cast)).contDiffAt (hV2_open.mem_nhds h0V2)).differentiableAt (by simp)
      exact (hd1'.hasDerivAt.sub (hd2'.hasDerivAt.const_mul (D : ℝ))).deriv
    have hu_dd := hdd_sub 1
    have hv_dd := hdd_sub Complex.I
    have hu_eq : (fun s : ℝ ↦ Real.log (φc (F ((s : ℂ) * 1)))) = u := by funext s; simp [u]
    have huN_eq : (fun s : ℝ ↦ Real.log (gNum ((s : ℂ) * 1))) =
        fun s : ℝ ↦ Real.log (gNum (s : ℂ)) := by funext s; simp
    have huD_eq : (fun s : ℝ ↦ Real.log (gDen ((s : ℂ) * 1))) =
        fun s : ℝ ↦ Real.log (gDen (s : ℂ)) := by funext s; simp
    rw [hu_eq, huN_eq, huD_eq] at hu_dd
    -- Identify the denominator Laplacian with `(fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re`!
    have hderiv_Den : (fun a ↦ deriv (hDen a) 0) = Fin.insertNth i (0 : ℂ) (deriv F 0) := by
      funext a
      refine Fin.succAboveCases i ?_ ?_ a
      · have hconst : hDen i = fun _ ↦ (1 : ℂ) := by funext t; simp [hDen]
        rw [hconst, deriv_const, Fin.insertNth_apply_same]
      · intro k
        have hk : hDen (i.succAbove k) = fun t ↦ F t k := by funext t; simp [hDen]
        rw [hk, Fin.insertNth_apply_succAbove]
        have hF_d : HasDerivAt F (deriv F 0) 0 := (hF.differentiableAt (by simp)).hasDerivAt
        let proj_k : (Fin N → ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) k
        exact (proj_k.hasFDerivAt.comp_hasDerivAt 0 hF_d).deriv
    have hFS_eq :
        ((∑ a : Fin (N + 1), Complex.normSq (hDen a 0)) *
            (∑ a : Fin (N + 1), Complex.normSq (deriv (hDen a) 0)) -
          Complex.normSq (stdHermitianInner (fun a ↦ deriv (hDen a) 0) (fun a ↦ hDen a 0))) /
          (∑ a : Fin (N + 1), Complex.normSq (hDen a 0)) ^ 2 =
        (fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re := by
      let Z := Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) (F 0)
      let V := Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) (deriv F 0)
      have hZ_eq : (fun a ↦ hDen a 0) = Z := rfl
      have hV_eq : (fun a ↦ deriv (hDen a) 0) = V := hderiv_Den
      rw [← fubiniStudyForm_eq_homog i (F 0) (deriv F 0) (deriv F 0)]
      have hZZ : stdHermitianInner Z Z = ((∑ a : Fin (N + 1), Complex.normSq (Z a) : ℝ) : ℂ) := by
        dsimp only [stdHermitianInner]; push_cast
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hVV : stdHermitianInner V V = ((∑ a : Fin (N + 1), Complex.normSq (V a) : ℝ) : ℂ) := by
        dsimp only [stdHermitianInner]; push_cast
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hVZ : stdHermitianInner V Z * stdHermitianInner Z V =
          ((Complex.normSq (stdHermitianInner V Z) : ℝ) : ℂ) := by
        rw [← stdHermitianInner_conj_symm V Z, Complex.star_def, Complex.mul_conj]
      dsimp only [fubiniStudyHomogForm]
      change ((∑ a : Fin (N + 1), Complex.normSq (Z a)) *
          (∑ a : Fin (N + 1), Complex.normSq (deriv (hDen a) 0)) -
        Complex.normSq (stdHermitianInner (fun a ↦ deriv (hDen a) 0) Z)) /
        (∑ a : Fin (N + 1), Complex.normSq (Z a)) ^ 2 =
        ((stdHermitianInner Z Z * stdHermitianInner V V -
          stdHermitianInner V Z * stdHermitianInner Z V) / (stdHermitianInner Z Z) ^ 2).re
      have hsumV : ∑ a : Fin (N + 1), Complex.normSq (deriv (hDen a) 0) =
          ∑ a : Fin (N + 1), Complex.normSq (V a) := by
        refine Finset.sum_congr rfl fun a _ ↦ by rw [congrFun hV_eq a]
      rw [hsumV, hV_eq, hZZ, hVV, hVZ]
      norm_cast
    have hcalc : (1 / 4 : ℝ) * (deriv (deriv u) 0 + deriv (deriv v) 0) +
        (D : ℝ) * (fubiniStudyForm (F 0) (deriv F 0) (deriv F 0)).re =
        (1 / 4 : ℝ) * (deriv (deriv (fun s : ℝ ↦ Real.log (gNum (s : ℂ)))) 0 +
          deriv (deriv (fun s : ℝ ↦ Real.log (gNum ((s : ℂ) * Complex.I)))) 0) := by
      rw [hu_dd, hv_dd, ← hFS_eq, ← hLDen.1]
      ring
    rw [hcalc]
    exact hLNum.2
  exact ⟨{
    embedding := e
    ambientDeg := D
    ambientDeg_pos := hD_pos
    numCount := m * (N + 1)
    numPoly := g
    numPoly_homog := hg_hom
    toFun := φ
    nonneg := hφ_nonneg
    eq_zero_iff := hzero_iff
    chart_formula := hchart_formula
    contMDiff_toFun := hcontMDiff
    levi_lower_bound := hlevi
  }⟩

end GlobalPshDefining

end HodgeConjecture.Cohomology
