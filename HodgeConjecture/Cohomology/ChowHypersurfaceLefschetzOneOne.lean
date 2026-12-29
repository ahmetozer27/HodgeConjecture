/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.KodairaHormanderGlobalSection
public import HodgeConjecture.Cohomology.UnconditionalCodimZero
public import HodgeConjecture.Cohomology.ProperMorphismPushforward
public import HodgeConjecture.Research.SmoothMorphismPhantomDuality
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Phase 26B (Module 26B-3): Chow Hypersurface Algebraicity, Poincaré–Lelong, and
# the Unconditional Zero-Free-Field Lefschetz `(1, 1)` Theorem

This module completes Phase 26B by proving unconditional classical theorems on the formal
zero-free-field `ClayMillenniumHodgeConjecture` definition:

1. **Reduction to Irreducible Varieties (`satisfiesClayHodgeConjectureAt_of_irreducible`)**:
   - Decomposing a smooth projective variety `X / Spec ℂ` into its codimension-0 components `X = ⨆_η X_η`,
     this reduces `SatisfiesClayHodgeConjectureAt d toSpecC p` in every codimension `p` to irreducible
     `[IrreducibleSpace Y]` components.
2. **Dual-Twist Product `s · t ∈ H⁰(X, 𝒪_X(l))` and Chow Algebraicity Theorem**:
   - Identity theorem on connected complex manifolds
     (`holomorphicLineBundleSection_nonvanishing_dense`),
   - Via the product `f = s · t ∈ H⁰(X, 𝒪_X(l))` of sections `s ∈ H⁰(X, L)` and `t ∈ H⁰(X, L⁻¹ ⊗ 𝒪_X(l))`,
     global polynomial growth, and Noether normalization, a proper Zariski-closed algebraic superset
     of the zero locus (`exists_properZariskiClosed_superset_zeroLocus`).
3. **Codimension-≥2 Truncation & Approximate-Identity Poincaré–Lelong Formula and Unconditional Lefschetz `(1, 1)`**:
   - `clay_lefschetz_one_one_unconditional`.
4. **Bertini Smooth Hyperplane Section, Unconditional `p = d - 1`, `d ≤ 3`, `d ≥ 4` Lower Bound, and
   Unconditional Phantom Reduction (`BertiniAndLowDimHodge.lean`)**:
   - Proven in `HodgeConjecture.Cohomology.BertiniAndLowDimHodge` on top of
     the unconditional `clay_lefschetz_one_one_unconditional` in this module.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Statement HodgeConjecture.Cycles HodgeConjecture.Research
open CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Topology

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Reduction to Irreducible Components ===

section IrreducibleReduction

/-- Left unit law on `RationalSingularCohomology`: `cohomCast (0 + q = q) (1 ⌣ β) = β`. -/
lemma rationalSingularCupProduct_one_left (T : TopCat.{u}) (q : ℕ)
    (β : RationalSingularCohomology T q) :
    cohomCast (Nat.zero_add q)
      (rationalSingularCupProduct T 0 q (rationalSingularCupUnit T) β) = β := by
  dsimp only [rationalSingularCupProduct, rationalSingularCupUnit, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(singularCohomologyEquivRational T 0).symm_apply_apply]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T q)
    ((singularCohomologyEquivRational T q).symm β)
  rw [← hc, singularCohomologyGroupCup_mk]
  have hcup_cl : singularCochainCup T 0 q (singularCochainOne T) c.val ∈
      singularCocycles T (0 + q) := by
    rw [singularCocycles, LinearMap.mem_ker]
    ext σ
    rw [singularCoboundary_cup, singularCoboundary_one,
      show singularCoboundary T q c.val = 0 from LinearMap.mem_ker.mp c.prop]
    simp [singularCochainCup]
  have hcast :
      cohomCast (Nat.zero_add q)
        (singularCohomologyEquivRational T (0 + q)
          (Submodule.Quotient.mk ⟨singularCochainCup T 0 q (singularCochainOne T) c.val,
            hcup_cl⟩)) =
      singularCohomologyEquivRational T q (Submodule.Quotient.mk c) := by
    let h0 : 0 + q = q := Nat.zero_add q
    have haux : ∀ {n : ℕ} (hn : n = q)
        (z : singularCocycles T n)
        (hval : ∀ σ : (TopCat.toSSet.obj T).obj (op (SimplexCategory.mk n)),
          z.val σ = c.val ((TopCat.toSSet.obj T).map (eqToHom (by rw [hn])).op σ)),
        cohomCast hn (singularCohomologyEquivRational T n (Submodule.Quotient.mk z)) =
          singularCohomologyEquivRational T q (Submodule.Quotient.mk c) := by
      rintro n rfl z hval
      dsimp only [cohomCast, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LinearMap.id_apply]
      congr 1
      refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
      simpa using hval σ
    exact haux h0 _ (fun σ ↦ singularCochainCup_one_left T q c.val σ)
  rw [hcast, hc]
  exact (singularCohomologyEquivRational T q).apply_symm_apply β

/-- Constant continuous `0`-simplex at a point `x : M`. -/
private def ptZeroSimplex (M : Type u) [TopologicalSpace M] (x : M) :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk 0)) :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))).symm
    (ContinuousMap.const _ x)

/-- Point value of a continuous `0`-simplex on `M`. -/
private def valOfZeroSimplex {M : Type u} [TopologicalSpace M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk 0))) : M :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0)) σ)
    (Convexity.StdSimplex.single (0 : Fin 1))

private lemma zeroSimplex_eq_ptZeroSimplex {M : Type u} [TopologicalSpace M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk 0))) :
    σ = ptZeroSimplex M (valOfZeroSimplex σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))).injective
  dsimp only [ptZeroSimplex, valOfZeroSimplex]
  rw [Equiv.apply_symm_apply]
  ext t
  have ht : t = Convexity.StdSimplex.single (0 : Fin 1) :=
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))) _ _
  rw [ht]; rfl

/-- Evaluation of a degree-`0` class `α ∈ RationalSingularCohomology (TopCat.of M) 0` at a point
`x : M`, extracting the value of its unique `0`-cocycle on the constant `0`-simplex at `x`. -/
private def evalRationalCohomZero {M : Type u} [TopologicalSpace M]
    (α : RationalSingularCohomology (TopCat.of M) 0) (x : M) : ℚ :=
  let z := ((contCohomEquivRationalSingular M 0).symm α).out
  z.val ⟨ptZeroSimplex M x, trivial⟩

private lemma evalRationalCohomZero_mk {M : Type u} [TopologicalSpace M]
    (z : ((contSimplexFamily M).cochainComplex ℚ).Z 0) (x : M) :
    evalRationalCohomZero (contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk z)) x =
      z.val ⟨ptZeroSimplex M x, trivial⟩ := by
  dsimp only [evalRationalCohomZero]
  rw [(contCohomEquivRationalSingular M 0).symm_apply_apply]
  have hEq : (Submodule.Quotient.mk z :
      ((contSimplexFamily M).cochainComplex ℚ).H 0).out = z := by
    have hq : (Submodule.Quotient.mk (Submodule.Quotient.mk z :
        ((contSimplexFamily M).cochainComplex ℚ).H 0).out :
        ((contSimplexFamily M).cochainComplex ℚ).H 0) = Submodule.Quotient.mk z :=
      Quotient.out_eq _
    rw [Submodule.Quotient.eq, SimpleCochainComplex.B, Submodule.mem_bot, sub_eq_zero] at hq
    exact hq
  rw [hEq]

private lemma evalRationalCohomZero_ext {M : Type u} [TopologicalSpace M]
    {α β : RationalSingularCohomology (TopCat.of M) 0}
    (h : ∀ x : M, evalRationalCohomZero α x = evalRationalCohomZero β x) : α = β := by
  apply (contCohomEquivRationalSingular M 0).symm.injective
  obtain ⟨za, hza⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm α)
  obtain ⟨zb, hzb⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm β)
  have hα : α = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk za) := by
    rw [hza]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply α).symm
  have hβ : β = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk zb) := by
    rw [hzb]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply β).symm
  rw [← hza, ← hzb]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
  have hpt : σ = ⟨ptZeroSimplex M (valOfZeroSimplex σ.val), trivial⟩ :=
    Subtype.ext (zeroSimplex_eq_ptZeroSimplex σ.val)
  rw [hpt]
  have hx := h (valOfZeroSimplex σ.val)
  rw [hα, hβ, evalRationalCohomZero_mk, evalRationalCohomZero_mk] at hx
  exact hx

private lemma evalRationalCohomZero_add {M : Type u} [TopologicalSpace M]
    (α β : RationalSingularCohomology (TopCat.of M) 0) (x : M) :
    evalRationalCohomZero (α + β) x = evalRationalCohomZero α x + evalRationalCohomZero β x := by
  obtain ⟨za, hza⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm α)
  obtain ⟨zb, hzb⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm β)
  have hα : α = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk za) := by
    rw [hza]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply α).symm
  have hβ : β = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk zb) := by
    rw [hzb]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply β).symm
  rw [hα, hβ, ← map_add, ← Submodule.Quotient.mk_add, evalRationalCohomZero_mk,
    evalRationalCohomZero_mk, evalRationalCohomZero_mk]
  rfl

private lemma evalRationalCohomZero_zero {M : Type u} [TopologicalSpace M] (x : M) :
    evalRationalCohomZero (0 : RationalSingularCohomology (TopCat.of M) 0) x = 0 := by
  have h0 : (0 : RationalSingularCohomology (TopCat.of M) 0) =
      contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk 0) := by
    rw [Submodule.Quotient.mk_zero, map_zero]
  rw [h0, evalRationalCohomZero_mk]; rfl

private lemma evalRationalCohomZero_sum {M : Type u} [TopologicalSpace M]
    {ι : Type*} (s : Finset ι) (f : ι → RationalSingularCohomology (TopCat.of M) 0) (x : M) :
    evalRationalCohomZero (∑ i ∈ s, f i) x = ∑ i ∈ s, evalRationalCohomZero (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRationalCohomZero_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalRationalCohomZero_add, ih]

private lemma evalRationalCohomZero_unit {M : Type u} [TopologicalSpace M] (x : M) :
    evalRationalCohomZero (rationalSingularCupUnit (TopCat.of M)) x = 1 := by
  let z1 : ((contSimplexFamily M).cochainComplex ℚ).Z 0 :=
    ⟨fun _ ↦ (1 : ℚ), by
      funext σ
      change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
      rw [Fin.sum_univ_two]; norm_num⟩
  have heq : rationalSingularCupUnit (TopCat.of M) =
      contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk z1) := by
    dsimp only [rationalSingularCupUnit, contCohomEquivRationalSingular]
    change _ = singularCohomologyEquivRational (TopCat.of M) 0
      ((singularCohomologyGroupEquivFamily M 0).symm (Submodule.Quotient.mk z1))
    refine congrArg (singularCohomologyEquivRational (TopCat.of M) 0) ?_
    apply (singularCohomologyGroupEquivFamily M 0).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [heq, evalRationalCohomZero_mk]

open Classical in
/-- Pointwise evaluation of a codimension-`0` cycle class `irreducibleCycleClass η hη` on any
smooth projective variety `X / Spec ℂ`: equals `1` on `Z_η(ℂ)` and `0` outside `Z_η(ℂ)`! -/
private lemma evalRationalCohomZero_irreducibleCycleClass
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (η : X) (hη : Order.coheight η = ((0 : ℕ) : ℕ∞))
    (hsm : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η))
    (x : ComplexPoints toSpecC) :
    evalRationalCohomZero
        (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη) x =
      if x ∈ subvarietyComplexPoints toSpecC η then 1 else 0 := by
  let M := ComplexPoints toSpecC
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Z_pts := subvarietyComplexPoints toSpecC η
  have hsing_empty : subvarietySingSet (toSpecC := toSpecC) η = ∅ := by
    ext y
    simp only [subvarietySingSet, Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro z hz _
    have hsm_all : subvarietySmoothLocus (toSpecC := toSpecC) η = ⊤ := by
      have : Smooth (subvarietyToSpecC toSpecC η) := by
        exact hsm.smooth
      exact Scheme.Hom.smoothLocus_eq_top_iff.mpr this
    rw [hsm_all] at hz
    exact hz trivial
  have hxU₀ : x ∈ U₀ := by
    change x.toSchemePoint ∉ subvarietySingSet (toSpecC := toSpecC) η
    rw [hsing_empty]; exact Set.notMem_empty _
  let xU : U₀ := ⟨x, hxU₀⟩
  let τ : (contSimplexFamily M).RelativeCohomology ℚ Z_ptsᶜ 0 :=
    subvarietyThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη
  let τ₀ : (contSimplexFamily U₀).RelativeCohomology ℚ (Subtype.val ⁻¹' Z_ptsᶜ) 0 :=
    subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη
  have hτ_pull :
      SimplexFamily.contRestrictOpensRelativeEquiv ℚ U₀ Z_ptsᶜ 0
        ((contSimplexFamily M).openPullbackRelative ℚ U₀ Z_ptsᶜ 0 τ) = τ₀ :=
    (subvariety_excision_singularLocus_equiv (d := d) (p := 0) (toSpecC := toSpecC)
      η hη).apply_symm_apply τ₀
  -- Unpack the gluing specification of `τ₀ = subvarietySmoothThomClass (p := 0) η hη`:
  let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
      continuous_subtypeVal⟩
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
    exact Classical.em (y.val ∈ Z_pts)
  have hEmpty : IsEmpty (U_Z ⊓ A₀ : Opens U₀) := ⟨fun p ↦ p.prop.2 p.prop.1⟩
  have : Subsingleton (((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).RelativeCohomology ℚ
      (Subtype.val ⁻¹' (A₀ : Set U₀)) 0) :=
    ((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).relativeCohomology_subsingleton_isEmpty ℚ _ 0
  let one_Z : ((contSimplexFamily U₀).restrictOpens U_Z).RelativeCohomology ℚ
      (Subtype.val ⁻¹' (A₀ : Set U₀)) 0 :=
    Submodule.Quotient.mk ⟨⟨fun _ ↦ 1, fun σ hσ ↦ by
      obtain ⟨q, hq⟩ := (((contSimplexFamily U₀).restrictOpens U_Z).simplexRange_nonempty σ)
      exact ((hσ hq) q.prop).elim⟩, by
      apply Subtype.ext; funext σ
      change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
      rw [Fin.sum_univ_two]; norm_num⟩
  have hτ₀_spec :
      (contSimplexFamily U₀).openPullbackRelative ℚ U_Z (A₀ : Set U₀) 0 τ₀ = one_Z ∧
      (contSimplexFamily U₀).openPullbackRelative ℚ A₀ (A₀ : Set U₀) 0 τ₀ = 0 := by
    dsimp only [τ₀, subvarietySmoothThomClass]
    exact ((contSimplexFamily U₀).relativeOpenMV_gluing ℚ hcov0 A₀ 0 (fun _ hm ↦ nomatch hm)
      one_Z 0 (Subsingleton.elim _ _)).choose_spec.1
  obtain ⟨z_rel, hz_rel⟩ := Submodule.Quotient.mk_surjective _ τ
  let z_fn : (contSimplexFamily M).RelativeCochains ℚ Z_ptsᶜ 0 := z_rel.val
  have hclass : irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη =
      contCohomEquivRationalSingular M 0
        (Submodule.Quotient.mk ⟨z_fn.val, by
          funext σ
          exact congrFun (congrArg Subtype.val z_rel.prop) σ⟩) := by
    change contCohomEquivRationalSingular M 0
      (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom 0 τ) = _
    rw [← hz_rel]; rfl
  rw [hclass, evalRationalCohomZero_mk]
  by_cases hxZ : x ∈ subvarietyComplexPoints toSpecC η
  · simp only [hxZ, ↓reduceIte]
    have hpull_UZ :
        (contSimplexFamily U₀).openPullbackRelative ℚ U_Z (A₀ : Set U₀) 0
          (SimplexFamily.contRestrictOpensRelativeEquiv ℚ U₀ Z_ptsᶜ 0
            ((contSimplexFamily M).openPullbackRelative ℚ U₀ Z_ptsᶜ 0
              (Submodule.Quotient.mk z_rel))) = one_Z := by
      rw [hz_rel, hτ_pull]; exact hτ₀_spec.1
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hpull_UZ
    rw [Submodule.Quotient.eq, SimpleCochainComplex.B, Submodule.mem_bot, sub_eq_zero] at hpull_UZ
    let xZ : U_Z := ⟨xU, hxZ⟩
    let σUZ : ((contSimplexFamily U₀).restrictOpens U_Z).Simplex 0 :=
      ⟨ptZeroSimplex U_Z xZ, trivial⟩
    have hval := congrFun (congrArg Subtype.val (congrArg Subtype.val hpull_UZ)) σUZ
    have hz1 : z_fn.val ⟨ptZeroSimplex M x, trivial⟩ = 1 := hval
    exact hz1
  · simp only [hxZ, ↓reduceIte]
    have hxA : x ∈ Z_ptsᶜ := hxZ
    exact z_fn.prop ⟨ptZeroSimplex M x, trivial⟩ fun q hq ↦ by
      obtain ⟨t, rfl⟩ := hq
      exact hxA

/-- **Reduction of Official `SatisfiesClayHodgeConjectureAt` to Irreducible Varieties**
(`satisfiesClayHodgeConjectureAt_of_irreducible`):
For ANY smooth projective variety `X / Spec ℂ` of dimension `d` and ANY codimension `p`, if
`SatisfiesClayHodgeConjectureAt d toSpecY p` holds on every **irreducible** smooth projective
`d`-fold `Y`, then it holds unconditionally on `X`! -/
theorem satisfiesClayHodgeConjectureAt_of_irreducible
    {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (hIrr : ∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
      [IrreducibleSpace Y],
      SatisfiesClayHodgeConjectureAt d toSpecY p) :
    SatisfiesClayHodgeConjectureAt d toSpecC p := by
  classical
  by_cases hpd : p ≤ d
  · intro α hα
    obtain ⟨hM₀_fin, huniq, _, hsmooth⟩ :=
      minimalPoints_partition_and_smooth (d := d) (toSpecC := toSpecC)
    let M₀ : Set X := {η : X | Order.coheight η = (0 : ℕ∞)}
    let S₀ : Finset X := hM₀_fin.toFinset
    have hS₀_mem : ∀ η : X, η ∈ S₀ ↔ Order.coheight η = ((0 : ℕ) : ℕ∞) := fun η ↦
      hM₀_fin.mem_toFinset
    -- For each minimal point `η ∈ S₀`, `α_η := (i_η)_*(i_η^* α)` is algebraic on `X`:
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) := α
    let piece : S₀ → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) :=
      fun η ↦
        have _ : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η.val) :=
          hsmooth η.val ((hS₀_mem η.val).mp η.prop)
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d)
          (toSpecX := subvarietyToSpecC toSpecC η.val) (subvarietyIncl η.val) rfl
          (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl
          (smoothProjective_pullback (d₁ := d) (d₂ := d)
            (toSpecX := subvarietyToSpecC toSpecC η.val) (subvarietyIncl η.val) rfl (2 * p) α')
    have hpiece_alg : ∀ η : S₀, piece η ∈ canonicalAlgebraicClasses d toSpecC p := by
      intro η
      have _ : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η.val) :=
        hsmooth η.val ((hS₀_mem η.val).mp η.prop)
      have hα_pull_hdg :
          smoothProjective_pullback (d₁ := d) (d₂ := d)
              (toSpecX := subvarietyToSpecC toSpecC η.val) (subvarietyIncl η.val) rfl (2 * p) α' ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := d)
              (toSpecC := subvarietyToSpecC toSpecC η.val) p).hodgeClasses := by
        have h1 := smoothProjective_pullback_mem_hodgePiece (d₁ := d) (d₂ := d)
          (toSpecX := subvarietyToSpecC toSpecC η.val)
          (subvarietyIncl η.val) rfl (2 * p) (p : ℤ) (complexificationMap _ α') hα
        change (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_pullback (d₁ := d) (d₂ := d)
            (toSpecX := subvarietyToSpecC toSpecC η.val) (subvarietyIncl η.val) rfl (2 * p) α' ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := subvarietyToSpecC toSpecC η.val) p).hodgePiece (p : ℤ)
        rw [← LinearMap.baseChange_tmul]
        exact h1
      have hα_pull_alg := hIrr (subvarietyScheme η.val) (subvarietyToSpecC toSpecC η.val) _
        hα_pull_hdg
      exact smoothProjective_blowup_preserves_canonicalAlgebraicClasses (d := d) (q := p)
        (toSpecY := subvarietyToSpecC toSpecC η.val) (subvarietyIncl η.val) rfl hpd hα_pull_alg
    -- Show `∑ η : S₀, piece η = α` via the Gysin projection formula and `∑ [Z_η] = 1_X`!
    have hpiece_eq_cup : ∀ η : S₀,
        piece η = cohomCast (Nat.zero_add (2 * p))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) 0 (2 * p)
            (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC)
              η.val ((hS₀_mem η.val).mp η.prop)) α') := by
      intro η
      have _ : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η.val) :=
        hsmooth η.val ((hS₀_mem η.val).mp η.prop)
      let Y := subvarietyScheme η.val
      let toSpecY := subvarietyToSpecC toSpecC η.val
      let i_η : Y ⟶ X := subvarietyIncl η.val
      let ηY : Y := genericPoint Y
      have hηY_coh : Order.coheight ηY = ((0 : ℕ) : ℕ∞) := by
        change Order.coheight ηY = (0 : ℕ∞)
        rw [Order.coheight_eq_zero]
        intro y _
        exact specializes_iff_mem_closure.mpr (by
          rw [genericPoint_spec Y]; exact Set.mem_univ y)
      have hunit_Y :
          irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecY) ηY hηY_coh =
            rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)) := by
        apply evalRationalCohomZero_ext; intro y
        have hsmY : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecY ηY) := by
          have hmem_M : ηY ∈ ({z : Y | Order.coheight z = (0 : ℕ∞)} : Set Y) := hηY_coh
          exact (minimalPoints_partition_and_smooth (d := d) (toSpecC := toSpecY)).2.2.2 ηY hmem_M
        rw [evalRationalCohomZero_irreducibleCycleClass ηY hηY_coh hsmY y,
          evalRationalCohomZero_unit]
        have hyZ : y ∈ subvarietyComplexPoints toSpecY ηY := by
          rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage, genericPoint_spec Y]
          exact Set.mem_univ _
        simp [hyZ]
      have hpush_unit :
          smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) (toSpecX := toSpecY) i_η rfl
              (Nat.zero_le _) (Nat.zero_le _) rfl
              (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
            irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC)
              η.val ((hS₀_mem η.val).mp η.prop) := by
        rw [← hunit_Y]
        have hgi := smoothProjective_gysinPushforward_irreducibleCycleClass (d_Y := d) (d_X := d)
          (p := 0) (toSpecY := toSpecY) i_η rfl ηY hηY_coh
        have hbase : i_η.base ηY = η.val := subvarietyIncl_genericPoint (toSpecC := toSpecC) η.val
        have haux : ∀ {a : ℕ} (ha : a = 0) {ξ : X} (hξ : ξ = η.val)
            (hcoh : Order.coheight ξ = (a : ℕ∞))
            (hle : 2 * a ≤ 2 * d) (hd : 2 * d - 2 * 0 = 2 * d - 2 * a),
            smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) (toSpecX := toSpecY) i_η rfl
              (Nat.zero_le _) hle hd
              (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecY) ηY hηY_coh) =
              irreducibleCycleClass (d := d) (p := a) (toSpecC := toSpecC) ξ hcoh →
            smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) (toSpecX := toSpecY) i_η rfl
              (Nat.zero_le _) (Nat.zero_le _) rfl
              (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecY) ηY hηY_coh) =
              irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC)
                η.val ((hS₀_mem η.val).mp η.prop) := by
          rintro _ rfl _ rfl hcoh hle hd h; exact h
        exact haux (by omega : d - (d - 0) = 0) hbase _ _ _ hgi
      have hproj := smoothProjective_gysinPushforward_projection (d₁ := d) (d₂ := d)
        (k₁ := 0) (k₂ := 0) (m := 2 * p) (toSpecX := toSpecY) i_η rfl (by omega) (by omega) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) α'
      rw [hpush_unit] at hproj
      have hcast_push : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * d) (hb : b ≤ 2 * d)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
          cohomCast hab (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) (toSpecX := toSpecY)
              i_η rfl ha ha rfl u) =
            smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) (toSpecX := toSpecY) i_η rfl
              hb hb rfl (cohomCast hab u) := by
        rintro a _ rfl ha hb u; simp [cohomCast]
      have hL := congrArg (cohomCast (Nat.zero_add (2 * p))) hproj
      rw [hcast_push (Nat.zero_add (2 * p)) _ (by omega),
        rationalSingularCupProduct_one_left] at hL
      exact hL
    have hsum_unit :
        (∑ η : S₀, irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC)
          η.val ((hS₀_mem η.val).mp η.prop)) =
        rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC)) := by
      apply evalRationalCohomZero_ext; intro x
      rw [evalRationalCohomZero_sum, evalRationalCohomZero_unit]
      obtain ⟨η₀, ⟨hη₀M, hxη₀⟩, hη₀_uniq⟩ := huniq x.toSchemePoint
      have hη₀S : η₀ ∈ S₀ := (hS₀_mem η₀).mpr hη₀M
      rw [Finset.sum_eq_single (⟨η₀, hη₀S⟩ : S₀)]
      · rw [evalRationalCohomZero_irreducibleCycleClass η₀ hη₀M (hsmooth η₀ hη₀M) x]
        have hxZ : x ∈ subvarietyComplexPoints toSpecC η₀ := by
          rw [subvarietyComplexPoints_eq_preimage]; exact hxη₀
        simp [hxZ]
      · intro η _ hne
        rw [evalRationalCohomZero_irreducibleCycleClass η.val ((hS₀_mem η.val).mp η.prop)
          (hsmooth η.val ((hS₀_mem η.val).mp η.prop)) x]
        have hnot : x ∉ subvarietyComplexPoints toSpecC η.val := fun hmem ↦ by
          rw [subvarietyComplexPoints_eq_preimage] at hmem
          exact hne (Subtype.ext (hη₀_uniq η.val ⟨(hS₀_mem η.val).mp η.prop, hmem⟩))
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hα_sum : α' = ∑ η : S₀, piece η := by
      simp_rw [hpiece_eq_cup]
      rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, hsum_unit,
        rationalSingularCupProduct_one_left]
    change α' ∈ canonicalAlgebraicClasses d toSpecC p
    rw [hα_sum]
    exact Submodule.sum_mem _ fun η _ ↦ hpiece_alg η
  · intro α _
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) := α
    have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d) (toSpecC := toSpecC)
        (by omega)
    change α' ∈ canonicalAlgebraicClasses d toSpecC p
    rw [Subsingleton.elim α' 0]
    exact Submodule.zero_mem _

end IrreducibleReduction

-- === SECTION 2: Identity Theorem, Dual-Twist Product, and Polynomial Growth ===

section SectionIdentityAndPolyGrowth

variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]

/-- **Identity Theorem for Holomorphic Line-Bundle Sections on Connected Complex Manifolds**:
If `M` is connected and `s ∈ H⁰(M, L)` does not vanish identically (`s.isNonzero`), then its
nonvanishing locus `{x : M | s.nonvanishingAt x}` is **open and dense** in `M`! -/
theorem holomorphicLineBundleSection_isOpen_nonvanishingAt
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L) :
    IsOpen {x : M | s.nonvanishingAt x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨i, hi, hne⟩ := hx
  let c := chartAt (Fin d → ℂ) x
  have hc : c ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
  let V : Set (Fin d → ℂ) := c.target ∩ c.symm ⁻¹' (L.cover i : Set M)
  have hV_open : IsOpen V := c.isOpen_inter_preimage_symm (L.cover i).isOpen
  have hcx_V : c x ∈ V := ⟨c.map_source (mem_chart_source _ x), by
    change c.symm (c x) ∈ L.cover i; rwa [c.left_inv (mem_chart_source _ x)]⟩
  have hcont : ContinuousAt (s.localVal i ∘ c.symm) (c x) :=
    ((s.hol i c hc).continuousOn.continuousAt (hV_open.mem_nhds hcx_V))
  have hne' : (s.localVal i ∘ c.symm) (c x) ≠ 0 := by
    change s.localVal i (c.symm (c x)) ≠ 0; rwa [c.left_inv (mem_chart_source _ x)]
  obtain ⟨W, hW_sub, hW_open, hcx_W⟩ :=
    mem_nhds_iff.mp ((hcont.eventually_ne hne').and (hV_open.mem_nhds hcx_V))
  refine ⟨c.source ∩ c ⁻¹' W, fun y hy ↦ ?_, c.isOpen_inter_preimage hW_open,
    ⟨mem_chart_source _ x, hcx_W⟩⟩
  have hcy := hW_sub hy.2
  have hyi : y ∈ L.cover i := by
    have : c.symm (c y) ∈ L.cover i := hcy.2.2
    rwa [c.left_inv hy.1] at this
  have hne_y : s.localVal i y ≠ 0 := by
    have := hcy.1; change s.localVal i (c.symm (c y)) ≠ 0 at this
    rwa [c.left_inv hy.1] at this
  exact ⟨i, hyi, hne_y⟩

theorem holomorphicLineBundleSection_nonvanishing_dense [ConnectedSpace M]
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L) (hs : s.isNonzero) :
    Dense {x : M | s.nonvanishingAt x} := by
  let U_zero : Set M := interior {x : M | s.nonvanishingAt x}ᶜ
  suffices hU_empty : U_zero = ∅ by
    rw [dense_iff_closure_eq, closure_eq_compl_interior_compl]
    change U_zeroᶜ = Set.univ
    rw [hU_empty, Set.compl_empty]
  have hU_open : IsOpen U_zero := isOpen_interior
  have hU_closed : IsClosed U_zero := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨i, hi⟩ := L.covers x
    let c := chartAt (Fin d → ℂ) x
    have hc : c ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
    let V : Set (Fin d → ℂ) := c.target ∩ c.symm ⁻¹' (L.cover i : Set M)
    have hV_open : IsOpen V := c.isOpen_inter_preimage_symm (L.cover i).isOpen
    have hcx_V : c x ∈ V := ⟨c.map_source (mem_chart_source _ x), by
      change c.symm (c x) ∈ L.cover i; rwa [c.left_inv (mem_chart_source _ x)]⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open (c x) hcx_V
    let B : Set (Fin d → ℂ) := Metric.ball (c x) r
    have hB_open : IsOpen B := Metric.isOpen_ball
    let O : Set M := c.source ∩ c ⁻¹' B
    have hO_open : IsOpen O := c.isOpen_inter_preimage hB_open
    have hxO : x ∈ O := ⟨mem_chart_source _ x, Metric.mem_ball_self hr_pos⟩
    obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.mp hx O hO_open hxO
    let f : (Fin d → ℂ) → ℂ := s.localVal i ∘ c.symm
    have hf_cd : ContDiffOn ℂ ∞ f B := (s.hol i c hc).mono hr_sub
    -- `f` vanishes on a neighborhood of `c y ∈ B`, hence on all of `B` by 1D complex line slicing!
    have hcy_B : c y ∈ B := hyO.2
    have hB_tgt : B ⊆ c.target := fun _ hw ↦ (hr_sub hw).1
    have hopen_y : IsOpen (B ∩ (c.target ∩ c.symm ⁻¹' U_zero)) :=
      hB_open.inter (c.isOpen_inter_preimage_symm hU_open)
    have hcy_mem : c y ∈ B ∩ (c.target ∩ c.symm ⁻¹' U_zero) :=
      ⟨hcy_B, hB_tgt hcy_B, by
        change c.symm (c y) ∈ U_zero; rwa [c.left_inv hyO.1]⟩
    have hev_cy : ∀ᶠ w in 𝓝 (c y), f w = 0 := by
      filter_upwards [hopen_y.mem_nhds hcy_mem] with w hw
      have hw_i : c.symm w ∈ L.cover i := (hr_sub hw.1).2
      have hw_not : ¬ s.nonvanishingAt (c.symm w) := interior_subset hw.2.2
      by_contra hne
      exact hw_not ((s.nonvanishingAt_iff hw_i).mpr hne)
    have hf_zero : ∀ w ∈ B, f w = 0 := by
      intro w hw
      let line : ℂ → (Fin d → ℂ) := fun t ↦ c y + t • (w - c y)
      let Ω : Set ℂ := line ⁻¹' B
      have hline_an : AnalyticOnNhd ℂ line Set.univ := fun t _ ↦
        ((contDiff_const.add (contDiff_id.smul contDiff_const) :
          ContDiff ℂ ω line).contDiffAt).analyticAt
      have hΩ_conv : Convex ℝ Ω := by
        intro t₁ ht₁ t₂ ht₂ a₁ a₂ ha₁ ha₂ hsum
        change c y + (a₁ • t₁ + a₂ • t₂) • (w - c y) ∈ B
        have hlin : c y + (a₁ • t₁ + a₂ • t₂) • (w - c y) =
            a₁ • line t₁ + a₂ • line t₂ := by
          funext k
          simp only [line, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
            smul_eq_mul]
          have hsumC : (a₁ : ℂ) + (a₂ : ℂ) = 1 := by exact_mod_cast hsum
          linear_combination (c y k) * hsumC.symm
        rw [hlin]
        exact (convex_ball (c x) r) ht₁ ht₂ ha₁ ha₂ hsum
      have h0_mem : (0 : ℂ) ∈ Ω := by simpa [Ω, line] using hcy_B
      have h1_mem : (1 : ℂ) ∈ Ω := by simpa [Ω, line] using hw
      have hline_d : Differentiable ℂ line :=
        (differentiable_const _).add (differentiable_id.smul_const _)
      have hΩ_open : IsOpen Ω := hB_open.preimage hline_d.continuous
      have hcomp_an : AnalyticOnNhd ℂ (f ∘ line) Ω :=
        (((hf_cd.differentiableOn (by simp)).comp hline_d.differentiableOn
          (fun _ ht ↦ ht))).analyticOnNhd hΩ_open
      have hev0 : ∀ᶠ t : ℂ in 𝓝 0, (f ∘ line) t = 0 := by
        have hmap : Filter.Tendsto line (𝓝 0) (𝓝 (c y)) := by
          simpa [line] using (hline_an 0 trivial).continuousAt.tendsto
        exact hmap.eventually hev_cy
      have hfreq : ∃ᶠ t : ℂ in 𝓝[≠] 0, (f ∘ line) t = 0 :=
        (hev0.filter_mono nhdsWithin_le_nhds).frequently
      have hzero_line :=
        hcomp_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          hΩ_conv.isPreconnected h0_mem hfreq
      simpa [line] using hzero_line h1_mem
    have hO_sub : O ⊆ {z : M | s.nonvanishingAt z}ᶜ := by
      intro z hz hnv
      have hcz_B : c z ∈ B := hz.2
      have hzi : z ∈ L.cover i := by
        have h1 : c.symm (c z) ∈ L.cover i := (hr_sub hcz_B).2
        rwa [c.left_inv hz.1] at h1
      have hfz : s.localVal i z = 0 := by
        have h1 := hf_zero (c z) hcz_B
        change s.localVal i (c.symm (c z)) = 0 at h1
        rwa [c.left_inv hz.1] at h1
      exact ((s.nonvanishingAt_iff hzi).mp hnv) hfz
    exact mem_interior.mpr ⟨O, hO_sub, hO_open, hxO⟩
  have hclop : IsClopen U_zero := ⟨hU_closed, hU_open⟩
  rcases isClopen_iff.mp hclop with hemp | huniv
  · exact hemp
  · obtain ⟨p₀, hp₀⟩ := hs
    have hp₀_U : p₀ ∈ U_zero := by rw [huniv]; trivial
    exact (interior_subset hp₀_U hp₀).elim

/-- **Dual-Twist Pairing of Holomorphic Sections**
(`HolomorphicLineBundleSection.pairWithDualTwist`):
Multiplying `s ∈ H⁰(M, L)` and `t ∈ H⁰(M, L⁻¹ ⊗ H)` cancels the transition cocycles of `L`
identically and produces a global holomorphic section `s · t ∈ H⁰(M, H)`! -/
def HolomorphicLineBundleSection.pairWithDualTwist
    {L H : HermHolLineBundle d M}
    (s : HolomorphicLineBundleSection L)
    (t : HolomorphicLineBundleSection (L.dual.tensor H)) :
    HolomorphicLineBundleSection H := by
  classical
  have hindep : ∀ (i j : Fin L.numOpens) (a : Fin H.numOpens) {x : M},
      x ∈ L.cover i → x ∈ L.cover j → x ∈ H.cover a →
      s.localVal i x * t.localVal (finProdFinEquiv (i, a)) x =
        s.localVal j x * t.localVal (finProdFinEquiv (j, a)) x := by
    intro i j a x hi hj ha
    have hpi : x ∈ (L.dual.tensor H).cover (finProdFinEquiv (i, a)) := by
      dsimp only [HermHolLineBundle.tensor, HermHolLineBundle.dual]
      erw [Equiv.symm_apply_apply]; exact ⟨hi, ha⟩
    have hpj : x ∈ (L.dual.tensor H).cover (finProdFinEquiv (j, a)) := by
      dsimp only [HermHolLineBundle.tensor, HermHolLineBundle.dual]
      erw [Equiv.symm_apply_apply]; exact ⟨hj, ha⟩
    rw [s.compat i j hi hj, t.compat (finProdFinEquiv (i, a)) (finProdFinEquiv (j, a)) hpi hpj]
    have htr : (L.dual.tensor H).trans (finProdFinEquiv (i, a)) (finProdFinEquiv (j, a)) x =
        (L.trans i j x)⁻¹ := by
      change (L.trans (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
          (finProdFinEquiv.symm (finProdFinEquiv (j, a))).1 x)⁻¹ *
        H.trans (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2
          (finProdFinEquiv.symm (finProdFinEquiv (j, a))).2 x = _
      rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
      dsimp only
      rw [H.trans_self a ha, mul_one]
    rw [htr]
    have hne : L.trans i j x ≠ 0 := L.trans_ne_zero i j hi hj
    calc (L.trans i j x * s.localVal j x) *
            ((L.trans i j x)⁻¹ * t.localVal (finProdFinEquiv (j, a)) x)
        = (L.trans i j x * (L.trans i j x)⁻¹) *
            (s.localVal j x * t.localVal (finProdFinEquiv (j, a)) x) := by ring
      _ = s.localVal j x * t.localVal (finProdFinEquiv (j, a)) x := by
          rw [mul_inv_cancel₀ hne, one_mul]
  exact
    { localVal := fun a x ↦
        if x ∈ H.cover a then
          s.localVal (L.covers x).choose x *
            t.localVal (finProdFinEquiv ((L.covers x).choose, a)) x
        else 0
      hol := fun a e he w hw ↦ by
        let i := (L.covers (e.symm w)).choose
        have hi : e.symm w ∈ L.cover i := (L.covers (e.symm w)).choose_spec
        let p : Fin (L.dual.tensor H).numOpens := finProdFinEquiv (i, a)
        have hp_cov : ((L.dual.tensor H).cover p : Set M) =
            (L.cover i : Set M) ∩ (H.cover a : Set M) := by
          ext y
          change y ∈ L.cover (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1 ∧
            y ∈ H.cover (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 ↔ _
          rw [finProdFinEquiv.symm_apply_apply]; rfl
        let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' ((L.cover i : Set M) ∩ (H.cover a : Set M))
        have hV_open : IsOpen V :=
          e.isOpen_inter_preimage_symm ((L.cover i).isOpen.inter (H.cover a).isOpen)
        have hwV : w ∈ V := ⟨hw.1, hi, hw.2⟩
        have hs_cd : ContDiffAt ℂ ∞ (s.localVal i ∘ e.symm) w :=
          ((s.hol i e he).mono (fun y (hy : y ∈ V) ↦ ⟨hy.1, hy.2.1⟩)).contDiffAt
            (hV_open.mem_nhds hwV)
        have ht_cd : ContDiffAt ℂ ∞ (t.localVal p ∘ e.symm) w := by
          have hsub : V ⊆ e.target ∩ e.symm ⁻¹' ((L.dual.tensor H).cover p : Set M) := by
            rw [hp_cov]
          exact ((t.hol p e he).mono hsub).contDiffAt (hV_open.mem_nhds hwV)
        have hev : (fun y ↦ if e.symm y ∈ H.cover a then
            s.localVal (L.covers (e.symm y)).choose (e.symm y) *
              t.localVal (finProdFinEquiv ((L.covers (e.symm y)).choose, a)) (e.symm y)
            else 0) =ᶠ[𝓝 w]
            fun y ↦ (s.localVal i ∘ e.symm) y * (t.localVal p ∘ e.symm) y := by
          filter_upwards [hV_open.mem_nhds hwV] with y hy
          have hya : e.symm y ∈ H.cover a := hy.2.2
          simp only [hya, ↓reduceIte, Function.comp_apply]
          exact hindep _ i a (L.covers (e.symm y)).choose_spec hy.2.1 hya
        exact ((hs_cd.mul ht_cd).congr_of_eventuallyEq hev).contDiffWithinAt
      compat := fun a b {x} ha hb ↦ by
        simp only [ha, hb, ↓reduceIte]
        let i := (L.covers x).choose
        have hi : x ∈ L.cover i := (L.covers x).choose_spec
        have hpa : x ∈ (L.dual.tensor H).cover (finProdFinEquiv (i, a)) := by
          dsimp only [HermHolLineBundle.tensor, HermHolLineBundle.dual]
          erw [Equiv.symm_apply_apply]; exact ⟨hi, ha⟩
        have hpb : x ∈ (L.dual.tensor H).cover (finProdFinEquiv (i, b)) := by
          dsimp only [HermHolLineBundle.tensor, HermHolLineBundle.dual]
          erw [Equiv.symm_apply_apply]; exact ⟨hi, hb⟩
        rw [t.compat (finProdFinEquiv (i, a)) (finProdFinEquiv (i, b)) hpa hpb]
        have htr : (L.dual.tensor H).trans (finProdFinEquiv (i, a)) (finProdFinEquiv (i, b)) x =
            H.trans a b x := by
          change (L.trans (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
              (finProdFinEquiv.symm (finProdFinEquiv (i, b))).1 x)⁻¹ *
            H.trans (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2
              (finProdFinEquiv.symm (finProdFinEquiv (i, b))).2 x = _
          rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          dsimp only
          rw [L.trans_self i hi, inv_one, one_mul]
        rw [htr]; ring }

lemma HolomorphicLineBundleSection.pairWithDualTwist_nonvanishingAt_iff
    {L H : HermHolLineBundle d M}
    (s : HolomorphicLineBundleSection L)
    (t : HolomorphicLineBundleSection (L.dual.tensor H)) (x : M) :
    (s.pairWithDualTwist t).nonvanishingAt x ↔ s.nonvanishingAt x ∧ t.nonvanishingAt x := by
  classical
  obtain ⟨a, ha⟩ := H.covers x
  let i := (L.covers x).choose
  have hi : x ∈ L.cover i := (L.covers x).choose_spec
  let p : Fin (L.dual.tensor H).numOpens := finProdFinEquiv (i, a)
  have hp : x ∈ (L.dual.tensor H).cover p := by
    change x ∈ L.cover (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1 ∧
      x ∈ H.cover (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2
    erw [Equiv.symm_apply_apply]; exact ⟨hi, ha⟩
  rw [(s.pairWithDualTwist t).nonvanishingAt_iff ha, s.nonvanishingAt_iff hi,
    t.nonvanishingAt_iff hp]
  have hval : (s.pairWithDualTwist t).localVal a x = s.localVal i x * t.localVal p x := by
    change (if x ∈ H.cover a then _ else 0) = _
    simp only [ha, ↓reduceIte]; rfl
  rw [hval]
  exact mul_ne_zero_iff

/-- **Global Fubini–Study Polynomial Growth for Sections of `𝒪_X(l)`**:
Every global holomorphic section `f ∈ H⁰(X(ℂ), 𝒪_X(l))` has polynomial growth of degree `≤ l` in
the standard affine coordinates of every projective chart `D₊(X_a)`. -/
theorem exists_polyGrowth_of_hyperplanePow_section
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (l : ℕ)
    (f : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         HolomorphicLineBundleSection ((HermHolLineBundle.hyperplane (d := d) e).pow l)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin (e.ambientDim + 1)) (x : ComplexPoints toSpecC),
      x ∈ (HermHolLineBundle.hyperplane (d := d) e).cover a →
      ‖f.localVal a x‖ ≤
        C * (1 + ‖projSpaceOpenChart.{u} e.ambientDim a
          (ComplexPoints.map e.hom e.comm x)‖) ^ l := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let H := HermHolLineBundle.hyperplane (d := d) e
  let Hl := H.pow l
  let sqNorm : M → ℝ := fun x ↦
    let a := (Hl.covers x).choose
    Real.exp (-Hl.weight a x) * Complex.normSq (f.localVal a x)
  have hsq_eq : ∀ (a : Fin Hl.numOpens) {x : M}, x ∈ Hl.cover a →
      sqNorm x = Real.exp (-Hl.weight a x) * Complex.normSq (f.localVal a x) := by
    intro a x ha
    let b := (Hl.covers x).choose
    have hb : x ∈ Hl.cover b := (Hl.covers x).choose_spec
    dsimp only [sqNorm]
    rw [f.compat b a hb ha, map_mul, ← mul_assoc, Hl.metric_compat b a hb ha]
  have hsq_cont : Continuous sqNorm := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨a, ha⟩ := Hl.covers x
    let c := chartAt (Fin d → ℂ) x
    have hc : c ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
    let V : Set (Fin d → ℂ) := c.target ∩ c.symm ⁻¹' (Hl.cover a : Set M)
    have hV_open : IsOpen V := c.isOpen_inter_preimage_symm (Hl.cover a).isOpen
    have hcx_V : c x ∈ V := ⟨c.map_source (mem_chart_source _ x), by
      change c.symm (c x) ∈ Hl.cover a; rwa [c.left_inv (mem_chart_source _ x)]⟩
    have hw_cont : ContinuousAt (fun w ↦ Real.exp (-(Hl.weight a (c.symm w)))) (c x) :=
      (Real.continuous_exp.continuousAt.comp
        (((Hl.weight_smooth a c hc).continuousOn.continuousAt
          (hV_open.mem_nhds hcx_V)).neg))
    have hf_cont : ContinuousAt (fun w ↦ Complex.normSq (f.localVal a (c.symm w))) (c x) :=
      Complex.continuous_normSq.continuousAt.comp
        ((f.hol a c hc).continuousOn.continuousAt (hV_open.mem_nhds hcx_V))
    have hprod_c : ContinuousAt
        (fun y ↦ Real.exp (-Hl.weight a y) * Complex.normSq (f.localVal a y)) x := by
      have hcomp := (hw_cont.mul hf_cont).comp (c.continuousAt (mem_chart_source _ x))
      refine hcomp.congr ?_
      filter_upwards [c.open_source.mem_nhds (mem_chart_source _ x)] with y hy
      change Real.exp (-Hl.weight a (c.symm (c y))) * Complex.normSq (f.localVal a (c.symm (c y))) =
        _
      rw [c.left_inv hy]
    refine hprod_c.congr ?_
    filter_upwards [(Hl.cover a).isOpen.mem_nhds ha] with y hy
    exact (hsq_eq a hy).symm
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hsq_cont.continuousOn
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hsq_le : ∀ x : M, sqNorm x ≤ B := fun x ↦ by
    have h1 : ‖sqNorm x‖ ≤ B₀ := hB₀ x (Set.mem_univ x)
    exact (le_abs_self (sqNorm x)).trans (h1.trans (le_max_left B₀ 0))
  refine ⟨Real.sqrt B * ((e.ambientDim : ℝ) + 1) ^ l, by positivity, fun a x ha ↦ ?_⟩
  let w : Fin e.ambientDim → ℂ :=
    projSpaceOpenChart.{u} e.ambientDim a (ComplexPoints.map e.hom e.comm x)
  have hS_pos : 0 < 1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _))
  have hwt : Hl.weight a x =
      (l : ℝ) * Real.log (1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)) := rfl
  have hexp : Real.exp (-Hl.weight a x) =
      ((1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)) ^ l)⁻¹ := by
    rw [hwt, show -((l : ℝ) * Real.log _) = (l : ℝ) * (-Real.log _) by ring,
      Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hS_pos, inv_pow]
  have hsq_x : Real.exp (-Hl.weight a x) * Complex.normSq (f.localVal a x) ≤ B := by
    rw [← hsq_eq a ha]; exact hsq_le x
  rw [hexp, Complex.normSq_eq_norm_sq] at hsq_x
  have hpow_pos : 0 < (1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)) ^ l := pow_pos hS_pos l
  have hns_le : ‖f.localVal a x‖ ^ 2 ≤
      B * (1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)) ^ l := by
    have hmul := mul_le_mul_of_nonneg_left hsq_x hpow_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul, mul_comm _ B] at hmul
    exact hmul
  have hsum_le : 1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r) ≤
      ((e.ambientDim : ℝ) + 1) * (1 + ‖w‖) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have hterm : ∀ r : Fin e.ambientDim, Complex.normSq (w r) ≤ (1 + ‖w‖) ^ 2 := fun r ↦ by
      rw [Complex.normSq_eq_norm_sq]
      have hwr : ‖w r‖ ≤ 1 + ‖w‖ := (norm_le_pi_norm w r).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) hwr 2
    calc 1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)
        ≤ (1 + ‖w‖) ^ 2 + ∑ _r : Fin e.ambientDim, (1 + ‖w‖) ^ 2 :=
          add_le_add h1 (Finset.sum_le_sum fun r _ ↦ hterm r)
      _ = ((e.ambientDim : ℝ) + 1) * (1 + ‖w‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hN1_ge : (1 : ℝ) ≤ ((e.ambientDim : ℝ) + 1) ^ l :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) e.ambientDim])
  have hsq_rhs : ‖f.localVal a x‖ ^ 2 ≤
      (Real.sqrt B * ((e.ambientDim : ℝ) + 1) ^ l * (1 + ‖w‖) ^ l) ^ 2 := by
    have h1 : (1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)) ^ l ≤
        (((e.ambientDim : ℝ) + 1) * (1 + ‖w‖) ^ 2) ^ l :=
      pow_le_pow_left₀ hS_pos.le hsum_le l
    have h2 : (((e.ambientDim : ℝ) + 1) * (1 + ‖w‖) ^ 2) ^ l ≤
        (((e.ambientDim : ℝ) + 1) ^ l) ^ 2 * ((1 + ‖w‖) ^ l) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 l, pow_mul, sq (((e.ambientDim : ℝ) + 1) ^ l)]
      have h3 : ((e.ambientDim : ℝ) + 1) ^ l ≤
          ((e.ambientDim : ℝ) + 1) ^ l * ((e.ambientDim : ℝ) + 1) ^ l := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    calc ‖f.localVal a x‖ ^ 2
        ≤ B * (1 + ∑ r : Fin e.ambientDim, Complex.normSq (w r)) ^ l := hns_le
      _ ≤ B * ((((e.ambientDim : ℝ) + 1) ^ l) ^ 2 * ((1 + ‖w‖) ^ l) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hB_nn
      _ = (Real.sqrt B * ((e.ambientDim : ℝ) + 1) ^ l * (1 + ‖w‖) ^ l) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hB_nn]; ring
  nlinarith [norm_nonneg (f.localVal a x),
    show 0 ≤ Real.sqrt B * ((e.ambientDim : ℝ) + 1) ^ l * (1 + ‖w‖) ^ l by positivity]

end SectionIdentityAndPolyGrowth

-- === SECTION 3: Chow Hypersurface Algebraicity (Proper Zariski-Closed Superset of the Zero Locus) ===

section ChowZeroLocusAlgebraicity

/-- Global polynomial growth bound for `MvPolynomial ι ℂ` over any finite index type `ι`. -/
private lemma mvPolynomial_norm_le_polyGrowth_fintype {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ z : ι → ℂ, ‖MvPolynomial.eval z p‖ ≤ C * (1 + ‖z‖) ^ D := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg a, fun z ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, max D₁ D₂, by linarith, fun z ↦ ?_⟩
    have hge : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖MvPolynomial.eval z (p + q)‖
        = ‖MvPolynomial.eval z p + MvPolynomial.eval z q‖ := by rw [map_add]
      _ ≤ ‖MvPolynomial.eval z p‖ + ‖MvPolynomial.eval z q‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖z‖) ^ D₁ + C₂ * (1 + ‖z‖) ^ D₂ := add_le_add (h₁ z) (h₂ z)
      _ ≤ C₁ * (1 + ‖z‖) ^ max D₁ D₂ + C₂ * (1 + ‖z‖) ^ max D₁ D₂ := add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (le_max_left _ _)) hC₁)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (le_max_right _ _)) hC₂)
      _ = (C₁ + C₂) * (1 + ‖z‖) ^ max D₁ D₂ := by ring
  | mul_X p k hp =>
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := hp
    refine ⟨C₁, D₁ + 1, hC₁, fun z ↦ ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ]
    have hzk : ‖z k‖ ≤ 1 + ‖z‖ := (norm_le_pi_norm z k).trans (by linarith)
    calc ‖MvPolynomial.eval z p‖ * ‖z k‖
        ≤ (C₁ * (1 + ‖z‖) ^ D₁) * (1 + ‖z‖) :=
          mul_le_mul (h₁ z) hzk (norm_nonneg _) (by positivity)
      _ = C₁ * ((1 + ‖z‖) ^ D₁ * (1 + ‖z‖)) := by ring

/-- **Chow's Algebraicity Theorem for Zero Loci of Global Holomorphic Line-Bundle Sections**
(`exists_properZariskiClosed_superset_zeroLocus`):
For EVERY irreducible smooth complex projective variety `X / Spec ℂ` of dimension `d`, EVERY
Hermitian holomorphic line bundle `L`, and EVERY nonzero global holomorphic section
`s ∈ H⁰(X(ℂ), L)`, there exists a **proper Zariski-closed subset** `Z_alg ⊊ X` whose complex locus
contains the entire zero locus `{x ∈ X(ℂ) | ¬ s.nonvanishingAt x}`! -/
theorem exists_properZariskiClosed_superset_zeroLocus
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC]
    [IrreducibleSpace X]
    (L : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         HermHolLineBundle d (ComplexPoints toSpecC))
    (s : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         HolomorphicLineBundleSection L)
    (hs : s.isNonzero) :
    ∃ Z_alg : Set X, IsClosed Z_alg ∧ Z_alg ≠ Set.univ ∧
      ∀ x : ComplexPoints toSpecC, ¬ s.nonvanishingAt x → x.toSchemePoint ∈ Z_alg := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  have _ : ConnectedSpace M := irreducible_smoothProjective_connectedSpace d toSpecC
  obtain ⟨p₀, hp₀⟩ := hs
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  -- Step 1: Multiply `s` by a dual-twist section `t ∈ H⁰(X, L⁻¹ ⊗ 𝒪_X(l))` nonvanishing at `p₀`
  -- to obtain `f = s · t ∈ H⁰(X, 𝒪_X(l))` with `f(p₀) ≠ 0` and `Z(s) ⊆ Z(f)`!
  obtain ⟨l, t, ht_p₀⟩ := exists_nonzero_holomorphic_section_twist (d := d) e L.dual p₀
  let f : HolomorphicLineBundleSection ((HermHolLineBundle.hyperplane (d := d) e).pow l) :=
    s.pairWithDualTwist t
  have hf_p₀ : f.nonvanishingAt p₀ :=
    (s.pairWithDualTwist_nonvanishingAt_iff t p₀).mpr ⟨hp₀, ht_p₀⟩
  have hf_dense : Dense {x : M | f.nonvanishingAt x} :=
    holomorphicLineBundleSection_nonvanishing_dense f ⟨p₀, hf_p₀⟩
  have hf_open : IsOpen {x : M | f.nonvanishingAt x} :=
    holomorphicLineBundleSection_isOpen_nonvanishingAt f
  -- Step 2: Noether normalization + primitive-element branched cover on `D.U₀ ∋ p₀`!
  let D := smoothProjectiveAffineDatum d e p₀
  obtain ⟨F⟩ := exists_irreducible_fiber_cover D
  let K := ULift.{u} ℂ
  let A := MvPolynomial (Fin F.s) K
  let S := Γ(X, D.U₀)
  let : Algebra K S := sectionComplexAlg toSpecC D.U₀
  have hS_dom : IsDomain S := isDomain_of_smooth_irreducible D
  let gC : MvPolynomial (Fin F.s) ℂ := unliftMvPoly F.g
  have hgC_ne : gC ≠ 0 := fun h0 ↦ F.hg_ne (unliftMvPoly_injective (h0.trans (map_zero _).symm))
  let W : Set (Fin F.s → ℂ) := {z | MvPolynomial.eval z gC ≠ 0}
  let PC : Polynomial (MvPolynomial (Fin F.s) ℂ) := F.P.map unliftMvPoly
  let uC : Polynomial (MvPolynomial (Fin F.s) ℂ) := F.u₁.map unliftMvPoly
  let vC : Polynomial (MvPolynomial (Fin F.s) ℂ) := F.v₁.map unliftMvPoly
  let d₁C : MvPolynomial (Fin F.s) ℂ := unliftMvPoly F.d₁
  have hPC_monic : PC.Monic := F.hP_monic.map unliftMvPoly
  have hcopC : uC * PC + vC * PC.derivative = Polynomial.C d₁C := by
    have h1 := congrArg (Polynomial.map unliftMvPoly) F.hcopA
    simpa [PC, uC, vC, d₁C, Polynomial.derivative_map] using h1
  let m : ℕ := PC.natDegree
  have hW_d₁ : ∀ z ∈ W, MvPolynomial.eval z d₁C ≠ 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := F.hd₁_dvd_g
    apply hz
    have : gC = d₁C * unliftMvPoly c := by dsimp only [gC, d₁C]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  have hW_da : ∀ z ∈ W, ∀ a : D.ι, MvPolynomial.eval z (unliftMvPoly (F.da a)) ≠ 0 := by
    intro z hz a h0
    obtain ⟨c, hc⟩ := F.hda_dvd_g a
    apply hz
    have : gC = unliftMvPoly (F.da a) * unliftMvPoly c := by dsimp only [gC]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  have hmv_cont : ∀ q : MvPolynomial (Fin F.s) ℂ,
      Continuous (fun z : Fin F.s → ℂ ↦ MvPolynomial.eval z q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p₁ p₂ h₁ h₂ =>
      have : (fun z ↦ MvPolynomial.eval z (p₁ + p₂)) =
          fun z ↦ MvPolynomial.eval z p₁ + MvPolynomial.eval z p₂ := funext fun _ ↦ map_add _ _ _
      rw [this]; exact h₁.add h₂
    | mul_X p₁ k h₁ =>
      have : (fun z ↦ MvPolynomial.eval z (p₁ * MvPolynomial.X k)) =
          fun z ↦ MvPolynomial.eval z p₁ * z k := funext fun _ ↦ by simp
      rw [this]; exact h₁.mul (continuous_apply k)
  have hmv_cd : ∀ q : MvPolynomial (Fin F.s) ℂ,
      ContDiff ℂ ω (fun z : Fin F.s → ℂ ↦ MvPolynomial.eval z q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p₁ p₂ h₁ h₂ =>
      have : (fun z ↦ MvPolynomial.eval z (p₁ + p₂)) =
          fun z ↦ MvPolynomial.eval z p₁ + MvPolynomial.eval z p₂ := funext fun _ ↦ map_add _ _ _
      rw [this]; exact h₁.add h₂
    | mul_X p₁ k h₁ =>
      have : (fun z ↦ MvPolynomial.eval z (p₁ * MvPolynomial.X k)) =
          fun z ↦ MvPolynomial.eval z p₁ * z k := funext fun _ ↦ by simp
      rw [this]; exact h₁.mul (contDiff_apply ℂ (fun _ : Fin F.s ↦ ℂ) k)
  have hW_open : IsOpen W := isOpen_ne.preimage (hmv_cont gC)
  have hUg_le : F.Ug ≤ D.U₀ := by rw [F.hUg_eq]; exact X.basicOpen_le (F.ι F.g)
  -- Step 3: Polynomial growth of `f.localVal D.chartIdx (F.fiberPt z hz t ht)` in `z ∈ W`!
  have hcoord_growth : ∃ (Cc : ℝ) (Dc : ℕ), 0 ≤ Cc ∧
      ∀ (z : Fin F.s → ℂ) (hz : z ∈ W) (t : ℂ) (ht : (PC.map (MvPolynomial.eval z)).eval t = 0),
        ‖D.coord (F.fiberPt z hz t ht) (F.hfiberPt_memU₀ z hz t ht)‖ ≤ Cc * (1 + ‖z‖) ^ Dc := by
    have hcoord_each : ∀ a : D.ι, ∃ (Ca : ℝ) (Da : ℕ), 0 ≤ Ca ∧
        ∀ (z : Fin F.s → ℂ) (hz : z ∈ W) (t : ℂ)
          (ht : (PC.map (MvPolynomial.eval z)).eval t = 0),
          ‖D.coord (F.fiberPt z hz t ht) (F.hfiberPt_memU₀ z hz t ht) a‖ ≤ Ca * (1 + ‖z‖) ^ Da := by
      intro a
      obtain ⟨pa, hpa_monic, hpa_ev⟩ := F.hgen_int a
      let paC : Polynomial (MvPolynomial (Fin F.s) ℂ) := pa.map unliftMvPoly
      have hpaC_monic : paC.Monic := hpa_monic.map unliftMvPoly
      have hcoeff_bd : ∀ j ∈ Finset.range paC.natDegree,
          ∃ (Cj : ℝ) (Dj : ℕ), 0 ≤ Cj ∧
            ∀ z : Fin F.s → ℂ, ‖MvPolynomial.eval z (paC.coeff j)‖ ≤ Cj * (1 + ‖z‖) ^ Dj :=
        fun j _ ↦ mvPolynomial_norm_le_polyGrowth (paC.coeff j)
      let Cj : ℕ → ℝ := fun j ↦
        if hj : j ∈ Finset.range paC.natDegree then (hcoeff_bd j hj).choose else 0
      let Dj : ℕ → ℕ := fun j ↦ if hj : j ∈ Finset.range paC.natDegree then
        (hcoeff_bd j hj).choose_spec.choose else 0
      let Da : ℕ := (Finset.range paC.natDegree).sup Dj
      let Ca : ℝ := 1 + ∑ j ∈ Finset.range paC.natDegree, Cj j
      have hCa_nn : 0 ≤ Ca := by
        dsimp only [Ca]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range paC.natDegree, Cj j :=
          Finset.sum_nonneg fun j hj ↦ by
            dsimp only [Cj]; simp only [hj, ↓reduceDIte]
            exact (hcoeff_bd j hj).choose_spec.choose_spec.1
        linarith
      refine ⟨Ca, Da, hCa_nn, fun z hz t ht ↦ ?_⟩
      let y := F.fiberPt z hz t ht
      have hyU₀ : y.toSchemePoint ∈ D.U₀ := F.hfiberPt_memU₀ z hz t ht
      let φy : S →ₐ[K] K := complexPointEvalAlgHom y D.U₀ hyU₀
      have hroot : (paC.map (MvPolynomial.eval z)).eval (D.coord y hyU₀ a) = 0 := by
        have hhom : ULift.ringEquiv.toRingHom.comp (φy.toRingHom.comp F.ι.toRingHom) =
            (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext fun q ↦
          F.hfiberPt_ι z hz t ht q
        have h1 := congrArg (fun x : S ↦ (φy x).down) hpa_ev
        rw [map_zero] at h1
        have h2 := Polynomial.hom_eval₂ pa F.ι.toRingHom
          (ULift.ringEquiv.toRingHom.comp φy.toRingHom) (D.gen a)
        change ((ULift.ringEquiv.toRingHom.comp φy.toRingHom)
          (Polynomial.eval₂ F.ι.toRingHom (D.gen a) pa)) = 0 at h1
        rw [h2] at h1
        change (Polynomial.eval₂ (ULift.ringEquiv.toRingHom.comp (φy.toRingHom.comp F.ι.toRingHom))
            (D.coord y hyU₀ a) pa) = 0 at h1
        rw [hhom] at h1
        dsimp only [paC]
        rwa [Polynomial.eval_map, Polynomial.eval₂_map]
      have hcauchy := cauchy_root_bound (hpaC_monic.map (MvPolynomial.eval z)) hroot
      rw [hpaC_monic.natDegree_map] at hcauchy
      have hge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hpow1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ Da := one_le_pow₀ hge1
      calc ‖D.coord y hyU₀ a‖
          ≤ 1 + ∑ j ∈ Finset.range paC.natDegree,
              ‖(paC.map (MvPolynomial.eval z)).coeff j‖ := hcauchy
        _ = 1 + ∑ j ∈ Finset.range paC.natDegree, ‖MvPolynomial.eval z (paC.coeff j)‖ := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_map]
        _ ≤ 1 * (1 + ‖z‖) ^ Da + ∑ j ∈ Finset.range paC.natDegree, Cj j * (1 + ‖z‖) ^ Da := by
            refine add_le_add (by linarith) (Finset.sum_le_sum fun j hj ↦ ?_)
            have hCj_nn : 0 ≤ Cj j := by
              dsimp only [Cj]; simp only [hj, ↓reduceDIte]
              exact (hcoeff_bd j hj).choose_spec.choose_spec.1
            have hbd : ‖MvPolynomial.eval z (paC.coeff j)‖ ≤ Cj j * (1 + ‖z‖) ^ Dj j := by
              dsimp only [Cj, Dj]; simp only [hj, ↓reduceDIte]
              exact (hcoeff_bd j hj).choose_spec.choose_spec.2 z
            exact hbd.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hge1 (Finset.le_sup hj)) hCj_nn)
        _ = Ca * (1 + ‖z‖) ^ Da := by dsimp only [Ca]; rw [← Finset.sum_mul]; ring
    let Ca : D.ι → ℝ := fun a ↦ (hcoord_each a).choose
    let Da : D.ι → ℕ := fun a ↦ (hcoord_each a).choose_spec.choose
    let Cc : ℝ := ∑ a : D.ι, Ca a
    let Dc : ℕ := Finset.univ.sup Da
    have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun a _ ↦ (hcoord_each a).choose_spec.choose_spec.1
    refine ⟨Cc, Dc, hCc_nn, fun z hz t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    have hge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hCa_nn : 0 ≤ Ca a := (hcoord_each a).choose_spec.choose_spec.1
    calc ‖D.coord (F.fiberPt z hz t ht) (F.hfiberPt_memU₀ z hz t ht) a‖
        ≤ Ca a * (1 + ‖z‖) ^ Da a := (hcoord_each a).choose_spec.choose_spec.2 z hz t ht
      _ ≤ Ca a * (1 + ‖z‖) ^ Dc :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hge1 (Finset.le_sup (Finset.mem_univ a))) hCa_nn
      _ ≤ Cc * (1 + ‖z‖) ^ Dc :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := Ca)
              (fun b _ ↦ (hcoord_each b).choose_spec.choose_spec.1) (Finset.mem_univ a))
            (by positivity)
  obtain ⟨Cc, Dc, hCc_nn, hcoord_bd⟩ := hcoord_growth
  obtain ⟨Cf₀, hCf₀_nn, hf_pg⟩ := exists_polyGrowth_of_hyperplanePow_section (d := d) e l f
  have hQ_growth : ∃ (Cq : ℝ) (Dq : ℕ), 0 ≤ Cq ∧
      ∀ w : D.ι → ℂ, ‖D.Q w‖ ≤ Cq * (1 + ‖w‖) ^ Dq := by
    have hQk : ∀ k : Fin e.ambientDim, ∃ (Ck : ℝ) (Dk : ℕ), 0 ≤ Ck ∧
        ∀ w : D.ι → ℂ, ‖D.Q w k‖ ≤ Ck * (1 + ‖w‖) ^ Dk := fun k ↦ by
      obtain ⟨Ck, Dk, hCk, hbd⟩ :=
        mvPolynomial_norm_le_polyGrowth_fintype (unliftMvPoly (D.Qpoly k))
      refine ⟨Ck, Dk, hCk, fun w ↦ ?_⟩
      change ‖evalMvPolyC.{u} w (D.Qpoly k)‖ ≤ _
      rw [← eval_unliftMvPoly]
      exact hbd w
    let Ck : Fin e.ambientDim → ℝ := fun k ↦ (hQk k).choose
    let Dk : Fin e.ambientDim → ℕ := fun k ↦ (hQk k).choose_spec.choose
    refine ⟨∑ k : Fin e.ambientDim, Ck k, Finset.univ.sup Dk,
      Finset.sum_nonneg fun k _ ↦ (hQk k).choose_spec.choose_spec.1, fun w ↦ ?_⟩
    have hsum_nn : 0 ≤ ∑ k : Fin e.ambientDim, Ck k :=
      Finset.sum_nonneg fun k _ ↦ (hQk k).choose_spec.choose_spec.1
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hge1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    calc ‖D.Q w k‖ ≤ Ck k * (1 + ‖w‖) ^ Dk k := (hQk k).choose_spec.choose_spec.2 w
      _ ≤ Ck k * (1 + ‖w‖) ^ (Finset.univ.sup Dk) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hge1 (Finset.le_sup (Finset.mem_univ k)))
            (hQk k).choose_spec.choose_spec.1
      _ ≤ (∑ j : Fin e.ambientDim, Ck j) * (1 + ‖w‖) ^ (Finset.univ.sup Dk) :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := Ck) (fun j _ ↦ (hQk j).choose_spec.choose_spec.1)
              (Finset.mem_univ k))
            (by positivity)
  obtain ⟨Cq, Dq, hCq_nn, hQ_bd⟩ := hQ_growth
  let Cf : ℝ := max (Cf₀ * (1 + Cq * (1 + Cc) ^ Dq) ^ l) 1
  let Df : ℕ := l * (Dq * Dc)
  have hCf_ge1 : 1 ≤ Cf := le_max_right _ _
  have hCf_nn : 0 ≤ Cf := by linarith
  have hf_fiber_bd : ∀ (z : Fin F.s → ℂ) (hz : z ∈ W) (t : ℂ)
      (ht : (PC.map (MvPolynomial.eval z)).eval t = 0),
      ‖f.localVal D.chartIdx (F.fiberPt z hz t ht)‖ ≤ Cf * (1 + ‖z‖) ^ Df := by
    intro z hz t ht
    let y := F.fiberPt z hz t ht
    have hyU₀ : y.toSchemePoint ∈ D.U₀ := F.hfiberPt_memU₀ z hz t ht
    have hy_cov : y ∈ (HermHolLineBundle.hyperplane (d := d) e).cover D.chartIdx :=
      ((D.mem_U₀_iff y).mp hyU₀).1
    have hge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have h1 : 1 + ‖D.coord y hyU₀‖ ≤ (1 + Cc) * (1 + ‖z‖) ^ Dc := by
      have hpow1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ Dc := one_le_pow₀ hge1
      have hc := hcoord_bd z hz t ht
      nlinarith
    have h2 : 1 + ‖D.Q (D.coord y hyU₀)‖ ≤ (1 + Cq * (1 + Cc) ^ Dq) * (1 + ‖z‖) ^ (Dq * Dc) := by
      have hpow2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (Dq * Dc) := one_le_pow₀ hge1
      have hq1 : ‖D.Q (D.coord y hyU₀)‖ ≤ Cq * ((1 + Cc) * (1 + ‖z‖) ^ Dc) ^ Dq :=
        (hQ_bd (D.coord y hyU₀)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 Dq) hCq_nn)
      rw [mul_pow, ← pow_mul, mul_comm Dc Dq] at hq1
      nlinarith
    have h3 : ‖f.localVal D.chartIdx y‖ ≤ Cf₀ * (1 + ‖D.Q (D.coord y hyU₀)‖) ^ l := by
      rw [← D.chart_eq_Q_coord y hyU₀]
      exact hf_pg D.chartIdx y hy_cov
    calc ‖f.localVal D.chartIdx y‖
        ≤ Cf₀ * ((1 + Cq * (1 + Cc) ^ Dq) * (1 + ‖z‖) ^ (Dq * Dc)) ^ l :=
          h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 l) hCf₀_nn)
      _ = (Cf₀ * (1 + Cq * (1 + Cc) ^ Dq) ^ l) * (1 + ‖z‖) ^ Df := by
          rw [mul_pow, ← pow_mul, mul_comm (Dq * Dc) l]; dsimp only [Df]; ring
      _ ≤ Cf * (1 + ‖z‖) ^ Df :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- Step 4: Define the fiber-norm product `G(z) = ∏_{t ∈ roots(PC(z))} f_a(fiberPt z t)` on `W`!
  let G : (Fin F.s → ℂ) → ℂ := fun z ↦
    if hz : z ∈ W then
      ∏ t ∈ (PC.map (MvPolynomial.eval z)).roots.toFinset,
        if ht : (PC.map (MvPolynomial.eval z)).eval t = 0 then
          f.localVal D.chartIdx (F.fiberPt z hz t ht)
        else 1
    else 0
  have hG_growth : ∃ (CG : ℝ) (DG : ℕ), 0 ≤ CG ∧
      ∀ z ∈ W, ‖G z‖ ≤ CG * (1 + ‖z‖) ^ DG := by
    refine ⟨Cf ^ m, m * Df, by positivity, fun z hz ↦ ?_⟩
    simp only [G, hz, ↓reduceDIte, norm_prod]
    let Rz := (PC.map (MvPolynomial.eval z)).roots.toFinset
    have hcard_le : Rz.card ≤ m := by
      calc Rz.card ≤ (PC.map (MvPolynomial.eval z)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (PC.map (MvPolynomial.eval z)).natDegree := Polynomial.card_roots' _
        _ = m := hPC_monic.natDegree_map _
    have hge1 : 1 ≤ Cf * (1 + ‖z‖) ^ Df := by
      have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ Df := one_le_pow₀ (by linarith [norm_nonneg z])
      nlinarith
    calc ∏ t ∈ Rz, ‖if ht : (PC.map (MvPolynomial.eval z)).eval t = 0 then
              f.localVal D.chartIdx (F.fiberPt z hz t ht) else 1‖
        ≤ ∏ _t ∈ Rz, (Cf * (1 + ‖z‖) ^ Df) := by
          gcongr with t _
          split_ifs with ht
          · exact hf_fiber_bd z hz t ht
          · rw [norm_one]; exact hge1
      _ = (Cf * (1 + ‖z‖) ^ Df) ^ Rz.card := by rw [Finset.prod_const]
      _ ≤ (Cf * (1 + ‖z‖) ^ Df) ^ m := pow_le_pow_right₀ hge1 hcard_le
      _ = Cf ^ m * (1 + ‖z‖) ^ (m * Df) := by rw [mul_pow, ← pow_mul, mul_comm Df m]
  -- Step 5: Holomorphicity `DifferentiableOn ℂ G W` via local holomorphic root branches!
  have hG_diff : DifferentiableOn ℂ G W := by
    intro z₀ hz₀
    obtain ⟨r₁, ρ, hr₁, _, hρ_cd, hρ_inj, hρ_iff⟩ :=
      exists_local_holomorphic_roots PC uC vC hPC_monic d₁C hcopC z₀ (hW_d₁ z₀ hz₀)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball z₀ r ⊆ W := (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
    have hsub₁ : Metric.ball z₀ r ⊆ Metric.ball z₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
    have hroot_ρ : ∀ (j : Fin m) {z : Fin F.s → ℂ} (hz : z ∈ Metric.ball z₀ r),
        (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 := fun j {z} hz ↦
      (hρ_iff z (hsub₁ hz) (ρ j z)).mpr ⟨j, rfl⟩
    have hG_diff_j : ∀ (j : Fin m),
        DifferentiableAt ℂ (fun z ↦ if hz : z ∈ Metric.ball z₀ r then
          f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j z) (hroot_ρ j hz)) else 0) z₀ := by
      intro j
      have hz₁ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
      let B := Metric.ball z₀ r
      let σj (z : B) : M := F.fiberPt z.val (hsub z.prop) (ρ j z.val) (hroot_ρ j z.prop)
      let coordMap : (Fin F.s → ℂ) → (D.ι → ℂ) := fun z a ↦
        (((F.Qa a).map unliftMvPoly).map (MvPolynomial.eval z)).eval (ρ j z) /
          MvPolynomial.eval z (unliftMvPoly (F.da a))
      have hcoord_cd : ContDiffAt ℂ ω coordMap z₀ := by
        rw [contDiffAt_pi]; intro a
        let QaC := (F.Qa a).map unliftMvPoly
        have hnum_eq : (fun z ↦ (QaC.map (MvPolynomial.eval z)).eval (ρ j z)) =
            fun z ↦ ∑ k ∈ Finset.range (QaC.natDegree + 1),
              MvPolynomial.eval z (QaC.coeff k) * (ρ j z) ^ k := by
          funext z
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
        have hnum_cd :
            ContDiffAt ℂ ω (fun z ↦ (QaC.map (MvPolynomial.eval z)).eval (ρ j z)) z₀ := by
          rw [hnum_eq]
          refine ContDiffAt.sum fun k _ ↦ ?_
          exact (hmv_cd (QaC.coeff k)).contDiffAt.mul
            (((hρ_cd j).contDiffAt (Metric.isOpen_ball.mem_nhds (hsub₁ hz₁))).pow k)
        exact hnum_cd.div (hmv_cd (unliftMvPoly (F.da a))).contDiffAt (hW_da z₀ (hsub hz₁) a)
      have hσj_cont : ContinuousAt (fun z : B ↦ σj z) ⟨z₀, hz₁⟩ := by
        let coordSub : B → {w : D.ι → ℂ // ∀ i : D.σ, evalMvPolyC.{u} w (D.rel i) = 0} :=
          fun z ↦ ⟨D.coord (σj z) (F.hfiberPt_memU₀ _ _ _ _),
            D.coord_rel (σj z) (F.hfiberPt_memU₀ _ _ _ _)⟩
        have hcoordSub_cont : ContinuousAt coordSub ⟨z₀, hz₁⟩ := by
          refine (continuousAt_codRestrict_iff (f := fun z : B ↦ (coordSub z).val)
            (t := {w | ∀ i : D.σ, evalMvPolyC.{u} w (D.rel i) = 0})
            (fun z ↦ (coordSub z).property)).mpr ?_
          change ContinuousAt (Subtype.val ∘ coordSub) ⟨z₀, hz₁⟩
          have hEq : (Subtype.val ∘ coordSub) = coordMap ∘ Subtype.val := by
            funext z; funext a
            exact F.hfiberPt_coord z.val (hsub z.prop) (ρ j z.val) (hroot_ρ j z.prop) a
          rw [hEq]
          exact hcoord_cd.continuousAt.comp continuous_subtypeVal.continuousAt
        have hσj_eq : σj = Subtype.val ∘ D.coordHomeomorph.symm ∘ coordSub := by
          funext z
          change σj z = D.fromZero (D.coord (σj z) _) (D.coord_rel (σj z) _)
          exact (D.fromZero_coord (σj z) _).symm
        rw [hσj_eq]
        exact continuous_subtypeVal.continuousAt.comp
          (D.coordHomeomorph.symm.continuous.continuousAt.comp hcoordSub_cont)
      let y₁ : M := σj ⟨z₀, hz₁⟩
      let C₁ := smoothProjectiveChartData d e y₁
      let c₁ : OpenPartialHomeomorph M (Fin d → ℂ) := C₁.toOpenPartialHomeomorph
      have hc₁_mem : c₁ ∈ atlas (Fin d → ℂ) M := ⟨y₁, rfl⟩
      have hy₁_c₁ : y₁ ∈ c₁.source := C₁.mem_chartSource_self
      let chD := projSpaceOpenChart.{u} e.ambientDim D.chartIdx
      let ch₁ := projSpaceOpenChart.{u} e.ambientDim C₁.datum.chartIdx
      let tr : (Fin e.ambientDim → ℂ) → (Fin e.ambientDim → ℂ) := chD.symm.trans ch₁
      let g₂ : (Fin e.ambientDim → ℂ) → (Fin d → ℂ) :=
        fun v ↦ (C₁.datum.splitCLE.symm (C₁.datum.R v)).1
      let chartMap : (Fin F.s → ℂ) → (Fin d → ℂ) := fun z ↦ g₂ (tr (D.Q (coordMap z)))
      have hy₁_U₀ : y₁.toSchemePoint ∈ D.U₀ := F.hfiberPt_memU₀ _ _ _ _
      have hy₁_chD : ComplexPoints.map e.hom e.comm y₁ ∈ chD.source :=
        ((D.mem_U₀_iff y₁).mp hy₁_U₀).1
      have hy₁_ch₁ : ComplexPoints.map e.hom e.comm y₁ ∈ ch₁.source :=
        ((C₁.datum.mem_U₀_iff y₁).mp hy₁_c₁.1).1
      have hQ_z₁ : D.Q (coordMap z₀) = chD (ComplexPoints.map e.hom e.comm y₁) := by
        have hcm : coordMap z₀ = D.coord y₁ hy₁_U₀ := by
          funext a; exact (F.hfiberPt_coord z₀ (hsub hz₁) (ρ j z₀) (hroot_ρ j hz₁) a).symm
        rw [hcm, ← D.chart_eq_Q_coord y₁ hy₁_U₀]
      have htr_src : D.Q (coordMap z₀) ∈ (chD.symm.trans ch₁).source :=
        ⟨Set.mem_univ _, by
          change chD.symm (D.Q (coordMap z₀)) ∈ ch₁.source
          rw [hQ_z₁, chD.left_inv hy₁_chD]; exact hy₁_ch₁⟩
      have htr_val : tr (D.Q (coordMap z₀)) = ch₁ (ComplexPoints.map e.hom e.comm y₁) := by
        change ch₁ (chD.symm (D.Q (coordMap z₀))) = _
        rw [hQ_z₁, chD.left_inv hy₁_chD]
      have hH₁_ne : evalMvPolyC.{u} (tr (D.Q (coordMap z₀))) C₁.datum.H ≠ 0 := by
        rw [htr_val]; exact ((C₁.datum.mem_U₀_iff y₁).mp hy₁_c₁.1).2
      have hchartMap_cd : ContDiffAt ℂ ω chartMap z₀ := by
        have hq1 : ContDiffAt ℂ ω (fun z ↦ D.Q (coordMap z)) z₀ :=
          D.contDiff_Q.contDiffAt.comp z₀ hcoord_cd
        have hq2 : ContDiffAt ℂ ω (fun z ↦ tr (D.Q (coordMap z))) z₀ :=
          ((projSpaceOpenChart_transition_contDiffOn.{u} D.chartIdx
            C₁.datum.chartIdx).contDiffAt
            ((chD.symm.trans ch₁).open_source.mem_nhds htr_src)).comp z₀ hq1
        have hq3 := (C₁.datum.contDiffOn_R.contDiffAt
            (C₁.datum.isOpen_evalH_ne_zero.mem_nhds hH₁_ne)).comp z₀ hq2
        have hq4 := C₁.datum.splitCLE.symm.contDiff.contDiffAt.comp z₀ hq3
        exact contDiffAt_fst.comp z₀ hq4
      have hchartMap_z₁ : chartMap z₀ = c₁ y₁ := by
        dsimp only [chartMap]; rw [htr_val]; rfl
      let V₁ : Set (Fin d → ℂ) :=
        c₁.target ∩ c₁.symm ⁻¹' (((HermHolLineBundle.hyperplane (d := d) e).pow l).cover D.chartIdx
          : Set M)
      have hV₁_open : IsOpen V₁ :=
        c₁.isOpen_inter_preimage_symm (((HermHolLineBundle.hyperplane (d := d) e).pow l).cover
          D.chartIdx).isOpen
      have hcy₁_V₁ : c₁ y₁ ∈ V₁ := ⟨c₁.map_source hy₁_c₁, by
        change c₁.symm (c₁ y₁) ∈ ((HermHolLineBundle.hyperplane (d := d) e).pow l).cover D.chartIdx
        rw [c₁.left_inv hy₁_c₁]; exact hy₁_chD⟩
      have hf_c₁_cd : ContDiffAt ℂ ∞ (f.localVal D.chartIdx ∘ c₁.symm) (chartMap z₀) := by
        rw [hchartMap_z₁]
        exact (f.hol D.chartIdx c₁ hc₁_mem).contDiffAt (hV₁_open.mem_nhds hcy₁_V₁)
      have hcomp_diff : DifferentiableAt ℂ ((f.localVal D.chartIdx ∘ c₁.symm) ∘ chartMap) z₀ :=
        (hf_c₁_cd.comp z₀ (hchartMap_cd.of_le (by simp))).differentiableAt (by simp)
      refine hcomp_diff.congr_of_eventuallyEq ?_
      have hnbhd_B : ∀ᶠ z : B in 𝓝 ⟨z₀, hz₁⟩, σj z ∈ c₁.source :=
        hσj_cont.eventually (c₁.open_source.mem_nhds hy₁_c₁)
      rw [nhds_subtype_eq_comap] at hnbhd_B
      obtain ⟨U_nb, hU_nb, hU_sub⟩ := Filter.mem_comap.mp hnbhd_B
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₁) hU_nb] with z ⟨hzB, hzU⟩
      simp only [hzB, ↓reduceDIte, Function.comp_apply]
      have hσ_c₁ : σj ⟨z, hzB⟩ ∈ c₁.source := hU_sub (a := ⟨z, hzB⟩) hzU
      have hchart_eq : chartMap z = c₁ (σj ⟨z, hzB⟩) := by
        have hcm : coordMap z = D.coord (σj ⟨z, hzB⟩) (F.hfiberPt_memU₀ _ _ _ _) := by
          funext a; exact (F.hfiberPt_coord z (hsub hzB) (ρ j z) (hroot_ρ j hzB) a).symm
        have hchD_z : ComplexPoints.map e.hom e.comm (σj ⟨z, hzB⟩) ∈ chD.source :=
          ((D.mem_U₀_iff (σj ⟨z, hzB⟩)).mp (F.hfiberPt_memU₀ _ _ _ _)).1
        dsimp only [chartMap]
        rw [hcm, ← D.chart_eq_Q_coord (σj ⟨z, hzB⟩) (F.hfiberPt_memU₀ _ _ _ _)]
        change g₂ (ch₁ (chD.symm (chD (ComplexPoints.map e.hom e.comm (σj ⟨z, hzB⟩))))) = _
        rw [chD.left_inv hchD_z]; rfl
      rw [hchart_eq, c₁.left_inv hσ_c₁]
    have hprod_diff : DifferentiableAt ℂ (fun z ↦ ∏ j : Fin m,
        if hz : z ∈ Metric.ball z₀ r then
          f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j z) (hroot_ρ j hz)) else 0) z₀ := by
      have hfin : ∀ (Sfin : Finset (Fin m)),
          DifferentiableAt ℂ (fun z ↦ ∏ j ∈ Sfin,
            if hz : z ∈ Metric.ball z₀ r then
              f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j z) (hroot_ρ j hz)) else 0) z₀ := by
        intro Sfin
        induction Sfin using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert j₀ S' hj₀ ih =>
          have hEq : (fun z ↦ ∏ j ∈ insert j₀ S',
              if hz : z ∈ Metric.ball z₀ r then
                f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j z) (hroot_ρ j hz)) else 0) =
              fun z ↦ (if hz : z ∈ Metric.ball z₀ r then
                f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j₀ z) (hroot_ρ j₀ hz)) else 0) *
                ∏ j ∈ S', if hz : z ∈ Metric.ball z₀ r then
                  f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j z) (hroot_ρ j hz)) else 0 :=
            funext fun z ↦ Finset.prod_insert hj₀
          rw [hEq]
          exact (hG_diff_j j₀).mul ih
      exact hfin Finset.univ
    have hev_G : G =ᶠ[𝓝 z₀] fun z ↦ ∏ j : Fin m,
        if hz : z ∈ Metric.ball z₀ r then
          f.localVal D.chartIdx (F.fiberPt z (hsub hz) (ρ j z) (hroot_ρ j hz)) else 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hzB
      have hzW : z ∈ W := hsub hzB
      simp only [G, hzW, hzB, ↓reduceDIte]
      have hroots_eq : (PC.map (MvPolynomial.eval z)).roots.toFinset =
          Finset.univ.image (fun j : Fin m ↦ ρ j z) := by
        ext t
        simp only [Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def,
          Finset.mem_image, Finset.mem_univ, true_and]
        simpa only [eq_comm] using hρ_iff z (hsub₁ hzB) t
      rw [hroots_eq, Finset.prod_image (fun j _ k _ hjk ↦ hρ_inj z (hsub₁ hzB) hjk)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hrt : (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 := hroot_ρ j hzB
      simp only [hrt, ↓reduceDIte]
    exact (hprod_diff.congr_of_eventuallyEq hev_G).differentiableWithinAt
  -- Step 6: Global multivariate polynomial `Q : MvPolynomial (Fin F.s) ℂ` representing `G` on `W`,
  -- and non-vanishing `Q ≠ 0` by open-sheet images + density of `{f ≠ 0}`!
  obtain ⟨CG, DG, hCG_nn, hG_bd⟩ := hG_growth
  obtain ⟨Q, hQ_eq⟩ :=
    exists_mvPolynomial_of_differentiableOn_polyGrowth F.s gC hgC_ne G hG_diff CG DG hCG_nn hG_bd
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨z₁, hz₁⟩ := (isConnected_mvPolynomial_ne_zero hgC_ne).nonempty
    obtain ⟨r₁, ρ, hr₁, _, hρ_cd, hρ_inj, hρ_iff⟩ :=
      exists_local_holomorphic_roots PC uC vC hPC_monic d₁C hcopC z₁ (hW_d₁ z₁ hz₁)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hW_open z₁ hz₁
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball z₁ r ⊆ W := (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
    have hsub₁ : Metric.ball z₁ r ⊆ Metric.ball z₁ r₁ := Metric.ball_subset_ball (min_le_left _ _)
    -- Choose separation radius `δ > 0` for distinct roots `ρ j z₁` and shrink to `B₀ = B(z₁, r₀)`:
    let pairs := (Finset.univ.product Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ p.1 ≠ p.2
    let δ : ℝ := if hne : pairs.Nonempty then
      (pairs.inf' hne fun p ↦ dist (ρ p.1 z₁) (ρ p.2 z₁)) / 2 else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hne
      · apply half_pos; rw [Finset.lt_inf'_iff]; intro p hp
        have hne_p : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        exact dist_pos.mpr fun hEq ↦ hne_p (hρ_inj z₁ (Metric.mem_ball_self hr₁) hEq)
      · exact zero_lt_one
    have hδ_sep0 : ∀ j k : Fin m, j ≠ k → 2 * δ ≤ dist (ρ j z₁) (ρ k z₁) := by
      intro j k hjk
      have hmem : (j, k) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
      have hne : pairs.Nonempty := ⟨(j, k), hmem⟩
      dsimp only [δ]; simp only [hne, ↓reduceDIte]
      have hle := Finset.inf'_le (f := fun p : Fin m × Fin m ↦ dist (ρ p.1 z₁) (ρ p.2 z₁)) hmem
      linarith
    have hρ_near : ∀ j : Fin m, ∃ rj : ℝ, 0 < rj ∧ rj ≤ r ∧
        ∀ z ∈ Metric.ball z₁ rj, dist (ρ j z) (ρ j z₁) < δ / 2 := fun j ↦ by
      have hcont : ContinuousAt (ρ j) z₁ :=
        (hρ_cd j).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
      obtain ⟨rj, hrj, hballj⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (half_pos hδ_pos)
      refine ⟨min rj r, lt_min hrj hr, min_le_right _ _, fun z hz ↦ ?_⟩
      exact hballj (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
    let r₀ : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then
      Finset.univ.inf' hne (fun j ↦ (hρ_near j).choose) else r
    have hr₀_pos : 0 < r₀ := by
      dsimp only [r₀]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; exact fun j _ ↦ (hρ_near j).choose_spec.1
      · exact hr
    have hr₀_le : r₀ ≤ r := by
      dsimp only [r₀]; split_ifs with hne
      · obtain ⟨j₀, hj₀⟩ := hne
        exact (Finset.inf'_le _ hj₀).trans (hρ_near j₀).choose_spec.2.1
      · exact le_rfl
    let B₀ : Set (Fin F.s → ℂ) := Metric.ball z₁ r₀
    have hB₀_sub : B₀ ⊆ Metric.ball z₁ r := Metric.ball_subset_ball hr₀_le
    have hB₀_W : B₀ ⊆ W := hB₀_sub.trans hsub
    have hB₀_r₁ : B₀ ⊆ Metric.ball z₁ r₁ := hB₀_sub.trans hsub₁
    have hsep_B₀ : ∀ z ∈ B₀, ∀ j k : Fin m, j ≠ k → δ < dist (ρ j z) (ρ k z) := by
      intro z hz j k hjk
      have hj_lt : dist (ρ j z) (ρ j z₁) < δ / 2 := by
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j, Finset.mem_univ j⟩
        have hle : r₀ ≤ (hρ_near j).choose := by
          dsimp only [r₀]; simp only [hne, ↓reduceDIte]
          exact Finset.inf'_le (f := fun i : Fin m ↦ (hρ_near i).choose) (Finset.mem_univ j)
        exact (hρ_near j).choose_spec.2.2 z (Metric.ball_subset_ball hle hz)
      have hk_lt : dist (ρ k z) (ρ k z₁) < δ / 2 := by
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k, Finset.mem_univ k⟩
        have hle : r₀ ≤ (hρ_near k).choose := by
          dsimp only [r₀]; simp only [hne, ↓reduceDIte]
          exact Finset.inf'_le (f := fun i : Fin m ↦ (hρ_near i).choose) (Finset.mem_univ k)
        exact (hρ_near k).choose_spec.2.2 z (Metric.ball_subset_ball hle hz)
      have htri1 := dist_triangle (ρ j z₁) (ρ j z) (ρ k z₁)
      have htri2 := dist_triangle (ρ j z) (ρ k z) (ρ k z₁)
      rw [dist_comm (ρ j z₁) (ρ j z)] at htri1
      linarith [hδ_sep0 j k hjk]
    have hroot_B₀ : ∀ (j : Fin m) {z : Fin F.s → ℂ} (hz : z ∈ B₀),
        (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 := fun j {z} hz ↦
      (hρ_iff z (hB₀_r₁ hz) (ρ j z)).mpr ⟨j, rfl⟩
    -- Continuous projection maps `π_A : Ug(ℂ) → ℂ^s` and `π_θ : Ug(ℂ) → ℂ`:
    let Ug_pts : Set M := {y : M | y.toSchemePoint ∈ F.Ug}
    have hUg_open : IsOpen Ug_pts :=
      F.Ug.isOpen.preimage (continuous_toSchemePoint_of_isProjective toSpecC)
    let U₀_pts : Set M := {y : M | y.toSchemePoint ∈ D.U₀}
    have hU₀_open : IsOpen U₀_pts :=
      D.U₀.isOpen.preimage (continuous_toSchemePoint_of_isProjective toSpecC)
    have hsec_cont : ∀ (q : S),
        ContinuousOn (fun y : M ↦ if hy : y.toSchemePoint ∈ D.U₀ then
          (complexPointEval y D.U₀ hy q).down else 0) U₀_pts := by
      intro q
      let pq : MvPolynomial D.ι K := D.pres.σ q
      have hcoord_cont : ContinuousOn (fun y : M ↦ if hy : y.toSchemePoint ∈ D.U₀ then
          D.coord y hy else 0) U₀_pts := by
        intro y hy
        have hcont_sub : Continuous (fun w : U₀_pts ↦ D.coord w.val w.prop) :=
          continuous_subtypeVal.comp D.coordHomeomorph.continuous
        have hy' : y.toSchemePoint ∈ D.U₀ := hy
        have hcat := hcont_sub.continuousAt (x := ⟨y, hy⟩)
        rw [ContinuousAt, nhds_subtype_eq_comap] at hcat
        refine ContinuousWithinAt.congr_of_eventuallyEq
          (f := fun w ↦ if hw : w.toSchemePoint ∈ D.U₀ then D.coord w hw else 0)
          ?_ ?_ rfl
        · rw [ContinuousWithinAt]
          intro U hU
          have hU' : U ∈ 𝓝 (D.coord y hy') := by simpa only [hy', ↓reduceDIte] using hU
          have hpre := hcat hU'
          rw [Filter.mem_map, Filter.mem_comap] at hpre
          obtain ⟨V, hV_nhds, hV_sub⟩ := hpre
          refine Filter.mem_map.mpr (Filter.mem_of_superset
            (inter_mem_nhdsWithin U₀_pts hV_nhds) ?_)
          intro w ⟨hwU₀, hwV⟩
          have hwU₀' : w.toSchemePoint ∈ D.U₀ := hwU₀
          simp only [Set.mem_preimage, hwU₀', ↓reduceDIte]
          exact hV_sub (a := ⟨w, hwU₀⟩) hwV
        · exact eventuallyEq_of_mem (self_mem_nhdsWithin) fun _ _ ↦ rfl
      refine ((contDiff_evalMvPolyC pq).continuous.comp_continuousOn hcoord_cont).congr
        fun y hy ↦ ?_
      have hy' : y.toSchemePoint ∈ D.U₀ := hy
      simp only [hy', ↓reduceDIte, Function.comp_apply]
      have hEq : D.coord y hy' =
          fun a ↦ (complexPointEvalAlgHom y D.U₀ hy' (D.pres.val a)).down := rfl
      rw [hEq, evalMvPolyC_of_algHom D.pres (complexPointEvalAlgHom y D.U₀ hy'),
        D.pres.aeval_val_σ]
      rfl
    let πA : M → (Fin F.s → ℂ) := fun y k ↦
      if hy : y.toSchemePoint ∈ D.U₀ then
        (complexPointEval y D.U₀ hy (F.ι (MvPolynomial.X k))).down else 0
    let πθ : M → ℂ := fun y ↦
      if hy : y.toSchemePoint ∈ D.U₀ then (complexPointEval y D.U₀ hy F.θ).down else 0
    have hπA_cont : ContinuousOn πA U₀_pts :=
      continuousOn_pi.mpr fun k ↦ hsec_cont (F.ι (MvPolynomial.X k))
    have hπθ_cont : ContinuousOn πθ U₀_pts := hsec_cont F.θ
    -- Sheet map `σ j z` sends every open `O ⊆ B₀` to an OPEN subset of `M`!
    let σ (j : Fin m) (z : Fin F.s → ℂ) : M :=
      if hz : z ∈ B₀ then F.fiberPt z (hB₀_W hz) (ρ j z) (hroot_B₀ j hz) else p₀
    have hσ_open : ∀ (j : Fin m) (O : Set (Fin F.s → ℂ)),
        IsOpen O → O ⊆ B₀ → IsOpen (σ j '' O) := by
      intro j O hO_open hO_sub
      have hEq_img : σ j '' O =
          Ug_pts ∩ {y : M | πA y ∈ O ∧ dist (πθ y) (ρ j (πA y)) < δ / 2} := by
        ext y; constructor
        · rintro ⟨z, hzO, rfl⟩
          have hzB₀ : z ∈ B₀ := hO_sub hzO
          simp only [σ, hzB₀, ↓reduceDIte]
          have hyU₀ : (F.fiberPt z (hB₀_W hzB₀) (ρ j z) (hroot_B₀ j hzB₀)).toSchemePoint ∈ D.U₀ :=
            F.hfiberPt_memU₀ _ _ _ _
          have hπA_y : πA (F.fiberPt z (hB₀_W hzB₀) (ρ j z) (hroot_B₀ j hzB₀)) = z := by
            funext k
            simp only [πA, hyU₀, ↓reduceDIte]
            rw [F.hfiberPt_ι]
            simp [unliftMvPoly]
          have hπθ_y : πθ (F.fiberPt z (hB₀_W hzB₀) (ρ j z) (hroot_B₀ j hzB₀)) = ρ j z := by
            simp only [πθ, hyU₀, ↓reduceDIte]
            exact F.hfiberPt_θ _ _ _ _
          refine ⟨F.hfiberPt_memUg _ _ _ _, by rw [hπA_y]; exact hzO, ?_⟩
          rw [hπA_y, hπθ_y, dist_self]; exact half_pos hδ_pos
        · rintro ⟨hyUg, hπA_O, hdist⟩
          obtain ⟨z', hz'W, t', ht', rfl⟩ := F.hfiberPt_surj y hyUg
          have hyU₀ : (F.fiberPt z' hz'W t' ht').toSchemePoint ∈ D.U₀ :=
            F.hfiberPt_memU₀ _ _ _ _
          have hπA_y : πA (F.fiberPt z' hz'W t' ht') = z' := by
            funext k; simp only [πA, hyU₀, ↓reduceDIte]
            rw [F.hfiberPt_ι]; simp [unliftMvPoly]
          have hπθ_y : πθ (F.fiberPt z' hz'W t' ht') = t' := by
            simp only [πθ, hyU₀, ↓reduceDIte]; exact F.hfiberPt_θ _ _ _ _
          rw [hπA_y] at hπA_O hdist
          rw [hπθ_y] at hdist
          have hz'B₀ : z' ∈ B₀ := hO_sub hπA_O
          obtain ⟨k, rfl⟩ := (hρ_iff z' (hB₀_r₁ hz'B₀) t').mp ht'
          have hkj : k = j := by
            by_contra hne
            have hsep := hsep_B₀ z' hz'B₀ k j hne
            linarith
          subst hkj
          refine ⟨z', hπA_O, ?_⟩
          simp only [σ, hz'B₀, ↓reduceDIte]
      rw [hEq_img]
      have hUg_sub_U₀ : Ug_pts ⊆ U₀_pts := fun _ hy ↦ hUg_le hy
      have hopen1 : IsOpen (Ug_pts ∩ πA ⁻¹' O) :=
        (hπA_cont.mono hUg_sub_U₀).isOpen_inter_preimage hUg_open hO_open
      have hdist_cont : ContinuousOn (fun y : M ↦ dist (πθ y) (ρ j (πA y)))
          (Ug_pts ∩ πA ⁻¹' O) :=
        continuous_dist.comp_continuousOn
          ((hπθ_cont.mono (Set.inter_subset_left.trans hUg_sub_U₀)).prodMk
            (((hρ_cd j).continuousOn.mono hB₀_r₁).comp
              (hπA_cont.mono (Set.inter_subset_left.trans hUg_sub_U₀))
              fun _ hy ↦ hO_sub hy.2))
      have hEq2 : Ug_pts ∩ {y : M | πA y ∈ O ∧ dist (πθ y) (ρ j (πA y)) < δ / 2} =
          (Ug_pts ∩ πA ⁻¹' O) ∩
            (fun y : M ↦ dist (πθ y) (ρ j (πA y))) ⁻¹' Set.Iio (δ / 2) := by
        ext y; simp [and_assoc]
      rw [hEq2]
      exact hdist_cont.isOpen_inter_preimage hopen1 isOpen_Iio
    have hσ_cont : ∀ j : Fin m, ContinuousOn (σ j) B₀ := by
      intro j z hzB₀
      let coordMap : (Fin F.s → ℂ) → (D.ι → ℂ) := fun w a ↦
        (((F.Qa a).map unliftMvPoly).map (MvPolynomial.eval w)).eval (ρ j w) /
          MvPolynomial.eval w (unliftMvPoly (F.da a))
      have hcoord_cont : ContinuousAt coordMap z := by
        refine continuousAt_pi.mpr fun a ↦ ?_
        let QaC := (F.Qa a).map unliftMvPoly
        have hnum_eq : (fun w ↦ (QaC.map (MvPolynomial.eval w)).eval (ρ j w)) =
            fun w ↦ ∑ k ∈ Finset.range (QaC.natDegree + 1),
              MvPolynomial.eval w (QaC.coeff k) * (ρ j w) ^ k := by
          funext w
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
        have hnum_cont : ContinuousAt (fun w ↦ (QaC.map (MvPolynomial.eval w)).eval (ρ j w)) z := by
          rw [hnum_eq]
          refine tendsto_finsetSum _ fun k _ ↦ ?_
          exact (hmv_cont (QaC.coeff k)).continuousAt.mul
            (((hρ_cd j).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (hB₀_r₁ hzB₀))).pow k)
        exact hnum_cont.div (hmv_cont (unliftMvPoly (F.da a))).continuousAt (hW_da z (hB₀_W hzB₀) a)
      let coordSub : B₀ → {w : D.ι → ℂ // ∀ i : D.σ, evalMvPolyC.{u} w (D.rel i) = 0} :=
        fun w ↦ ⟨D.coord (σ j w.val)
            (by simp only [σ, w.prop, ↓reduceDIte]; exact F.hfiberPt_memU₀ _ _ _ _),
          D.coord_rel (σ j w.val) _⟩
      have hcoordSub_cont : ContinuousAt coordSub ⟨z, hzB₀⟩ := by
        refine (continuousAt_codRestrict_iff (f := fun w : B₀ ↦ (coordSub w).val)
          (t := {w | ∀ i : D.σ, evalMvPolyC.{u} w (D.rel i) = 0})
          (fun w ↦ (coordSub w).property)).mpr ?_
        have hEq : (fun w : B₀ ↦ (coordSub w).val) = coordMap ∘ Subtype.val := by
          funext w; funext a
          simp only [coordSub, σ, w.prop, ↓reduceDIte, Function.comp_apply]
          exact F.hfiberPt_coord w.val (hB₀_W w.prop) (ρ j w.val) (hroot_B₀ j w.prop) a
        rw [hEq]
        exact hcoord_cont.comp continuous_subtypeVal.continuousAt
      have hsub_cont : ContinuousAt (fun w : B₀ ↦ σ j w.val) ⟨z, hzB₀⟩ := by
        have hEq : (fun w : B₀ ↦ σ j w.val) = Subtype.val ∘ D.coordHomeomorph.symm ∘ coordSub := by
          funext w
          simp only [Function.comp_apply, coordSub]
          change σ j w.val = D.fromZero (D.coord (σ j w.val) _) (D.coord_rel (σ j w.val) _)
          exact (D.fromZero_coord (σ j w.val) _).symm
        rw [hEq]
        exact continuous_subtypeVal.continuousAt.comp
          (D.coordHomeomorph.symm.continuous.continuousAt.comp hcoordSub_cont)
      rw [ContinuousAt, nhds_subtype_eq_comap] at hsub_cont
      rw [ContinuousWithinAt]
      intro U hU
      have hpre := hsub_cont hU
      rw [Filter.mem_map, Filter.mem_comap] at hpre
      obtain ⟨V, hV_nhds, hV_sub⟩ := hpre
      refine Filter.mem_map.mpr (Filter.mem_of_superset
        (inter_mem_nhdsWithin B₀ hV_nhds) ?_)
      intro w ⟨hwB₀, hwV⟩
      exact hV_sub (a := ⟨w, hwB₀⟩) hwV
    -- Shrink nonempty open subsets of `B₀` across all `j : Fin m` so every sheet is nonvanishing!
    have hex_good : ∀ (J : Finset (Fin m)),
        ∃ O : Set (Fin F.s → ℂ), IsOpen O ∧ O ⊆ B₀ ∧ O.Nonempty ∧
          ∀ j ∈ J, ∀ z ∈ O, f.nonvanishingAt (σ j z) := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
        exact ⟨B₀, Metric.isOpen_ball, Subset.rfl, ⟨z₁, Metric.mem_ball_self hr₀_pos⟩,
          fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert j₀ J' hj₀ ih =>
        obtain ⟨O, hO_open, hO_sub, hO_ne, hO_good⟩ := ih
        let O' : Set (Fin F.s → ℂ) := O ∩ (σ j₀) ⁻¹' {y : M | f.nonvanishingAt y}
        have hO'_open : IsOpen O' :=
          ((hσ_cont j₀).mono hO_sub).isOpen_inter_preimage hO_open hf_open
        have hO'_ne : O'.Nonempty := by
          have himg_ne : (σ j₀ '' O).Nonempty := hO_ne.image (σ j₀)
          obtain ⟨y, hy_img, hy_nv⟩ :=
            dense_iff_inter_open.mp hf_dense (σ j₀ '' O) (hσ_open j₀ O hO_open hO_sub) himg_ne
          obtain ⟨z, hzO, rfl⟩ := hy_img
          exact ⟨z, hzO, hy_nv⟩
        refine ⟨O', hO'_open, Set.inter_subset_left.trans hO_sub, hO'_ne, fun j hj z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hz.2
        · exact hO_good j hj' z hz.1
    obtain ⟨O_all, _, hO_sub, ⟨z₀, hz₀O⟩, hO_good⟩ := hex_good Finset.univ
    have hz₀B₀ : z₀ ∈ B₀ := hO_sub hz₀O
    have hz₀W : z₀ ∈ W := hB₀_W hz₀B₀
    intro hQ0
    have hGz₀_0 : G z₀ = 0 := by rw [hQ_eq z₀ hz₀W, hQ0, map_zero]
    have hroots_eq : (PC.map (MvPolynomial.eval z₀)).roots.toFinset =
        Finset.univ.image (fun j : Fin m ↦ ρ j z₀) := by
      ext t
      simp only [Multiset.mem_toFinset,
        Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z₀)).ne_zero, Polynomial.IsRoot.def,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact (hρ_iff z₀ (hB₀_r₁ hz₀B₀) t).trans (exists_congr fun j ↦ eq_comm)
    have hGz₀_ne : G z₀ ≠ 0 := by
      simp only [G, hz₀W, ↓reduceDIte]
      rw [hroots_eq, Finset.prod_image (fun j _ k _ hjk ↦ hρ_inj z₀ (hB₀_r₁ hz₀B₀) hjk)]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hrt : (PC.map (MvPolynomial.eval z₀)).eval (ρ j z₀) = 0 := hroot_B₀ j hz₀B₀
      simp only [hrt, ↓reduceDIte]
      have hnv := hO_good j (Finset.mem_univ j) z₀ hz₀O
      simp only [σ, hz₀B₀, ↓reduceDIte] at hnv
      have hcov : F.fiberPt z₀ hz₀W (ρ j z₀) hrt ∈
          ((HermHolLineBundle.hyperplane (d := d) e).pow l).cover D.chartIdx :=
        ((D.mem_U₀_iff _).mp (F.hfiberPt_memU₀ z₀ hz₀W (ρ j z₀) hrt)).1
      exact (f.nonvanishingAt_iff hcov).mp hnv
    exact hGz₀_ne hGz₀_0
  -- Step 7: Build the proper Zariski-closed superset `Z_alg = (X.basicOpen (F.ι (lift Q * g)))ᶜ`!
  let QgA : A := liftMvPoly Q * F.g
  have hQgA_ne : QgA ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ hQ_ne ?_) F.hg_ne
    rw [← unliftMvPoly_liftMvPoly.{u} Q, h0, map_zero]
  have hιQg_ne : F.ι QgA ≠ 0 := fun h0 ↦ hQgA_ne (F.hι_inj (h0.trans (map_zero _).symm))
  let U_alg : X.Opens := X.basicOpen (F.ι QgA)
  have hU_alg_ne : (U_alg : Set X).Nonempty := by
    have h0_prime : (⊥ : Ideal S).IsPrime := ⟨by simp, fun {a b} hab ↦ mul_eq_zero.mp hab⟩
    let p_gen : Spec Γ(X, D.U₀) := (⟨⊥, h0_prime⟩ : PrimeSpectrum Γ(X, D.U₀))
    refine ⟨D.hU₀_aff.fromSpec p_gen, ?_⟩
    have hmem : D.hU₀_aff.fromSpec p_gen ∈ (D.U₀ : Set X) := by
      rw [← D.hU₀_aff.range_fromSpec]; exact Set.mem_range_self p_gen
    have hprime_eq : D.hU₀_aff.primeIdealOf ⟨D.hU₀_aff.fromSpec p_gen, hmem⟩ = p_gen := by
      apply D.hU₀_aff.fromSpec.isOpenEmbedding.injective
      rw [D.hU₀_aff.fromSpec_primeIdealOf]
    change (⟨D.hU₀_aff.fromSpec p_gen, hmem⟩ : D.U₀).val ∈ X.basicOpen (F.ι QgA)
    rw [D.hU₀_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hmem⟩ (F.ι QgA), hprime_eq]
    exact hιQg_ne
  refine ⟨(U_alg : Set X)ᶜ, U_alg.isOpen.isClosed_compl, ?_, ?_⟩
  · intro huniv
    obtain ⟨pt, hpt⟩ := hU_alg_ne
    have hmem : pt ∈ (U_alg : Set X)ᶜ := by rw [huniv]; trivial
    exact hmem hpt
  · intro x hnot_s
    change x.toSchemePoint ∉ U_alg
    intro hxU
    have hxU₀ : x.toSchemePoint ∈ D.U₀ := X.basicOpen_le (F.ι QgA) hxU
    have hx_ne : complexPointEval x D.U₀ hxU₀ (F.ι QgA) ≠ 0 :=
      (mem_basicOpen_iff_complexPointEval_ne_zero x hxU₀ (F.ι QgA)).mp hxU
    have hmul_ne : complexPointEval x D.U₀ hxU₀ (F.ι (liftMvPoly Q)) ≠ 0 ∧
        complexPointEval x D.U₀ hxU₀ (F.ι F.g) ≠ 0 := by
      dsimp only [QgA] at hx_ne
      rw [map_mul, map_mul] at hx_ne
      exact mul_ne_zero_iff.mp hx_ne
    have hxUg : x.toSchemePoint ∈ F.Ug := by
      rw [F.hUg_eq]
      exact (mem_basicOpen_iff_complexPointEval_ne_zero x hxU₀ (F.ι F.g)).mpr hmul_ne.2
    let tsec := t
    obtain ⟨z, hzW, t, ht, rfl⟩ := F.hfiberPt_surj x hxUg
    have hQz_ne : MvPolynomial.eval z Q ≠ 0 := by
      intro h0
      apply hmul_ne.1
      apply ULift.ext
      rw [F.hfiberPt_ι z hzW t ht (liftMvPoly Q), unliftMvPoly_liftMvPoly]
      exact h0
    have hGz_ne : G z ≠ 0 := by rwa [hQ_eq z hzW]
    have ht_mem : t ∈ (PC.map (MvPolynomial.eval z)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
        Polynomial.IsRoot.def]
      exact ht
    have hf_ne : f.localVal D.chartIdx (F.fiberPt z hzW t ht) ≠ 0 := by
      intro hf0
      apply hGz_ne
      have hzW' : z ∈ W := hzW
      simp only [G, hzW', ↓reduceDIte]
      refine Finset.prod_eq_zero ht_mem ?_
      have ht' : (PC.map (MvPolynomial.eval z)).eval t = 0 := ht
      simp only [ht', ↓reduceDIte]
      exact hf0
    have hcov : F.fiberPt z hzW t ht ∈
        ((HermHolLineBundle.hyperplane (d := d) e).pow l).cover D.chartIdx :=
      ((D.mem_U₀_iff _).mp (F.hfiberPt_memU₀ z hzW t ht)).1
    have hf_nv : f.nonvanishingAt (F.fiberPt z hzW t ht) := (f.nonvanishingAt_iff hcov).mpr hf_ne
    exact hnot_s ((s.pairWithDualTwist_nonvanishingAt_iff tsec _).mp hf_nv).1

end ChowZeroLocusAlgebraicity

-- === SECTION 4: Poincaré–Lelong Approximate-Identity Theorem in Euclidean Space ===

section EuclideanPoincareLelong

/-- Explicit norm of `Complex.equivRealProd.symm (polarCoord.symm (r, θ))` for `0 ≤ r`. -/
private lemma norm_equivRealProd_symm_polarCoord_symm {r θ : ℝ} (hr : 0 ≤ r) :
    ‖Complex.equivRealProd.symm (polarCoord.symm (r, θ))‖ = r := by
  have h1 : Complex.equivRealProd.symm (polarCoord.symm (r, θ)) =
      (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I := by
    simp [polarCoord, Complex.equivRealProd_symm_apply]
  rw [h1, Complex.norm_def, Complex.normSq_add_mul_I]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hr]

/-- Polar-coordinate integral of a radial function on a complex disc `Metric.ball (0 : ℂ) R`. -/
private lemma integral_radial_ball_complex {R : ℝ} (_hR : 0 < R) (φ : ℝ → ℝ) :
    ∫ z in Metric.ball (0 : ℂ) R, φ ‖z‖ =
      (2 * Real.pi) * ∫ r in Set.Ioo (0 : ℝ) R, r * φ r := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  let f : ℂ → ℝ := Set.indicator (Metric.ball (0 : ℂ) R) (fun z ↦ φ ‖z‖)
  have hLHS : ∫ z in Metric.ball (0 : ℂ) R, φ ‖z‖ = ∫ z : ℂ, f z :=
    (MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet).symm
  rw [hLHS, ← hmp.integral_comp' (g := f), ← integral_comp_polarCoord_symm]
  have hcongr :
      ∫ p in polarCoord.target,
          p.1 • f (Complex.measurableEquivRealProd.symm (polarCoord.symm p)) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r) p.1 := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    rintro ⟨r, θ⟩ ⟨hr0, _⟩
    have hr : 0 < r := hr0
    have hnorm : ‖Complex.measurableEquivRealProd.symm (polarCoord.symm (r, θ))‖ = r :=
      norm_equivRealProd_symm_polarCoord_symm hr.le
    by_cases hrR : r < R
    · have hmem : Complex.measurableEquivRealProd.symm (polarCoord.symm (r, θ)) ∈
          Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hrR
      have hrIoo : r ∈ Set.Ioo (0 : ℝ) R := ⟨hr, hrR⟩
      simp only [f, Set.indicator_of_mem hmem, Set.indicator_of_mem hrIoo, hnorm, smul_eq_mul]
    · have hnot : Complex.measurableEquivRealProd.symm (polarCoord.symm (r, θ)) ∉
          Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hrR
      have hrNot : r ∉ Set.Ioo (0 : ℝ) R := fun h ↦ hrR h.2
      simp only [f, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hrNot, smul_zero]
  rw [hcongr]
  have hprod :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r) p.1 =
        (∫ r in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r) r) *
          (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    have hEq :
        (fun p : ℝ × ℝ ↦ Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r) p.1) =
          fun p : ℝ × ℝ ↦ Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r) p.1 * (1 : ℝ) :=
      funext fun _ ↦ (mul_one _).symm
    rw [hEq, Measure.volume_eq_prod]
    exact setIntegral_prod_mul
      (f := Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r))
      (g := fun _ : ℝ ↦ (1 : ℝ)) _ _
  rw [hprod]
  have hθ : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hr_eq :
      ∫ r in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo (0 : ℝ) R) (fun r ↦ r * φ r) r =
        ∫ r in Set.Ioo (0 : ℝ) R, r * φ r := by
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (fun (r : ℝ) (h : r ∈ Set.Ioo 0 R) ↦ h.1)]
  rw [hθ, hr_eq, mul_comm]

/-- `z ↦ ‖z‖⁻¹` is Lebesgue-integrable on every complex ball `Metric.ball (0 : ℂ) R`. -/
private lemma integrableOn_inv_norm_ball_complex {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball (0 : ℂ) R) volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖⁻¹) (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  let g : ℂ → ENNReal := Set.indicator (Metric.ball (0 : ℂ) R) (fun z ↦ ENNReal.ofReal ‖z‖⁻¹)
  have hLHS :
      ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖z‖⁻¹ = ∫⁻ z : ℂ, g z :=
    (MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet _).symm
  rw [hLHS, ← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm]
  have hcongr :
      ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • g (Complex.measurableEquivRealProd.symm (polarCoord.symm p)) =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          Set.indicator (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi)
            (fun _ ↦ (1 : ENNReal)) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩
    have hr : 0 < r := hr0
    have hnorm : ‖Complex.measurableEquivRealProd.symm (polarCoord.symm (r, θ))‖ = r :=
      norm_equivRealProd_symm_polarCoord_symm hr.le
    by_cases hrR : r < R
    · have hmem : Complex.measurableEquivRealProd.symm (polarCoord.symm (r, θ)) ∈
          Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hrR
      have hp : (r, θ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr, hrR⟩, hθ⟩
      simp only [g, Set.indicator_of_mem hmem, Set.indicator_of_mem hp, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
    · have hnot : Complex.measurableEquivRealProd.symm (polarCoord.symm (r, θ)) ∉
          Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hrR
      have hp : (r, θ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hrR h.1.2
      simp only [g, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp, smul_zero]
  rw [hcongr, setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hsub : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.prod_mono (fun _ h ↦ h.1) Subset.rfl
  rw [Set.inter_eq_left.mpr hsub, setLIntegral_const, one_mul, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Radial Poincaré–Lelong approximate-identity kernel `K_ε(r) = n² ε r^{2n-2} / (r^{2n} + ε)²`. -/
private def poincareLelongKernel (n : ℕ) (ε r : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * ε * (r ^ 2) ^ (n - 1)) / ((r ^ 2) ^ n + ε) ^ 2

private lemma poincareLelongKernel_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ poincareLelongKernel n ε r := by
  dsimp only [poincareLelongKernel]
  positivity

/-- Exact mass of `poincareLelongKernel n ε` on `Metric.ball (0 : ℂ) R`:
`∫_{|z| < R} K_ε(‖z‖) dz = n · π · R^{2n} / (R^{2n} + ε)`. -/
private lemma integral_poincareLelongKernel_ball {n : ℕ} (hn : 1 ≤ n) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) :
    ∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖ =
      (n : ℝ) * Real.pi * R ^ (2 * n) / (R ^ (2 * n) + ε) := by
  rw [integral_radial_ball_complex hR (poincareLelongKernel n ε)]
  let F : ℝ → ℝ := fun r ↦ -((n : ℝ) / 2) * ε / (r ^ (2 * n) + ε)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (r * poincareLelongKernel n ε r) r := by
    intro r _
    have hden_pos : 0 < r ^ (2 * n) + ε := by
      have : 0 ≤ r ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) n
      linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n) + ε) ((2 * n : ℕ) * r ^ (2 * n - 1)) r := by
      simpa using (hasDerivAt_pow (2 * n) r).add_const ε
    have h2 : HasDerivAt F
        (-(-((n : ℝ) / 2) * ε) * ((2 * n : ℕ) * r ^ (2 * n - 1)) / (r ^ (2 * n) + ε) ^ 2) r := by
      have hinv := (h1.inv hden_pos.ne').const_mul (-((n : ℝ) / 2) * ε)
      convert hinv using 1
      · funext t; dsimp [F]; ring
      · ring
    convert h2 using 1
    dsimp only [poincareLelongKernel]
    have hp1 : (r ^ 2) ^ n = r ^ (2 * n) := by rw [← pow_mul]
    have hp2 : r * (r ^ 2) ^ (n - 1) = r ^ (2 * n - 1) := by
      rw [← pow_mul]
      have h1_eq : 1 + 2 * (n - 1) = 2 * n - 1 := by omega
      calc r * r ^ (2 * (n - 1)) = r ^ 1 * r ^ (2 * (n - 1)) := by rw [pow_one]
        _ = r ^ (1 + 2 * (n - 1)) := (pow_add r 1 (2 * (n - 1))).symm
        _ = r ^ (2 * n - 1) := by rw [h1_eq]
    rw [hp1]
    push_cast
    have hnum : r * ((n : ℝ) ^ 2 * ε * (r ^ 2) ^ (n - 1)) =
        (n : ℝ) ^ 2 * ε * r ^ (2 * n - 1) := by
      calc r * ((n : ℝ) ^ 2 * ε * (r ^ 2) ^ (n - 1))
          = (n : ℝ) ^ 2 * ε * (r * (r ^ 2) ^ (n - 1)) := by ring
        _ = (n : ℝ) ^ 2 * ε * r ^ (2 * n - 1) := by rw [hp2]
    rw [← mul_div_assoc, hnum]
    ring
  have hcont : Continuous (fun r : ℝ ↦ r * poincareLelongKernel n ε r) := by
    dsimp only [poincareLelongKernel]
    refine continuous_id.mul (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ ?_)
    have : 0 < (r ^ 2) ^ n + ε := by linarith [pow_nonneg (sq_nonneg r) n]
    exact (pow_pos this 2).ne'
  have hint_eq : ∫ r in Set.Ioo (0 : ℝ) R, r * poincareLelongKernel n ε r =
      F R - F 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)
  rw [hint_eq]
  have h0pow : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
  have hdenR : R ^ (2 * n) + ε ≠ 0 := by positivity
  dsimp only [F]
  rw [h0pow, zero_add]
  field_simp [hε.ne', hdenR]
  ring

/-- Approximate-identity limit for `poincareLelongKernel n ε` against any bounded continuous
function `g : ℂ → ℂ` on `Metric.ball (0 : ℂ) R`. -/
private lemma tendsto_integral_poincareLelongKernel_mul {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) R))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, ‖g z‖ ≤ M) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ z in Metric.ball (0 : ℂ) R,
        (poincareLelongKernel n ε ‖z‖ : ℂ) * g z)
      (𝓝[>] 0) (𝓝 (((n : ℂ) * (Real.pi : ℂ)) * g 0)) := by
  obtain ⟨M, hM_nn, hM_bd⟩ := hg_bdd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnπ_pos : (0 : ℝ) < (n : ℝ) * Real.pi := mul_pos hn_pos Real.pi_pos
  rw [Metric.tendsto_nhds]
  intro τ hτ
  have hτ3 : 0 < τ / (3 * ((n : ℝ) * Real.pi)) := by positivity
  have hg_at0 : ContinuousAt g 0 := hg_cont.continuousAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hR))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg_at0 (τ / (3 * ((n : ℝ) * Real.pi))) hτ3
  let δ : ℝ := min (R / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (half_pos hR) hδ₀_pos
  have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right _ _
  have hball_sub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (0 : ℂ) R :=
    Metric.ball_subset_ball hδ_lt_R.le
  -- Choose `ε₀ > 0` so that the outer-annulus and mass-deficit error terms are `< τ / 3`:
  have hM1_pos : 0 < 2 * M + 1 := by linarith
  let ε₁ : ℝ := δ ^ (2 * n) * (τ / (3 * ((n : ℝ) * Real.pi * (2 * M + 1))))
  have hε₁_pos : 0 < ε₁ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε ⟨hε_pos, hε_lt⟩
  have hK_cont : Continuous (fun z : ℂ ↦ poincareLelongKernel n ε ‖z‖) := by
    dsimp only [poincareLelongKernel]
    have hns : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
    have : 0 < (‖z‖ ^ 2) ^ n + ε := by linarith [pow_nonneg (sq_nonneg ‖z‖) n]
    exact (pow_pos this 2).ne'
  have hK_bdd : ∀ z : ℂ, ‖poincareLelongKernel n ε ‖z‖‖ ≤
      ((n : ℝ) ^ 2 * ε * (R ^ 2) ^ (n - 1)) / ε ^ 2 ∨ z ∉ Metric.ball (0 : ℂ) R := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · left
      rw [Real.norm_of_nonneg (poincareLelongKernel_nonneg n hε_pos _)]
      have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
      dsimp only [poincareLelongKernel]
      have hden_ge : ε ^ 2 ≤ ((‖z‖ ^ 2) ^ n + ε) ^ 2 := by
        have h1 : ε ≤ (‖z‖ ^ 2) ^ n + ε := le_add_of_nonneg_left (pow_nonneg (sq_nonneg _) n)
        exact pow_le_pow_left₀ hε_pos.le h1 2
      have hnum_le : (n : ℝ) ^ 2 * ε * (‖z‖ ^ 2) ^ (n - 1) ≤
          (n : ℝ) ^ 2 * ε * (R ^ 2) ^ (n - 1) := by
        gcongr
      exact div_le_div₀ (by positivity) hnum_le (pow_pos hε_pos 2) hden_ge
    · exact Or.inr hz
  have hK_int_R : IntegrableOn (fun z : ℂ ↦ poincareLelongKernel n ε ‖z‖)
      (Metric.ball (0 : ℂ) R) volume := by
    refine IntegrableOn.mono_set (t := Metric.closedBall (0 : ℂ) R) ?_ Metric.ball_subset_closedBall
    exact hK_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hKg_int_R : IntegrableOn (fun z : ℂ ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * g z)
      (Metric.ball (0 : ℂ) R) volume := by
    refine Integrable.mono' (g := fun z ↦ poincareLelongKernel n ε ‖z‖ * M)
      (hK_int_R.mul_const M) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hK_cont).continuousOn.mul hg_cont).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poincareLelongKernel_nonneg n hε_pos _)]
      exact mul_le_mul_of_nonneg_left (hM_bd z hz) (poincareLelongKernel_nonneg n hε_pos _)
  have hKg0_int_R : IntegrableOn (fun z : ℂ ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * g 0)
      (Metric.ball (0 : ℂ) R) volume :=
    (Complex.ofRealCLM.integrable_comp hK_int_R).mul_const (g 0)
  have hmass_R := integral_poincareLelongKernel_ball hn hε_pos hR
  have hmass_δ := integral_poincareLelongKernel_ball hn hε_pos hδ_pos
  -- Split `∫_{B(R)} K_ε g - (n π) g(0) = ∫_{B(R)} K_ε (g - g(0)) + (mass_R - n π) g(0)`:
  have hdiff_eq :
      (∫ z in Metric.ball (0 : ℂ) R, (poincareLelongKernel n ε ‖z‖ : ℂ) * g z) -
        ((n : ℂ) * (Real.pi : ℂ)) * g 0 =
      (∫ z in Metric.ball (0 : ℂ) R, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)) +
        (((∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖) -
          (n : ℝ) * Real.pi : ℝ) : ℂ) * g 0 := by
    have hmul_sub : (fun z : ℂ ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)) =
        fun z ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * g z -
          (poincareLelongKernel n ε ‖z‖ : ℂ) * g 0 := funext fun z ↦ mul_sub _ _ _
    rw [hmul_sub, integral_sub hKg_int_R hKg0_int_R, integral_mul_const]
    have hcast : ∫ z in Metric.ball (0 : ℂ) R, (poincareLelongKernel n ε ‖z‖ : ℂ) =
        ((∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hK_int_R
    rw [hcast, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [dist_eq_norm, hdiff_eq]
  -- Split `B(R) = B(δ) ∪ (B(R) \ B(δ))`:
  have hBR_eq : Metric.ball (0 : ℂ) R =
      Metric.ball (0 : ℂ) δ ∪ (Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ) :=
    (Set.union_sdiff_cancel hball_sub).symm
  have hdisj : Disjoint (Metric.ball (0 : ℂ) δ)
      (Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ) := disjoint_sdiff_self_right
  have hmeas_diff : MeasurableSet (Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hint_sub : IntegrableOn (fun z : ℂ ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0))
      (Metric.ball (0 : ℂ) R) volume := by
    have : (fun z : ℂ ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)) =
        fun z ↦ (poincareLelongKernel n ε ‖z‖ : ℂ) * g z -
          (poincareLelongKernel n ε ‖z‖ : ℂ) * g 0 := funext fun z ↦ mul_sub _ _ _
    rw [this]; exact hKg_int_R.sub hKg0_int_R
  have hsplit :
      ∫ z in Metric.ball (0 : ℂ) R, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0) =
      (∫ z in Metric.ball (0 : ℂ) δ, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)) +
      (∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
        (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)) := by
    conv_lhs => rw [hBR_eq]
    exact setIntegral_union hdisj hmeas_diff (hint_sub.mono_set hball_sub)
      (hint_sub.mono_set Set.sdiff_subset)
  -- Bound 1 (inner ball `B(δ)`): `< τ / 3`:
  have hB1 : ‖∫ z in Metric.ball (0 : ℂ) δ, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ ≤
      τ / 3 := by
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) δ,
        ‖(poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ ≤
          poincareLelongKernel n ε ‖z‖ * (τ / (3 * ((n : ℝ) * Real.pi))) := fun z hz ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poincareLelongKernel_nonneg n hε_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (poincareLelongKernel_nonneg n hε_pos _)
      have hz0 : dist z 0 < δ₀ := lt_of_lt_of_le (Metric.mem_ball.mp hz) hδ_le_δ₀
      exact (dist_eq_norm (g z) (g 0) ▸ hδ₀ hz0).le
    calc ‖∫ z in Metric.ball (0 : ℂ) δ, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖
        ≤ ∫ z in Metric.ball (0 : ℂ) δ, ‖(poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in Metric.ball (0 : ℂ) δ,
            poincareLelongKernel n ε ‖z‖ * (τ / (3 * ((n : ℝ) * Real.pi))) := by
          refine setIntegral_mono_on (hint_sub.mono_set hball_sub).norm
            ((hK_int_R.mono_set hball_sub).mul_const _) Metric.isOpen_ball.measurableSet hpt
      _ = (∫ z in Metric.ball (0 : ℂ) δ, poincareLelongKernel n ε ‖z‖) *
            (τ / (3 * ((n : ℝ) * Real.pi))) := integral_mul_const _ _
      _ = ((n : ℝ) * Real.pi * δ ^ (2 * n) / (δ ^ (2 * n) + ε)) *
            (τ / (3 * ((n : ℝ) * Real.pi))) := by rw [hmass_δ]
      _ ≤ ((n : ℝ) * Real.pi) * (τ / (3 * ((n : ℝ) * Real.pi))) := by
          refine mul_le_mul_of_nonneg_right ?_ hτ3.le
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right hnπ_pos.le
            ((div_le_one (by positivity)).mpr (by linarith))
      _ = τ / 3 := by field_simp [hnπ_pos.ne']
  -- Bound 2 (outer annulus `B(R) \ B(δ)`): `< τ / 3`:
  have hann_mass :
      ∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ, poincareLelongKernel n ε ‖z‖ =
        (n : ℝ) * Real.pi * (R ^ (2 * n) / (R ^ (2 * n) + ε) -
          δ ^ (2 * n) / (δ ^ (2 * n) + ε)) := by
    have hun : ∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖ =
        (∫ z in Metric.ball (0 : ℂ) δ, poincareLelongKernel n ε ‖z‖) +
        (∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ, poincareLelongKernel n ε ‖z‖) := by
      conv_lhs => rw [hBR_eq]
      exact setIntegral_union hdisj hmeas_diff (hK_int_R.mono_set hball_sub)
        (hK_int_R.mono_set Set.sdiff_subset)
    rw [hmass_R, hmass_δ] at hun
    ring_nf at hun ⊢
    linarith
  have hB2 : ‖∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
      (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ < τ / 3 := by
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
        ‖(poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ ≤
          poincareLelongKernel n ε ‖z‖ * (2 * M) := fun z hz ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poincareLelongKernel_nonneg n hε_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (poincareLelongKernel_nonneg n hε_pos _)
      calc ‖g z - g 0‖ ≤ ‖g z‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM_bd z hz.1) (hM_bd 0 (Metric.mem_ball_self hR))
        _ = 2 * M := by ring
    have hdiff_lt : R ^ (2 * n) / (R ^ (2 * n) + ε) - δ ^ (2 * n) / (δ ^ (2 * n) + ε) <
        ε / δ ^ (2 * n) := by
      have h1 : R ^ (2 * n) / (R ^ (2 * n) + ε) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have h2 : 1 - δ ^ (2 * n) / (δ ^ (2 * n) + ε) = ε / (δ ^ (2 * n) + ε) := by
        have hd : δ ^ (2 * n) + ε ≠ 0 := by positivity
        field_simp [hd]; ring
      have h3 : ε / (δ ^ (2 * n) + ε) < ε / δ ^ (2 * n) :=
        div_lt_div_of_pos_left hε_pos (by positivity) (by linarith)
      linarith
    calc ‖∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
            (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖
        ≤ ∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
            ‖(poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
            poincareLelongKernel n ε ‖z‖ * (2 * M) := by
          refine setIntegral_mono_on (hint_sub.mono_set Set.sdiff_subset).norm
            ((hK_int_R.mono_set Set.sdiff_subset).mul_const _) hmeas_diff hpt
      _ = (∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
            poincareLelongKernel n ε ‖z‖) * (2 * M) := integral_mul_const _ _
      _ = (n : ℝ) * Real.pi * (R ^ (2 * n) / (R ^ (2 * n) + ε) -
            δ ^ (2 * n) / (δ ^ (2 * n) + ε)) * (2 * M) := by rw [hann_mass]
      _ ≤ (n : ℝ) * Real.pi * (ε / δ ^ (2 * n)) * (2 * M + 1) := by
          have hnonneg : 0 ≤ R ^ (2 * n) / (R ^ (2 * n) + ε) - δ ^ (2 * n) / (δ ^ (2 * n) + ε) := by
            have hpow_le : δ ^ (2 * n) ≤ R ^ (2 * n) := pow_le_pow_left₀ hδ_pos.le hδ_lt_R.le _
            rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc (n : ℝ) * Real.pi * (R ^ (2 * n) / (R ^ (2 * n) + ε) -
                  δ ^ (2 * n) / (δ ^ (2 * n) + ε)) * (2 * M)
              ≤ (n : ℝ) * Real.pi * (R ^ (2 * n) / (R ^ (2 * n) + ε) -
                  δ ^ (2 * n) / (δ ^ (2 * n) + ε)) * (2 * M + 1) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hnπ_pos.le hnonneg)
            _ ≤ (n : ℝ) * Real.pi * (ε / δ ^ (2 * n)) * (2 * M + 1) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdiff_lt.le hnπ_pos.le) hM1_pos.le
      _ < (n : ℝ) * Real.pi * (ε₁ / δ ^ (2 * n)) * (2 * M + 1) := by
          gcongr
      _ = τ / 3 := by
          dsimp only [ε₁]
          have hδp : δ ^ (2 * n) ≠ 0 := by positivity
          field_simp [hδp, hnπ_pos.ne', hM1_pos.ne']
  -- Bound 3 (mass deficit `|mass_R - n π| · ‖g 0‖`): `< τ / 3`:
  have hB3 : ‖(((∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖) -
      (n : ℝ) * Real.pi : ℝ) : ℂ) * g 0‖ < τ / 3 := by
    rw [norm_mul, Complex.norm_real, hmass_R]
    have hdef : (n : ℝ) * Real.pi * R ^ (2 * n) / (R ^ (2 * n) + ε) - (n : ℝ) * Real.pi =
        -((n : ℝ) * Real.pi * (ε / (R ^ (2 * n) + ε))) := by
      have hden : R ^ (2 * n) + ε ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hdef, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hpow_lt : δ ^ (2 * n) < R ^ (2 * n) + ε := by
      have : δ ^ (2 * n) ≤ R ^ (2 * n) := pow_le_pow_left₀ hδ_pos.le hδ_lt_R.le _
      linarith
    have h1 : ε / (R ^ (2 * n) + ε) < ε / δ ^ (2 * n) :=
      div_lt_div_of_pos_left hε_pos (by positivity) hpow_lt
    calc (n : ℝ) * Real.pi * (ε / (R ^ (2 * n) + ε)) * ‖g 0‖
        ≤ (n : ℝ) * Real.pi * (ε / δ ^ (2 * n)) * (2 * M + 1) := by
          have hg0 : ‖g 0‖ ≤ 2 * M + 1 := by
            linarith [hM_bd 0 (Metric.mem_ball_self hR)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1.le hnπ_pos.le) hg0 (norm_nonneg _)
            (by positivity)
      _ < (n : ℝ) * Real.pi * (ε₁ / δ ^ (2 * n)) * (2 * M + 1) := by gcongr
      _ = τ / 3 := by
          dsimp only [ε₁]
          have hδp : δ ^ (2 * n) ≠ 0 := by positivity
          field_simp [hδp, hnπ_pos.ne', hM1_pos.ne']
  calc ‖(∫ z in Metric.ball (0 : ℂ) R, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)) +
          (((∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖) -
            (n : ℝ) * Real.pi : ℝ) : ℂ) * g 0‖
      ≤ ‖∫ z in Metric.ball (0 : ℂ) R, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ +
          ‖(((∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖) -
            (n : ℝ) * Real.pi : ℝ) : ℂ) * g 0‖ := norm_add_le _ _
    _ ≤ (‖∫ z in Metric.ball (0 : ℂ) δ, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖ +
          ‖∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
            (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0)‖) +
          ‖(((∫ z in Metric.ball (0 : ℂ) R, poincareLelongKernel n ε ‖z‖) -
            (n : ℝ) * Real.pi : ℝ) : ℂ) * g 0‖ := by
        rw [hsplit]; linarith [norm_add_le
          (∫ z in Metric.ball (0 : ℂ) δ, (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0))
          (∫ z in Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) δ,
            (poincareLelongKernel n ε ‖z‖ : ℂ) * (g z - g 0))]
    _ < (τ / 3 + τ / 3) + τ / 3 := by linarith
    _ = τ := by ring

/-- Exact `extDeriv (localChernConn (log (|z_{d'}|^{2n} + ε)))` on `stdRealBasis (d' + 1)`. -/
private lemma extDeriv_localChernConn_radialLogPow {d' n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (w : Fin (d' + 1) → ℂ) :
    let F0 : (Fin (d' + 1) → ℂ) → ℝ :=
      fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε)
    (∀ (i j : Fin (2 * (d' + 1))), i.val < 2 * d' ∨ j.val < 2 * d' →
      extDeriv (localChernConn F0) w ![stdRealBasis (d' + 1) i, stdRealBasis (d' + 1) j] = 0) ∧
    extDeriv (localChernConn F0) w
        ![stdRealBasis (d' + 1) ⟨2 * d', by omega⟩,
          stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩] =
      (poincareLelongKernel n ε ‖w (Fin.last d')‖ : ℂ) := by
  intro F0
  let φ1 : ℂ → ℝ := fun z ↦ Real.log (Complex.normSq z ^ n + ε)
  have hns_cd : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    have hEq : (fun z : ℂ ↦ Complex.normSq z) = fun z ↦ z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    rw [hEq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hφ1_cd : ContDiff ℝ ∞ φ1 :=
    ((hns_cd.pow n).add contDiff_const).log fun z ↦
      (lt_of_lt_of_le hε (le_add_of_nonneg_left (pow_nonneg (Complex.normSq_nonneg z) n))).ne'
  let proj : (Fin (d' + 1) → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
      (Fin.last d')).restrictScalars ℝ
  have hF0_eq : F0 = φ1 ∘ proj := rfl
  have hF0_cd : ContDiff ℝ ∞ F0 := hφ1_cd.comp proj.contDiff
  -- First derivative of `F0`: `fderiv ℝ F0 y v = fderiv ℝ φ1 (proj y) (proj v)`:
  have hfd1 : ∀ y : Fin (d' + 1) → ℂ,
      fderiv ℝ F0 y = (fderiv ℝ φ1 (proj y)).comp proj := fun y ↦ by
    rw [hF0_eq]
    exact ((hφ1_cd.differentiable (by simp) (proj y)).hasFDerivAt.comp y proj.hasFDerivAt).fderiv
  -- Second derivative of `F0`: `D²F0 y u v = D²φ1 (proj y) (proj u) (proj v)`:
  have hfd2 : ∀ (u v : Fin (d' + 1) → ℂ),
      fderiv ℝ (fderiv ℝ F0) w u v =
        fderiv ℝ (fderiv ℝ φ1) (proj w) (proj u) (proj v) := fun u v ↦ by
    have hfun : (fun y ↦ fderiv ℝ F0 y v) = (fun z ↦ fderiv ℝ φ1 z (proj v)) ∘ proj := by
      funext y; rw [hfd1 y]; rfl
    have hdiff_φ1 : DifferentiableAt ℝ (fderiv ℝ φ1) (proj w) :=
      ((hφ1_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) (proj w)
    have hdiff_F0 : DifferentiableAt ℝ (fderiv ℝ F0) w :=
      ((hF0_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w
    have hLHS : fderiv ℝ (fderiv ℝ F0) w u v = fderiv ℝ (fun y ↦ fderiv ℝ F0 y v) w u := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w
        hdiff_F0.hasFDerivAt).fderiv
      exact (congrArg (fun L ↦ L u) h1).symm
    have hRHS : fderiv ℝ (fderiv ℝ φ1) (proj w) (proj u) (proj v) =
        fderiv ℝ (fun z ↦ fderiv ℝ φ1 z (proj v)) (proj w) (proj u) := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (proj v)).hasFDerivAt.comp (proj w)
        hdiff_φ1.hasFDerivAt).fderiv
      exact (congrArg (fun L ↦ L (proj u)) h1).symm
    rw [hLHS, hRHS, hfun]
    have hcomp := (((ContinuousLinearMap.apply ℝ ℝ (proj v)).hasFDerivAt.comp (proj w)
      hdiff_φ1.hasFDerivAt).comp w proj.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun z ↦ fderiv ℝ φ1 z (proj v)) (proj w) =
        (ContinuousLinearMap.apply ℝ ℝ (proj v)).comp (fderiv ℝ (fderiv ℝ φ1) (proj w)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (proj v)).hasFDerivAt.comp (proj w)
        hdiff_φ1.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (proj v) ∘ fderiv ℝ φ1) ∘ proj) w u = _
    rw [hcomp, h2]; rfl
  have hproj_I : ∀ u : Fin (d' + 1) → ℂ, proj (Complex.I • u) = Complex.I * proj u := fun u ↦ rfl
  have hproj_lt : ∀ k : Fin (2 * (d' + 1)), k.val < 2 * d' →
      proj (stdRealBasis (d' + 1) k) = 0 := fun k hk ↦ by
    have hk_div : k.val / 2 < d' := by omega
    let j : Fin (d' + 1) := ⟨k.val / 2, by omega⟩
    have hj_ne : j ≠ Fin.last d' := by
      intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
    rcases Nat.even_or_odd k.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk_eq : k = ⟨2 * j.val, by omega⟩ := by ext; dsimp [j]; omega
      rw [hk_eq, stdRealBasis_even]
      change Pi.single (M := fun _ : Fin (d' + 1) ↦ ℂ) j (1 : ℂ) (Fin.last d') = 0
      exact Pi.single_eq_of_ne (M := fun _ : Fin (d' + 1) ↦ ℂ) (Ne.symm hj_ne) (1 : ℂ)
    · have hk_eq : k = ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp [j]; omega
      rw [hk_eq, stdRealBasis_odd]
      change Pi.single (M := fun _ : Fin (d' + 1) ↦ ℂ) j Complex.I (Fin.last d') = 0
      exact Pi.single_eq_of_ne (M := fun _ : Fin (d' + 1) ↦ ℂ) (Ne.symm hj_ne) Complex.I
  constructor
  · intro i j hij
    rw [extDeriv_localChernConn_apply_pair isOpen_univ hF0_cd.contDiffOn (Set.mem_univ w),
      hfd2, hfd2, hproj_I, hproj_I]
    rcases hij with hi | hj
    · rw [hproj_lt i hi, mul_zero, map_zero, zero_apply, map_zero, sub_self,
        mul_zero, Complex.ofReal_zero]
    · rw [hproj_lt j hj, mul_zero, map_zero, map_zero, zero_apply, sub_self,
        mul_zero, Complex.ofReal_zero]
  · rw [extDeriv_localChernConn_apply_pair isOpen_univ hF0_cd.contDiffOn (Set.mem_univ w),
      hfd2, hfd2, hproj_I, hproj_I]
    have hpe : proj (stdRealBasis (d' + 1) ⟨2 * d', by omega⟩) = (1 : ℂ) := by
      have h1 : stdRealBasis (d' + 1) ⟨2 * (Fin.last d').val, by omega⟩ =
          Pi.single (Fin.last d') (1 : ℂ) := stdRealBasis_even (d' + 1) (Fin.last d')
      change (stdRealBasis (d' + 1) ⟨2 * (Fin.last d').val, by omega⟩) (Fin.last d') = 1
      rw [h1, Pi.single_eq_same]
    have hpo : proj (stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩) = Complex.I := by
      have h1 : stdRealBasis (d' + 1) ⟨2 * (Fin.last d').val + 1, by omega⟩ =
          Pi.single (Fin.last d') Complex.I := stdRealBasis_odd (d' + 1) (Fin.last d')
      change (stdRealBasis (d' + 1) ⟨2 * (Fin.last d').val + 1, by omega⟩) (Fin.last d') = Complex.I
      rw [h1, Pi.single_eq_same]
    rw [hpe, hpo, Complex.I_mul_I, mul_one]
    -- Compute `D²φ1(z₀)(1, -1) - D²φ1(z₀)(I, I) = -(∂_x² φ1 + ∂_y² φ1)` via 1D `deriv`!
    let z₀ : ℂ := proj w
    have hdiff_φ1 : Differentiable ℝ (fderiv ℝ φ1) :=
      (hφ1_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have hline_deriv2 : ∀ (v : ℂ),
        fderiv ℝ (fderiv ℝ φ1) z₀ v v =
          deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * v)) t) 0 := fun v ↦ by
      let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * v
      have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        simpa [γ] using (h1.mul_const v).const_add z₀
      have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ φ1 (γ s)) t = fderiv ℝ φ1 (γ t) v := fun t ↦
        ((hφ1_cd.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
      have hEq1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (γ s)) t) =
          fun t ↦ fderiv ℝ φ1 (γ t) v := funext hd1
      rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * v)) t) =
          fun t ↦ fderiv ℝ φ1 (γ t) v from hEq1]
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ 0)
        (hdiff_φ1 (γ 0)).hasFDerivAt).comp_hasDerivAt 0 (hγ_d 0)
      have hγ0 : γ 0 = z₀ := by simp [γ]
      change _ = deriv ((ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ φ1) ∘ γ) 0
      simpa [hγ0] using h2.deriv.symm
    have hneg1 : fderiv ℝ (fderiv ℝ φ1) z₀ 1 (-1) = -fderiv ℝ (fderiv ℝ φ1) z₀ 1 1 := by
      rw [map_neg]
    rw [hneg1, hline_deriv2 1, hline_deriv2 Complex.I]
    -- Compute `∂_x² φ1(z₀)` and `∂_y² φ1(z₀)` explicitly!
    let x : ℝ := z₀.re
    let y : ℝ := z₀.im
    let r2 : ℝ := x ^ 2 + y ^ 2
    have hr2_eq : r2 = Complex.normSq z₀ := by
      dsimp [r2, x, y]; rw [Complex.normSq_apply]; ring
    have hden_pos : 0 < r2 ^ n + ε := by
      have : 0 ≤ r2 ^ n := pow_nonneg (by dsimp [r2]; positivity) n
      linarith
    have hdx_inner : ∀ t : ℝ,
        deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * 1)) t =
          (2 * (n : ℝ) * (x + t) * ((x + t) ^ 2 + y ^ 2) ^ (n - 1)) /
            (((x + t) ^ 2 + y ^ 2) ^ n + ε) := fun t ↦ by
      have hfun : (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * 1)) =
          fun s : ℝ ↦ Real.log (((x + s) ^ 2 + y ^ 2) ^ n + ε) := by
        funext s; dsimp [φ1, x, y]
        congr 2; rw [Complex.normSq_apply]; simp [mul_one]; ring
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ ↦ (x + s) ^ 2 + y ^ 2) (2 * (x + t)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := (hasDerivAt_id t).const_add x
        simpa using ((ha.pow 2).add_const (y ^ 2))
      have h2 : HasDerivAt (fun s : ℝ ↦ ((x + s) ^ 2 + y ^ 2) ^ n + ε)
          ((n : ℝ) * ((x + t) ^ 2 + y ^ 2) ^ (n - 1) * (2 * (x + t))) t := by
        simpa using (h1.pow n).add_const ε
      have hpos : 0 < ((x + t) ^ 2 + y ^ 2) ^ n + ε := by
        have : 0 ≤ ((x + t) ^ 2 + y ^ 2) ^ n := pow_nonneg (by positivity) n
        linarith
      convert (h2.log hpos.ne').deriv using 1; ring
    have hdy_inner : ∀ t : ℝ,
        deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * Complex.I)) t =
          (2 * (n : ℝ) * (y + t) * (x ^ 2 + (y + t) ^ 2) ^ (n - 1)) /
            ((x ^ 2 + (y + t) ^ 2) ^ n + ε) := fun t ↦ by
      have hfun : (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * Complex.I)) =
          fun s : ℝ ↦ Real.log ((x ^ 2 + (y + s) ^ 2) ^ n + ε) := by
        funext s; dsimp [φ1, x, y]
        congr 2; rw [Complex.normSq_apply]; simp; ring
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ ↦ x ^ 2 + (y + s) ^ 2) (2 * (y + t)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ y + s) 1 t := (hasDerivAt_id t).const_add y
        simpa using ((ha.pow 2).const_add (x ^ 2))
      have h2 : HasDerivAt (fun s : ℝ ↦ (x ^ 2 + (y + s) ^ 2) ^ n + ε)
          ((n : ℝ) * (x ^ 2 + (y + t) ^ 2) ^ (n - 1) * (2 * (y + t))) t := by
        simpa using (h1.pow n).add_const ε
      have hpos : 0 < (x ^ 2 + (y + t) ^ 2) ^ n + ε := by
        have : 0 ≤ (x ^ 2 + (y + t) ^ 2) ^ n := pow_nonneg (by positivity) n
        linarith
      convert (h2.log hpos.ne').deriv using 1; ring
    have hdxx : deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * 1)) t) 0 =
        ((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2) / (r2 ^ n + ε) ^ 2 := by
      rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * 1)) t) =
          fun t ↦ (2 * (n : ℝ) * (x + t) * ((x + t) ^ 2 + y ^ 2) ^ (n - 1)) /
            (((x + t) ^ 2 + y ^ 2) ^ n + ε) from funext hdx_inner]
      have ha : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := (hasDerivAt_id 0).const_add x
      have hq : HasDerivAt (fun t : ℝ ↦ (x + t) ^ 2 + y ^ 2) (2 * x) 0 := by
        simpa [add_zero] using (ha.pow 2).add_const (y ^ 2)
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * (x + t) * ((x + t) ^ 2 + y ^ 2) ^ (n - 1))
          (2 * (n : ℝ) * 1 * r2 ^ (n - 1) +
            2 * (n : ℝ) * x * (((n - 1 : ℕ) : ℝ) * r2 ^ (n - 2) * (2 * x))) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * (x + t)) (2 * (n : ℝ) * 1) 0 :=
          ha.const_mul (2 * (n : ℝ))
        have h2 : HasDerivAt (fun t : ℝ ↦ ((x + t) ^ 2 + y ^ 2) ^ (n - 1))
            (((n - 1 : ℕ) : ℝ) * r2 ^ (n - 2) * (2 * x)) 0 := by
          have hp := hq.pow (n - 1)
          convert hp using 1
          simp [r2, add_zero, Nat.sub_sub]
        have hm := h1.mul h2
        convert hm using 1
        simp [r2, add_zero]
      have hden : HasDerivAt (fun t : ℝ ↦ ((x + t) ^ 2 + y ^ 2) ^ n + ε)
          ((n : ℝ) * r2 ^ (n - 1) * (2 * x)) 0 := by
        have hp := (hq.pow n).add_const ε
        convert hp using 1
        simp [r2, add_zero]
      have hdiv := (hnum.div hden (by simpa [r2, add_zero] using hden_pos.ne')).deriv
      exact hdiv.trans (by simp only [add_zero]; dsimp only [r2]; ring)
    have hdyy : deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * Complex.I)) t) 0 =
        ((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2) / (r2 ^ n + ε) ^ 2 := by
      rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ1 (z₀ + (s : ℂ) * Complex.I)) t) =
          fun t ↦ (2 * (n : ℝ) * (y + t) * (x ^ 2 + (y + t) ^ 2) ^ (n - 1)) /
            ((x ^ 2 + (y + t) ^ 2) ^ n + ε) from funext hdy_inner]
      have ha : HasDerivAt (fun t : ℝ ↦ y + t) 1 0 := (hasDerivAt_id 0).const_add y
      have hq : HasDerivAt (fun t : ℝ ↦ x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
        simpa [add_zero] using (ha.pow 2).const_add (x ^ 2)
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * (y + t) * (x ^ 2 + (y + t) ^ 2) ^ (n - 1))
          (2 * (n : ℝ) * 1 * r2 ^ (n - 1) +
            2 * (n : ℝ) * y * (((n - 1 : ℕ) : ℝ) * r2 ^ (n - 2) * (2 * y))) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * (y + t)) (2 * (n : ℝ) * 1) 0 :=
          ha.const_mul (2 * (n : ℝ))
        have h2 : HasDerivAt (fun t : ℝ ↦ (x ^ 2 + (y + t) ^ 2) ^ (n - 1))
            (((n - 1 : ℕ) : ℝ) * r2 ^ (n - 2) * (2 * y)) 0 := by
          have hp := hq.pow (n - 1)
          convert hp using 1
          simp [r2, add_zero, Nat.sub_sub]
        have hm := h1.mul h2
        convert hm using 1
        simp [r2, add_zero]
      have hden : HasDerivAt (fun t : ℝ ↦ (x ^ 2 + (y + t) ^ 2) ^ n + ε)
          ((n : ℝ) * r2 ^ (n - 1) * (2 * y)) 0 := by
        have hp := (hq.pow n).add_const ε
        convert hp using 1
        simp [r2, add_zero]
      have hdiv := (hnum.div hden (by simpa [r2, add_zero] using hden_pos.ne')).deriv
      exact hdiv.trans (by simp only [add_zero]; dsimp only [r2]; ring)
    rw [hdxx, hdyy]
    congr 1
    have hnorm_sq : ‖w (Fin.last d')‖ ^ 2 = r2 := by
      rw [Complex.sq_norm]; exact hr2_eq.symm
    dsimp only [poincareLelongKernel]
    rw [hnorm_sq]
    have hpow_rel1 : r2 * r2 ^ (n - 1) = r2 ^ n := by
      have : 1 + (n - 1) = n := by omega
      calc r2 * r2 ^ (n - 1) = r2 ^ 1 * r2 ^ (n - 1) := by rw [pow_one]
        _ = r2 ^ (1 + (n - 1)) := (pow_add _ _ _).symm
        _ = r2 ^ n := by rw [this]
    have hpow_rel2 : ((n - 1 : ℕ) : ℝ) * (r2 * r2 ^ (n - 2)) =
        ((n - 1 : ℕ) : ℝ) * r2 ^ (n - 1) := by
      rcases n with _ | _ | k
      · omega
      · simp
      · have : 1 + k = k + 1 := by omega
        calc ((k + 1 : ℕ) : ℝ) * (r2 * r2 ^ k)
            = ((k + 1 : ℕ) : ℝ) * (r2 ^ 1 * r2 ^ k) := by rw [pow_one]
          _ = ((k + 1 : ℕ) : ℝ) * r2 ^ (1 + k) := by rw [← pow_add]
          _ = ((k + 1 : ℕ) : ℝ) * r2 ^ (k + 1) := by rw [this]
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hn
    have hcomb :
        (2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) +
        (2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2)) =
          4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) := by
      have hxy : x ^ 2 + y ^ 2 = r2 := rfl
      calc (2 * (n : ℝ) * r2 ^ (n - 1) +
              4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) +
            (2 * (n : ℝ) * r2 ^ (n - 1) +
              4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2))
          = 4 * (n : ℝ) * r2 ^ (n - 1) +
              4 * (n : ℝ) * (((n - 1 : ℕ) : ℝ) * ((x ^ 2 + y ^ 2) * r2 ^ (n - 2))) := by ring
        _ = 4 * (n : ℝ) * r2 ^ (n - 1) +
              4 * (n : ℝ) * (((n - 1 : ℕ) : ℝ) * r2 ^ (n - 1)) := by rw [hxy, hpow_rel2]
        _ = 4 * (n : ℝ) * r2 ^ (n - 1) +
              4 * (n : ℝ) * (((n : ℝ) - 1) * r2 ^ (n - 1)) := by rw [hcast_sub]
        _ = 4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) := by ring
    have hsq_xy : (2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2 +
        (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2 =
          4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) * r2 ^ n := by
      have hxy : x ^ 2 + y ^ 2 = r2 := rfl
      calc (2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2 + (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2
          = 4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) * ((x ^ 2 + y ^ 2) * r2 ^ (n - 1)) := by ring
        _ = 4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) * r2 ^ n := by rw [hxy, hpow_rel1]
    have hnum_all :
        ((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2) +
        ((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2) =
          4 * (n : ℝ) ^ 2 * ε * r2 ^ (n - 1) := by
      calc _ = ((2 * (n : ℝ) * r2 ^ (n - 1) +
                4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) +
              (2 * (n : ℝ) * r2 ^ (n - 1) +
                4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2))) * (r2 ^ n + ε) -
              ((2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2 + (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2) := by
                ring
        _ = 4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) * (r2 ^ n + ε) -
              4 * (n : ℝ) ^ 2 * r2 ^ (n - 1) * r2 ^ n := by rw [hcomb, hsq_xy]
        _ = 4 * (n : ℝ) ^ 2 * ε * r2 ^ (n - 1) := by ring
    have hden2 : (r2 ^ n + ε) ^ 2 ≠ 0 := (pow_pos hden_pos 2).ne'
    have hstep : -((1 : ℝ) / 4) *
        (-(((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2) / (r2 ^ n + ε) ^ 2) -
         (((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2) / (r2 ^ n + ε) ^ 2)) =
        ((((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * x * r2 ^ (n - 1)) ^ 2) +
         ((2 * (n : ℝ) * r2 ^ (n - 1) +
            4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ 2 * r2 ^ (n - 2)) * (r2 ^ n + ε) -
          (2 * (n : ℝ) * y * r2 ^ (n - 1)) ^ 2)) / (4 * (r2 ^ n + ε) ^ 2)) := by
      field_simp [hden2]; ring
    rw [hstep, hnum_all]
    field_simp [hden2]

/-- Evaluating the wedge product of a last-coordinate 2-form `α` with a `(2d')`-form `η` on
`stdRealBasis (d' + 1)` yields `+ α(e_{2d'}, e_{2d'+1}) · η(Fin.snoc (stdRealBasis d' ·) 0)`. -/
private lemma altWedge_lastCoordTwoForm_stdRealBasis {d' : ℕ}
    (α : (Fin (d' + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hα_van : ∀ (i j : Fin (2 * (d' + 1))), i.val < 2 * d' ∨ j.val < 2 * d' →
      α ![stdRealBasis (d' + 1) i, stdRealBasis (d' + 1) j] = 0)
    (η : (Fin (d' + 1) → ℂ) [⋀^Fin (2 * d')]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1)) (altWedge α η) (stdRealBasis (d' + 1)) =
      α ![stdRealBasis (d' + 1) ⟨2 * d', by omega⟩,
          stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩] *
        η (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0) := by
  have hcast_eq : 2 + 2 * d' = 2 * (d' + 1) := by omega
  let eF : Fin (2 + 2 * d') ≃ Fin (2 * (d' + 1)) := finCongr hcast_eq
  let v : Fin (2 + 2 * d') → (Fin (d' + 1) → ℂ) := fun k ↦ stdRealBasis (d' + 1) (eF k)
  rw [altDomCast_apply]
  change altWedge α η v = _
  have hfact_ne : ((Nat.factorial 2 * Nat.factorial (2 * d') : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  apply mul_left_cancel₀ hfact_ne
  rw [altWedge_eq_perm_sum]
  -- Define the even block-swap permutation `τ₀` moving `(2d', 2d'+1)` to `(0, 1)`:
  let shift1 : Equiv.Perm (Fin (2 + 2 * d')) :=
    { toFun := fun k ↦ ⟨(k.val + (2 * d' + 1)) % (2 + 2 * d'), Nat.mod_lt _ (by omega)⟩
      invFun := fun k ↦ ⟨(k.val + 1) % (2 + 2 * d'), Nat.mod_lt _ (by omega)⟩
      left_inv := fun k ↦ by
        ext; dsimp only
        rw [Nat.mod_add_mod,
          show k.val + (2 * d' + 1) + 1 = k.val + (2 + 2 * d') by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun k ↦ by
        ext; dsimp only
        rw [Nat.mod_add_mod,
          show k.val + 1 + (2 * d' + 1) = k.val + (2 + 2 * d') by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
  let τ₀ : Equiv.Perm (Fin (2 + 2 * d')) := shift1 * shift1
  have hτ₀_sign : Equiv.Perm.sign τ₀ = 1 := by
    dsimp only [τ₀]; rw [map_mul, Int.units_mul_self]
  have hτ₀_0 : (τ₀ 0).val = 2 * d' := by
    change ((0 + (2 * d' + 1)) % (2 + 2 * d') + (2 * d' + 1)) % (2 + 2 * d') = 2 * d'
    rw [Nat.mod_add_mod, show 0 + (2 * d' + 1) + (2 * d' + 1) = 2 * d' + (2 + 2 * d') by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h1_val : (1 : Fin (2 + 2 * d')).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hτ₀_1 : (τ₀ 1).val = 2 * d' + 1 := by
    change (((1 : Fin (2 + 2 * d')).val + (2 * d' + 1)) % (2 + 2 * d') + (2 * d' + 1)) %
      (2 + 2 * d') = 2 * d' + 1
    rw [h1_val, Nat.mod_add_mod,
      show 1 + (2 * d' + 1) + (2 * d' + 1) = (2 * d' + 1) + (2 + 2 * d') by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hτ₀_natAdd : ∀ j : Fin (2 * d'), (τ₀ (Fin.natAdd 2 j)).val = j.val := by
    intro j
    change ((2 + j.val + (2 * d' + 1)) % (2 + 2 * d') + (2 * d' + 1)) % (2 + 2 * d') = j.val
    rw [Nat.mod_add_mod,
      show 2 + j.val + (2 * d' + 1) + (2 * d' + 1) = j.val + 2 * (2 + 2 * d') by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  -- Split the permutation sum: only `τ` sending `{0, 1}` onto `{2d', 2d'+1}` contribute!
  let good : Finset (Equiv.Perm (Fin (2 + 2 * d'))) :=
    Finset.univ.filter fun τ ↦ 2 * d' ≤ (τ 0).val ∧ 2 * d' ≤ (τ 1).val
  have hc1 : Fin.castAdd (2 * d') (1 : Fin 2) = (1 : Fin (2 + 2 * d')) := by
    ext; exact h1_val.symm
  have hsum_good :
      ∑ τ : Equiv.Perm (Fin (2 + 2 * d')),
        (Equiv.Perm.sign τ : ℤ) •
          (α (fun i : Fin 2 ↦ v (τ (Fin.castAdd (2 * d') i))) *
           η (fun j : Fin (2 * d') ↦ v (τ (Fin.natAdd 2 j)))) =
      ∑ τ ∈ good,
        (Equiv.Perm.sign τ : ℤ) •
          (α (fun i : Fin 2 ↦ v (τ (Fin.castAdd (2 * d') i))) *
           η (fun j : Fin (2 * d') ↦ v (τ (Fin.natAdd 2 j)))) := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun τ : Equiv.Perm (Fin (2 + 2 * d')) ↦ 2 * d' ≤ (τ 0).val ∧ 2 * d' ≤ (τ 1).val)
      Finset.univ)]
    intro τ _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hnot
    have hα0 : α (fun i : Fin 2 ↦ v (τ (Fin.castAdd (2 * d') i))) = 0 := by
      have hvec : (fun i : Fin 2 ↦ v (τ (Fin.castAdd (2 * d') i))) =
          ![stdRealBasis (d' + 1) (eF (τ 0)), stdRealBasis (d' + 1) (eF (τ 1))] := by
        funext i; fin_cases i
        · rfl
        · change v (τ (Fin.castAdd (2 * d') 1)) = v (τ 1)
          rw [hc1]
      rw [hvec]
      exact hα_van (eF (τ 0)) (eF (τ 1)) (by simpa [eF] using hnot)
    rw [hα0, zero_mul, smul_zero]
  rw [hsum_good]
  -- Biject `good` with `Perm (Fin 2) × Perm (Fin (2 * d'))` via `τ = τ₀ * blockPerm σ₁ σ₂`!
  let blockEquiv (σ₁ : Equiv.Perm (Fin 2)) (σ₂ : Equiv.Perm (Fin (2 * d'))) :
      Equiv.Perm (Fin (2 + 2 * d')) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)
  let φ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * d')) → Equiv.Perm (Fin (2 + 2 * d')) :=
    fun p ↦ τ₀ * blockEquiv p.1 p.2
  have hφ_mem : ∀ p, φ p ∈ good := fun ⟨σ₁, σ₂⟩ ↦ by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, φ, Equiv.Perm.mul_apply]
    have h0 : blockEquiv σ₁ σ₂ 0 = Fin.castAdd (2 * d') (σ₁ 0) := by
      change finSumFinEquiv
        (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm (Fin.castAdd (2 * d') 0))) = _
      rw [finSumFinEquiv_symm_apply_castAdd]; rfl
    have h1 : blockEquiv σ₁ σ₂ 1 = Fin.castAdd (2 * d') (σ₁ 1) := by
      rw [← hc1]
      change finSumFinEquiv
        (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm (Fin.castAdd (2 * d') 1))) = _
      rw [finSumFinEquiv_symm_apply_castAdd]; rfl
    rw [h0, h1]
    constructor
    · generalize hsi : σ₁ 0 = s
      fin_cases s
      · change 2 * d' ≤ (τ₀ 0).val; omega
      · change 2 * d' ≤ (τ₀ (Fin.castAdd (2 * d') 1)).val; rw [hc1]; omega
    · generalize hsi : σ₁ 1 = s
      fin_cases s
      · change 2 * d' ≤ (τ₀ 0).val; omega
      · change 2 * d' ≤ (τ₀ (Fin.castAdd (2 * d') 1)).val; rw [hc1]; omega
  have hφ_inj : Function.Injective φ := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by
    have hb : blockEquiv a₁ a₂ = blockEquiv b₁ b₂ := mul_left_cancel h
    have h1 : a₁ = b₁ := by
      ext i
      have hi := Equiv.congr_fun hb (Fin.castAdd (2 * d') i)
      simp only [blockEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left] at hi
      simpa using congrArg Fin.val hi
    have h2 : a₂ = b₂ := by
      ext j
      have hj := Equiv.congr_fun hb (Fin.natAdd 2 j)
      simp only [blockEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right] at hj
      have h2 := congrArg Fin.val hj
      simp only [Fin.val_natAdd, add_right_inj] at h2
      exact h2
    exact Prod.ext h1 h2
  have hφ_surj : ∀ τ ∈ good, ∃ p, φ p = τ := fun τ hτ ↦ by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    let ρ : Equiv.Perm (Fin (2 + 2 * d')) := τ₀⁻¹ * τ
    have hρ_lt2 : ∀ i : Fin 2, (ρ (Fin.castAdd (2 * d') i)).val < 2 := by
      intro i
      have hge : 2 * d' ≤ (τ (Fin.castAdd (2 * d') i)).val := by
        fin_cases i
        · exact hτ.1
        · change 2 * d' ≤ (τ (Fin.castAdd (2 * d') (1 : Fin 2))).val
          rw [hc1]; exact hτ.2
      have hτ₀_apply : τ₀ (ρ (Fin.castAdd (2 * d') i)) = τ (Fin.castAdd (2 * d') i) := by
        simp [ρ]
      by_contra hnot
      push Not at hnot
      let j : Fin (2 * d') := ⟨(ρ (Fin.castAdd (2 * d') i)).val - 2, by omega⟩
      have hEq : ρ (Fin.castAdd (2 * d') i) = Fin.natAdd 2 j := by ext; dsimp [j]; omega
      rw [hEq] at hτ₀_apply
      have hlt := hτ₀_natAdd j
      rw [hτ₀_apply] at hlt
      omega
    have hρ_ge2 : ∀ j : Fin (2 * d'), 2 ≤ (ρ (Fin.natAdd 2 j)).val := by
      intro j
      by_contra hlt
      push Not at hlt
      let k : Fin 2 := ⟨(ρ (Fin.natAdd 2 j)).val, hlt⟩
      have hEq : ρ (Fin.natAdd 2 j) = Fin.castAdd (2 * d') k := by ext; rfl
      have hinj2 : Function.Injective (fun i : Fin 2 ↦ (⟨(ρ (Fin.castAdd (2 * d') i)).val,
          hρ_lt2 i⟩ : Fin 2)) := fun i₁ i₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv
        have heq : ρ (Fin.castAdd (2 * d') i₁) = ρ (Fin.castAdd (2 * d') i₂) := Fin.ext hv
        have := ρ.injective heq
        exact Fin.ext (by simpa using congrArg Fin.val this)
      obtain ⟨i₀, hi₀⟩ := Finite.injective_iff_surjective.mp hinj2 k
      have hsame : ρ (Fin.castAdd (2 * d') i₀) = ρ (Fin.natAdd 2 j) :=
        Fin.ext (by have hv : (ρ (Fin.castAdd (2 * d') i₀)).val = k.val :=
                      congrArg (fun x : Fin 2 ↦ x.val) hi₀
                    simpa [k] using hv)
      have := congrArg Fin.val (ρ.injective hsame)
      simp at this; omega
    let f1 : Fin 2 → Fin 2 := fun i ↦ ⟨(ρ (Fin.castAdd (2 * d') i)).val, hρ_lt2 i⟩
    have hf1_inj : Function.Injective f1 := fun i₁ i₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp [f1] at hv
      have := ρ.injective (Fin.ext hv)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let σ₁ : Equiv.Perm (Fin 2) := Equiv.ofBijective f1
      ⟨hf1_inj, Finite.injective_iff_surjective.mp hf1_inj⟩
    let f2 : Fin (2 * d') → Fin (2 * d') :=
      fun j ↦ ⟨(ρ (Fin.natAdd 2 j)).val - 2, by have := hρ_ge2 j; omega⟩
    have hf2_inj : Function.Injective f2 := fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp [f2] at hv
      have h1 := hρ_ge2 j₁; have h2 := hρ_ge2 j₂
      have := ρ.injective (Fin.ext (by omega : (ρ (Fin.natAdd 2 j₁)).val =
        (ρ (Fin.natAdd 2 j₂)).val))
      exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
    let σ₂ : Equiv.Perm (Fin (2 * d')) := Equiv.ofBijective f2
      ⟨hf2_inj, Finite.injective_iff_surjective.mp hf2_inj⟩
    refine ⟨(σ₁, σ₂), ?_⟩
    have hbl : blockEquiv σ₁ σ₂ = ρ := by
      ext k
      by_cases hk : k.val < 2
      · let i : Fin 2 := ⟨k.val, hk⟩
        have hk_eq : k = Fin.castAdd (2 * d') i := by ext; rfl
        rw [hk_eq]
        simp only [blockEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd]
        rfl
      · let j : Fin (2 * d') := ⟨k.val - 2, by omega⟩
        have hk_eq : k = Fin.natAdd 2 j := by ext; dsimp [j]; omega
        rw [hk_eq]
        simp only [blockEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
        have := hρ_ge2 j
        change 2 + ((ρ (Fin.natAdd 2 j)).val - 2) = (ρ (Fin.natAdd 2 j)).val
        omega
    simp [φ, hbl, ρ]
  have hgood_eq : good = Finset.univ.image φ := by
    ext τ; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hφ_surj τ, by rintro ⟨p, rfl⟩; exact hφ_mem p⟩
  rw [hgood_eq, Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab)]
  -- Each term `(σ₁, σ₂)` equals the SAME constant value!
  have hsnoc_eq : ∀ j : Fin (2 * d'),
      v (τ₀ (Fin.natAdd 2 j)) = Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' j) 0 := fun j ↦ by
    have hj_lt : j.val < 2 * d' := j.isLt
    have hidx : (eF (τ₀ (Fin.natAdd 2 j))).val = j.val := by
      simpa [eF] using hτ₀_natAdd j
    let k : Fin d' := ⟨j.val / 2, by omega⟩
    rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hj_eq : j = ⟨2 * k.val, by omega⟩ := by ext; dsimp [k]; omega
      have heF_eq : eF (τ₀ (Fin.natAdd 2 j)) = ⟨2 * k.castSucc.val, by omega⟩ := by
        ext; rw [hidx]; dsimp [k]; omega
      change stdRealBasis (d' + 1) (eF (τ₀ (Fin.natAdd 2 j))) = _
      rw [heF_eq, stdRealBasis_even, hj_eq, stdRealBasis_even]
      funext r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · rw [Fin.snoc_last]
        exact Pi.single_eq_of_ne (M := fun _ : Fin (d' + 1) ↦ ℂ) (Fin.castSucc_ne_last k).symm 1
      · rw [Fin.snoc_castSucc]
        by_cases hr : r' = k
        · subst hr; simp [Pi.single_eq_same]
        · have hne : r'.castSucc ≠ k.castSucc := fun h ↦ hr (Fin.castSucc_injective _ h)
          simp [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hne]
    · have hj_eq : j = ⟨2 * k.val + 1, by omega⟩ := by ext; dsimp [k]; omega
      have heF_eq : eF (τ₀ (Fin.natAdd 2 j)) = ⟨2 * k.castSucc.val + 1, by omega⟩ := by
        ext; rw [hidx]; dsimp [k]; omega
      change stdRealBasis (d' + 1) (eF (τ₀ (Fin.natAdd 2 j))) = _
      rw [heF_eq, stdRealBasis_odd, hj_eq, stdRealBasis_odd]
      funext r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · rw [Fin.snoc_last]
        exact Pi.single_eq_of_ne (M := fun _ : Fin (d' + 1) ↦ ℂ) (Fin.castSucc_ne_last k).symm
          Complex.I
      · rw [Fin.snoc_castSucc]
        by_cases hr : r' = k
        · subst hr; simp [Pi.single_eq_same]
        · have hne : r'.castSucc ≠ k.castSucc := fun h ↦ hr (Fin.castSucc_injective _ h)
          simp [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hne]
  have hterm : ∀ p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * d')),
      (Equiv.Perm.sign (φ p) : ℤ) •
        (α (fun i : Fin 2 ↦ v (φ p (Fin.castAdd (2 * d') i))) *
         η (fun j : Fin (2 * d') ↦ v (φ p (Fin.natAdd 2 j)))) =
      α ![stdRealBasis (d' + 1) ⟨2 * d', by omega⟩,
          stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩] *
        η (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0) := by
    rintro ⟨σ₁, σ₂⟩
    have hsign : Equiv.Perm.sign (φ (σ₁, σ₂)) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
      dsimp only [φ, blockEquiv]
      rw [map_mul, hτ₀_sign, one_mul]
      have hconj : finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv) =
          Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongrHom _ _ (σ₁, σ₂)) := by
        ext x; rfl
      rw [hconj, Equiv.Perm.sign_permCongr]
      exact Equiv.Perm.sign_sumCongr σ₁ σ₂
    have hv1 : (fun i : Fin 2 ↦ v (φ (σ₁, σ₂) (Fin.castAdd (2 * d') i))) =
        (![stdRealBasis (d' + 1) ⟨2 * d', by omega⟩,
           stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩]) ∘ σ₁ := by
      funext i
      have hb : blockEquiv σ₁ σ₂ (Fin.castAdd (2 * d') i) = Fin.castAdd (2 * d') (σ₁ i) := by
        simp [blockEquiv]
      change v (τ₀ (blockEquiv σ₁ σ₂ (Fin.castAdd (2 * d') i))) = _
      rw [hb]
      dsimp only [Function.comp_apply]
      generalize hsi : σ₁ i = s
      fin_cases s
      · change stdRealBasis (d' + 1) (eF (τ₀ 0)) = stdRealBasis (d' + 1) ⟨2 * d', by omega⟩
        congr 1; ext; simpa [eF] using hτ₀_0
      · change stdRealBasis (d' + 1) (eF (τ₀ (Fin.castAdd (2 * d') 1))) =
          stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩
        rw [hc1]; congr 1; ext; simpa [eF] using hτ₀_1
    have hv2 : (fun j : Fin (2 * d') ↦ v (φ (σ₁, σ₂) (Fin.natAdd 2 j))) =
        (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0) ∘ σ₂ := by
      funext j
      have hb : blockEquiv σ₁ σ₂ (Fin.natAdd 2 j) = Fin.natAdd 2 (σ₂ j) := by
        simp [blockEquiv]
      change v (τ₀ (blockEquiv σ₁ σ₂ (Fin.natAdd 2 j))) = _
      rw [hb, hsnoc_eq (σ₂ j)]; rfl
    rw [hv1, hv2, hsign]
    have hα_p := α.toAlternatingMap.map_perm
      ![stdRealBasis (d' + 1) ⟨2 * d', by omega⟩,
        stdRealBasis (d' + 1) ⟨2 * d' + 1, by omega⟩] σ₁
    have hη_p := η.toAlternatingMap.map_perm
      (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0) σ₂
    change _ • (α.toAlternatingMap _ * η.toAlternatingMap _) = _
    rw [hα_p, hη_p]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]

/-- Coordinate split equivalence `(Fin (d' + 1) → ℂ) ≃ᵐ (Fin d' → ℂ) × ℂ` preserving Lebesgue
volume (for Fubini's theorem on the last coordinate). -/
def splitLastMeasurableEquiv (d' : ℕ) :
    (Fin (d' + 1) → ℂ) ≃ᵐ (Fin d' → ℂ) × ℂ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℂ) (Fin.last d')).trans
    (MeasurableEquiv.prodComm)

private lemma measurePreserving_splitLast (d' : ℕ) :
    MeasurePreserving (splitLastMeasurableEquiv d') volume volume :=
  (MeasureTheory.Measure.measurePreserving_swap).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℂ) (Fin.last d'))

private lemma splitLastMeasurableEquiv_symm_apply (d' : ℕ) (p : (Fin d' → ℂ) × ℂ) :
    (splitLastMeasurableEquiv d').symm p = Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2 := by
  funext k
  change Fin.insertNth (α := fun _ : Fin (d' + 1) ↦ ℂ) (Fin.last d') p.2 p.1 k =
    Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2 k
  simp

/-- Exterior derivative of the constant zero form is zero. -/
private lemma extDeriv_zero_fun {N k : ℕ} (w : Fin N → ℂ) :
    extDeriv (0 : (Fin N → ℂ) → ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w = 0 := by
  ext v
  change extDeriv (fun _ : Fin N → ℂ ↦ (0 : (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w v = 0
  rw [extDeriv_apply (differentiableAt_const (0 : _))]
  simp

/-- Helper: exterior derivative commutes with `altDomCast`. -/
private lemma extDeriv_altDomCast_eq {N m n : ℕ} (h : m = n)
    {ζ : (Fin N → ℂ) → ((Fin N → ℂ) [⋀^Fin m]→L[ℝ] ℂ)} {w : Fin N → ℂ} :
    extDeriv (fun y ↦ altDomCast h (ζ y)) w =
      altDomCast (congrArg (· + 1) h) (extDeriv ζ w) := by
  subst h
  have h1 : (fun y ↦ altDomCast rfl (ζ y)) = ζ := funext fun y ↦ altDomCast_rfl (ζ y)
  rw [h1, altDomCast_rfl]

/-- Helper: `IntegrableOn` on a superset `Ω` when vanishing outside compact `K ⊆ Ω`. -/
private lemma integrableOn_of_compact_support_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → F} {K Ω : Set E} (hΩ : MeasurableSet Ω) (hK_comp : IsCompact K)
    (hK_closed : IsClosed K) (hK_sub : K ⊆ Ω) (hf_cont : ContinuousOn f K)
    (hf_zero : ∀ w ∈ Ω, w ∉ K → f w = 0) :
    IntegrableOn f Ω μ := by
  have hEq : Ω.indicator f = K.indicator f := by
    funext w
    by_cases hwK : w ∈ K
    · simp only [Set.indicator_of_mem hwK, Set.indicator_of_mem (hK_sub hwK)]
    · by_cases hwΩ : w ∈ Ω
      · simp only [Set.indicator_of_mem hwΩ, Set.indicator_of_notMem hwK, hf_zero w hwΩ hwK]
      · simp only [Set.indicator_of_notMem hwΩ, Set.indicator_of_notMem hwK]
  exact (MeasureTheory.integrable_indicator_iff hΩ).mp
    (by rw [hEq, MeasureTheory.integrable_indicator_iff hK_closed.measurableSet]
        exact hf_cont.integrableOn_compact hK_comp)

/-- **Euclidean Single-Chart Poincaré–Lelong Limit (`poincare_lelong_euclidean_limit`)**:
For `d' : ℕ`, `n : ℕ` (`0` or `≥ 1`), open product of balls `Ω = B_{d'}(0, r₁) × B_1(0, r₂)`,
strictly positive smooth weight `h > 0` on `Ω`, and compactly supported `C^∞` `(2d')`-form `η` on
`Ω`, as `ε → 0⁺`:
`∫_Ω ddbar(log(|z|^{2n} + ε h)) ∧ η → n · π · ∫_{B_{d'}(0, r₁)} η(w', 0)(stdRealBasis d') dw'`. -/
private theorem poincare_lelong_euclidean_limit {d' : ℕ} (n : ℕ) {r₁ r₂ : ℝ}
    (_hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : (Fin (d' + 1) → ℂ) → ℝ)
    (Ω : Set (Fin (d' + 1) → ℂ))
    (hΩ_eq : Ω = (splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂))
    (hh_cd : ContDiffOn ℝ ∞ h Ω)
    (hh_pos : ∀ w ∈ Ω, 0 < h w)
    (η : (Fin (d' + 1) → ℂ) → ((Fin (d' + 1) → ℂ) [⋀^Fin (2 * d')]→L[ℝ] ℂ))
    (hη_cd : ContDiff ℝ ∞ η)
    (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ w in Ω,
        (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
          (altWedge (extDeriv (localChernConn (fun y ↦
            Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h y))) w) (η w)))
          (stdRealBasis (d' + 1)))
      (𝓝[>] 0)
      (𝓝 (((n : ℂ) * (Real.pi : ℂ)) *
        ∫ w' in Metric.ball (0 : Fin d' → ℂ) r₁,
          η (Fin.snoc (α := fun _ ↦ ℂ) w' 0)
            (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0))) := by
  classical
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    have hEq_sp : (splitLastMeasurableEquiv d' : (Fin (d' + 1) → ℂ) → (Fin d' → ℂ) × ℂ) =
        fun x ↦ (fun k : Fin d' ↦ x k.castSucc, x (Fin.last d')) := by
      funext x
      apply Prod.ext
      · funext k
        change x ((Fin.last d').succAbove k) = x k.castSucc
        rw [Fin.succAbove_last]
      · rfl
    have hcont : Continuous (splitLastMeasurableEquiv d') := by
      rw [hEq_sp]
      exact (continuous_pi fun k : Fin d' ↦ continuous_apply k.castSucc).prodMk
        (continuous_apply (Fin.last d'))
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hcont
  let K : Set (Fin (d' + 1) → ℂ) := tsupport η
  have hK_comp : IsCompact K := hη_cs
  have hK_sub : K ⊆ Ω := hη_sub
  -- Integration by parts on `Ω` via `euclidean_stokes_eq_zero`:
  have hIBP : ∀ (G : (Fin (d' + 1) → ℂ) → ℝ) (hG_cd : ContDiffOn ℝ ∞ G Ω),
      (∫ w in Ω, (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
        (altWedge (extDeriv (localChernConn G) w) (η w))) (stdRealBasis (d' + 1))) =
      ∫ w in Ω, (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
        (altWedge (localChernConn G w) (extDeriv η w))) (stdRealBasis (d' + 1)) := by
    intro G hG_cd
    let ζ : (Fin (d' + 1) → ℂ) → ((Fin (d' + 1) → ℂ) [⋀^Fin (2 * (d' + 1) - 1)]→L[ℝ] ℂ) :=
      fun w ↦ if w ∈ Ω then
        altDomCast (by omega : 1 + 2 * d' = 2 * (d' + 1) - 1)
          (altWedge (localChernConn G w) (η w))
      else 0
    have hζ_sub : tsupport ζ ⊆ K := by
      refine closure_minimal (fun w hw ↦ subset_tsupport η fun h0 ↦ hw ?_) (isClosed_tsupport η)
      dsimp only [ζ]; split_ifs
      · rw [h0]
        change altDomCast _ ((altWedgeCLM (d' + 1) 1 (2 * d')) (localChernConn G w) 0) = 0
        simp
      · rfl
    have hζ_cs : HasCompactSupport ζ := hK_comp.of_isClosed_subset (isClosed_tsupport ζ) hζ_sub
    have hζ_cd : ContDiff ℝ ∞ ζ := by
      rw [contDiff_iff_contDiffAt]; intro w
      by_cases hw : w ∈ Ω
      · have hcd_loc := contDiffOn_localChernConn hΩ_open hG_cd
        have hcd_w : ContDiffOn ℝ ∞ (fun y ↦
            altDomCast (by omega : 1 + 2 * d' = 2 * (d' + 1) - 1)
              (altWedge (localChernConn G y) (η y))) Ω :=
          (altDomCast (by omega : 1 + 2 * d' = 2 * (d' + 1) - 1)).contDiff.comp_contDiffOn
            (((altWedgeCLM (d' + 1) 1 (2 * d')).contDiff.comp_contDiffOn hcd_loc).clm_apply
              hη_cd.contDiffOn)
        refine (hcd_w.contDiffAt (hΩ_open.mem_nhds hw)).congr_of_eventuallyEq ?_
        filter_upwards [hΩ_open.mem_nhds hw] with y hy; simp only [ζ, hy, ↓reduceIte]
      · have hwK : w ∉ K := fun h ↦ hw (hK_sub h)
        refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hwK] with y hy
        have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only [ζ]; split_ifs
        · rw [hη0]
          change altDomCast _ ((altWedgeCLM (d' + 1) 1 (2 * d')) (localChernConn G y) 0) = 0
          simp
        · rfl
    have hstokes := euclidean_stokes_eq_zero (by omega : 1 ≤ d' + 1) ζ hζ_cd hζ_cs
    have hfull_to_Ω :
        (∫ w : Fin (d' + 1) → ℂ,
          altDomCast (by omega : 2 * (d' + 1) - 1 + 1 = 2 * (d' + 1)) (extDeriv ζ w)
            (stdRealBasis (d' + 1))) =
        ∫ w in Ω,
          altDomCast (by omega : 2 * (d' + 1) - 1 + 1 = 2 * (d' + 1)) (extDeriv ζ w)
            (stdRealBasis (d' + 1)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_).symm
      have hwK : w ∉ K := fun h ↦ hw (hK_sub h)
      have hev : ζ =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hwK] with y hy
        have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only [ζ]; split_ifs
        · rw [hη0]
          change altDomCast _ ((altWedgeCLM (d' + 1) 1 (2 * d')) (localChernConn G y) 0) = 0
          simp
        · rfl
      rw [hev.extDeriv_eq, extDeriv_zero_fun]; simp
    rw [hfull_to_Ω] at hstokes
    have hpt_eq : ∀ w ∈ Ω,
        altDomCast (by omega : 2 * (d' + 1) - 1 + 1 = 2 * (d' + 1)) (extDeriv ζ w)
            (stdRealBasis (d' + 1)) =
        (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
            (altWedge (extDeriv (localChernConn G) w) (η w))) (stdRealBasis (d' + 1)) -
        (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge (localChernConn G w) (extDeriv η w))) (stdRealBasis (d' + 1)) := by
      intro w hw
      have hev : ζ =ᶠ[𝓝 w] fun y ↦
          altDomCast (by omega : 1 + 2 * d' = 2 * (d' + 1) - 1)
            (altWedge (localChernConn G y) (η y)) := by
        filter_upwards [hΩ_open.mem_nhds hw] with y hy; simp only [ζ, hy, ↓reduceIte]
      have hcd_loc := contDiffOn_localChernConn hΩ_open hG_cd
      have hd_loc : DifferentiableAt ℝ (localChernConn G) w :=
        (hcd_loc.contDiffAt (hΩ_open.mem_nhds hw)).differentiableAt (by simp)
      have hd_η : DifferentiableAt ℝ η w := (hη_cd.differentiable (by simp)) w
      have hcast_ext : extDeriv ζ w =
          altDomCast (by omega : 1 + 2 * d' + 1 = 2 * (d' + 1) - 1 + 1)
            (extDeriv (fun y ↦ altWedge (localChernConn G y) (η y)) w) := by
        rw [hev.extDeriv_eq]
        exact extDeriv_altDomCast_eq (by omega : 1 + 2 * d' = 2 * (d' + 1) - 1)
      rw [hcast_ext, extDeriv_altWedge hd_loc hd_η]
      simp only [pow_one, neg_smul, one_smul, map_add, map_neg,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
        altDomCast_comp_eq]
      rw [sub_eq_add_neg]
    have hint1 : IntegrableOn (fun w ↦ (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
        (altWedge (extDeriv (localChernConn G) w) (η w))) (stdRealBasis (d' + 1))) Ω volume := by
      have hcd1 : ContDiffOn ℝ ∞ (fun w ↦ (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
          (altWedge (extDeriv (localChernConn G) w) (η w))) (stdRealBasis (d' + 1))) Ω :=
        (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ
          (stdRealBasis (d' + 1))).contDiff.comp_contDiffOn
          ((altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))).contDiff.comp_contDiffOn
            (((altWedgeCLM (d' + 1) 2 (2 * d')).contDiff.comp_contDiffOn
              (contDiffOn_extDeriv_localChernConn hΩ_open hG_cd)).clm_apply hη_cd.contDiffOn))
      refine integrableOn_of_compact_support_subset hΩ_open.measurableSet hK_comp
        (isClosed_tsupport η) hK_sub (hcd1.continuousOn.mono hK_sub) fun w _ hwK ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport hwK]
      change (altDomCast _ ((altWedgeCLM (d' + 1) 2 (2 * d')) _ 0)) _ = 0
      simp
    have hint2 : IntegrableOn (fun w ↦ (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
        (altWedge (localChernConn G w) (extDeriv η w))) (stdRealBasis (d' + 1))) Ω volume := by
      have hcd2 : ContDiffOn ℝ ∞ (fun w ↦ (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
          (altWedge (localChernConn G w) (extDeriv η w))) (stdRealBasis (d' + 1))) Ω :=
        (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ
          (stdRealBasis (d' + 1))).contDiff.comp_contDiffOn
          ((altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))).contDiff.comp_contDiffOn
            (((altWedgeCLM (d' + 1) 1 (2 * d' + 1)).contDiff.comp_contDiffOn
              (contDiffOn_localChernConn hΩ_open hG_cd)).clm_apply
                (contDiffOn_extDeriv_infty_of_open isOpen_univ hη_cd.contDiffOn |>.mono
                  (Set.subset_univ _))))
      refine integrableOn_of_compact_support_subset hΩ_open.measurableSet hK_comp
        (isClosed_tsupport η) hK_sub (hcd2.continuousOn.mono hK_sub) fun w _ hwK ↦ ?_
      have hev : η =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hwK] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.extDeriv_eq, extDeriv_zero_fun]
      change (altDomCast _ ((altWedgeCLM (d' + 1) 1 (2 * d' + 1)) _ 0)) _ = 0
      simp
    rw [setIntegral_congr_fun hΩ_open.measurableSet hpt_eq, integral_sub hint1 hint2] at hstokes
    exact sub_eq_zero.mp hstokes
  -- Now establish the DCT limit of `∫_Ω localChernConn (F_ε) ∧ dη` for ANY smooth `h > 0`:
  have hDCT_common : ∀ (h₁ : (Fin (d' + 1) → ℂ) → ℝ) (hh₁_cd : ContDiffOn ℝ ∞ h₁ Ω)
      (hh₁_pos : ∀ w ∈ Ω, 0 < h₁ w),
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w in Ω,
          (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge (localChernConn (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w) (extDeriv η w)))
            (stdRealBasis (d' + 1)))
        (𝓝[>] 0)
        (𝓝 (∫ w in Ω,
          (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge
              (if w (Fin.last d') ≠ 0 then
                localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w
              else 0)
              (extDeriv η w)))
            (stdRealBasis (d' + 1)))) := by
    intro h₁ hh₁_cd hh₁_pos
    -- Uniform positive lower bound `h_min` for `h₁` on `K`, and bounds on `‖fderiv h₁‖`, `‖dη‖`:
    have hh₁_cont : ContinuousOn h₁ K := hh₁_cd.continuousOn.mono hK_sub
    have hfd_h₁_cd : ContDiffOn ℝ ∞ (fderiv ℝ h₁) Ω :=
      (hh₁_cd.fderivWithin hΩ_open.uniqueDiffOn (m := ∞) (by simp)).congr fun w hw ↦
        (fderivWithin_of_isOpen hΩ_open hw).symm
    have hdη_cd : ContDiff ℝ ∞ (extDeriv η) := by
      rw [← contDiffOn_univ]; exact contDiffOn_extDeriv_infty_of_open isOpen_univ hη_cd.contDiffOn
    obtain ⟨h_min, hh_min_pos, hh_min_le⟩ : ∃ c > 0, ∀ w ∈ K, c ≤ h₁ w := by
      by_cases hKne : K.Nonempty
      · obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK_comp.exists_isMinOn hKne hh₁_cont
        exact ⟨h₁ w₀, hh₁_pos w₀ (hK_sub hw₀K), fun w hw ↦ hw₀_min hw⟩
      · exact ⟨1, zero_lt_one, fun w hw ↦ (hKne ⟨w, hw⟩).elim⟩
    obtain ⟨M_h, hM_h_nn, hM_h_le⟩ : ∃ M ≥ 0, ∀ w ∈ K, ‖fderiv ℝ h₁ w‖ ≤ M := by
      obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn
        (hfd_h₁_cd.continuousOn.mono hK_sub).norm).isBounded.subset_closedBall 0
      refine ⟨max M 0, le_max_right _ _, fun w hw ↦ ?_⟩
      have h1 := hM ⟨w, hw, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    obtain ⟨M_η, hM_η_nn, hM_η_le⟩ : ∃ M ≥ 0, ∀ w ∈ K, ‖extDeriv η w‖ ≤ M := by
      obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn
        (hdη_cd.continuous.continuousOn.mono hK_sub).norm).isBounded.subset_closedBall 0
      refine ⟨max M 0, le_max_right _ _, fun w hw ↦ ?_⟩
      have h1 := hM ⟨w, hw, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    -- Operator-norm constant `C_op` for `A ↦ (altDomCast (altWedge A B))(stdRealBasis)`:
    let castCLM : ((Fin (d' + 1) → ℂ) [⋀^Fin (1 + (2 * d' + 1))]→L[ℝ] ℂ) →L[ℝ]
        ((Fin (d' + 1) → ℂ) [⋀^Fin (2 * (d' + 1))]→L[ℝ] ℂ) :=
      (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))).toContinuousLinearMap
    let C_op : ℝ :=
      ‖ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ (stdRealBasis (d' + 1))‖ *
      ‖castCLM‖ * ‖altWedgeCLM (d' + 1) 1 (2 * d' + 1)‖
    have hC_op_nn : 0 ≤ C_op := by dsimp only [C_op]; positivity
    let bound : (Fin (d' + 1) → ℂ) → ℝ := fun w ↦
      C_op * ((2 * (n : ℝ) * ‖w (Fin.last d')‖⁻¹ + M_h / h_min) / 4) * M_η
    have hbound_int : IntegrableOn bound Ω volume := by
      rw [hΩ_eq]
      have hmp := (measurePreserving_splitLast d').symm
      rw [← hmp.integrableOn_comp_preimage (splitLastMeasurableEquiv d').symm.measurableEmbedding]
      have hpre : (splitLastMeasurableEquiv d').symm ⁻¹' ((splitLastMeasurableEquiv d') ⁻¹'
          (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂)) =
          Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂ := by
        ext p; simp
      rw [hpre]
      have hEq : (fun p : (Fin d' → ℂ) × ℂ ↦ bound ((splitLastMeasurableEquiv d').symm p)) =
          fun p ↦ (1 : ℝ) * (C_op * ((2 * (n : ℝ) * ‖p.2‖⁻¹ + M_h / h_min) / 4) * M_η) := by
        funext p; dsimp only [bound]
        rw [splitLastMeasurableEquiv_symm_apply, Fin.snoc_last, one_mul]
      change IntegrableOn (fun p ↦ bound ((splitLastMeasurableEquiv d').symm p))
        (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂) volume
      rw [hEq]
      have h1 : IntegrableOn (fun _ : Fin d' → ℂ ↦ (1 : ℝ)) (Metric.ball 0 r₁) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have h2 : IntegrableOn (fun z : ℂ ↦ C_op * ((2 * (n : ℝ) * ‖z‖⁻¹ + M_h / h_min) / 4) * M_η)
          (Metric.ball 0 r₂) volume :=
        ((((integrableOn_inv_norm_ball_complex hr₂).const_mul (2 * (n : ℝ))).add
          (integrableOn_const (hs := measure_ball_lt_top.ne))).div_const 4 |>.const_mul
            C_op).mul_const M_η
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1.mul_prod h2
    -- A.e. nonvanishing of the last coordinate on `Ω`:
    have hae_ne0 : ∀ᵐ w ∂(volume.restrict Ω), w (Fin.last d') ≠ 0 := by
      have hzero_meas : volume {w : Fin (d' + 1) → ℂ | w (Fin.last d') = 0} = 0 := by
        have hEq : {w : Fin (d' + 1) → ℂ | w (Fin.last d') = 0} =
            (splitLastMeasurableEquiv d') ⁻¹' (Set.univ ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
          ext w
          change w (Fin.last d') = 0 ↔
            ((splitLastMeasurableEquiv d') w).1 ∈ Set.univ ∧ ((splitLastMeasurableEquiv d') w).2 = 0
          simp only [Set.mem_univ, true_and]; rfl
        rw [hEq, (measurePreserving_splitLast d').measure_preimage
          (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.measure_singleton, mul_zero]
      exact ae_restrict_of_ae (ae_iff.mpr (by simpa using hzero_meas))
    -- Derivative formula for `F_ε(w) = log(|z|^{2n} + ε h₁(w))`:
    have hns_cd : ContDiff ℝ ∞ (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) := by
      have hEq : (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) =
          fun y ↦ (y (Fin.last d')).re * (y (Fin.last d')).re +
            (y (Fin.last d')).im * (y (Fin.last d')).im := funext fun y ↦ Complex.normSq_apply _
      rw [hEq]
      have hp : ContDiff ℝ ∞ (fun y : Fin (d' + 1) → ℂ ↦ y (Fin.last d')) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
          (Fin.last d')).restrictScalars ℝ).contDiff
      exact ((Complex.reCLM.contDiff.comp hp).mul (Complex.reCLM.contDiff.comp hp)).add
        ((Complex.imCLM.contDiff.comp hp).mul (Complex.imCLM.contDiff.comp hp))
    have hfderiv_ns : ∀ (w v : Fin (d' + 1) → ℂ),
        fderiv ℝ (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) w v =
          2 * ((w (Fin.last d')).re * (v (Fin.last d')).re +
            (w (Fin.last d')).im * (v (Fin.last d')).im) := fun w v ↦ by
      let pR : (Fin (d' + 1) → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
          (Fin.last d')).restrictScalars ℝ)
      let pI : (Fin (d' + 1) → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
          (Fin.last d')).restrictScalars ℝ)
      have hEq : (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) =
          fun y ↦ pR y * pR y + pI y * pI y := funext fun y ↦ Complex.normSq_apply _
      rw [hEq]
      have h1 := (pR.hasFDerivAt (x := w)).mul (pR.hasFDerivAt (x := w))
      have h2 := (pI.hasFDerivAt (x := w)).mul (pI.hasFDerivAt (x := w))
      have hpR : ∀ u, pR u = (u (Fin.last d')).re := fun _ ↦ rfl
      have hpI : ∀ u, pI u = (u (Fin.last d')).im := fun _ ↦ rfl
      change fderiv ℝ (⇑pR * ⇑pR + ⇑pI * ⇑pI) w v = _
      rw [(h1.add h2).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hpR, hpI]
      ring
    have hfderiv_Fε : ∀ {ε : ℝ} (hε : 0 < ε) {w : Fin (d' + 1) → ℂ} (hw : w ∈ Ω)
        (v : Fin (d' + 1) → ℂ),
        fderiv ℝ (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w v =
          ((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1) *
              (2 * ((w (Fin.last d')).re * (v (Fin.last d')).re +
                (w (Fin.last d')).im * (v (Fin.last d')).im)) +
            ε * fderiv ℝ h₁ w v) /
          (Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w) := by
      intro ε hε w hw v
      have hdiff_h : DifferentiableAt ℝ h₁ w :=
        (hh₁_cd.contDiffAt (hΩ_open.mem_nhds hw)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d')) ^ n)
          (((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1)) •
            fderiv ℝ (fun y ↦ Complex.normSq (y (Fin.last d'))) w) w := by
        simpa [nsmul_eq_mul] using ((hns_cd.differentiable (by simp) w).hasFDerivAt).pow n
      have h2 : HasFDerivAt (fun y ↦ Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)
          (((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1)) •
            fderiv ℝ (fun y ↦ Complex.normSq (y (Fin.last d'))) w + ε • fderiv ℝ h₁ w) w :=
        h1.add (hdiff_h.hasFDerivAt.const_mul ε)
      have hpos : 0 < Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w := by
        have : 0 ≤ Complex.normSq (w (Fin.last d')) ^ n :=
          pow_nonneg (Complex.normSq_nonneg _) n
        have : 0 < ε * h₁ w := mul_pos hε (hh₁_pos w hw)
        linarith
      rw [(h2.log hpos.ne').fderiv]
      simp only [smul_apply, add_apply, smul_eq_mul, hfderiv_ns w v, inv_mul_eq_div]
    have hfderiv_log : ∀ {w : Fin (d' + 1) → ℂ} (hw0 : w (Fin.last d') ≠ 0)
        (v : Fin (d' + 1) → ℂ),
        fderiv ℝ (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w v =
          ((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1) *
              (2 * ((w (Fin.last d')).re * (v (Fin.last d')).re +
                (w (Fin.last d')).im * (v (Fin.last d')).im))) /
          (Complex.normSq (w (Fin.last d')) ^ n) := by
      intro w hw0 v
      have h1 : HasFDerivAt (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d')) ^ n)
          (((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1)) •
            fderiv ℝ (fun y ↦ Complex.normSq (y (Fin.last d'))) w) w := by
        simpa [nsmul_eq_mul] using ((hns_cd.differentiable (by simp) w).hasFDerivAt).pow n
      have hpos : 0 < Complex.normSq (w (Fin.last d')) ^ n :=
        pow_pos (Complex.normSq_pos.mpr hw0) n
      rw [(h1.log hpos.ne').fderiv]
      simp only [smul_apply, smul_eq_mul, hfderiv_ns w v, inv_mul_eq_div]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hFε_cd : ContDiffOn ℝ ∞ (fun y ↦
          Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) Ω :=
        ((hns_cd.contDiffOn.pow n).add (hh₁_cd.const_smul ε)).log fun y hy ↦ by
          have hpos : 0 < Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y := by
            have : 0 ≤ Complex.normSq (y (Fin.last d')) ^ n :=
              pow_nonneg (Complex.normSq_nonneg _) n
            linarith [mul_pos hε (hh₁_pos y hy)]
          exact hpos.ne'
      exact ((ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ
        (stdRealBasis (d' + 1))).contDiff.comp_contDiffOn
          (castCLM.contDiff.comp_contDiffOn
            (((altWedgeCLM (d' + 1) 1 (2 * d' + 1)).contDiff.comp_contDiffOn
              (contDiffOn_localChernConn hΩ_open hFε_cd)).clm_apply
                hdη_cd.contDiffOn))).continuousOn.aestronglyMeasurable hΩ_open.measurableSet
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hae_ne0] with w hw hw0
      by_cases hwK : w ∈ K
      · have hlc_bd : ‖localChernConn (fun y ↦
            Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w‖ ≤
            (2 * (n : ℝ) * ‖w (Fin.last d')‖⁻¹ + M_h / h_min) / 4 := by
          refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          rw [localChernConn_apply, Complex.norm_real, Real.norm_eq_abs,
            hfderiv_Fε hε hw (Complex.I • v 0)]
          have hnorm_v0 : ‖v 0‖ = ∏ i : Fin 1, ‖v i‖ := by simp
          rw [← hnorm_v0]
          have hden_pos : 0 < Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w := by
            have : 0 ≤ Complex.normSq (w (Fin.last d')) ^ n :=
              pow_nonneg (Complex.normSq_nonneg _) n
            linarith [mul_pos hε (hh₁_pos w hw)]
          have hcs : |(w (Fin.last d')).re * ((Complex.I • v 0) (Fin.last d')).re +
              (w (Fin.last d')).im * ((Complex.I • v 0) (Fin.last d')).im| ≤
              ‖w (Fin.last d')‖ * ‖v 0‖ := by
            have h1 := Complex.abs_re_le_norm (starRingEnd ℂ (w (Fin.last d')) *
              ((Complex.I • v 0) (Fin.last d')))
            have hre : (starRingEnd ℂ (w (Fin.last d')) * ((Complex.I • v 0) (Fin.last d'))).re =
                (w (Fin.last d')).re * ((Complex.I • v 0) (Fin.last d')).re +
                (w (Fin.last d')).im * ((Complex.I • v 0) (Fin.last d')).im := by
              simp [Complex.mul_re]
            rw [hre, norm_mul, Complex.norm_conj] at h1
            have hIv : ‖(Complex.I • v 0) (Fin.last d')‖ ≤ ‖v 0‖ := by
              change ‖Complex.I * v 0 (Fin.last d')‖ ≤ ‖v 0‖
              rw [norm_mul, Complex.norm_I, one_mul]
              exact norm_le_pi_norm (v 0) (Fin.last d')
            exact h1.trans (mul_le_mul_of_nonneg_left hIv (norm_nonneg _))
          have ht1 : |(n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1) *
              (2 * ((w (Fin.last d')).re * ((Complex.I • v 0) (Fin.last d')).re +
                (w (Fin.last d')).im * ((Complex.I • v 0) (Fin.last d')).im))| /
              (Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w) ≤
              2 * (n : ℝ) * ‖w (Fin.last d')‖⁻¹ * ‖v 0‖ := by
            rcases n with _ | k
            · simp
            · have hz_pos : 0 < ‖w (Fin.last d')‖ := norm_pos_iff.mpr hw0
              have hns_nn : 0 ≤ Complex.normSq (w (Fin.last d')) := Complex.normSq_nonneg _
              have hns_eq : Complex.normSq (w (Fin.last d')) = ‖w (Fin.last d')‖ ^ 2 :=
                (Complex.sq_norm _).symm
              have hden_ge : Complex.normSq (w (Fin.last d')) ^ (k + 1) ≤
                  Complex.normSq (w (Fin.last d')) ^ (k + 1) + ε * h₁ w :=
                le_add_of_nonneg_right (mul_pos hε (hh₁_pos w hw)).le
              have hnum : |((k + 1 : ℕ) : ℝ) * Complex.normSq (w (Fin.last d')) ^ k *
                  (2 * ((w (Fin.last d')).re * ((Complex.I • v 0) (Fin.last d')).re +
                    (w (Fin.last d')).im * ((Complex.I • v 0) (Fin.last d')).im))| ≤
                  2 * ((k + 1 : ℕ) : ℝ) * Complex.normSq (w (Fin.last d')) ^ k *
                    (‖w (Fin.last d')‖ * ‖v 0‖) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
                  abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                have := mul_le_mul_of_nonneg_left hcs (by positivity :
                  0 ≤ ((k + 1 : ℕ) : ℝ) * Complex.normSq (w (Fin.last d')) ^ k * 2)
                linarith
              calc _ ≤ (2 * ((k + 1 : ℕ) : ℝ) * Complex.normSq (w (Fin.last d')) ^ k *
                      (‖w (Fin.last d')‖ * ‖v 0‖)) /
                    Complex.normSq (w (Fin.last d')) ^ (k + 1) :=
                  div_le_div₀ (by positivity) hnum (pow_pos (Complex.normSq_pos.mpr hw0) _) hden_ge
                _ = 2 * ((k + 1 : ℕ) : ℝ) * ‖w (Fin.last d')‖⁻¹ * ‖v 0‖ := by
                  rw [pow_succ, hns_eq]
                  have hne : ‖w (Fin.last d')‖ ≠ 0 := hz_pos.ne'
                  have hpne : (‖w (Fin.last d')‖ ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hne)
                  field_simp [hne, hpne]
          have ht2 : |ε * fderiv ℝ h₁ w (Complex.I • v 0)| /
              (Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w) ≤ (M_h / h_min) * ‖v 0‖ := by
            have hden_ge : ε * h_min ≤ Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w := by
              have h1 : 0 ≤ Complex.normSq (w (Fin.last d')) ^ n :=
                pow_nonneg (Complex.normSq_nonneg _) n
              have h2 : ε * h_min ≤ ε * h₁ w :=
                mul_le_mul_of_nonneg_left (hh_min_le w hwK) hε.le
              linarith
            have hnum : |ε * fderiv ℝ h₁ w (Complex.I • v 0)| ≤ ε * M_h * ‖v 0‖ := by
              rw [abs_mul, abs_of_pos hε]
              have h1 : |fderiv ℝ h₁ w (Complex.I • v 0)| ≤ ‖fderiv ℝ h₁ w‖ * ‖Complex.I • v 0‖ :=
                Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
              have h2 : ‖Complex.I • v 0‖ = ‖v 0‖ := by
                rw [norm_smul, Complex.norm_I, one_mul]
              rw [h2] at h1
              calc ε * |fderiv ℝ h₁ w (Complex.I • v 0)|
                  ≤ ε * (M_h * ‖v 0‖) := mul_le_mul_of_nonneg_left
                    (h1.trans (mul_le_mul_of_nonneg_right (hM_h_le w hwK) (norm_nonneg _))) hε.le
                _ = ε * M_h * ‖v 0‖ := by ring
            calc _ ≤ (ε * M_h * ‖v 0‖) / (ε * h_min) :=
                div_le_div₀ (by positivity) hnum (mul_pos hε hh_min_pos) hden_ge
              _ = (M_h / h_min) * ‖v 0‖ := by field_simp [hε.ne', hh_min_pos.ne']
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_div, abs_of_pos hden_pos]
          have htri := div_le_div_of_nonneg_right
            (abs_add_le
              ((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1) *
                (2 * ((w (Fin.last d')).re * ((Complex.I • v 0) (Fin.last d')).re +
                  (w (Fin.last d')).im * ((Complex.I • v 0) (Fin.last d')).im)))
              (ε * fderiv ℝ h₁ w (Complex.I • v 0))) hden_pos.le
          rw [add_div] at htri
          linarith
        let lc := localChernConn (fun y ↦
          Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w
        have hstep1 := (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ
          (stdRealBasis (d' + 1))).le_opNorm (castCLM (altWedge lc (extDeriv η w)))
        have hstep2 := castCLM.le_opNorm (altWedge lc (extDeriv η w))
        have hstep3 := ((altWedgeCLM (d' + 1) 1 (2 * d' + 1)) lc).le_opNorm (extDeriv η w)
        have hstep4 := (altWedgeCLM (d' + 1) 1 (2 * d' + 1)).le_opNorm lc
        calc ‖(altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
                (altWedge lc (extDeriv η w))) (stdRealBasis (d' + 1))‖
            ≤ ‖ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ (stdRealBasis (d' + 1))‖ *
              (‖castCLM‖ *
                ((‖altWedgeCLM (d' + 1) 1 (2 * d' + 1)‖ * ‖lc‖) * ‖extDeriv η w‖)) :=
              hstep1.trans (mul_le_mul_of_nonneg_left
                (hstep2.trans (mul_le_mul_of_nonneg_left
                  (hstep3.trans (mul_le_mul_of_nonneg_right hstep4 (norm_nonneg _)))
                  (norm_nonneg _)))
                (norm_nonneg _))
          _ = C_op * ‖lc‖ * ‖extDeriv η w‖ := by dsimp only [C_op]; ring
          _ ≤ bound w := by
              dsimp only [bound]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hlc_bd hC_op_nn)
                (hM_η_le w hwK) (norm_nonneg _) (by positivity)
      · have hev : η =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hwK] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [hev.extDeriv_eq, extDeriv_zero_fun]
        have h0 : (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge (localChernConn (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w) 0))
            (stdRealBasis (d' + 1)) = 0 := by
          change (altDomCast _ ((altWedgeCLM (d' + 1) 1 (2 * d' + 1)) _ 0)) _ = 0; simp
        rw [h0, norm_zero]; dsimp only [bound]; positivity
    · filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hae_ne0] with w hw hw0
      have hite : (if w (Fin.last d') ≠ 0 then
          localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w
        else 0) = localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w := by
        split_ifs
        rfl
      rw [hite]
      have hlc_tend : Filter.Tendsto
          (fun ε : ℝ ↦ localChernConn (fun y ↦
            Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w)
          (𝓝[>] 0)
          (𝓝 (localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w)) := by
        let rotI : (Fin (d' + 1) → ℂ) →L[ℝ] (Fin (d' + 1) → ℂ) :=
          (Complex.I • ContinuousLinearMap.id ℂ (Fin (d' + 1) → ℂ)).restrictScalars ℝ
        let T : ((Fin (d' + 1) → ℂ) →L[ℝ] ℝ) →L[ℝ] ((Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun L ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin (d' + 1) → ℂ) ℂ
                (0 : Fin 1) ((-((1 : ℝ) / 4) : ℝ) • (Complex.ofRealCLM.comp (L.comp rotI)))
              map_add' := fun L₁ L₂ ↦ by ext v; simp
              map_smul' := fun c L ↦ by ext v; simp; ring }
        have hlc_T : ∀ φ : (Fin (d' + 1) → ℂ) → ℝ, localChernConn φ w = T (fderiv ℝ φ w) :=
          fun φ ↦ by ext v; rfl
        rw [hlc_T]
        have hfd_tend : Filter.Tendsto
            (fun ε : ℝ ↦ fderiv ℝ (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h₁ y)) w)
            (𝓝[>] 0)
            (𝓝 (fderiv ℝ (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w)) := by
          let L0 : (Fin (d' + 1) → ℂ) →L[ℝ] ℝ :=
            ((n : ℝ) * Complex.normSq (w (Fin.last d')) ^ (n - 1)) •
              fderiv ℝ (fun y ↦ Complex.normSq (y (Fin.last d'))) w
          let den : ℝ → ℝ := fun ε ↦ Complex.normSq (w (Fin.last d')) ^ n + ε * h₁ w
          have hden0 : den 0 ≠ 0 := by
            dsimp only [den]; rw [zero_mul, add_zero]
            exact (pow_pos (Complex.normSq_pos.mpr hw0) n).ne'
          have hden_tend : Filter.Tendsto den (𝓝[>] 0) (𝓝 (den 0)) :=
            ((continuous_const.add
              (continuous_id.mul continuous_const)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          have hnum_tend : Filter.Tendsto (fun ε : ℝ ↦ L0 + ε • fderiv ℝ h₁ w)
              (𝓝[>] 0) (𝓝 L0) := by
            have h0 : L0 + (0 : ℝ) • fderiv ℝ h₁ w = L0 := by simp
            conv_rhs => rw [← h0]
            exact tendsto_const_nhds.add
              ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
          have hcomb := (hden_tend.inv₀ hden0).smul hnum_tend
          have hlim0 : (den 0)⁻¹ • L0 =
              fderiv ℝ (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w := by
            ext v
            rw [hfderiv_log hw0 v]
            simp only [smul_apply, smul_eq_mul, L0, den, zero_mul, add_zero, hfderiv_ns w v]
            ring
          rw [hlim0] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          ext v
          rw [hfderiv_Fε hε hw v]
          simp only [smul_apply, add_apply, smul_eq_mul, L0, den, hfderiv_ns w v]
          ring
        exact ((T.continuous.tendsto _).comp hfd_tend).congr fun _ ↦ (hlc_T _).symm
      have hcont_ev : Continuous (fun A : (Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦
          (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge A (extDeriv η w))) (stdRealBasis (d' + 1))) :=
        (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ
          (stdRealBasis (d' + 1))).continuous.comp
          (castCLM.continuous.comp
            ((ContinuousLinearMap.apply ℝ _ (extDeriv η w)).continuous.comp
              (altWedgeCLM (d' + 1) 1 (2 * d' + 1)).continuous))
      exact (hcont_ev.tendsto _).comp hlc_tend
  -- Helper: `Fin.snoc` is jointly continuous in `(w', z)`:
  have hsnoc_cont : Continuous (fun p : (Fin d' → ℂ) × ℂ ↦
      Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2) :=
    continuous_pi fun k ↦ by
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · have hEq : (fun p : (Fin d' → ℂ) × ℂ ↦
            Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2 (Fin.last d')) = Prod.snd :=
          funext fun p ↦ by simp [Fin.snoc_last]
        rw [hEq]; exact continuous_snd
      · have hEq : (fun p : (Fin d' → ℂ) × ℂ ↦
            Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2 k'.castSucc) = fun p ↦ p.1 k' :=
          funext fun p ↦ by simp [Fin.snoc_castSucc]
        rw [hEq]; exact (continuous_apply k').comp continuous_fst
  -- Now split `n = 0` vs `1 ≤ n`:
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- Case `n = 0`: `log(1 + ε h(w)) → log 1 = 0`, so the DCT limit is `0`!
    have hT := hDCT_common h hh_cd hh_pos
    have h0_eq : (∫ w in Ω,
        (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
          (altWedge
            (if w (Fin.last d') ≠ 0 then
              localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ 0)) w
            else 0)
            (extDeriv η w)))
          (stdRealBasis (d' + 1))) = 0 := by
      have hfun0 : ∀ w : Fin (d' + 1) → ℂ,
          (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge
              (if w (Fin.last d') ≠ 0 then
                localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ 0)) w
              else 0)
              (extDeriv η w)))
            (stdRealBasis (d' + 1)) = 0 := fun w ↦ by
        have hlc0 : (if w (Fin.last d') ≠ 0 then
            localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ 0)) w
          else 0) = 0 := by
          split_ifs
          · simp only [pow_zero, Real.log_one]
            ext v; simp [localChernConn_apply]
          · rfl
        rw [hlc0]
        change (altDomCast _ ((altWedgeCLM (d' + 1) 1 (2 * d' + 1)) 0 (extDeriv η w))) _ = 0
        simp
      simp only [hfun0, integral_zero]
    rw [h0_eq] at hT
    simp only [Nat.cast_zero, zero_mul]
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hF_cd : ContDiffOn ℝ ∞ (fun y ↦
        Real.log (Complex.normSq (y (Fin.last d')) ^ 0 + ε * h y)) Ω :=
      (contDiffOn_const.add (hh_cd.const_smul ε)).log fun y hy ↦ by
        have hpos : 0 < Complex.normSq (y (Fin.last d')) ^ 0 + ε * h y := by
          simp only [pow_zero]; linarith [mul_pos hε (hh_pos y hy)]
        exact hpos.ne'
    exact (hIBP _ hF_cd).symm
  · -- Case `1 ≤ n`: compare `h` with constant `1` via `hDCT_common` + approximate identity!
    have hT_h := hDCT_common h hh_cd hh_pos
    have hT_1 := hDCT_common (fun _ ↦ 1) contDiffOn_const (fun _ _ ↦ zero_lt_one)
    -- Pure-radial limit (`h₁ = 1`) via Fubini + `tendsto_integral_poincareLelongKernel_mul`:
    let g : ℂ → ℂ := fun z ↦
      ∫ w' in Metric.ball (0 : Fin d' → ℂ) r₁,
        η (Fin.snoc (α := fun _ ↦ ℂ) w' z)
          (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)
    have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) r₂) := by
      obtain ⟨Mη, hMη⟩ := (hK_comp.image_of_continuousOn
        (hη_cd.continuous.continuousOn.mono hK_sub).norm).isBounded.subset_closedBall 0
      let B_η : ℝ := (max Mη 0) *
        ∏ i : Fin (2 * d'), ‖Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0‖
      intro z₀ _
      refine (MeasureTheory.continuousAt_of_dominated
        (bound := fun _ ↦ B_η) ?_ ?_ ?_ ?_).continuousWithinAt
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        have hc : Continuous (fun w' : Fin d' → ℂ ↦
            η (Fin.snoc (α := fun _ ↦ ℂ) w' z)
              (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)) :=
          (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ _).continuous.comp
            (hη_cd.continuous.comp (hsnoc_cont.comp (continuous_id.prodMk continuous_const)))
        exact hc.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun w' ↦ ?_
        by_cases hm : Fin.snoc (α := fun _ ↦ ℂ) w' z ∈ K
        · have h1 := hMη ⟨_, hm, rfl⟩
          simp only [Metric.mem_closedBall, dist_zero_right,
            Real.norm_of_nonneg (norm_nonneg _)] at h1
          exact ((η _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (by positivity))
        · rw [image_eq_zero_of_notMem_tsupport hm]; change ‖(0 : ℂ)‖ ≤ B_η
          rw [norm_zero]; dsimp only [B_η]; positivity
      · exact integrableOn_const (hs := measure_ball_lt_top.ne)
      · refine Filter.Eventually.of_forall fun w' ↦ ?_
        have hc : Continuous (fun z : ℂ ↦
            η (Fin.snoc (α := fun _ ↦ ℂ) w' z)
              (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)) :=
          (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ _).continuous.comp
            (hη_cd.continuous.comp (hsnoc_cont.comp (continuous_const.prodMk continuous_id)))
        exact hc.continuousAt
    have hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball (0 : ℂ) r₂, ‖g z‖ ≤ M := by
      obtain ⟨Mη, hMη⟩ := (hK_comp.image_of_continuousOn
        (hη_cd.continuous.continuousOn.mono hK_sub).norm).isBounded.subset_closedBall 0
      let B_η : ℝ := (max Mη 0) *
        ∏ i : Fin (2 * d'), ‖Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0‖
      refine ⟨B_η * (volume (Metric.ball (0 : Fin d' → ℂ) r₁)).toReal, by positivity, fun z _ ↦ ?_⟩
      calc ‖g z‖ ≤ ∫ w' in Metric.ball (0 : Fin d' → ℂ) r₁,
              ‖η (Fin.snoc (α := fun _ ↦ ℂ) w' z)
                (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _w' in Metric.ball (0 : Fin d' → ℂ) r₁, B_η := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
              Metric.isOpen_ball.measurableSet fun w' _ ↦ ?_
            · have hc : Continuous (fun w' : Fin d' → ℂ ↦
                  ‖η (Fin.snoc (α := fun _ ↦ ℂ) w' z)
                    (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)‖) :=
                continuous_norm.comp
                  ((ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ _).continuous.comp
                    (hη_cd.continuous.comp
                      (hsnoc_cont.comp (continuous_id.prodMk continuous_const))))
              exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₁)).mono_set
                Metric.ball_subset_closedBall
            · by_cases hm : Fin.snoc (α := fun _ ↦ ℂ) w' z ∈ K
              · have h1 := hMη ⟨_, hm, rfl⟩
                simp only [Metric.mem_closedBall, dist_zero_right,
                  Real.norm_of_nonneg (norm_nonneg _)] at h1
                exact ((η _).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (by positivity))
              · rw [image_eq_zero_of_notMem_tsupport hm]; change ‖(0 : ℂ)‖ ≤ B_η
                rw [norm_zero]; dsimp only [B_η]; positivity
        _ = B_η * (volume (Metric.ball (0 : Fin d' → ℂ) r₁)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have hrad_tend := tendsto_integral_poincareLelongKernel_mul hn_pos hr₂ hg_cont hg_bdd
    -- Identify the pure-radial integral on `Ω` with `∫_{B(r₂)} K_ε(‖z‖) * g(z) dz`!
    have hrad_eq : ∀ {ε : ℝ} (hε : 0 < ε),
        (∫ w in Ω,
          (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
            (altWedge (extDeriv (localChernConn (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * 1))) w) (η w)))
            (stdRealBasis (d' + 1))) =
        ∫ z in Metric.ball (0 : ℂ) r₂, (poincareLelongKernel n ε ‖z‖ : ℂ) * g z := by
      intro ε hε
      simp only [mul_one]
      have hpt : ∀ w : Fin (d' + 1) → ℂ,
          (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
            (altWedge (extDeriv (localChernConn (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε))) w) (η w)))
            (stdRealBasis (d' + 1)) =
          (poincareLelongKernel n ε ‖w (Fin.last d')‖ : ℂ) *
            η w (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0) := fun w ↦ by
        obtain ⟨hvan, hval⟩ := extDeriv_localChernConn_radialLogPow hn_pos hε w
        rw [altWedge_lastCoordTwoForm_stdRealBasis _ hvan (η w), hval]
      simp_rw [hpt]
      rw [hΩ_eq]
      have hmp := (measurePreserving_splitLast d').symm
      rw [← hmp.setIntegral_preimage_emb (splitLastMeasurableEquiv d').symm.measurableEmbedding]
      have hpre : (splitLastMeasurableEquiv d').symm ⁻¹' ((splitLastMeasurableEquiv d') ⁻¹'
          (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂)) =
          Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂ := by ext p; simp
      rw [hpre]
      have hEqp : (fun p : (Fin d' → ℂ) × ℂ ↦
          (poincareLelongKernel n ε ‖(splitLastMeasurableEquiv d').symm p (Fin.last d')‖ : ℂ) *
            η ((splitLastMeasurableEquiv d').symm p)
              (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)) =
          fun p ↦ (poincareLelongKernel n ε ‖p.2‖ : ℂ) *
            η (Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2)
              (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0) := by
        funext p; rw [splitLastMeasurableEquiv_symm_apply, Fin.snoc_last]
      rw [hEqp]
      have hint_prod : IntegrableOn (fun p : (Fin d' → ℂ) × ℂ ↦
          (poincareLelongKernel n ε ‖p.2‖ : ℂ) *
            η (Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2)
              (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0))
          (Metric.ball 0 r₁ ×ˢ Metric.ball 0 r₂) volume := by
        have hc : Continuous (fun p : (Fin d' → ℂ) × ℂ ↦
            (poincareLelongKernel n ε ‖p.2‖ : ℂ) *
              η (Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2)
                (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)) := by
          have hK : Continuous (fun z : ℂ ↦ poincareLelongKernel n ε ‖z‖) := by
            dsimp only [poincareLelongKernel]
            refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
            have : 0 < (‖z‖ ^ 2) ^ n + ε := by linarith [pow_nonneg (sq_nonneg ‖z‖) n]
            exact (pow_pos this 2).ne'
          refine (Complex.continuous_ofReal.comp (hK.comp continuous_snd)).mul ?_
          exact (ContinuousAlternatingMap.apply ℝ (Fin (d' + 1) → ℂ) ℂ _).continuous.comp
            (hη_cd.continuous.comp hsnoc_cont)
        exact (hc.continuousOn.integrableOn_compact
          ((isCompact_closedBall 0 r₁).prod (isCompact_closedBall 0 r₂))).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_symm _ (by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod)]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
      dsimp only
      rw [integral_const_mul]
    -- Both `hT_h` and `hT_1` converge to the same DCT limit, and `hT_1` converges to `n π g(0)`!
    have hT_1_lhs : Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w in Ω,
          (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
            (altWedge (extDeriv (localChernConn (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * 1))) w) (η w)))
            (stdRealBasis (d' + 1)))
        (𝓝[>] 0)
        (𝓝 (∫ w in Ω,
          (altDomCast (by omega : 1 + (2 * d' + 1) = 2 * (d' + 1))
            (altWedge
              (if w (Fin.last d') ≠ 0 then
                localChernConn (fun y ↦ Real.log (Complex.normSq (y (Fin.last d')) ^ n)) w
              else 0)
              (extDeriv η w)))
            (stdRealBasis (d' + 1)))) := by
      refine hT_1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hF1_cd : ContDiffOn ℝ ∞ (fun y ↦
          Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * 1)) Ω := by
        have hns : ContDiff ℝ ∞ (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) := by
          have hEq : (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) =
              fun y ↦ (y (Fin.last d')).re * (y (Fin.last d')).re +
                (y (Fin.last d')).im * (y (Fin.last d')).im := funext fun y ↦ Complex.normSq_apply _
          rw [hEq]
          have hp : ContDiff ℝ ∞ (fun y : Fin (d' + 1) → ℂ ↦ y (Fin.last d')) :=
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
              (Fin.last d')).restrictScalars ℝ).contDiff
          exact ((Complex.reCLM.contDiff.comp hp).mul (Complex.reCLM.contDiff.comp hp)).add
            ((Complex.imCLM.contDiff.comp hp).mul (Complex.imCLM.contDiff.comp hp))
        exact ((hns.contDiffOn.pow n).add contDiffOn_const).log fun y _ ↦ by
          have h1 : 0 < Complex.normSq (y (Fin.last d')) ^ n + ε * 1 := by
            have : 0 ≤ Complex.normSq (y (Fin.last d')) ^ n :=
              pow_nonneg (Complex.normSq_nonneg _) n
            linarith
          exact h1.ne'
      exact (hIBP _ hF1_cd).symm
    have hT_1_rad : Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w in Ω,
          (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
            (altWedge (extDeriv (localChernConn (fun y ↦
              Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * 1))) w) (η w)))
            (stdRealBasis (d' + 1)))
        (𝓝[>] 0) (𝓝 (((n : ℂ) * (Real.pi : ℂ)) * g 0)) := by
      refine hrad_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hrad_eq hε).symm
    have hlim_eq := tendsto_nhds_unique hT_1_lhs hT_1_rad
    rw [hlim_eq] at hT_h
    refine hT_h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hFh_cd : ContDiffOn ℝ ∞ (fun y ↦
        Real.log (Complex.normSq (y (Fin.last d')) ^ n + ε * h y)) Ω := by
      have hns : ContDiff ℝ ∞ (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) := by
        have hEq : (fun y : Fin (d' + 1) → ℂ ↦ Complex.normSq (y (Fin.last d'))) =
            fun y ↦ (y (Fin.last d')).re * (y (Fin.last d')).re +
              (y (Fin.last d')).im * (y (Fin.last d')).im := funext fun y ↦ Complex.normSq_apply _
        rw [hEq]
        have hp : ContDiff ℝ ∞ (fun y : Fin (d' + 1) → ℂ ↦ y (Fin.last d')) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
            (Fin.last d')).restrictScalars ℝ).contDiff
        exact ((Complex.reCLM.contDiff.comp hp).mul (Complex.reCLM.contDiff.comp hp)).add
          ((Complex.imCLM.contDiff.comp hp).mul (Complex.imCLM.contDiff.comp hp))
      exact ((hns.contDiffOn.pow n).add (hh_cd.const_smul ε)).log fun y hy ↦ by
        have h1 : 0 < Complex.normSq (y (Fin.last d')) ^ n + ε * h y := by
          have : 0 ≤ Complex.normSq (y (Fin.last d')) ^ n :=
            pow_nonneg (Complex.normSq_nonneg _) n
          linarith [mul_pos hε (hh_pos y hy)]
        exact h1.ne'
    exact (hIBP _ hFh_cd).symm

end EuclideanPoincareLelong

-- === SECTION 5: Holomorphic Factorization Along a Hypersurface ===

section HolomorphicFactorization

/-- Helper: `Fin.snoc` as a `ℂ`-continuous linear map in `(w', z) ∈ (Fin d' → ℂ) × ℂ`. -/
private def snocCLM (d' : ℕ) : ((Fin d' → ℂ) × ℂ) →L[ℂ] (Fin (d' + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ ℂ) p.1 p.2
      map_add' := fun p q ↦ by
        funext k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun c p ↦ by
        funext k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }

/-- **Holomorphic Factorization Along `{z_{d'} = 0}`**
(`exists_holomorphic_factorization_lastCoord`):
Given a holomorphic function `f` on a product of open balls
`Ω = B_{d'}(0, r₁) × B_1(0, r₂) ⊆ ℂ^{d'+1}` that does not vanish anywhere on `Ω \ {z_{d'} = 0}`,
there exist a unique multiplicity `n : ℕ` and a `C^∞` nonvanishing function `u : ℂ^{d'+1} → ℂ`
on `Ω` such that `f w = (w (Fin.last d')) ^ n * u w` for all `w ∈ Ω`. -/
private theorem exists_holomorphic_factorization_lastCoord {d' : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (Ω : Set (Fin (d' + 1) → ℂ))
    (hΩ_eq : Ω = (splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂))
    (f : (Fin (d' + 1) → ℂ) → ℂ)
    (hf_hol : ContDiffOn ℂ ∞ f Ω)
    (hf_ne : ∀ w ∈ Ω, w (Fin.last d') ≠ 0 → f w ≠ 0) :
    ∃ (n : ℕ) (u : (Fin (d' + 1) → ℂ) → ℂ),
      ContDiffOn ℝ ∞ u Ω ∧ (∀ w ∈ Ω, u w ≠ 0) ∧
      (∀ w ∈ Ω, f w = (w (Fin.last d')) ^ n * u w) := by
  classical
  have hsnoc_mem : ∀ {w' : Fin d' → ℂ} {z : ℂ},
      w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁ → z ∈ Metric.ball (0 : ℂ) r₂ →
      Fin.snoc (α := fun _ ↦ ℂ) w' z ∈ Ω := fun {w' z} hw' hz ↦ by
    rw [hΩ_eq, Set.mem_preimage]
    have h1 : splitLastMeasurableEquiv d' (Fin.snoc (α := fun _ ↦ ℂ) w' z) = (w', z) := by
      rw [← splitLastMeasurableEquiv_symm_apply d' (w', z), MeasurableEquiv.apply_symm_apply]
    rw [h1]; exact ⟨hw', hz⟩
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    have hEq_sp : (splitLastMeasurableEquiv d' : (Fin (d' + 1) → ℂ) → (Fin d' → ℂ) × ℂ) =
        fun x ↦ (fun k : Fin d' ↦ x k.castSucc, x (Fin.last d')) := by
      funext x
      apply Prod.ext
      · funext k
        change x ((Fin.last d').succAbove k) = x k.castSucc
        rw [Fin.succAbove_last]
      · rfl
    have hcont : Continuous (splitLastMeasurableEquiv d') := by
      rw [hEq_sp]
      exact (continuous_pi fun k : Fin d' ↦ continuous_apply k.castSucc).prodMk
        (continuous_apply (Fin.last d'))
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hcont
  -- Step 1: For fixed `w' ∈ B(0, r₁)`, 1D factorization gives `m(w')` and `u_{w'}` on `B(0, r₂)`.
  have hslice_an : ∀ w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁,
      AnalyticOnNhd ℂ (fun z : ℂ ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z)) (Metric.ball 0 r₂) := by
    intro w' hw'
    have hmap : ContDiff ℂ ∞ (fun z : ℂ ↦ Fin.snoc (α := fun _ ↦ ℂ) w' z) :=
      (snocCLM d').contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hcd : ContDiffOn ℂ ∞ (fun z : ℂ ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z))
        (Metric.ball (0 : ℂ) r₂) :=
      hf_hol.comp hmap.contDiffOn fun z hz ↦ hsnoc_mem hw' hz
    exact (hcd.differentiableOn (by simp)).analyticOnNhd Metric.isOpen_ball
  have hex_slice : ∀ w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁,
      ∃ (m : ℕ) (u₁ : ℂ → ℂ), AnalyticOnNhd ℂ u₁ (Metric.ball 0 r₂) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₂, u₁ z ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₂, f (Fin.snoc (α := fun _ ↦ ℂ) w' z) = z ^ m * u₁ z) := by
    intro w' hw'
    let g : ℂ → ℂ := fun z ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z)
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 r₂) := hslice_an w' hw'
    have hg_not_zero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
      intro hev
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      let z₁ : ℂ := ((min (r₂ / 2) (δ / 2) : ℝ) : ℂ)
      have hz₁_pos : 0 < min (r₂ / 2) (δ / 2) := lt_min (half_pos hr₂) (half_pos hδ_pos)
      have hz₁_ne : z₁ ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁_pos.ne'
      have hz₁_norm : ‖z₁‖ = min (r₂ / 2) (δ / 2) := by
        simp [z₁, Complex.norm_real, abs_of_pos hz₁_pos]
      have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) r₂ := by
        rw [mem_ball_zero_iff, hz₁_norm]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₂)
      have hz₁_δ : dist z₁ 0 < δ := by
        rw [dist_zero_right, hz₁_norm]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have h0 : g z₁ = 0 := hδ hz₁_δ
      have hne : g z₁ ≠ 0 := by
        refine hf_ne (Fin.snoc (α := fun _ ↦ ℂ) w' z₁) (hsnoc_mem hw' hz₁_ball) ?_
        simpa [Fin.snoc_last] using hz₁_ne
      exact hne h0
    obtain ⟨m, u0, hu0_an, hu0_ne, hu0_ev⟩ :=
      (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff
        (hg_an 0 (Metric.mem_ball_self hr₂))).mpr hg_not_zero
    let u₁ : ℂ → ℂ := fun z ↦ if z = 0 then u0 0 else g z / z ^ m
    have hu₁_eq0 : u₁ =ᶠ[𝓝 (0 : ℂ)] u0 := by
      filter_upwards [hu0_ev] with z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [u₁]
      · simp only [u₁, hz0, ↓reduceIte, sub_zero, smul_eq_mul] at hz ⊢
        rw [hz, mul_div_cancel_left₀ _ (pow_ne_zero m hz0)]
    refine ⟨m, u₁, ?_, ?_, ?_⟩
    · intro z hz
      by_cases hz0 : z = 0
      · subst hz0; exact hu0_an.congr hu₁_eq0.symm
      · have hne_nhds : ∀ᶠ ζ in 𝓝 z, ζ ≠ 0 := isOpen_ne.mem_nhds hz0
        have hdiv : AnalyticAt ℂ (fun ζ ↦ g ζ / ζ ^ m) z :=
          (hg_an z hz).div (analyticAt_id.pow m) (pow_ne_zero m hz0)
        refine hdiv.congr ?_
        filter_upwards [hne_nhds] with ζ hζ; simp [u₁, hζ]
    · intro z hz
      by_cases hz0 : z = 0
      · subst hz0; simpa [u₁] using hu0_ne
      · simp only [u₁, hz0, ↓reduceIte]
        have hne : g z ≠ 0 := by
          refine hf_ne (Fin.snoc (α := fun _ ↦ ℂ) w' z) (hsnoc_mem hw' hz) ?_
          simpa [Fin.snoc_last] using hz0
        exact div_ne_zero hne (pow_ne_zero m hz0)
    · intro z hz
      by_cases hz0 : z = 0
      · subst hz0
        have h0 := hu0_ev.self_of_nhds
        simp only [sub_zero, smul_eq_mul] at h0
        simpa [u₁] using h0
      · simp only [u₁, hz0, ↓reduceIte]
        exact (mul_div_cancel₀ (g z) (pow_ne_zero m hz0)).symm
  -- Step 2: Argument principle on `|ζ| = r₂ / 2` proves `m(w')` is constant on `B(0, r₁)`!
  let ρ₀ : ℝ := r₂ / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos hr₂
  have hρ₀_lt : ρ₀ < r₂ := half_lt_self hr₂
  let wind : (Fin d' → ℂ) → ℂ := fun w' ↦
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C((0 : ℂ), ρ₀),
        deriv (fun z : ℂ ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z)) ζ /
          f (Fin.snoc (α := fun _ ↦ ℂ) w' ζ)
  have hwind_eq : ∀ w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁,
      ∀ (m : ℕ) (u₁ : ℂ → ℂ), AnalyticOnNhd ℂ u₁ (Metric.ball 0 r₂) →
        (∀ z ∈ Metric.ball (0 : ℂ) r₂, u₁ z ≠ 0) →
        (∀ z ∈ Metric.ball (0 : ℂ) r₂, f (Fin.snoc (α := fun _ ↦ ℂ) w' z) = z ^ m * u₁ z) →
      wind w' = (m : ℂ) := by
    intro w' _ m u₁ hu₁_an hu₁_ne hfac
    have hcl_sub : Metric.closedBall (0 : ℂ) ρ₀ ⊆ Metric.ball (0 : ℂ) r₂ :=
      Metric.closedBall_subset_ball hρ₀_lt
    have hball_sub : Metric.ball (0 : ℂ) ρ₀ ⊆ Metric.ball (0 : ℂ) r₂ :=
      Metric.ball_subset_ball hρ₀_lt.le
    have hlog_eq : Set.EqOn
        (fun ζ : ℂ ↦ deriv (fun z : ℂ ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z)) ζ /
          f (Fin.snoc (α := fun _ ↦ ℂ) w' ζ))
        (fun ζ : ℂ ↦ (m : ℂ) * (ζ - 0)⁻¹ + deriv u₁ ζ / u₁ ζ)
        (Metric.sphere (0 : ℂ) ρ₀) := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; linarith
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) r₂ := hcl_sub (Metric.sphere_subset_closedBall hζ)
      have hev : (fun z : ℂ ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z)) =ᶠ[𝓝 ζ]
          fun z ↦ z ^ m * u₁ z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hζ_ball] with z hz
        exact hfac z hz
      have hdu₁ : HasDerivAt u₁ (deriv u₁ ζ) ζ :=
        (hu₁_an ζ hζ_ball).differentiableAt.hasDerivAt
      have hprod : HasDerivAt (fun z : ℂ ↦ z ^ m * u₁ z)
          (((m : ℂ) * ζ ^ (m - 1)) * u₁ ζ + ζ ^ m * deriv u₁ ζ) ζ :=
        (hasDerivAt_pow m ζ).mul hdu₁
      dsimp only
      rw [hev.deriv_eq, hprod.deriv, hfac ζ hζ_ball, sub_zero]
      have hu_ne : u₁ ζ ≠ 0 := hu₁_ne ζ hζ_ball
      have hpow_ne : ζ ^ m ≠ 0 := pow_ne_zero m hζ_ne
      rcases m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        have hpk_ne : ζ ^ k ≠ 0 := pow_ne_zero k hζ_ne
        field_simp [hζ_ne, hpk_ne, hu_ne]
    have hu_hol : DiffContOnCl ℂ (fun ζ ↦ deriv u₁ ζ / u₁ ζ) (Metric.ball (0 : ℂ) ρ₀) := by
      have hcd : AnalyticOnNhd ℂ (fun ζ ↦ deriv u₁ ζ / u₁ ζ) (Metric.ball (0 : ℂ) r₂) :=
        fun ζ hζ ↦ (hu₁_an.deriv ζ hζ).div (hu₁_an ζ hζ) (hu₁_ne ζ hζ)
      refine ⟨fun ζ hζ ↦ (hcd ζ (hball_sub hζ)).differentiableAt.differentiableWithinAt, ?_⟩
      rw [closure_ball 0 hρ₀_pos.ne']
      exact hcd.continuousOn.mono hcl_sub
    have hu_int : CircleIntegrable (fun ζ ↦ deriv u₁ ζ / u₁ ζ) 0 ρ₀ :=
      (hu_hol.continuousOn_ball.mono Metric.sphere_subset_closedBall).circleIntegrable hρ₀_pos.le
    have hinv_int : CircleIntegrable (fun ζ : ℂ ↦ (m : ℂ) * (ζ - 0)⁻¹) 0 ρ₀ := by
      have hc : ContinuousOn (fun ζ : ℂ ↦ (m : ℂ) * (ζ - 0)⁻¹) (Metric.sphere (0 : ℂ) ρ₀) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ by
          have h1 : ‖ζ‖ = ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
          change ζ - 0 ≠ 0; rw [sub_zero]; intro h0; rw [h0, norm_zero] at h1; linarith)
      exact hc.circleIntegrable hρ₀_pos.le
    dsimp only [wind]
    rw [circleIntegral.integral_congr hρ₀_pos.le hlog_eq,
      circleIntegral.integral_add hinv_int hu_int,
      hu_hol.circleIntegral_eq_zero hρ₀_pos.le, add_zero,
      circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hρ₀_pos)]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [h2pi]
  -- Continuity of `wind` on `B(0, r₁)` via `ContDiffOn.parametric_integral`:
  have hwind_cont : ContinuousOn wind (Metric.ball (0 : Fin d' → ℂ) r₁) := by
    let eLast : Fin (d' + 1) → ℂ := Pi.single (Fin.last d') (1 : ℂ)
    let G : (Fin d' → ℂ) → ℝ → ℂ := fun w' θ ↦
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ((circleMap 0 ρ₀ θ * Complex.I) *
          (fderiv ℂ f (Fin.snoc (α := fun _ ↦ ℂ) w' (circleMap 0 ρ₀ θ)) eLast *
            (f (Fin.snoc (α := fun _ ↦ ℂ) w' (circleMap 0 ρ₀ θ)))⁻¹))
    have hG_cd : ContDiffOn ℝ ∞ G.uncurry
        (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      have hcmap : ContDiff ℝ ∞ (fun p : (Fin d' → ℂ) × ℝ ↦ circleMap 0 ρ₀ p.2) := by
        have h1 : (fun p : (Fin d' → ℂ) × ℝ ↦ circleMap 0 ρ₀ p.2) =
            fun p ↦ (0 : ℂ) + (ρ₀ : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := rfl
        rw [h1]
        exact contDiff_const.add (contDiff_const.mul
          (Complex.contDiff_exp.comp
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
      have hsnoc_p : ContDiff ℝ ∞ (fun p : (Fin d' → ℂ) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℂ) p.1 (circleMap 0 ρ₀ p.2)) :=
        ((snocCLM d').restrictScalars ℝ).contDiff.comp (contDiff_fst.prodMk hcmap)
      have hmaps : Set.MapsTo (fun p : (Fin d' → ℂ) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℂ) p.1 (circleMap 0 ρ₀ p.2))
          (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) Ω := fun p hp ↦ by
        refine hsnoc_mem hp.1 ?_
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ₀_pos]; exact hρ₀_lt
      have hf_fd : ContDiffOn ℂ ∞ (fderiv ℂ f) Ω :=
        (hf_hol.fderivWithin hΩ_open.uniqueDiffOn (m := ∞) (by simp)).congr fun w hw ↦
          (fderivWithin_of_isOpen hΩ_open hw).symm
      have hnum : ContDiffOn ℝ ∞ (fun p : (Fin d' → ℂ) × ℝ ↦
          fderiv ℂ f (Fin.snoc (α := fun _ ↦ ℂ) p.1 (circleMap 0 ρ₀ p.2)) eLast)
          (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        ((ContinuousLinearMap.apply ℂ ℂ eLast).restrictScalars ℝ).contDiff.comp_contDiffOn
          ((hf_fd.restrict_scalars ℝ).comp hsnoc_p.contDiffOn hmaps)
      have hden : ContDiffOn ℝ ∞ (fun p : (Fin d' → ℂ) × ℝ ↦
          f (Fin.snoc (α := fun _ ↦ ℂ) p.1 (circleMap 0 ρ₀ p.2)))
          (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        (hf_hol.restrict_scalars ℝ).comp hsnoc_p.contDiffOn hmaps
      have hden_ne : ∀ p ∈ Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
          f (Fin.snoc (α := fun _ ↦ ℂ) p.1 (circleMap 0 ρ₀ p.2)) ≠ 0 := fun p hp ↦ by
        refine hf_ne _ (hmaps hp) ?_
        rw [Fin.snoc_last]
        exact circleMap_ne_center hρ₀_pos.ne'
      exact contDiffOn_const.mul ((hcmap.contDiffOn.mul contDiffOn_const).mul
        (hnum.mul (hden.inv hden_ne)))
    have hint_cd : ContDiffOn ℝ ∞ (fun w' ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G w' θ)
        (Metric.ball (0 : Fin d' → ℂ) r₁) :=
      hG_cd.parametric_integral Metric.isOpen_ball isCompact_Icc Set.Ioc_subset_Icc_self
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hint_cd.continuousOn.congr fun w' hw' ↦ ?_
    dsimp only [wind, circleIntegral]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    have hd_slice : deriv (fun z : ℂ ↦ f (Fin.snoc (α := fun _ ↦ ℂ) w' z)) (circleMap 0 ρ₀ θ) =
        fderiv ℂ f (Fin.snoc (α := fun _ ↦ ℂ) w' (circleMap 0 ρ₀ θ)) eLast := by
      have hz_mem : Fin.snoc (α := fun _ ↦ ℂ) w' (circleMap 0 ρ₀ θ) ∈ Ω := by
        refine hsnoc_mem hw' ?_
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ₀_pos]; exact hρ₀_lt
      have hdf : HasFDerivAt f (fderiv ℂ f (Fin.snoc (α := fun _ ↦ ℂ) w' (circleMap 0 ρ₀ θ)))
          (Fin.snoc (α := fun _ ↦ ℂ) w' (circleMap 0 ρ₀ θ)) :=
        ((hf_hol.contDiffAt (hΩ_open.mem_nhds hz_mem)).differentiableAt (by simp)).hasFDerivAt
      have hdl : HasDerivAt (fun z : ℂ ↦ (snocCLM d') (w', z)) eLast (circleMap 0 ρ₀ θ) := by
        have h1 : HasFDerivAt (fun z : ℂ ↦ (w', z))
            ((0 : ℂ →L[ℂ] (Fin d' → ℂ)).prod (ContinuousLinearMap.id ℂ ℂ)) (circleMap 0 ρ₀ θ) :=
          (hasFDerivAt_const w' _).prodMk (hasFDerivAt_id _)
        have h2 : HasDerivAt (fun z : ℂ ↦ (snocCLM d') (w', z))
            ((snocCLM d') ((0 : Fin d' → ℂ), (1 : ℂ))) (circleMap 0 ρ₀ θ) :=
          ((snocCLM d').hasFDerivAt.comp (circleMap 0 ρ₀ θ) h1).hasDerivAt
        have heq : (snocCLM d') (0, (1 : ℂ)) = eLast := by
          funext k
          refine Fin.lastCases ?_ (fun k' ↦ ?_) k
          · simp [snocCLM, eLast, Fin.snoc_last]
          · simp [snocCLM, eLast, Fin.snoc_castSucc]
        rw [heq] at h2
        exact h2
      exact (hdf.comp_hasDerivAt (circleMap 0 ρ₀ θ) hdl).deriv
    rw [deriv_circleMap, smul_eq_mul, hd_slice, div_eq_mul_inv]
  -- Step 3: Deduce `n` is constant on the connected ball `B(0, r₁)`!
  obtain ⟨n, u₀, hu₀_an, hu₀_ne, hu₀_fac⟩ := hex_slice 0 (Metric.mem_ball_self hr₁)
  have hwind0 : wind 0 = (n : ℂ) := hwind_eq 0 (Metric.mem_ball_self hr₁) n u₀ hu₀_an hu₀_ne hu₀_fac
  have hn_const : ∀ w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁, wind w' = (n : ℂ) := by
    have hclop_eq : {w' : Metric.ball (0 : Fin d' → ℂ) r₁ | wind w'.val = (n : ℂ)} =
        Set.univ := by
      have hopen : IsOpen {w' : Metric.ball (0 : Fin d' → ℂ) r₁ | wind w'.val = (n : ℂ)} := by
        have hEq : {w' : Metric.ball (0 : Fin d' → ℂ) r₁ | wind w'.val = (n : ℂ)} =
            (fun w' : Metric.ball (0 : Fin d' → ℂ) r₁ ↦ wind w'.val) ⁻¹'
              Metric.ball ((n : ℂ)) (1 / 2) := by
          ext w'; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball]
          constructor
          · intro h; rw [h, dist_self]; norm_num
          · intro hlt
            obtain ⟨m, u₁, hu₁_an, hu₁_ne, hu₁_fac⟩ := hex_slice w'.val w'.prop
            have hwm := hwind_eq w'.val w'.prop m u₁ hu₁_an hu₁_ne hu₁_fac
            rw [hwm] at hlt ⊢
            have hdist : dist (m : ℂ) (n : ℂ) = |(m : ℝ) - (n : ℝ)| := by
              rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
                ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [hdist] at hlt
            have hmn : m = n := by
              by_contra hne
              have hge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
                rcases Nat.lt_or_gt_of_ne hne with h1 | h1
                · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
                  rw [abs_of_neg (by linarith)]; linarith
                · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
                  rw [abs_of_pos (by linarith)]; linarith
              linarith
            rw [hmn]
        rw [hEq]
        exact Metric.isOpen_ball.preimage (continuousOn_iff_continuous_domRestrict.mp hwind_cont)
      have hclosed : IsClosed {w' : Metric.ball (0 : Fin d' → ℂ) r₁ | wind w'.val = (n : ℂ)} :=
        isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hwind_cont)
      have hconn : ConnectedSpace (Metric.ball (0 : Fin d' → ℂ) r₁) :=
        Subtype.connectedSpace ⟨⟨0, Metric.mem_ball_self hr₁⟩,
          (convex_ball (0 : Fin d' → ℂ) r₁).isPreconnected⟩
      rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hemp | huniv
      · exfalso
        have h0 : (⟨0, Metric.mem_ball_self hr₁⟩ : Metric.ball (0 : Fin d' → ℂ) r₁) ∈
            {w' : Metric.ball (0 : Fin d' → ℂ) r₁ | wind w'.val = (n : ℂ)} := hwind0
        rw [hemp] at h0; exact h0
      · exact huniv
    intro w' hw'
    have hmem : (⟨w', hw'⟩ : Metric.ball (0 : Fin d' → ℂ) r₁) ∈
        {p : Metric.ball (0 : Fin d' → ℂ) r₁ | wind p.val = (n : ℂ)} := by
      rw [hclop_eq]; trivial
    exact hmem
  -- Step 4: Define `u` globally on `Ω` and prove `ContDiffOn ℝ ∞ u Ω` via Cauchy's formula!
  have hfac_all : ∀ w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁,
      ∃ u₁ : ℂ → ℂ, AnalyticOnNhd ℂ u₁ (Metric.ball 0 r₂) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₂, u₁ z ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₂, f (Fin.snoc (α := fun _ ↦ ℂ) w' z) = z ^ n * u₁ z) := by
    intro w' hw'
    obtain ⟨m, u₁, hu₁_an, hu₁_ne, hu₁_fac⟩ := hex_slice w' hw'
    have hmn : (m : ℂ) = (n : ℂ) :=
      (hwind_eq w' hw' m u₁ hu₁_an hu₁_ne hu₁_fac).symm.trans (hn_const w' hw')
    have hmn_nat : m = n := Nat.cast_injective hmn
    subst hmn_nat
    exact ⟨u₁, hu₁_an, hu₁_ne, hu₁_fac⟩
  let u : (Fin (d' + 1) → ℂ) → ℂ := fun w ↦
    if hw : w ∈ Ω then
      let w' : Fin d' → ℂ := (splitLastMeasurableEquiv d' w).1
      have hw' : w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁ := by
        rw [hΩ_eq] at hw; exact hw.1
      (hfac_all w' hw').choose (w (Fin.last d'))
    else 0
  have hu_eq_slice : ∀ (w' : Fin d' → ℂ) (hw' : w' ∈ Metric.ball (0 : Fin d' → ℂ) r₁)
      (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r₂),
      u (Fin.snoc (α := fun _ ↦ ℂ) w' z) = (hfac_all w' hw').choose z := fun w' hw' z hz ↦ by
    have hmem : Fin.snoc (α := fun _ ↦ ℂ) w' z ∈ Ω := hsnoc_mem hw' hz
    simp only [u, hmem, ↓reduceDIte]
    have h1 : (splitLastMeasurableEquiv d' (Fin.snoc (α := fun _ ↦ ℂ) w' z)).1 = w' := by
      rw [← splitLastMeasurableEquiv_symm_apply d' (w', z), MeasurableEquiv.apply_symm_apply]
    have h2 : Fin.snoc (α := fun _ ↦ ℂ) w' z (Fin.last d') = z := by simp [Fin.snoc_last]
    have hch : ∀ w'₁ w'₂ (hw'₁ : w'₁ ∈ Metric.ball (0 : Fin d' → ℂ) r₁)
        (hw'₂ : w'₂ ∈ Metric.ball (0 : Fin d' → ℂ) r₁), w'₁ = w'₂ →
        (hfac_all w'₁ hw'₁).choose = (hfac_all w'₂ hw'₂).choose := by
      rintro _ _ _ _ rfl; rfl
    rw [h2]
    exact congrFun (hch _ _ (by rw [hΩ_eq] at hmem; exact hmem.1) hw' h1) z
  have hu_ne : ∀ w ∈ Ω, u w ≠ 0 := by
    intro w hw
    have hw_sp := hw
    rw [hΩ_eq] at hw_sp
    have hsn : Fin.snoc (α := fun _ ↦ ℂ) (splitLastMeasurableEquiv d' w).1
        (splitLastMeasurableEquiv d' w).2 = w := by
      have h1 := (splitLastMeasurableEquiv d').symm_apply_apply w
      rw [splitLastMeasurableEquiv_symm_apply] at h1
      exact h1
    rw [← hsn, hu_eq_slice _ hw_sp.1 _ hw_sp.2]
    exact (hfac_all _ hw_sp.1).choose_spec.2.1 _ hw_sp.2
  have hu_fac : ∀ w ∈ Ω, f w = (w (Fin.last d')) ^ n * u w := by
    intro w hw
    have hw_sp := hw
    rw [hΩ_eq] at hw_sp
    have hsn : Fin.snoc (α := fun _ ↦ ℂ) (splitLastMeasurableEquiv d' w).1
        (splitLastMeasurableEquiv d' w).2 = w := by
      have h1 := (splitLastMeasurableEquiv d').symm_apply_apply w
      rw [splitLastMeasurableEquiv_symm_apply] at h1
      exact h1
    have h2 : (splitLastMeasurableEquiv d' w).2 = w (Fin.last d') := rfl
    rw [← hsn, hu_eq_slice _ hw_sp.1 _ hw_sp.2, Fin.snoc_last]
    exact (hfac_all _ hw_sp.1).choose_spec.2.2 _ hw_sp.2
  have hu_cd : ContDiffOn ℝ ∞ u Ω := by
    intro w₀ hw₀
    have hw₀_sp := hw₀
    rw [hΩ_eq] at hw₀_sp
    let z₀ : ℂ := w₀ (Fin.last d')
    let ρ : ℝ := (‖z₀‖ + r₂) / 2
    have hnorm_z₀ : ‖z₀‖ < r₂ := by
      have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) r₂ := hw₀_sp.2
      simpa [mem_ball_zero_iff] using hz₀_mem
    have hρ_gt : ‖z₀‖ < ρ := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_gt
    have hρ_lt : ρ < r₂ := by dsimp [ρ]; linarith
    let Ω_ρ : Set (Fin (d' + 1) → ℂ) :=
      (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) ρ)
    have hΩ_ρ_open : IsOpen Ω_ρ := by
      have hEq_sp : (splitLastMeasurableEquiv d' : (Fin (d' + 1) → ℂ) → (Fin d' → ℂ) × ℂ) =
          fun x ↦ (fun k : Fin d' ↦ x k.castSucc, x (Fin.last d')) := by
        funext x; apply Prod.ext
        · funext k; change x ((Fin.last d').succAbove k) = x k.castSucc; rw [Fin.succAbove_last]
        · rfl
      have hcont : Continuous (splitLastMeasurableEquiv d') := by
        rw [hEq_sp]
        exact (continuous_pi fun k : Fin d' ↦ continuous_apply k.castSucc).prodMk
          (continuous_apply (Fin.last d'))
      exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hcont
    have hw₀_ρ : w₀ ∈ Ω_ρ := ⟨hw₀_sp.1, by rw [mem_ball_zero_iff]; exact hρ_gt⟩
    -- Express `u` on `Ω_ρ` via the Cauchy integral formula on `|ζ| = ρ`!
    let K_c : (Fin (d' + 1) → ℂ) → ℝ → ℂ := fun w θ ↦
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ((circleMap 0 ρ θ * Complex.I) *
          ((circleMap 0 ρ θ - w (Fin.last d'))⁻¹ *
            (f (Fin.snoc (α := fun _ ↦ ℂ) (fun k : Fin d' ↦ w k.castSucc) (circleMap 0 ρ θ)) *
              (circleMap 0 ρ θ ^ n)⁻¹)))
    have hK_cd : ContDiffOn ℝ ∞ K_c.uncurry (Ω_ρ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      have hcmap : ContDiff ℝ ∞ (fun p : (Fin (d' + 1) → ℂ) × ℝ ↦ circleMap 0 ρ p.2) := by
        have h1 : (fun p : (Fin (d' + 1) → ℂ) × ℝ ↦ circleMap 0 ρ p.2) =
            fun p ↦ (0 : ℂ) + (ρ : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := rfl
        rw [h1]
        exact contDiff_const.add (contDiff_const.mul
          (Complex.contDiff_exp.comp
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
      have hproj_w' : ContDiff ℝ ∞ (fun p : (Fin (d' + 1) → ℂ) × ℝ ↦
          fun k : Fin d' ↦ p.1 k.castSucc) :=
        contDiff_pi.mpr fun k ↦
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
            k.castSucc).restrictScalars ℝ).contDiff.comp contDiff_fst
      have hproj_z : ContDiff ℝ ∞ (fun p : (Fin (d' + 1) → ℂ) × ℝ ↦ p.1 (Fin.last d')) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
          (Fin.last d')).restrictScalars ℝ).contDiff.comp contDiff_fst
      have hsnoc_p : ContDiff ℝ ∞ (fun p : (Fin (d' + 1) → ℂ) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℂ) (fun k : Fin d' ↦ p.1 k.castSucc) (circleMap 0 ρ p.2)) :=
        ((snocCLM d').restrictScalars ℝ).contDiff.comp (hproj_w'.prodMk hcmap)
      have hmaps : Set.MapsTo (fun p : (Fin (d' + 1) → ℂ) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℂ) (fun k : Fin d' ↦ p.1 k.castSucc) (circleMap 0 ρ p.2))
          (Ω_ρ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) Ω := fun p hp ↦ by
        refine hsnoc_mem ?_ ?_
        · have hp1 := hp.1.1
          have heq : (fun k : Fin d' ↦ p.1 k.castSucc) = (splitLastMeasurableEquiv d' p.1).1 := by
            funext k; change p.1 k.castSucc = p.1 ((Fin.last d').succAbove k)
            rw [Fin.succAbove_last]
          rwa [heq]
        · rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ_lt
      have hsub_ne : ∀ p ∈ Ω_ρ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
          circleMap 0 ρ p.2 - p.1 (Fin.last d') ≠ 0 := fun p hp h0 ↦ by
        have heq : circleMap 0 ρ p.2 = p.1 (Fin.last d') := sub_eq_zero.mp h0
        have hn1 : ‖circleMap 0 ρ p.2‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ_pos]
        have hpz : p.1 (Fin.last d') ∈ Metric.ball (0 : ℂ) ρ := hp.1.2
        have hn2 : ‖p.1 (Fin.last d')‖ < ρ := by simpa [mem_ball_zero_iff] using hpz
        rw [heq] at hn1; linarith
      have hpow_ne : ∀ p ∈ Ω_ρ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
          circleMap 0 ρ p.2 ^ n ≠ 0 := fun p _ ↦ pow_ne_zero n (circleMap_ne_center hρ_pos.ne')
      exact contDiffOn_const.mul ((hcmap.contDiffOn.mul contDiffOn_const).mul
        (((hcmap.contDiffOn.sub hproj_z.contDiffOn).inv hsub_ne).mul
          (((hf_hol.restrict_scalars ℝ).comp hsnoc_p.contDiffOn hmaps).mul
            ((hcmap.contDiffOn.pow n).inv hpow_ne))))
    have hint_cd : ContDiffOn ℝ ∞ (fun w ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K_c w θ) Ω_ρ :=
      hK_cd.parametric_integral hΩ_ρ_open isCompact_Icc Set.Ioc_subset_Icc_self
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hev_u : u =ᶠ[𝓝 w₀] fun w ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K_c w θ := by
      filter_upwards [hΩ_ρ_open.mem_nhds hw₀_ρ] with w hw
      have hw' : (splitLastMeasurableEquiv d' w).1 ∈ Metric.ball (0 : Fin d' → ℂ) r₁ := hw.1
      have hwz : w (Fin.last d') ∈ Metric.ball (0 : ℂ) ρ := hw.2
      have hsn : Fin.snoc (α := fun _ ↦ ℂ) (splitLastMeasurableEquiv d' w).1 (w (Fin.last d')) =
          w := by
        have h1 := (splitLastMeasurableEquiv d').symm_apply_apply w
        rw [splitLastMeasurableEquiv_symm_apply] at h1; exact h1
      let u₁ := (hfac_all _ hw').choose
      have hu₁_an : AnalyticOnNhd ℂ u₁ (Metric.ball 0 r₂) := (hfac_all _ hw').choose_spec.1
      have hu₁_fac : ∀ z ∈ Metric.ball (0 : ℂ) r₂,
          f (Fin.snoc (α := fun _ ↦ ℂ) (splitLastMeasurableEquiv d' w).1 z) = z ^ n * u₁ z :=
        (hfac_all _ hw').choose_spec.2.2
      have hcauchy :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (c := (0 : ℂ)) (R := ρ) (s := ∅) Set.countable_empty hwz
          (hu₁_an.continuousOn.mono (Metric.closedBall_subset_ball hρ_lt))
          (fun z hz ↦ (hu₁_an z (Metric.ball_subset_ball hρ_lt.le hz.1)).differentiableAt)
      have hu_val : u w = u₁ (w (Fin.last d')) := by
        conv_lhs => rw [← hsn]
        exact hu_eq_slice _ hw' _ (Metric.ball_subset_ball hρ_lt.le hwz)
      rw [hu_val, ← hcauchy, smul_eq_mul, circleIntegral,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      have hζ_mem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r₂ := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ_lt
      have hζ_ne : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ_pos.ne'
      have hw'_eq : (fun k : Fin d' ↦ w k.castSucc) = (splitLastMeasurableEquiv d' w).1 := by
        funext k; change w k.castSucc = w ((Fin.last d').succAbove k); rw [Fin.succAbove_last]
      have hu₁_div : u₁ (circleMap 0 ρ θ) =
          f (Fin.snoc (α := fun _ ↦ ℂ) (fun k : Fin d' ↦ w k.castSucc) (circleMap 0 ρ θ)) *
            (circleMap 0 ρ θ ^ n)⁻¹ := by
        rw [hw'_eq, hu₁_fac _ hζ_mem, ← div_eq_mul_inv,
          mul_div_cancel_left₀ _ (pow_ne_zero n hζ_ne)]
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, hu₁_div]
    exact ((hint_cd.contDiffAt (hΩ_ρ_open.mem_nhds hw₀_ρ)).congr_of_eventuallyEq
      hev_u).contDiffWithinAt
  exact ⟨n, u, hu_cd, hu_ne, hu_fac⟩

/-- Uniqueness of the vanishing order `n` in `f w = (w (Fin.last d'))^n * u w` at any point
`(w₀', 0) ∈ Ω` with `u(w₀', 0) ≠ 0`. -/
private lemma holomorphic_factorization_order_unique {d' : ℕ}
    {Ω : Set (Fin (d' + 1) → ℂ)}
    {f u₁ u₂ : (Fin (d' + 1) → ℂ) → ℂ} {m n : ℕ} {w₀ : Fin (d' + 1) → ℂ}
    (hΩ_open : IsOpen Ω) (hw₀ : w₀ ∈ Ω) (hw₀_z : w₀ (Fin.last d') = 0)
    (hu₁_cont : ContinuousAt u₁ w₀) (hu₂_cont : ContinuousAt u₂ w₀)
    (hu₁_ne : u₁ w₀ ≠ 0) (hu₂_ne : u₂ w₀ ≠ 0)
    (h1 : ∀ w ∈ Ω, f w = (w (Fin.last d')) ^ m * u₁ w)
    (h2 : ∀ w ∈ Ω, f w = (w (Fin.last d')) ^ n * u₂ w) :
    m = n := by
  let line : ℂ → (Fin (d' + 1) → ℂ) :=
    fun z ↦ Fin.snoc (α := fun _ ↦ ℂ) (fun k : Fin d' ↦ w₀ k.castSucc) z
  have hline_0 : line 0 = w₀ := by
    funext k
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · dsimp only [line]; rw [Fin.snoc_last]; exact hw₀_z.symm
    · dsimp only [line]; rw [Fin.snoc_castSucc]
  have hline_cont : Continuous line := by
    change Continuous (fun z : ℂ ↦
      ((snocCLM d').restrictScalars ℝ) (fun k : Fin d' ↦ w₀ k.castSucc, z))
    exact ((snocCLM d').restrictScalars ℝ).continuous.comp (continuous_const.prodMk continuous_id)
  have hmem_nhds : ∀ᶠ z : ℂ in 𝓝 0, line z ∈ Ω :=
    hline_cont.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds (hline_0.symm ▸ hw₀))
  have hpow_eq : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ^ m * u₁ (line z) = z ^ n * u₂ (line z) := by
    filter_upwards [nhdsWithin_le_nhds hmem_nhds] with z hz
    have h1z := h1 (line z) hz
    have h2z := h2 (line z) hz
    simp only [line, Fin.snoc_last] at h1z h2z
    exact h1z.symm.trans h2z
  have hu₁_c : ContinuousAt u₁ (line 0) := hline_0.symm ▸ hu₁_cont
  have hu₂_c : ContinuousAt u₂ (line 0) := hline_0.symm ▸ hu₂_cont
  have ht1 : Filter.Tendsto (fun z : ℂ ↦ u₁ (line z)) (𝓝[≠] 0) (𝓝 (u₁ w₀)) := by
    have h : Filter.Tendsto (u₁ ∘ line) (𝓝[≠] 0) (𝓝 (u₁ (line 0))) :=
      (hu₁_c.comp hline_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, hline_0] using h
  have ht2 : Filter.Tendsto (fun z : ℂ ↦ u₂ (line z)) (𝓝[≠] 0) (𝓝 (u₂ w₀)) := by
    have h : Filter.Tendsto (u₂ ∘ line) (𝓝[≠] 0) (𝓝 (u₂ (line 0))) :=
      (hu₂_c.comp hline_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, hline_0] using h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlim0 : Filter.Tendsto (fun z : ℂ ↦ z ^ (n - m) * u₂ (line z)) (𝓝[≠] 0) (𝓝 0) := by
      have hpow0 : Filter.Tendsto (fun z : ℂ ↦ z ^ (n - m)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [zero_pow (by omega : n - m ≠ 0)] using
          ((continuous_pow (n - m)).continuousAt (x := (0 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using hpow0.mul ht2
    have hcongr : (fun z : ℂ ↦ u₁ (line z)) =ᶠ[𝓝[≠] 0] fun z ↦ z ^ (n - m) * u₂ (line z) := by
      filter_upwards [hpow_eq, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
      have hmul : z ^ m * u₁ (line z) = z ^ m * (z ^ (n - m) * u₂ (line z)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]; exact hz
      exact mul_left_cancel₀ (pow_ne_zero m hz0) hmul
    exact hu₁_ne (tendsto_nhds_unique ht1 (hlim0.congr' hcongr.symm))
  · have hlim0 : Filter.Tendsto (fun z : ℂ ↦ z ^ (m - n) * u₁ (line z)) (𝓝[≠] 0) (𝓝 0) := by
      have hpow0 : Filter.Tendsto (fun z : ℂ ↦ z ^ (m - n)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [zero_pow (by omega : m - n ≠ 0)] using
          ((continuous_pow (m - n)).continuousAt (x := (0 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using hpow0.mul ht1
    have hcongr : (fun z : ℂ ↦ u₂ (line z)) =ᶠ[𝓝[≠] 0] fun z ↦ z ^ (m - n) * u₁ (line z) := by
      filter_upwards [hpow_eq, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
      have hmul : z ^ n * u₂ (line z) = z ^ n * (z ^ (m - n) * u₁ (line z)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]; exact hz.symm
      exact mul_left_cancel₀ (pow_ne_zero n hz0) hmul
    exact hu₂_ne (tendsto_nhds_unique ht2 (hlim0.congr' hcongr.symm))

/-- Upgrade `exists_holomorphic_factorization_lastCoord` to full `ContDiffOn ℂ ∞ u Ω`: since `u`
is `C^∞` on `Ω` and holomorphic on the dense open subset `Ω \ {z_{d'} = 0}`, its real Fréchet
derivative is `ℂ`-linear everywhere on `Ω`. -/
private theorem exists_holomorphic_factorization_lastCoord_complex {d' : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (Ω : Set (Fin (d' + 1) → ℂ))
    (hΩ_eq : Ω = (splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂))
    (f : (Fin (d' + 1) → ℂ) → ℂ)
    (hf_hol : ContDiffOn ℂ ∞ f Ω)
    (hf_ne : ∀ w ∈ Ω, w (Fin.last d') ≠ 0 → f w ≠ 0) :
    ∃ (n : ℕ) (u : (Fin (d' + 1) → ℂ) → ℂ),
      ContDiffOn ℂ ∞ u Ω ∧ (∀ w ∈ Ω, u w ≠ 0) ∧
      (∀ w ∈ Ω, f w = (w (Fin.last d')) ^ n * u w) := by
  obtain ⟨n, u, hu_cdR, hu_ne, hu_fac⟩ :=
    exists_holomorphic_factorization_lastCoord hr₁ hr₂ Ω hΩ_eq f hf_hol hf_ne
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    have hEq_sp : (splitLastMeasurableEquiv d' : (Fin (d' + 1) → ℂ) → (Fin d' → ℂ) × ℂ) =
        fun x ↦ (fun k : Fin d' ↦ x k.castSucc, x (Fin.last d')) := by
      funext x; apply Prod.ext
      · funext k; change x ((Fin.last d').succAbove k) = x k.castSucc; rw [Fin.succAbove_last]
      · rfl
    have hcont : Continuous (splitLastMeasurableEquiv d') := by
      rw [hEq_sp]
      exact (continuous_pi fun k : Fin d' ↦ continuous_apply k.castSucc).prodMk
        (continuous_apply (Fin.last d'))
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hcont
  have hu_I : ∀ w ∈ Ω, ∀ ξ : Fin (d' + 1) → ℂ,
      fderiv ℝ u w (Complex.I • ξ) = Complex.I • fderiv ℝ u w ξ := by
    intro w hw ξ
    have hfd_cont : ContinuousOn (fderiv ℝ u) Ω :=
      ((hu_cdR.fderivWithin hΩ_open.uniqueDiffOn (m := ∞) (by simp)).continuousOn).congr
        fun y hy ↦ (fderivWithin_of_isOpen hΩ_open hy).symm
    let D : (Fin (d' + 1) → ℂ) → ℂ :=
      fun y ↦ fderiv ℝ u y (Complex.I • ξ) - Complex.I • fderiv ℝ u y ξ
    have hD_cont : ContinuousOn D Ω :=
      ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • ξ)).continuous.comp_continuousOn hfd_cont).sub
        ((continuousOn_const (c := Complex.I)).smul
          ((ContinuousLinearMap.apply ℝ ℂ ξ).continuous.comp_continuousOn hfd_cont))
    have hD_off : ∀ y ∈ Ω, y (Fin.last d') ≠ 0 → D y = 0 := by
      intro y hy hyz
      let V : Set (Fin (d' + 1) → ℂ) := Ω ∩ {q | q (Fin.last d') ≠ 0}
      have hV_open : IsOpen V := hΩ_open.inter (isOpen_ne.preimage (continuous_apply (Fin.last d')))
      have hyV : y ∈ V := ⟨hy, hyz⟩
      have hdiv_cd : ContDiffAt ℂ ∞ (fun q ↦ f q / (q (Fin.last d')) ^ n) y :=
        (hf_hol.contDiffAt (hΩ_open.mem_nhds hy)).div
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
            (Fin.last d')).contDiff.contDiffAt).pow n)
          (pow_ne_zero n hyz)
      have hev : u =ᶠ[𝓝 y] fun q ↦ f q / (q (Fin.last d')) ^ n := by
        filter_upwards [hV_open.mem_nhds hyV] with q hq
        rw [hu_fac q hq.1, mul_div_cancel_left₀ _ (pow_ne_zero n hq.2)]
      have hu_diffC : DifferentiableAt ℂ u y :=
        (hdiv_cd.congr_of_eventuallyEq hev).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ u y = (fderiv ℂ u y).restrictScalars ℝ :=
        (hu_diffC.hasFDerivAt.restrictScalars ℝ).fderiv
      dsimp only [D]
      rw [hfd_eq]
      change fderiv ℂ u y (Complex.I • ξ) - Complex.I • fderiv ℂ u y ξ = 0
      rw [map_smul, sub_self]
    by_cases hwz : w (Fin.last d') ≠ 0
    · exact sub_eq_zero.mp (hD_off w hw hwz)
    · push Not at hwz
      let eL : Fin (d' + 1) → ℂ := Pi.single (Fin.last d') (1 : ℂ)
      let seq : ℕ → Fin (d' + 1) → ℂ := fun k ↦ w + (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • eL)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 w) := by
        have hinv : Filter.Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) Filter.atTop (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hadd := (tendsto_const_nhds (x := w)).add (hinv.smul (tendsto_const_nhds (x := eL)))
        simpa [seq] using hadd
      have hseq_mem : ∀ᶠ k in Filter.atTop, seq k ∈ Ω :=
        hseq_tend.eventually (hΩ_open.mem_nhds hw)
      have hseq_ne : ∀ k : ℕ, seq k (Fin.last d') ≠ 0 := fun k ↦ by
        simp only [seq, eL, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          hwz, zero_add]
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
      have hD_lim : Filter.Tendsto (D ∘ seq) Filter.atTop (𝓝 (D w)) :=
        (hD_cont.continuousAt (hΩ_open.mem_nhds hw)).tendsto.comp hseq_tend
      have hD_zero_ev : (D ∘ seq) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hseq_mem] with k hk
        exact hD_off (seq k) hk (hseq_ne k)
      exact sub_eq_zero.mp (tendsto_nhds_unique hD_lim (tendsto_const_nhds.congr' hD_zero_ev.symm))
  exact ⟨n, u, contDiffOn_complex_infty_of_real_I_linear hΩ_open hu_cdR hu_I, hu_ne, hu_fac⟩

end HolomorphicFactorization

-- === SECTION 6: Smooth Locus Connectedness of Irreducible Subvarieties & Global Chern Connection ===

section SubvarietyConnectednessAndGlobalChernConn

attribute [local instance] MvPolynomial.gradedAlgebra

open Classical in
/-- **Global Chern-Connection 1-Form of a Global `C^∞` Real Potential `G : M → ℝ`**
(`globalLocalChernConnForm`):
defined in every holomorphic chart `e` as `localChernConn (G ∘ e.symm) = (i / 4)(∂̄G - ∂G)`,
chart-compatible by `localChernConn_comp_holomorphic`! -/
private def globalLocalChernConnForm (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (G : M → ℝ)
    (hG : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)),
      e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (G ∘ e.symm) e.target) :
    CInfDifferentialForm d M 1 where
  inChart e _ w := if w ∈ e.target then localChernConn (G ∘ e.symm) w else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn e he w hw := by
    have hcd := contDiffOn_localChernConn e.open_target (hG e he)
    have hev : (fun y ↦ if y ∈ e.target then localChernConn (G ∘ e.symm) y else 0) =ᶠ[𝓝 w]
        localChernConn (G ∘ e.symm) := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy; simp [hy]
    exact ((hcd.contDiffAt (e.open_target.mem_nhds hw)).congr_of_eventuallyEq hev).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    simp only [hw1, hw2, ↓reduceIte]
    have htr_hol : ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
      intro z hz
      have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₁ he₂).1 z
        ⟨by simpa using hz, ⟨z, rfl⟩⟩
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.preimage_id, Set.inter_univ] using hmem
    have hτ_diff : DifferentiableAt ℂ (e₁.symm.trans e₂) w :=
      (htr_hol.contDiffAt ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
    have hG₂_diff : DifferentiableAt ℝ (G ∘ e₂.symm) ((e₁.symm.trans e₂) w) :=
      ((hG e₂ he₂).contDiffAt (e₂.open_target.mem_nhds hw2)).differentiableAt (by simp)
    have hev_G : (G ∘ e₁.symm) =ᶠ[𝓝 w] (G ∘ e₂.symm) ∘ (e₁.symm.trans e₂) := by
      filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with y hy
      have hy2 : e₁.symm y ∈ e₂.source := hy.2
      change G (e₁.symm y) = G (e₂.symm (e₂ (e₁.symm y)))
      rw [e₂.left_inv hy2]
    have hconn_eq : localChernConn (G ∘ e₁.symm) w =
        localChernConn ((G ∘ e₂.symm) ∘ (e₁.symm.trans e₂)) w := by
      ext v; rw [localChernConn_apply, localChernConn_apply, hev_G.fderiv_eq]
    rw [hconn_eq]
    exact (localChernConn_comp_holomorphic hτ_diff hG₂_diff).symm

open Classical in
private lemma cinfExtDeriv_globalLocalChernConnForm_inChart {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (G : M → ℝ)
    (hG : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)),
      e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (G ∘ e.symm) e.target)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) :
    (cinfExtDeriv d M 1 (globalLocalChernConnForm d M G hG)).inChart e he w =
      extDeriv (localChernConn (G ∘ e.symm)) w := by
  rw [cinfExtDeriv_inChart_of_mem _ e he hw]
  have hev : (globalLocalChernConnForm d M G hG).inChart e he =ᶠ[𝓝 w]
      localChernConn (G ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    change (if y ∈ e.target then localChernConn (G ∘ e.symm) y else 0) = _
    simp [hy]
  exact hev.extDeriv_eq

/-- For any compact `d`-dimensional complex manifold `M` (`1 ≤ d`), any globally `C^∞` potential
`G : M → ℝ`, and any closed global `(2d - 2)`-form `β`, the integral
`∫_M d(localChernConn G) ∧ β = 0` vanishes identically (since `[d θ] = 0` in de Rham cohomology). -/
private lemma manifoldIntegral_wedge_extDeriv_globalLocalChernConnForm_eq_zero {d : ℕ}
    (hd : 1 ≤ d) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (G : M → ℝ)
    (hG : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)),
      e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (G ∘ e.symm) e.target)
    (β : CInfDifferentialForm d M (2 * d - 2)) (hβ : cinfExtDeriv d M (2 * d - 2) β = 0) :
    manifoldIntegral d M
        (CInfDifferentialForm.castDeg (by omega : 2 + (2 * d - 2) = 2 * d)
          (cinfWedge d M 2 (2 * d - 2)
            (cinfExtDeriv d M 1 (globalLocalChernConnForm d M G hG)) β)) = 0 := by
  let θ := globalLocalChernConnForm d M G hG
  have hdθ_cl : cinfExtDeriv d M 2 (cinfExtDeriv d M 1 θ) = 0 := cinfExtDeriv_sq θ
  have hcls0 : cinfDeRhamClass (cinfExtDeriv d M 1 θ) hdθ_cl = 0 := by
    change Submodule.Quotient.mk _ = (0 : CInfDeRhamCohomology d M 2)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨θ, rfl⟩
  have hpair := deRhamPoincarePairing_cinfDeRhamClass (n := d) (M := M) (by omega : 2 ≤ 2 * d)
    (cinfExtDeriv d M 1 θ) hdθ_cl β hβ
  rw [hcls0, map_zero, LinearMap.zero_apply] at hpair
  exact hpair.symm

set_option maxHeartbeats 800000 in
-- Multi-step Noether normalization + primitive-element branched cover connectedness proof.
/-- **Preconnectedness of Smooth Open Loci of Irreducible Subvarieties**
(`isPreconnected_subvarietySmoothComplexPoints_sdiff_closed`):
For ANY irreducible closed subvariety `Z = closure {η}` of codimension `p` in a smooth projective
variety `X / Spec ℂ` and ANY Zariski-closed subset `B ⊆ X` with `η ∉ B`, the open complement
`Z_reg(ℂ) \ B(ℂ)` is **preconnected** (`IsPreconnected`)!
Proof: Noether normalization + Primitive Element on an affine basic open `V ≤ Z_reg \ B` inside a
projective chart `D₊(X_i)`, combined with `build_monic_poly_factor_of_holomorphic_roots` and
`zariskiOpen_dense_in_subvarietySmoothComplexPoints`. -/
private theorem isPreconnected_subvarietySmoothComplexPoints_sdiff_closed
    {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC]
    (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (B : Set X) (hB_closed : IsClosed B) (_hη_notB : η ∉ B) :
    IsPreconnected
      {y : subvarietySmoothComplexPoints (toSpecC := toSpecC) η | y.val.toSchemePoint ∉ B} := by
  classical
  let Z := subvarietyScheme η
  let toSpecZ : Z ⟶ SpecComplex.{u} := subvarietyToSpecC toSpecC η
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let U_Z : Set Zreg := {y : Zreg | y.val.toSchemePoint ∉ B}
  by_cases hU_empty : U_Z = ∅
  · change IsPreconnected U_Z; rw [hU_empty]; exact isPreconnected_empty
  obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hU_empty
  have hU_open : IsOpen U_Z :=
    hB_closed.isOpen_compl.preimage
      ((continuous_toSchemePoint_of_isProjective toSpecC).comp continuous_subtypeVal)
  -- Lift `y₀` to `z₀ ∈ ComplexPoints toSpecZ` and choose a projective chart `D₊(X_i) ∋ e(y₀)`:
  obtain ⟨z₀, hz₀_eq⟩ := y₀.prop.1
  have hz₀_reg : z₀.toSchemePoint ∈ subvarietySmoothLocus (toSpecC := toSpecC) η := by
    by_contra hnot
    exact y₀.prop.2 ⟨z₀.toSchemePoint, hnot, by rw [← hz₀_eq]; rfl⟩
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let N := e.ambientDim
  let fP : Z ⟶ ProjSpaceComplex.{u} N := subvarietyIncl η ≫ e.hom
  have hfP_comm : fP ≫ projSpaceToSpecC.{u} N = toSpecZ := by
    dsimp only [fP, toSpecZ, subvarietyToSpecC]; rw [Category.assoc, e.comm]
  have : IsClosedImmersion fP := inferInstance
  obtain ⟨i, hi_src⟩ := exists_chart_projComplexPoint (ComplexPoints.map e.hom e.comm y₀.val)
  let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
  let UZ : Z.Opens := fP ⁻¹ᵁ Ui
  have hUZ_aff : IsAffineOpen UZ := hUi_aff.preimage fP
  have hz₀_UZ : z₀.toSchemePoint ∈ UZ := by
    change fP.base z₀.toSchemePoint ∈ Ui
    have h1 : fP.base z₀.toSchemePoint = (ComplexPoints.map e.hom e.comm y₀.val).toSchemePoint := by
      rw [← hz₀_eq]; rfl
    rw [h1]; exact hi_src
  let W_good : Z.Opens := subvarietySmoothLocus (toSpecC := toSpecC) η ⊓
    ⟨(subvarietyIncl η).base ⁻¹' Bᶜ, hB_closed.isOpen_compl.preimage (subvarietyIncl η).continuous⟩
  have hz₀_Wgood : z₀.toSchemePoint ∈ W_good := ⟨hz₀_reg, by
    change (subvarietyIncl η).base z₀.toSchemePoint ∉ B
    have h1 : (subvarietyIncl η).base z₀.toSchemePoint = y₀.val.toSchemePoint := by
      rw [← hz₀_eq]; rfl
    rw [h1]; exact hy₀⟩
  -- Shrink `UZ ∩ W_good` to a principal affine open `V = Z.basicOpen h_sec` containing `z₀`:
  obtain ⟨h_sec, hV_le_good, hz₀_V⟩ :=
    hUZ_aff.exists_basicOpen_le (V := W_good) ⟨z₀.toSchemePoint, hz₀_Wgood⟩ hz₀_UZ
  let V : Z.Opens := Z.basicOpen h_sec
  have hV_aff : IsAffineOpen V := hUZ_aff.basicOpen h_sec
  have hV_le_UZ : V ≤ UZ := Z.basicOpen_le h_sec
  have hV_le_reg : V ≤ subvarietySmoothLocus (toSpecC := toSpecC) η :=
    hV_le_good.trans inf_le_left
  have hV_le_Bcompl : ∀ z : Z, z ∈ V → (subvarietyIncl η).base z ∉ B :=
    fun z hz ↦ (hV_le_good hz).2
  -- Show `S = Γ(Z, V)` is a finitely generated `ULift ℂ`-domain with explicit `N + 1` generators!
  let K := ULift.{u} ℂ
  let S := Γ(Z, V)
  let : Algebra K S := sectionComplexAlg toSpecZ V
  have hS_dom : IsDomain S := isDomain_sections_of_isIntegral_open V ⟨z₀.toSchemePoint, hz₀_V⟩
  let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
    (mem_projGrading_X N i) Nat.zero_lt_one
  let πUZ : MvPolynomial (Fin N) K →+* Γ(Z, UZ) :=
    ((eUi.hom ≫ fP.app Ui).hom).comp (polyNToAwayEquiv.{u} N i).toRingHom
  have hπUZ_surj : Function.Surjective πUZ :=
    ((fP.app_surjective Ui hUi_aff).comp (ConcreteCategory.bijective_of_isIso eUi.hom).2).comp
      (polyNToAwayEquiv.{u} N i).surjective
  have : IsLocalization.Away h_sec S := hUZ_aff.isLocalization_basicOpen h_sec
  let res : Γ(Z, UZ) →+* S := algebraMap Γ(Z, UZ) S
  let gen : Fin (N + 1) → S :=
    Fin.snoc (fun k : Fin N ↦ res (πUZ (MvPolynomial.X k)))
      (IsLocalization.Away.invSelf (S := S) h_sec)
  have hπUZ_C : ∀ c : K, res (πUZ (MvPolynomial.C c)) = algebraMap K S c := fun c ↦ by
    have h1 : (polyNToAwayEquiv.{u} N i) (MvPolynomial.C c) = complexToAwayHom.{u} N i c :=
      polyNToAwayEquiv_C N i c
    let : Algebra K Γ(Z, UZ) := sectionComplexAlg toSpecZ UZ
    have hres_alg : ∀ x : K, res (algebraMap K Γ(Z, UZ) x) = algebraMap K S x := fun x ↦ by
      have hle_UZ : UZ ≤ toSpecZ ⁻¹ᵁ ⊤ := le_top
      have hmap : toSpecZ.appLE ⊤ UZ hle_UZ ≫ Z.presheaf.map (homOfLE hV_le_UZ).op =
          toSpecZ.appLE ⊤ V (hV_le_UZ.trans hle_UZ) :=
        Scheme.Hom.appLE_map toSpecZ hle_UZ (homOfLE hV_le_UZ).op
      change (Z.presheaf.map (homOfLE hV_le_UZ).op).hom
        (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          toSpecZ.appLE ⊤ UZ hle_UZ).hom x) =
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          toSpecZ.appLE ⊤ V (hV_le_UZ.trans hle_UZ)).hom x
      have hcomm :
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            toSpecZ.appLE ⊤ UZ hle_UZ ≫ Z.presheaf.map (homOfLE hV_le_UZ).op =
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            toSpecZ.appLE ⊤ V (hV_le_UZ.trans hle_UZ) := by rw [hmap]
      exact congrArg (fun g ↦ g.hom x) hcomm
    rw [← hres_alg c]
    congr 1
    -- Show `πUZ (MvPolynomial.C c) = algebraMap K Γ(Z, UZ) c` via `awayι_toSpecZero`:
    let awayι := Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    have hle_away : ⊤ ≤ awayι ⁻¹ᵁ Ui := fun pt _ ↦ by
      have hr := Proj.opensRange_awayι (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
      change awayι.base pt ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      rw [← hr]; exact ⟨pt, rfl⟩
    have hcomp_scheme :
        awayι ≫ projSpaceToSpecC.{u} N =
          Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} N i)) := by
      dsimp [awayι, projSpaceToSpecC, complexToAwayHom]
      rw [Proj.awayι_toSpecZero_assoc (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one, ← Spec.map_comp]; rfl
    have happ_top :
        (projSpaceToSpecC.{u} N).appLE ⊤ Ui le_top ≫ awayι.appLE Ui ⊤ hle_away =
          (Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} N i))).appTop := by
      have hcomp_app :
          (projSpaceToSpecC.{u} N).appLE ⊤ Ui le_top ≫ awayι.appLE Ui ⊤ hle_away =
            (awayι ≫ projSpaceToSpecC.{u} N).appLE ⊤ ⊤ le_top := by
        rw [Scheme.Hom.comp_appLE awayι (projSpaceToSpecC.{u} N) ⊤ ⊤ le_top]
        dsimp only [Scheme.Hom.appLE]
        rw [Category.assoc]
        congr 1; exact Scheme.Hom.map_appLE awayι hle_away (homOfLE le_top).op
      rw [hcomp_app]
      have hcongr : ∀ {A₁ B₁ : Scheme.{u}} {f₁ f₂ : A₁ ⟶ B₁} (h : f₁ = f₂)
          (U : B₁.Opens) (V' : A₁.Opens) (hf₁ : V' ≤ f₁ ⁻¹ᵁ U),
          f₁.appLE U V' hf₁ = f₂.appLE U V' (h ▸ hf₁) := by rintro _ _ _ _ rfl _ _ _; rfl
      have happ_top_eq : ∀ {A₁ B₁ : Scheme.{u}} (f : A₁ ⟶ B₁), f.appLE ⊤ ⊤ le_top = f.appTop := by
        intro A₁ B₁ f
        have hmap : A₁.presheaf.map (homOfLE (le_top : (⊤ : A₁.Opens) ≤ f ⁻¹ᵁ ⊤)).op =
            𝟙 Γ(A₁, ⊤) := CategoryTheory.Functor.map_id A₁.presheaf (Opposite.op (⊤ : A₁.Opens))
        exact (congrArg (fun m ↦ f.app ⊤ ≫ m) hmap).trans (Category.comp_id _)
      exact (hcongr hcomp_scheme ⊤ ⊤ le_top).trans (happ_top_eq _)
    have hle_top_Ui : Ui ≤ projSpaceToSpecC.{u} N ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
    have hle_top_UZ : UZ ≤ toSpecZ ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
    have hsq_cat :
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (projSpaceToSpecC.{u} N).appLE ⊤ Ui hle_top_Ui =
          CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (complexToAwayHom.{u} N i))
      have hcancel :
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
              (projSpaceToSpecC.{u} N).appLE ⊤ Ui hle_top_Ui) ≫
              awayι.appLE Ui ⊤ hle_away =
            (CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom) ≫
              awayι.appLE Ui ⊤ hle_away := by
        have hL :
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                (projSpaceToSpecC.{u} N).appLE ⊤ Ui hle_top_Ui) ≫
                awayι.appLE Ui ⊤ hle_away =
              CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫
                (Scheme.ΓSpecIso _).inv := by
          rw [Category.assoc, happ_top, ← hnat]
        have hR :
            (CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom) ≫
                awayι.appLE Ui ⊤ hle_away =
              CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫
                (Scheme.ΓSpecIso _).inv := by
          change CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫
              (eUi.hom ≫ awayι.appLE Ui ⊤ hle_away) = _
          congr 1
          exact awayToSection_comp_awayι_appLE.{u} N i
        exact hL.trans hR.symm
      have : IsIso (awayι.appLE Ui ⊤ hle_away) := by
        have h1' := awayToSection_comp_awayι_appLE.{u} N i
        have : IsIso (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i)) :=
          inferInstanceAs (IsIso eUi.hom)
        have : IsIso (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i) ≫
            awayι.appLE Ui ⊤ hle_away) := by
          change IsIso (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i) ≫
            (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
              (mem_projGrading_X N i) Nat.zero_lt_one).appLE _ ⊤ _)
          rw [h1']; infer_instance
        exact IsIso.of_isIso_comp_left
          (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i))
          (awayι.appLE Ui ⊤ hle_away)
      exact (cancel_mono (awayι.appLE Ui ⊤ hle_away)).mp hcancel
    have hfP_sq :
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ toSpecZ.appLE ⊤ UZ hle_top_UZ =
          CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom ≫ fP.app Ui := by
      have h1' : (CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom) ≫ fP.app Ui =
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            ((projSpaceToSpecC.{u} N).appLE ⊤ Ui hle_top_Ui ≫ fP.app Ui) :=
        (congrArg (· ≫ fP.app Ui) hsq_cat.symm).trans (Category.assoc _ _ _)
      have h2' : CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom ≫ fP.app Ui =
          (CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom) ≫ fP.app Ui :=
        (Category.assoc _ _ _).symm
      rw [h2', h1']
      congr 1
      have hfP_appLE : fP.appLE Ui UZ le_rfl = fP.app Ui := by
        dsimp [Scheme.Hom.appLE]; rw [Z.presheaf.map_id, Category.comp_id]
      have hcongr : ∀ {f₁ f₂ : Z ⟶ SpecComplex.{u}} (h : f₁ = f₂)
          (hle : UZ ≤ f₁ ⁻¹ᵁ ⊤),
          f₁.appLE ⊤ UZ hle = f₂.appLE ⊤ UZ (h ▸ hle) := by rintro _ _ rfl _; rfl
      rw [← hfP_appLE, ← hcongr hfP_comm (fun _ _ ↦ trivial),
        Scheme.Hom.comp_appLE fP (projSpaceToSpecC.{u} N) ⊤ UZ (fun _ _ ↦ trivial)]
      dsimp only [Scheme.Hom.appLE]
      rw [Category.assoc]
      congr 1
      exact (Scheme.Hom.map_appLE fP (le_rfl : UZ ≤ fP ⁻¹ᵁ Ui) (homOfLE hle_top_Ui).op).symm
    have hval := congrArg (fun g ↦ g.hom c) hfP_sq
    change (fP.app Ui).hom (eUi.hom.hom (polyNToAwayEquiv.{u} N i (MvPolynomial.C c))) = _
    rw [h1]
    exact hval.symm
  have haeval_rename : ∀ q : MvPolynomial (Fin N) K,
      MvPolynomial.aeval gen (MvPolynomial.rename Fin.castSucc q) = res (πUZ q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp [hπUZ_C c]
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p₁ j h₁ =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X, h₁, gen, Fin.snoc_castSucc]
  have haeval_surj :
      Function.Surjective (MvPolynomial.aeval gen : MvPolynomial (Fin (N + 1)) K →ₐ[K] S) := by
    intro x
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers h_sec) x
    obtain ⟨q, hq⟩ := hπUZ_surj b
    refine ⟨MvPolynomial.rename Fin.castSucc q * (MvPolynomial.X (Fin.last N)) ^ k, ?_⟩
    rw [map_mul, map_pow, MvPolynomial.aeval_X, haeval_rename q, hq]
    have hinv : gen (Fin.last N) = IsLocalization.Away.invSelf (S := S) h_sec := by
      simp [gen, Fin.snoc_last]
    rw [hinv]
    have hmul_eq : x * (res h_sec) ^ k = res b := by
      have h1 : x * res (h_sec ^ k) = res b := hx
      simpa [map_pow] using h1
    have hinv_mul : res h_sec * IsLocalization.Away.invSelf (S := S) h_sec = 1 :=
      IsLocalization.Away.mul_invSelf (S := S) h_sec
    calc res b * (IsLocalization.Away.invSelf (S := S) h_sec) ^ k
        = (x * (res h_sec) ^ k) * (IsLocalization.Away.invSelf (S := S) h_sec) ^ k := by
          rw [hmul_eq]
      _ = x * (res h_sec * IsLocalization.Away.invSelf (S := S) h_sec) ^ k := by
          rw [mul_assoc, mul_pow]
      _ = x := by rw [hinv_mul, one_pow, mul_one]
  have hS_ft : Algebra.FiniteType K S :=
    Algebra.FiniteType.of_surjective (MvPolynomial.aeval gen) haeval_surj
  -- Step 1: Noether normalization + Primitive element on `S`:
  obtain ⟨s, ι, hι_inj, hι_fin⟩ := exists_finite_inj_algHom_of_fg K S
  let A := MvPolynomial (Fin s) K
  let : Algebra A S := ι.toRingHom.toAlgebra
  have hAS_fin : Module.Finite A S := hι_fin
  have hAS_int : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
  let F := FractionRing A
  let L := FractionRing S
  have hA_ufd : UniqueFactorizationMonoid A := MvPolynomial.uniqueFactorizationMonoid (Fin s)
  have hA_ic : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let ιF : F →+* L := IsFractionRing.map (A := A) (B := S) (K := F) (L := L) hι_inj
  let : Algebra F L := ιF.toAlgebra
  have hAL_tower_F : IsScalarTower A F L := ⟨fun a x y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1
    rw [IsScalarTower.algebraMap_apply A S L a]
    change ιF (algebraMap A F a) = algebraMap S L (ι a)
    exact IsLocalization.map_eq _ a⟩
  have hAL_tower_S : IsScalarTower A S L := inferInstance
  have hclear_elem : ∀ b : S, b ≠ 0 → ∃ (r : S) (a : A), a ≠ 0 ∧ r * b = ι a := by
    intro b hb
    have hb_intL : IsIntegral A (algebraMap S L b) :=
      (hAS_int.isIntegral b).map (IsScalarTower.toAlgHom A S L)
    let pA : Polynomial A := minpoly A (algebraMap S L b)
    have hp_irr : Irreducible (pA.map (algebraMap A F)) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hb_intL]
      exact minpoly.irreducible (hb_intL.tower_top (R := A))
    have hp_ev : pA.eval₂ ι b = 0 := by
      apply IsFractionRing.injective S L
      rw [map_zero]
      have h1 : algebraMap S L (pA.eval₂ ι b) = Polynomial.aeval (algebraMap S L b) pA := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl
      rw [h1]; exact minpoly.aeval A (algebraMap S L b)
    have hp0_ne : pA.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hq_ev : q.eval₂ ι b = 0 := by
        have h1 : b * q.eval₂ ι b = 0 := by
          have := congrArg (Polynomial.eval₂ ι b) hq
          rw [hp_ev, Polynomial.eval₂_mul, Polynomial.eval₂_X] at this; exact this.symm
        exact (mul_eq_zero.mp h1).resolve_left hb
      have hq_map : (pA.map (algebraMap A F)) = Polynomial.X * (q.map (algebraMap A F)) := by
        rw [hq, Polynomial.map_mul, Polynomial.map_X]
      rcases hp_irr.isUnit_or_isUnit hq_map with hX | hqu
      · exact Polynomial.not_isUnit_X hX
      · have hqF_ev : Polynomial.aeval (algebraMap S L b) (q.map (algebraMap A F)) = 0 := by
          rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
          have h1 : Polynomial.eval₂ (algebraMap A L) (algebraMap S L b) q =
              algebraMap S L (q.eval₂ ι b) := by rw [Polynomial.hom_eval₂]; rfl
          rw [h1, hq_ev, map_zero]
        obtain ⟨u, hu⟩ := hqu
        have h1 : Polynomial.aeval (algebraMap S L b) (u * u⁻¹ : Polynomial F) = 1 := by
          rw [Units.mul_inv, map_one]
        rw [map_mul, hu, hqF_ev, zero_mul] at h1
        exact zero_ne_one h1
    let q : Polynomial A := pA.divX
    have hsplit : Polynomial.X * q + Polynomial.C (pA.coeff 0) = pA := by
      rw [mul_comm, Polynomial.divX_mul_X_add]
    have hmul : (-(q.eval₂ ι b)) * b = ι (pA.coeff 0) := by
      have h1 := congrArg (Polynomial.eval₂ ι b) hsplit
      rw [hp_ev, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at h1
      change (-(q.eval₂ ι b)) * b = (ι : A →+* S) (pA.coeff 0)
      linear_combination -h1
    exact ⟨-(q.eval₂ ι b), pA.coeff 0, hp0_ne, hmul⟩
  have hFL_fin : FiniteDimensional F L := by
    obtain ⟨B₀, hB₀⟩ := hAS_fin.fg_top
    refine Module.Finite.of_fg_top ⟨B₀.image (algebraMap S L), ?_⟩
    rw [eq_top_iff]; intro x _
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors S) x
    obtain ⟨r, a, ha_ne, hra⟩ := hclear_elem den (mem_nonZeroDivisors_iff_ne_zero.mp hden)
    have hmem_span : r * num ∈ Submodule.span A (B₀ : Set S) := hB₀.symm ▸ trivial
    have hx_eq : x = (algebraMap A F a)⁻¹ • algebraMap S L (r * num) := by
      have haF_ne : algebraMap A F a ≠ 0 :=
        (IsFractionRing.injective A F).ne_iff' (map_zero _) |>.mpr ha_ne
      have haL_ne : algebraMap F L (algebraMap A F a) ≠ 0 :=
        (RingHom.injective (algebraMap F L)).ne_iff' (map_zero _) |>.mpr haF_ne
      apply mul_left_cancel₀ haL_ne
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ haF_ne, map_one, one_mul]
      have h1 : algebraMap F L (algebraMap A F a) = algebraMap S L (ι a) := by
        rw [← IsScalarTower.algebraMap_apply A F L a, IsScalarTower.algebraMap_apply A S L a]; rfl
      rw [h1, ← hra, map_mul, map_mul]
      calc algebraMap S L r * algebraMap S L den * x
          = algebraMap S L r * (x * algebraMap S L den) := by ring
        _ = algebraMap S L r * algebraMap S L num := by rw [hx]
    rw [hx_eq]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c y _ hy ↦ ?_) hmem_span
    · exact Submodule.subset_span (by rw [Finset.coe_image]; exact Set.mem_image_of_mem _ hy)
    · have hsm : algebraMap S L (c • y) = algebraMap A F c • algebraMap S L y := by
        change algebraMap S L (ι c * y) = algebraMap F L (algebraMap A F c) * algebraMap S L y
        have h1 : algebraMap F L (algebraMap A F c) = algebraMap S L (ι c) := by
          rw [← IsScalarTower.algebraMap_apply A F L c, IsScalarTower.algebraMap_apply A S L c]; rfl
        rw [map_mul, h1]
      rw [hsm]; exact Submodule.smul_mem _ _ hy
  have hF_char0 : CharZero F := by
    have hinjK : Function.Injective ((algebraMap A F).comp (algebraMap K A)) :=
      (IsFractionRing.injective A F).comp (MvPolynomial.C_injective (Fin s) K)
    have : CharZero K := ⟨fun m n h ↦ Nat.cast_injective (congrArg ULift.down h)⟩
    exact charZero_of_injective_algebraMap (R := K) (A := F) hinjK
  have hFL_sep : Algebra.IsSeparable F L :=
    ⟨fun x ↦ (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩
  obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element F L
  obtain ⟨⟨s₁, ⟨s₂, hs₂⟩⟩, hα_eq⟩ := IsLocalization.surj (nonZeroDivisors S) α
  obtain ⟨r₀, a₀, ha₀_ne, hr₀⟩ := hclear_elem s₂ (mem_nonZeroDivisors_iff_ne_zero.mp hs₂)
  let θ : S := r₀ * s₁
  have hθ_eq : algebraMap S L θ = algebraMap A F a₀ • α := by
    have h1 : algebraMap F L (algebraMap A F a₀) = algebraMap S L (ι a₀) := by
      rw [← IsScalarTower.algebraMap_apply A F L a₀, IsScalarTower.algebraMap_apply A S L a₀]; rfl
    rw [Algebra.smul_def, h1, ← hr₀]; dsimp only [θ]; rw [map_mul, map_mul, ← hα_eq]; ring
  have hθ_gen : IntermediateField.adjoin F ({algebraMap S L θ} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hα_gen, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have ha₀F : algebraMap A F a₀ ≠ 0 :=
      (IsFractionRing.injective A F).ne_iff' (map_zero _) |>.mpr ha₀_ne
    have hα_expr : α = (algebraMap A F a₀)⁻¹ • algebraMap S L θ := by
      rw [hθ_eq, smul_smul, inv_mul_cancel₀ ha₀F, one_smul]
    rw [hα_expr]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F _)
  have hθ_intL : IsIntegral A (algebraMap S L θ) :=
    (hAS_int.isIntegral θ).map (IsScalarTower.toAlgHom A S L)
  let P : Polynomial A := minpoly A (algebraMap S L θ)
  have hP_monic : P.Monic := minpoly.monic hθ_intL
  let PF : Polynomial F := P.map (algebraMap A F)
  have hPF_eq : PF = minpoly F (algebraMap S L θ) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' F hθ_intL).symm
  have hPF_irr : Irreducible PF := hPF_eq ▸ minpoly.irreducible (hθ_intL.tower_top (R := A))
  have hP_eval : P.eval₂ ι θ = 0 := by
    apply IsFractionRing.injective S L; rw [map_zero]
    have h1 : algebraMap S L (P.eval₂ ι θ) = Polynomial.aeval (algebraMap S L θ) P := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl
    rw [h1]; exact minpoly.aeval A (algebraMap S L θ)
  have hclear_poly : ∀ qF : Polynomial F,
      ∃ (dA : A) (qA : Polynomial A),
        dA ≠ 0 ∧ qA.map (algebraMap A F) = Polynomial.C (algebraMap A F dA) * qF := by
    intro qF
    have hcoeff : ∀ n ∈ qF.support, ∃ (num den : A), den ≠ 0 ∧
        algebraMap A F den * qF.coeff n = algebraMap A F num := by
      intro n _
      obtain ⟨⟨num, ⟨den, hden⟩⟩, hspec⟩ := IsLocalization.surj (nonZeroDivisors A) (qF.coeff n)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, by rw [mul_comm, hspec]⟩
    let denF : ℕ → A := fun n ↦ if hn : n ∈ qF.support then (hcoeff n hn).choose_spec.choose else 1
    let dA : A := ∏ n ∈ qF.support, denF n
    have hd_ne : dA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn ↦ by
      dsimp only [denF]; simp only [hn, ↓reduceDIte]
      exact (hcoeff n hn).choose_spec.choose_spec.1
    have hterm : ∀ n : ℕ, ∃ c : A, algebraMap A F c = algebraMap A F dA * qF.coeff n := by
      intro n
      by_cases hn : n ∈ qF.support
      · let rest : A := ∏ k ∈ qF.support.erase n, denF k
        have hd_split : dA = rest * denF n := by
          dsimp only [dA, rest]; rw [mul_comm, Finset.mul_prod_erase _ _ hn]
        let num := (hcoeff n hn).choose
        have hspec : algebraMap A F (denF n) * qF.coeff n = algebraMap A F num := by
          dsimp only [denF]; simp only [hn, ↓reduceDIte]
          exact (hcoeff n hn).choose_spec.choose_spec.2
        refine ⟨rest * num, ?_⟩
        rw [hd_split, map_mul, map_mul, mul_assoc, hspec]
      · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]⟩
    let qA : Polynomial A := ∑ n ∈ qF.support, Polynomial.monomial n (hterm n).choose
    refine ⟨dA, qA, hd_ne, ?_⟩
    ext n; rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]; dsimp only [qA]
    have hsum_c : (∑ k ∈ qF.support, Polynomial.monomial k (hterm k).choose).coeff n =
        ∑ k ∈ qF.support, (Polynomial.monomial k (hterm k).choose).coeff n :=
      map_sum (Polynomial.lcoeff A n) _ qF.support
    have hmono : ∀ k : ℕ, (Polynomial.monomial k (hterm k).choose).coeff n =
        if k = n then (hterm k).choose else 0 := fun k ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsum_c, map_sum]
    by_cases hn : n ∈ qF.support
    · rw [Finset.sum_eq_single n]
      · rw [hmono n]; simp [(hterm n).choose_spec]
      · intro k _ hkn; rw [hmono k]; simp [hkn]
      · intro h; exact (h hn).elim
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
          have hkn : k ≠ n := fun h ↦ hn (h ▸ hk); rw [hmono k]; simp [hkn]),
        Polynomial.notMem_support_iff.mp hn, mul_zero]
  obtain ⟨uF, vF, huvF⟩ := hPF_irr.separable
  obtain ⟨du, uA, hdu_ne, huA⟩ := hclear_poly uF
  obtain ⟨dv, vA, hdv_ne, hvA⟩ := hclear_poly vF
  let d₁ : A := du * dv
  have hd₁_ne : d₁ ≠ 0 := mul_ne_zero hdu_ne hdv_ne
  let u₁ : Polynomial A := Polynomial.C dv * uA
  let v₁ : Polynomial A := Polynomial.C du * vA
  have hcopA : u₁ * P + v₁ * P.derivative = Polynomial.C d₁ := by
    apply Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
    simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C, u₁, v₁, d₁, huA, hvA]
    change Polynomial.C (algebraMap A F dv) * (Polynomial.C (algebraMap A F du) * uF) * PF +
        Polynomial.C (algebraMap A F du) * (Polynomial.C (algebraMap A F dv) * vF) * PF.derivative =
      Polynomial.C (algebraMap A F (du * dv))
    calc Polynomial.C (algebraMap A F dv) * (Polynomial.C (algebraMap A F du) * uF) * PF +
          Polynomial.C (algebraMap A F du) * (Polynomial.C (algebraMap A F dv) * vF) * PF.derivative
        = Polynomial.C (algebraMap A F du * algebraMap A F dv) *
            (uF * PF + vF * PF.derivative) := by rw [map_mul]; ring
      _ = Polynomial.C (algebraMap A F (du * dv)) := by rw [huvF, mul_one, ← map_mul]
  have hgen_expr : ∀ a : Fin (N + 1), ∃ (da : A) (Qa : Polynomial A),
      da ≠ 0 ∧ ι da * gen a = Qa.eval₂ ι θ := by
    intro a
    have hmem : algebraMap S L (gen a) ∈
        (IntermediateField.adjoin F ({algebraMap S L θ} : Set L)).toSubalgebra :=
      hθ_gen.symm ▸ trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        ((hθ_intL.tower_top (R := A)).isAlgebraic),
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨qF, hqF⟩ := hmem
    obtain ⟨da, Qa, hda_ne, hQa⟩ := hclear_poly qF
    refine ⟨da, Qa, hda_ne, ?_⟩
    apply IsFractionRing.injective S L; rw [map_mul]
    have h1 : algebraMap S L (Qa.eval₂ ι θ) = Polynomial.aeval (algebraMap S L θ) Qa := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl
    have hqF' : Polynomial.aeval (algebraMap S L θ) qF = algebraMap S L (gen a) := hqF
    rw [h1, ← Polynomial.aeval_map_algebraMap (R := A) (A := F), hQa, map_mul,
      Polynomial.aeval_C, hqF']
    have h2 : algebraMap S L (ι da) = algebraMap F L (algebraMap A F da) := by
      rw [← IsScalarTower.algebraMap_apply A F L da, IsScalarTower.algebraMap_apply A S L da]; rfl
    rw [h2]
  choose da Qa hda_ne hQa using hgen_expr
  let g : A := d₁ * ∏ a : Fin (N + 1), da a
  have hg_ne : g ≠ 0 := mul_ne_zero hd₁_ne (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hda_ne a)
  have hd₁_dvd_g : d₁ ∣ g := dvd_mul_right d₁ _
  have hda_dvd_g : ∀ a : Fin (N + 1), da a ∣ g := fun a ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem da (Finset.mem_univ a)) d₁
  have hS_repr : ∀ x : S, ∃ (M₀ : ℕ) (q : Polynomial A), ι (g ^ M₀) * x = q.eval₂ ι θ := by
    intro x
    obtain ⟨q₀, rfl⟩ := haeval_surj x
    induction q₀ using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, Polynomial.C (MvPolynomial.C c), ?_⟩
      simp only [pow_zero, map_one, one_mul, MvPolynomial.aeval_C, Polynomial.eval₂_C]
      change algebraMap K S c = ι (algebraMap K A c); exact (ι.commutes c).symm
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨N₁, q₁, hq₁⟩ := h₁; obtain ⟨N₂, q₂, hq₂⟩ := h₂
      refine ⟨N₁ + N₂, Polynomial.C (g ^ N₂) * q₁ + Polynomial.C (g ^ N₁) * q₂, ?_⟩
      rw [map_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, mul_add, pow_add, map_mul]
      calc ι (g ^ N₁) * ι (g ^ N₂) * MvPolynomial.aeval gen p₁ +
            ι (g ^ N₁) * ι (g ^ N₂) * MvPolynomial.aeval gen p₂
          = ι (g ^ N₂) * (ι (g ^ N₁) * MvPolynomial.aeval gen p₁) +
            ι (g ^ N₁) * (ι (g ^ N₂) * MvPolynomial.aeval gen p₂) := by ring
        _ = ι (g ^ N₂) * q₁.eval₂ ι θ + ι (g ^ N₁) * q₂.eval₂ ι θ := by rw [hq₁, hq₂]
    | mul_X p₁ a h₁ =>
      obtain ⟨N₁, q₁, hq₁⟩ := h₁; obtain ⟨ca, hca⟩ := hda_dvd_g a
      refine ⟨N₁ + 1, q₁ * (Polynomial.C ca * Qa a), ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, pow_succ, map_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have hga : ι g * gen a = ι ca * (Qa a).eval₂ ι θ := by
        rw [hca, map_mul, mul_comm (ι (da a)), mul_assoc, hQa a]
      calc ι (g ^ N₁) * ι g * (MvPolynomial.aeval gen p₁ * gen a)
          = (ι (g ^ N₁) * MvPolynomial.aeval gen p₁) * (ι g * gen a) := by ring
        _ = q₁.eval₂ ι θ * (ι ca * (Qa a).eval₂ ι θ) := by rw [hq₁, hga]
  have hP_dvd_ker : ∀ q : Polynomial A, q.eval₂ ι θ = 0 → P ∣ q := by
    intro q hq
    have hrem : (q %ₘ P).eval₂ ι θ = 0 := by
      have hev := congrArg (Polynomial.eval₂ ι θ) (Polynomial.modByMonic_add_div q P)
      rw [hq, Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_eval, zero_mul, add_zero] at hev
      exact hev
    have hremF : (q %ₘ P).map (algebraMap A F) = 0 := by
      have hrem_aeval :
          Polynomial.aeval (algebraMap S L θ) ((q %ₘ P).map (algebraMap A F)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
        have h1 : Polynomial.eval₂ (algebraMap A L) (algebraMap S L θ) (q %ₘ P) =
            algebraMap S L ((q %ₘ P).eval₂ ι θ) := by rw [Polynomial.hom_eval₂]; rfl
        rw [h1, hrem, map_zero]
      have hdvd : PF ∣ (q %ₘ P).map (algebraMap A F) :=
        hPF_eq ▸ minpoly.dvd F (algebraMap S L θ) hrem_aeval
      by_contra hne0
      have hdeg_le : PF.degree ≤ ((q %ₘ P).map (algebraMap A F)).degree :=
        Polynomial.degree_le_of_dvd hdvd hne0
      have hdeg_lt : (q %ₘ P).degree < P.degree := Polynomial.degree_modByMonic_lt q hP_monic
      rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective A F),
        Polynomial.degree_map_eq_of_injective (IsFractionRing.injective A F)] at hdeg_le
      exact not_lt_of_ge hdeg_le hdeg_lt
    have hrem0 : q %ₘ P = 0 :=
      Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
        (hremF.trans (Polynomial.map_zero _).symm)
    have hdiv := Polynomial.modByMonic_add_div q P
    rw [hrem0, zero_add] at hdiv
    exact ⟨q /ₘ P, hdiv.symm⟩
  -- Step 2: Covering locus `W = {z | g(z) ≠ 0} ⊆ ℂ^s` and fiber points in `U_Z ⊆ Z_reg(ℂ)`!
  let gC : MvPolynomial (Fin s) ℂ := unliftMvPoly g
  have hgC_ne : gC ≠ 0 := fun h0 ↦ hg_ne (unliftMvPoly_injective (h0.trans (map_zero _).symm))
  let W : Set (Fin s → ℂ) := {z | MvPolynomial.eval z gC ≠ 0}
  have hW_conn : IsConnected W := isConnected_mvPolynomial_ne_zero hgC_ne
  let PC : Polynomial (MvPolynomial (Fin s) ℂ) := P.map unliftMvPoly
  let uC : Polynomial (MvPolynomial (Fin s) ℂ) := u₁.map unliftMvPoly
  let vC : Polynomial (MvPolynomial (Fin s) ℂ) := v₁.map unliftMvPoly
  let d₁C : MvPolynomial (Fin s) ℂ := unliftMvPoly d₁
  have hPC_monic : PC.Monic := hP_monic.map unliftMvPoly
  have hcopC : uC * PC + vC * PC.derivative = Polynomial.C d₁C := by
    have h1 := congrArg (Polynomial.map unliftMvPoly) hcopA
    simpa [PC, uC, vC, d₁C, Polynomial.derivative_map] using h1
  let m : ℕ := PC.natDegree
  have hW_d₁ : ∀ z ∈ W, MvPolynomial.eval z d₁C ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨c, hc⟩ := hd₁_dvd_g
    apply hz
    have : gC = d₁C * unliftMvPoly c := by dsimp only [gC, d₁C]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  have hW_da : ∀ z ∈ W, ∀ a : Fin (N + 1), MvPolynomial.eval z (unliftMvPoly (da a)) ≠ 0 :=
    fun z hz a h0 ↦ by
      obtain ⟨c, hc⟩ := hda_dvd_g a
      apply hz
      have : gC = unliftMvPoly (da a) * unliftMvPoly c := by dsimp only [gC]; rw [hc, map_mul]
      rw [this, map_mul, h0, zero_mul]
  let Ug : Z.Opens := Z.basicOpen (ι g)
  have hUg_le_V : Ug ≤ V := Z.basicOpen_le (ι g)
  have hUg_ne : (Ug : Set Z).Nonempty := by
    have hιg_ne : ι g ≠ 0 := fun h0 ↦ hg_ne (hι_inj (h0.trans (map_zero _).symm))
    have h0_prime : (⊥ : Ideal S).IsPrime := ⟨by simp, fun {a b} hab ↦ mul_eq_zero.mp hab⟩
    let p0 : Spec Γ(Z, V) := (⟨⊥, h0_prime⟩ : PrimeSpectrum Γ(Z, V))
    refine ⟨hV_aff.fromSpec p0, ?_⟩
    have hmem : hV_aff.fromSpec p0 ∈ (V : Set Z) := by
      rw [← hV_aff.range_fromSpec]; exact Set.mem_range_self p0
    have hprime_eq : hV_aff.primeIdealOf ⟨hV_aff.fromSpec p0, hmem⟩ = p0 :=
      hV_aff.fromSpec.isOpenEmbedding.injective (hV_aff.fromSpec_primeIdealOf ⟨_, hmem⟩)
    change (⟨hV_aff.fromSpec p0, hmem⟩ : V).val ∈ Z.basicOpen (ι g)
    rw [hV_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hmem⟩ (ι g), hprime_eq]
    exact hιg_ne
  have hUg_dense := (zariskiOpen_dense_in_subvarietySmoothComplexPoints (d := d) (p := p)
    (toSpecY := toSpecC) η hη Ug hUg_ne).2
  have hιc : ∀ a : A, (ι : A →+* S) a = ι a := fun _ ↦ rfl
  let evAf (z : Fin s → ℂ) : A →+* K := ULift.ringEquiv.symm.toRingHom.comp (evalMvPolyC.{u} z)
  have hevAf_down : ∀ (z : Fin s → ℂ) (a : A),
      (evAf z a).down = MvPolynomial.eval z (unliftMvPoly a) :=
    fun z a ↦ (eval_unliftMvPoly z a).symm
  have hevAf_g : ∀ z ∈ W, evAf z g ≠ 0 := fun z hz h0 ↦ hz (by
    change MvPolynomial.eval z (unliftMvPoly g) = 0
    rw [eval_unliftMvPoly]; exact congrArg ULift.down h0)
  have hevAT_P : ∀ (z : Fin s → ℂ) (t : ℂ), (PC.map (MvPolynomial.eval z)).eval t = 0 →
      pmEval₂Hom (evAf z) (ULift.up t) P = 0 := by
    intro z t ht; apply ULift.ext
    have hΨ : ULift.ringEquiv.toRingHom.comp (evAf z) =
        (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext (hevAf_down z)
    have ht' : Polynomial.eval₂ ((MvPolynomial.eval z).comp unliftMvPoly) t P = 0 := by
      have h0 := ht; dsimp only [PC] at h0; rwa [Polynomial.eval_map, Polynomial.eval₂_map] at h0
    have h1 : ULift.ringEquiv.toRingHom (Polynomial.eval₂ (evAf z) (ULift.up t) P) = 0 := by
      rw [Polynomial.hom_eval₂, hΨ]; exact ht'
    exact h1
  have hfiber_exists : ∀ (z : Fin s → ℂ), z ∈ W → ∀ (t : ℂ),
      (PC.map (MvPolynomial.eval z)).eval t = 0 →
      ∃ φ : S →ₐ[K] K, ∀ (x : S) (M₀ : ℕ) (q : Polynomial A), ι (g ^ M₀) * x = q.eval₂ ι θ →
        φ x = pmEval₂Hom (evAf z) (ULift.up t) q / (evAf z g) ^ M₀ := by
    intro z hz t ht
    have hevA_g := hevAf_g z hz
    have hevAT_zero : ∀ q : Polynomial A, q.eval₂ ι θ = 0 →
        pmEval₂Hom (evAf z) (ULift.up t) q = 0 := fun q hq ↦ by
      obtain ⟨r, hr⟩ := hP_dvd_ker q hq
      rw [hr, map_mul, hevAT_P z t ht, zero_mul]
    have hwd : ∀ (x : S) (N₁ N₂ : ℕ) (q₁ q₂ : Polynomial A),
        ι (g ^ N₁) * x = q₁.eval₂ ι θ → ι (g ^ N₂) * x = q₂.eval₂ ι θ →
        pmEval₂Hom (evAf z) (ULift.up t) q₁ / (evAf z g) ^ N₁ =
          pmEval₂Hom (evAf z) (ULift.up t) q₂ / (evAf z g) ^ N₂ := fun x N₁ N₂ q₁ q₂ h₁ h₂ ↦ by
      have hker : (Polynomial.C (g ^ N₂) * q₁ - Polynomial.C (g ^ N₁) * q₂).eval₂ ι θ = 0 := by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_C, ← h₁, ← h₂]; simp only [hιc]; ring
      have he0 := hevAT_zero _ hker
      rw [map_sub, map_mul, map_mul, pmEval₂Hom_C, pmEval₂Hom_C,
        map_pow, map_pow, sub_eq_zero] at he0
      rw [div_eq_div_iff (pow_ne_zero N₁ hevA_g) (pow_ne_zero N₂ hevA_g)]
      linear_combination he0
    let val : S → K := fun x ↦
      pmEval₂Hom (evAf z) (ULift.up t) (hS_repr x).choose_spec.choose /
        (evAf z g) ^ (hS_repr x).choose
    have hval_spec : ∀ (x : S) (M₀ : ℕ) (q : Polynomial A),
        ι (g ^ M₀) * x = q.eval₂ ι θ →
        val x = pmEval₂Hom (evAf z) (ULift.up t) q / (evAf z g) ^ M₀ := fun x M₀ q hq ↦
      hwd x _ M₀ _ q (hS_repr x).choose_spec.choose_spec hq
    refine ⟨
      { toFun := val
        map_one' := by rw [hval_spec 1 0 1 (by simp), map_one, pow_zero, div_one]
        map_mul' := fun x y ↦ by
          obtain ⟨N₁, q₁, h₁⟩ := hS_repr x; obtain ⟨N₂, q₂, h₂⟩ := hS_repr y
          rw [hval_spec x N₁ q₁ h₁, hval_spec y N₂ q₂ h₂,
            hval_spec (x * y) (N₁ + N₂) (q₁ * q₂) (by
              rw [pow_add, map_mul, Polynomial.eval₂_mul, ← h₁, ← h₂]; ring),
            map_mul, pow_add, div_mul_div_comm]
        map_zero' := by rw [hval_spec 0 0 0 (by simp), map_zero, pow_zero, div_one]
        map_add' := fun x y ↦ by
          obtain ⟨N₁, q₁, h₁⟩ := hS_repr x; obtain ⟨N₂, q₂, h₂⟩ := hS_repr y
          rw [hval_spec x N₁ q₁ h₁, hval_spec y N₂ q₂ h₂,
            hval_spec (x + y) (N₁ + N₂)
              (Polynomial.C (g ^ N₂) * q₁ + Polynomial.C (g ^ N₁) * q₂) (by
                rw [pow_add, map_mul, mul_add, Polynomial.eval₂_add, Polynomial.eval₂_mul,
                  Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, ← h₁, ← h₂]
                simp only [hιc]; ring),
            map_add, map_mul, map_mul, pmEval₂Hom_C, pmEval₂Hom_C,
            map_pow, map_pow, pow_add, div_add_div _ _ (pow_ne_zero N₁ hevA_g)
              (pow_ne_zero N₂ hevA_g)]
          congr 1; ring
        commutes' := fun c ↦ by
          rw [hval_spec (algebraMap K S c) 0 (Polynomial.C (MvPolynomial.C c)) (by
            simp only [pow_zero, map_one, one_mul, Polynomial.eval₂_C]; exact (ι.commutes c).symm),
            pow_zero, div_one, pmEval₂Hom_C]
          change ULift.up (evalMvPolyC.{u} z (MvPolynomial.C c)) = c
          rw [evalMvPolyC_C] },
      fun x M₀ q hq ↦ hval_spec x M₀ q hq⟩
  choose fiberHom hfiberHom_spec using hfiber_exists
  let fiberZ (z : Fin s → ℂ) (hz : z ∈ W) (t : ℂ)
      (ht : (PC.map (MvPolynomial.eval z)).eval t = 0) : ComplexPoints toSpecZ :=
    complexPointOfAlgHom hV_aff (fiberHom z hz t ht)
  have hfiberZ_memV : ∀ z hz t ht, (fiberZ z hz t ht).toSchemePoint ∈ V :=
    fun z hz t ht ↦ complexPointOfAlgHom_mem hV_aff (fiberHom z hz t ht)
  have hfiberZ_eval : ∀ z hz t ht (x : S),
      complexPointEval (fiberZ z hz t ht) V (hfiberZ_memV z hz t ht) x =
        fiberHom z hz t ht x :=
    fun z hz t ht x ↦ complexPointEval_complexPointOfAlgHom hV_aff (fiberHom z hz t ht) x
  have hfiberZ_memZreg : ∀ z hz t ht,
      ComplexPoints.map (subvarietyIncl η) rfl (fiberZ z hz t ht) ∈ Zreg := fun z hz t ht ↦ by
    refine ⟨⟨fiberZ z hz t ht, rfl⟩, ?_⟩
    rintro ⟨w, hw_notreg, hw_eq⟩
    have hzw : w = (fiberZ z hz t ht).toSchemePoint :=
      (subvarietyIncl η).isClosedEmbedding.injective hw_eq
    exact hw_notreg (hzw ▸ hV_le_reg (hfiberZ_memV z hz t ht))
  let fiberPt (z : Fin s → ℂ) (hz : z ∈ W) (t : ℂ)
      (ht : (PC.map (MvPolynomial.eval z)).eval t = 0) : Zreg :=
    ⟨ComplexPoints.map (subvarietyIncl η) rfl (fiberZ z hz t ht), hfiberZ_memZreg z hz t ht⟩
  have hfiberPt_memUZ : ∀ z hz t ht, fiberPt z hz t ht ∈ U_Z := fun z hz t ht ↦
    hV_le_Bcompl _ (hfiberZ_memV z hz t ht)
  have hfiberPt_projMem : ∀ z hz t ht,
      ComplexPoints.map e.hom e.comm (fiberPt z hz t ht).val ∈
        (projSpaceOpenChart.{u} N i).source := fun z hz t ht ↦ by
    have h1 : ComplexPoints.map e.hom e.comm (fiberPt z hz t ht).val =
        ComplexPoints.map fP hfP_comm (fiberZ z hz t ht) := by
      apply Subtype.ext; change (fiberZ z hz t ht).val ≫ subvarietyIncl η ≫ e.hom = _; rfl
    rw [h1]
    exact hV_le_UZ (hfiberZ_memV z hz t ht)
  have hfiberPt_chartCoord : ∀ z hz t ht (k : Fin N),
      projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm (fiberPt z hz t ht).val) k =
        (((Qa (Fin.castSucc k)).map unliftMvPoly).map (MvPolynomial.eval z)).eval t /
          MvPolynomial.eval z (unliftMvPoly (da (Fin.castSucc k))) := by
    intro z hz t ht k
    have h1 : ComplexPoints.map e.hom e.comm (fiberPt z hz t ht).val =
        ComplexPoints.map fP hfP_comm (fiberZ z hz t ht) := by
      apply Subtype.ext; change (fiberZ z hz t ht).val ≫ subvarietyIncl η ≫ e.hom = _; rfl
    rw [h1]
    have hmemUZ : (fiberZ z hz t ht).toSchemePoint ∈ UZ := hV_le_UZ (hfiberZ_memV z hz t ht)
    have hcoord_eq : (complexPointEval (fiberZ z hz t ht) V (hfiberZ_memV z hz t ht)
        (gen (Fin.castSucc k))).down =
        projSpaceOpenChart.{u} N i (ComplexPoints.map fP hfP_comm (fiberZ z hz t ht)) k := by
      have hgk : gen (Fin.castSucc k) =
          (Z.presheaf.map (homOfLE hV_le_UZ).op).hom (πUZ (MvPolynomial.X k)) := by
        simp [gen, Fin.snoc_castSucc, res]; rfl
      rw [hgk, complexPointEval_res (fiberZ z hz t ht) hV_le_UZ (hfiberZ_memV z hz t ht)]
      change (complexPointEval (fiberZ z hz t ht) (fP ⁻¹ᵁ projBasicOpen.{u} N i) hmemUZ
        ((eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i (MvPolynomial.X k)))).down = _
      rw [polyNToAwayEquiv_X, ← complexPointEval_pullback_projChart (fiberZ z hz t ht) N i
        fP hfP_comm hmemUZ]
      have hy_src : ComplexPoints.map fP hfP_comm (fiberZ z hz t ht) ∈ projChartSet.{u} N i :=
        hmemUZ
      change (projPointChartRingHom (ComplexPoints.map fP hfP_comm (fiberZ z hz t ht)) i hmemUZ
        (coordRatio.{u} N i (i.succAbove k))).down =
        projSpaceOpenChart.{u} N i (ComplexPoints.map fP hfP_comm (fiberZ z hz t ht)) k
      rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
      rfl
    rw [← hcoord_eq, hfiberZ_eval]
    have hda_eq : (fiberHom z hz t ht (ι (da (Fin.castSucc k)))).down =
        MvPolynomial.eval z (unliftMvPoly (da (Fin.castSucc k))) := by
      have h := hfiberHom_spec z hz t ht (ι (da (Fin.castSucc k))) 0
        (Polynomial.C (da (Fin.castSucc k))) (by simp)
      rw [pmEval₂Hom_C, pow_zero, div_one] at h
      exact (congrArg ULift.down h).trans (hevAf_down z _)
    have hι_ev : ∀ a : A, (fiberHom z hz t ht (ι a)).down = MvPolynomial.eval z (unliftMvPoly a) :=
      fun a ↦ by
        have h := hfiberHom_spec z hz t ht (ι a) 0 (Polynomial.C a) (by simp)
        rw [pmEval₂Hom_C, pow_zero, div_one] at h
        exact (congrArg ULift.down h).trans (hevAf_down z a)
    have hθ_ev : (fiberHom z hz t ht θ).down = t := by
      have h := hfiberHom_spec z hz t ht θ 0 Polynomial.X (by simp)
      rw [pmEval₂Hom_X, pow_zero, div_one] at h
      exact congrArg ULift.down h
    have hmul := congrArg (fun x : S ↦ (fiberHom z hz t ht x).down) (hQa (Fin.castSucc k))
    rw [map_mul] at hmul
    change (fiberHom z hz t ht (ι (da (Fin.castSucc k)))).down *
        (fiberHom z hz t ht (gen (Fin.castSucc k))).down = _ at hmul
    have hQa_ev : (fiberHom z hz t ht ((Qa (Fin.castSucc k)).eval₂ ι θ)).down =
        (((Qa (Fin.castSucc k)).map unliftMvPoly).map (MvPolynomial.eval z)).eval t := by
      let ψ : S →+* ℂ := ULift.ringEquiv.toRingHom.comp (fiberHom z hz t ht).toRingHom
      have hψ := Polynomial.hom_eval₂ (Qa (Fin.castSucc k)) (ι : A →+* S) ψ θ
      have hc : ψ.comp (ι : A →+* S) = (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext hι_ev
      have hψθ : ψ θ = t := hθ_ev
      change ψ ((Qa (Fin.castSucc k)).eval₂ (ι : A →+* S) θ) = _
      rw [hψ, hc, hψθ, Polynomial.eval_map, Polynomial.eval₂_map]
    rw [hda_eq, hQa_ev] at hmul
    exact eq_div_of_mul_eq (hW_da z hz (Fin.castSucc k)) (by rw [mul_comm]; exact hmul)
  have hfiberPt_surj : ∀ (y : Zreg) (z_pt : ComplexPoints toSpecZ),
      ComplexPoints.map (subvarietyIncl η) rfl z_pt = y.val → z_pt.toSchemePoint ∈ Ug →
      ∃ (z : Fin s → ℂ) (hz : z ∈ W) (t : ℂ) (ht : (PC.map (MvPolynomial.eval z)).eval t = 0),
        y = fiberPt z hz t ht := by
    intro y z_pt hz_eq hzUg
    have hzV : z_pt.toSchemePoint ∈ V := hUg_le_V hzUg
    let φ : S →ₐ[K] K := complexPointEvalAlgHom z_pt V hzV
    let z : Fin s → ℂ := fun k ↦ (φ (ι (MvPolynomial.X k))).down
    have hφι : ∀ a : A, (φ (ι a)).down = MvPolynomial.eval z (unliftMvPoly a) := fun a ↦ by
      have hhom : ULift.ringEquiv.toRingHom.comp (φ.toRingHom.comp ι.toRingHom) =
          (MvPolynomial.eval z).comp unliftMvPoly := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change (φ (ι (MvPolynomial.C c))).down =
            MvPolynomial.eval z (unliftMvPoly (MvPolynomial.C c))
          have h1 : ι (MvPolynomial.C c) = algebraMap K S c := ι.commutes c
          rw [h1, AlgHom.commutes]
          simp only [unliftMvPoly, MvPolynomial.map_C, MvPolynomial.eval_C]; rfl
        · intro k
          change (φ (ι (MvPolynomial.X k))).down =
            MvPolynomial.eval z (unliftMvPoly (MvPolynomial.X k))
          simp [unliftMvPoly, z]
      exact RingHom.congr_fun hhom a
    have hzW : z ∈ W := by
      change MvPolynomial.eval z gC ≠ 0
      rw [← hφι g]
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero z_pt hzV (ι g)).mp hzUg
      intro h0; exact hne (ULift.ext h0)
    let t : ℂ := (φ θ).down
    have ht : (PC.map (MvPolynomial.eval z)).eval t = 0 := by
      let ψ : S →+* ℂ := ULift.ringEquiv.toRingHom.comp φ.toRingHom
      have hψ := Polynomial.hom_eval₂ P (ι : A →+* S) ψ θ
      have hc : ψ.comp (ι : A →+* S) = (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext hφι
      have hψθ : ψ θ = t := rfl
      have h0 : ψ (P.eval₂ (ι : A →+* S) θ) = 0 := by
        change ψ (P.eval₂ ι θ) = 0; rw [hP_eval, map_zero]
      rw [hψ, hc, hψθ] at h0
      simpa [PC, Polynomial.eval_map, Polynomial.eval₂_map] using h0
    refine ⟨z, hzW, t, ht, ?_⟩
    have hφ_eq : φ = fiberHom z hzW t ht := by
      apply AlgHom.ext; intro x
      obtain ⟨M₀, q, hq⟩ := hS_repr x
      rw [hfiberHom_spec z hzW t ht x M₀ q hq]
      apply ULift.ext
      have h1 : (φ (ι (g ^ M₀))).down * (φ x).down = (φ (q.eval₂ ι θ)).down := by
        change (φ (ι (g ^ M₀)) * φ x).down = (φ (q.eval₂ ι θ)).down
        rw [← map_mul, hq]
      have h2 : (φ (ι (g ^ M₀))).down = (MvPolynomial.eval z gC) ^ M₀ := by
        rw [hφι (g ^ M₀), map_pow, map_pow]
      have h3 : (φ (q.eval₂ ι θ)).down = (pmEval₂Hom (evAf z) (ULift.up t) q).down := by
        let ψ : S →+* ℂ := ULift.ringEquiv.toRingHom.comp φ.toRingHom
        have hψ := Polynomial.hom_eval₂ q (ι : A →+* S) ψ θ
        have hc : ψ.comp (ι : A →+* S) = (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext hφι
        have hψ2 := Polynomial.hom_eval₂ q (evAf z) ULift.ringEquiv.toRingHom (ULift.up t)
        have hc2 : ULift.ringEquiv.toRingHom.comp (evAf z) =
            (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext (hevAf_down z)
        change ψ (q.eval₂ (ι : A →+* S) θ) =
          ULift.ringEquiv.toRingHom (Polynomial.eval₂ (evAf z) (ULift.up t) q)
        rw [hψ, hc, hψ2, hc2]; rfl
      rw [h2, h3] at h1
      have hg_pow_ne : (MvPolynomial.eval z gC) ^ M₀ ≠ 0 := pow_ne_zero M₀ hzW
      change (φ x).down = (pmEval₂Hom (evAf z) (ULift.up t) q).down / ((evAf z g).down) ^ M₀
      rw [hevAf_down z g]
      exact eq_div_of_mul_eq hg_pow_ne (by rw [mul_comm]; exact h1)
    -- Compare the two complex points via their affine chart coordinates in `D₊(X_i) ⊂ ℙ^N`:
    apply Subtype.ext
    apply (isClosedEmbedding_map_of_isClosedImmersion e.hom e.comm).injective
    have hy_src : ComplexPoints.map e.hom e.comm y.val ∈ (projSpaceOpenChart.{u} N i).source := by
      have h1 : ComplexPoints.map e.hom e.comm y.val = ComplexPoints.map fP hfP_comm z_pt := by
        apply Subtype.ext; rw [← hz_eq]; rfl
      rw [h1]; exact hV_le_UZ hzV
    have hfib_src := hfiberPt_projMem z hzW t ht
    apply (projSpaceOpenChart.{u} N i).injOn hy_src hfib_src
    funext k
    have hy_eq : projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm y.val) k =
        (φ (gen (Fin.castSucc k))).down := by
      have h1 : ComplexPoints.map e.hom e.comm y.val = ComplexPoints.map fP hfP_comm z_pt := by
        apply Subtype.ext; rw [← hz_eq]; rfl
      rw [h1]
      have hgk : gen (Fin.castSucc k) =
          (Z.presheaf.map (homOfLE hV_le_UZ).op).hom (πUZ (MvPolynomial.X k)) := by
        simp [gen, Fin.snoc_castSucc, res]; rfl
      change _ = (complexPointEval z_pt V hzV (gen (Fin.castSucc k))).down
      rw [hgk, complexPointEval_res z_pt hV_le_UZ hzV]
      change _ = (complexPointEval z_pt (fP ⁻¹ᵁ projBasicOpen.{u} N i) (hV_le_UZ hzV)
        ((eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i (MvPolynomial.X k)))).down
      rw [polyNToAwayEquiv_X, ← complexPointEval_pullback_projChart z_pt N i fP hfP_comm
        (hV_le_UZ hzV)]
      have hy_src' : ComplexPoints.map fP hfP_comm z_pt ∈ projChartSet.{u} N i := hV_le_UZ hzV
      change projSpaceOpenChart.{u} N i (ComplexPoints.map fP hfP_comm z_pt) k =
        (projPointChartRingHom (ComplexPoints.map fP hfP_comm z_pt) i (hV_le_UZ hzV)
          (coordRatio.{u} N i (i.succAbove k))).down
      rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src']
      rfl
    have hfib_eq : projSpaceOpenChart.{u} N i
        (ComplexPoints.map e.hom e.comm (fiberPt z hzW t ht).val) k =
        (fiberHom z hzW t ht (gen (Fin.castSucc k))).down := by
      have h1 : ComplexPoints.map e.hom e.comm (fiberPt z hzW t ht).val =
          ComplexPoints.map fP hfP_comm (fiberZ z hzW t ht) := by
        apply Subtype.ext; rfl
      rw [h1]
      have hgk : gen (Fin.castSucc k) =
          (Z.presheaf.map (homOfLE hV_le_UZ).op).hom (πUZ (MvPolynomial.X k)) := by
        simp [gen, Fin.snoc_castSucc, res]; rfl
      rw [← hfiberZ_eval z hzW t ht (gen (Fin.castSucc k)), hgk,
        complexPointEval_res (fiberZ z hzW t ht) hV_le_UZ (hfiberZ_memV z hzW t ht)]
      change _ = (complexPointEval (fiberZ z hzW t ht) (fP ⁻¹ᵁ projBasicOpen.{u} N i)
        (hV_le_UZ (hfiberZ_memV z hzW t ht))
        ((eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i (MvPolynomial.X k)))).down
      rw [polyNToAwayEquiv_X, ← complexPointEval_pullback_projChart (fiberZ z hzW t ht) N i fP
        hfP_comm (hV_le_UZ (hfiberZ_memV z hzW t ht))]
      have hf_src' : ComplexPoints.map fP hfP_comm (fiberZ z hzW t ht) ∈ projChartSet.{u} N i :=
        hV_le_UZ (hfiberZ_memV z hzW t ht)
      change projSpaceOpenChart.{u} N i (ComplexPoints.map fP hfP_comm (fiberZ z hzW t ht)) k =
        (projPointChartRingHom (ComplexPoints.map fP hfP_comm (fiberZ z hzW t ht)) i
          (hV_le_UZ (hfiberZ_memV z hzW t ht)) (coordRatio.{u} N i (i.succAbove k))).down
      rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hf_src']
      rfl
    rw [hy_eq, hfib_eq, hφ_eq]
  -- Step 3: Assume `U_Z` is disconnected into `Aset, Bset` closed in `Zreg`, and factor `P`!
  by_contra hnot_conn
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot_conn
  push Not at hnot_conn
  obtain ⟨Aset, Bset, hA_cl, hB_cl, hcov, hdisj, hA_ne, hB_ne⟩ := hnot_conn
  have hAB_disj : ∀ y ∈ U_Z, y ∈ Aset → y ∈ Bset → False := fun y hyU hA hB ↦ by
    have hmem : y ∈ U_Z ∩ (Aset ∩ Bset) := ⟨hyU, hA, hB⟩
    rw [hdisj] at hmem; exact hmem
  have hAU_open : IsOpen (U_Z ∩ Aset) := by
    have hEq : U_Z ∩ Aset = U_Z ∩ Bsetᶜ := by
      ext y; constructor
      · rintro ⟨hyU, hyA⟩; exact ⟨hyU, fun hyB ↦ hAB_disj y hyU hyA hyB⟩
      · rintro ⟨hyU, hyB⟩; exact ⟨hyU, (hcov hyU).resolve_right hyB⟩
    rw [hEq]; exact hU_open.inter hB_cl.isOpen_compl
  have hBU_open : IsOpen (U_Z ∩ Bset) := by
    have hEq : U_Z ∩ Bset = U_Z ∩ Asetᶜ := by
      ext y; constructor
      · rintro ⟨hyU, hyB⟩; exact ⟨hyU, fun hyA ↦ hAB_disj y hyU hyA hyB⟩
      · rintro ⟨hyU, hyA⟩; exact ⟨hyU, (hcov hyU).resolve_left hyA⟩
    rw [hEq]; exact hU_open.inter hA_cl.isOpen_compl
  have hA_Ug_ne : ∃ (y : Zreg) (z_pt : ComplexPoints toSpecZ),
      y ∈ U_Z ∩ Aset ∧ ComplexPoints.map (subvarietyIncl η) rfl z_pt = y.val ∧
        z_pt.toSchemePoint ∈ Ug := by
    obtain ⟨y, hyU, hyB_not⟩ := Set.not_subset.mp hB_ne
    have hyA : y ∈ U_Z ∩ Aset := ⟨hyU, (hcov hyU).resolve_right hyB_not⟩
    obtain ⟨y', hy'A, z_pt, hz_eq, hzUg⟩ :=
      dense_iff_inter_open.mp hUg_dense (U_Z ∩ Aset) hAU_open ⟨y, hyA⟩
    exact ⟨y', z_pt, hy'A, hz_eq, hzUg⟩
  have hB_Ug_ne : ∃ (y : Zreg) (z_pt : ComplexPoints toSpecZ),
      y ∈ U_Z ∩ Bset ∧ ComplexPoints.map (subvarietyIncl η) rfl z_pt = y.val ∧
        z_pt.toSchemePoint ∈ Ug := by
    obtain ⟨y, hyU, hyA_not⟩ := Set.not_subset.mp hA_ne
    have hyB : y ∈ U_Z ∩ Bset := ⟨hyU, (hcov hyU).resolve_left hyA_not⟩
    obtain ⟨y', hy'B, z_pt, hz_eq, hzUg⟩ :=
      dense_iff_inter_open.mp hUg_dense (U_Z ∩ Bset) hBU_open ⟨y, hyB⟩
    exact ⟨y', z_pt, hy'B, hz_eq, hzUg⟩
  let rootsA (z : Fin s → ℂ) (hz : z ∈ W) : Finset ℂ :=
    ((PC.map (MvPolynomial.eval z)).roots.toFinset).filter fun t ↦
      if ht : (PC.map (MvPolynomial.eval z)).eval t = 0 then fiberPt z hz t ht ∈ Aset else False
  let rootsB (z : Fin s → ℂ) (hz : z ∈ W) : Finset ℂ :=
    ((PC.map (MvPolynomial.eval z)).roots.toFinset).filter fun t ↦
      if ht : (PC.map (MvPolynomial.eval z)).eval t = 0 then fiberPt z hz t ht ∈ Bset else False
  have hbranch_const : ∀ (z₀ : Fin s → ℂ) (hz₀ : z₀ ∈ W),
      ∃ (r : ℝ) (_ : 0 < r) (hsub : Metric.ball z₀ r ⊆ W)
        (ρ : Fin m → (Fin s → ℂ) → ℂ) (JA JB : Finset (Fin m)),
        (∀ j : Fin m, ContDiffOn ℂ ω (ρ j) (Metric.ball z₀ r)) ∧
        (∀ z ∈ Metric.ball z₀ r, Function.Injective (fun j ↦ ρ j z)) ∧
        (∀ (z : Fin s → ℂ) (hz : z ∈ Metric.ball z₀ r),
          rootsA z (hsub hz) = JA.image (fun j ↦ ρ j z) ∧
          rootsB z (hsub hz) = JB.image (fun j ↦ ρ j z)) := by
    intro z₀ hz₀
    obtain ⟨r₁, ρ, hr₁, _, hρ_cd, hρ_inj, hρ_iff⟩ :=
      exists_local_holomorphic_roots PC uC vC hPC_monic d₁C hcopC z₀ (hW_d₁ z₀ hz₀)
    have hmv_cont : ∀ q : MvPolynomial (Fin s) ℂ,
        Continuous (fun z : Fin s → ℂ ↦ MvPolynomial.eval z q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simpa using continuous_const
      | add p₁ p₂ h₁ h₂ =>
        have : (fun z ↦ MvPolynomial.eval z (p₁ + p₂)) =
            fun z ↦ MvPolynomial.eval z p₁ + MvPolynomial.eval z p₂ := funext fun _ ↦ map_add _ _ _
        rw [this]; exact h₁.add h₂
      | mul_X p₁ k h₁ =>
        have : (fun z ↦ MvPolynomial.eval z (p₁ * MvPolynomial.X k)) =
            fun z ↦ MvPolynomial.eval z p₁ * z k := funext fun _ ↦ by simp
        rw [this]; exact h₁.mul (continuous_apply k)
    have hW_open : IsOpen W := isOpen_ne.preimage (hmv_cont gC)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball z₀ r ⊆ W :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
    have hsub₁ : Metric.ball z₀ r ⊆ Metric.ball z₀ r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    let Bball := Metric.ball z₀ r
    let σ (j : Fin m) (z : Bball) : Zreg :=
      fiberPt z.val (hsub z.prop) (ρ j z.val)
        ((hρ_iff z.val (hsub₁ z.prop) (ρ j z.val)).mpr ⟨j, rfl⟩)
    have hσ_cont : ∀ j : Fin m, Continuous (σ j) := by
      intro j
      have hρj_cont : Continuous (fun z : Bball ↦ ρ j z.val) :=
        (hρ_cd j).continuousOn.comp_continuous continuous_subtypeVal (fun z ↦ hsub₁ z.prop)
      have hchart_cont : Continuous (fun z : Bball ↦
          projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm (σ j z).val)) := by
        refine continuous_pi fun k ↦ ?_
        have hEq : (fun z : Bball ↦
            projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm (σ j z).val) k) =
            fun z : Bball ↦
              (((Qa (Fin.castSucc k)).map unliftMvPoly).map (MvPolynomial.eval z.val)).eval
                (ρ j z.val) /
                MvPolynomial.eval z.val (unliftMvPoly (da (Fin.castSucc k))) :=
          funext fun z ↦ hfiberPt_chartCoord z.val (hsub z.prop) (ρ j z.val) _ k
        rw [hEq]
        refine Continuous.div ?_
          ((hmv_cont (unliftMvPoly (da (Fin.castSucc k)))).comp continuous_subtypeVal)
          (fun z ↦ hW_da z.val (hsub z.prop) (Fin.castSucc k))
        let QaC := (Qa (Fin.castSucc k)).map unliftMvPoly
        have hsum : (fun z : Bball ↦ (QaC.map (MvPolynomial.eval z.val)).eval (ρ j z.val)) =
            fun z : Bball ↦ ∑ l ∈ Finset.range (QaC.natDegree + 1),
              MvPolynomial.eval z.val (QaC.coeff l) * (ρ j z.val) ^ l := by
          funext z
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
          refine Finset.sum_congr rfl fun l _ ↦ by rw [Polynomial.coeff_map]
        rw [hsum]
        have hfin_cont : ∀ (Sfin : Finset ℕ) (f : ℕ → Bball → ℂ),
            (∀ l ∈ Sfin, Continuous (f l)) → Continuous (fun z ↦ ∑ l ∈ Sfin, f l z) := by
          intro Sfin f hf
          induction Sfin using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert l₀ s₀ hl₀ ih =>
            have hEq' : (fun z ↦ ∑ l ∈ insert l₀ s₀, f l z) =
                fun z ↦ f l₀ z + ∑ l ∈ s₀, f l z := funext fun z ↦ Finset.sum_insert hl₀
            rw [hEq']
            exact (hf l₀ (Finset.mem_insert_self l₀ s₀)).add
              (ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))
        exact hfin_cont _ _ fun l _ ↦
          ((hmv_cont (QaC.coeff l)).comp continuous_subtypeVal).mul (hρj_cont.pow l)
      have hproj_cont : Continuous (fun z : Bball ↦
          ComplexPoints.map e.hom e.comm (σ j z).val) := by
        have hEq : (fun z : Bball ↦ ComplexPoints.map e.hom e.comm (σ j z).val) =
            (projSpaceOpenChart.{u} N i).symm ∘ fun z : Bball ↦
              projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm (σ j z).val) :=
          funext fun z ↦ ((projSpaceOpenChart.{u} N i).left_inv
            (hfiberPt_projMem z.val (hsub z.prop) (ρ j z.val) _)).symm
        rw [hEq]
        exact (projSpaceOpenChart.{u} N i).continuousOn_symm.comp_continuous hchart_cont
          (fun _ ↦ Set.mem_univ _)
      have hval_cont : Continuous (fun z : Bball ↦ (σ j z).val) :=
        ((isClosedEmbedding_map_of_isClosedImmersion e.hom e.comm).isInducing).continuous_iff.mpr
          hproj_cont
      exact continuous_induced_rng.mpr hval_cont
    have hBball_conn : ConnectedSpace Bball :=
      Subtype.connectedSpace ⟨⟨z₀, Metric.mem_ball_self hr⟩, (convex_ball z₀ r).isPreconnected⟩
    let z₀B : Bball := ⟨z₀, Metric.mem_ball_self hr⟩
    have hσ_dichot : ∀ j : Fin m,
        (σ j z₀B ∈ Aset → ∀ z : Bball, σ j z ∈ Aset) ∧
        (σ j z₀B ∈ Bset → ∀ z : Bball, σ j z ∈ Bset) := by
      intro j
      have hpreA_eq : σ j ⁻¹' Aset = σ j ⁻¹' (U_Z ∩ Aset) := by
        ext z; exact ⟨fun h ↦ ⟨hfiberPt_memUZ _ _ _ _, h⟩, fun h ↦ h.2⟩
      have hpreB_eq : σ j ⁻¹' Bset = σ j ⁻¹' (U_Z ∩ Bset) := by
        ext z; exact ⟨fun h ↦ ⟨hfiberPt_memUZ _ _ _ _, h⟩, fun h ↦ h.2⟩
      have hclopA : IsClopen (σ j ⁻¹' Aset) :=
        ⟨hA_cl.preimage (hσ_cont j), hpreA_eq ▸ hAU_open.preimage (hσ_cont j)⟩
      have hclopB : IsClopen (σ j ⁻¹' Bset) :=
        ⟨hB_cl.preimage (hσ_cont j), hpreB_eq ▸ hBU_open.preimage (hσ_cont j)⟩
      refine ⟨fun h0 z ↦ ?_, fun h0 z ↦ ?_⟩
      · rcases isClopen_iff.mp hclopA with hemp | huniv
        · have h0' : z₀B ∈ σ j ⁻¹' Aset := h0; rw [hemp] at h0'; exact h0'.elim
        · have hz_mem : z ∈ σ j ⁻¹' Aset := by rw [huniv]; trivial
          exact hz_mem
      · rcases isClopen_iff.mp hclopB with hemp | huniv
        · have h0' : z₀B ∈ σ j ⁻¹' Bset := h0; rw [hemp] at h0'; exact h0'.elim
        · have hz_mem : z ∈ σ j ⁻¹' Bset := by rw [huniv]; trivial
          exact hz_mem
    let JA : Finset (Fin m) := Finset.univ.filter fun j ↦ σ j z₀B ∈ Aset
    let JB : Finset (Fin m) := Finset.univ.filter fun j ↦ σ j z₀B ∈ Bset
    refine ⟨r, hr, hsub, ρ, JA, JB,
      fun j ↦ (hρ_cd j).mono hsub₁, fun z hz ↦ hρ_inj z (hsub₁ hz), fun z hz ↦ ?_⟩
    constructor
    · ext t
      simp only [rootsA, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def,
        Finset.mem_image, JA, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ht, htA⟩
        simp only [ht, ↓reduceDIte] at htA
        obtain ⟨j, rfl⟩ := (hρ_iff z (hsub₁ hz) t).mp ht
        refine ⟨j, ?_, rfl⟩
        by_contra hnotA
        have hB0 : σ j z₀B ∈ Bset :=
          (hcov (hfiberPt_memUZ _ _ _ _)).resolve_left hnotA
        have hBz : σ j ⟨z, hz⟩ ∈ Bset := (hσ_dichot j).2 hB0 ⟨z, hz⟩
        exact hAB_disj _ (hfiberPt_memUZ _ _ _ _) htA hBz
      · rintro ⟨j, hjA, rfl⟩
        have ht : (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 :=
          (hρ_iff z (hsub₁ hz) (ρ j z)).mpr ⟨j, rfl⟩
        refine ⟨ht, ?_⟩; simp only [ht, ↓reduceDIte]
        exact (hσ_dichot j).1 hjA ⟨z, hz⟩
    · ext t
      simp only [rootsB, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def,
        Finset.mem_image, JB, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ht, htB⟩
        simp only [ht, ↓reduceDIte] at htB
        obtain ⟨j, rfl⟩ := (hρ_iff z (hsub₁ hz) t).mp ht
        refine ⟨j, ?_, rfl⟩
        by_contra hnotB
        have hA0 : σ j z₀B ∈ Aset :=
          (hcov (hfiberPt_memUZ _ _ _ _)).resolve_right hnotB
        have hAz : σ j ⟨z, hz⟩ ∈ Aset := (hσ_dichot j).1 hA0 ⟨z, hz⟩
        exact hAB_disj _ (hfiberPt_memUZ _ _ _ _) hAz htB
      · rintro ⟨j, hjB, rfl⟩
        have ht : (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 :=
          (hρ_iff z (hsub₁ hz) (ρ j z)).mpr ⟨j, rfl⟩
        refine ⟨ht, ?_⟩; simp only [ht, ↓reduceDIte]
        exact (hσ_dichot j).2 hjB ⟨z, hz⟩
  let cardA : W → ℕ := fun z ↦ (rootsA z.val z.prop).card
  let cardB : W → ℕ := fun z ↦ (rootsB z.val z.prop).card
  have hW_conn_sub : ConnectedSpace W := Subtype.connectedSpace hW_conn
  have hcardA_loc : IsLocallyConstant cardA := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨z₀, hz₀⟩
    obtain ⟨r, hr, _, ρ, JA, _, _, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
    filter_upwards [(Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds
      (Metric.mem_ball_self hr)] with ⟨z, hz⟩ hz_ball
    change (rootsA z hz).card = (rootsA z₀ hz₀).card
    rw [(hroots_eq z hz_ball).1, (hroots_eq z₀ (Metric.mem_ball_self hr)).1,
      Finset.card_image_of_injective _ (hρ_inj z hz_ball),
      Finset.card_image_of_injective _ (hρ_inj z₀ (Metric.mem_ball_self hr))]
  have hcardB_loc : IsLocallyConstant cardB := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨z₀, hz₀⟩
    obtain ⟨r, hr, _, ρ, _, JB, _, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
    filter_upwards [(Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds
      (Metric.mem_ball_self hr)] with ⟨z, hz⟩ hz_ball
    change (rootsB z hz).card = (rootsB z₀ hz₀).card
    rw [(hroots_eq z hz_ball).2, (hroots_eq z₀ (Metric.mem_ball_self hr)).2,
      Finset.card_image_of_injective _ (hρ_inj z hz_ball),
      Finset.card_image_of_injective _ (hρ_inj z₀ (Metric.mem_ball_self hr))]
  obtain ⟨z_base, hz_base⟩ := hW_conn.nonempty
  let mA : ℕ := (rootsA z_base hz_base).card
  let mB : ℕ := (rootsB z_base hz_base).card
  have hcardA_eq : ∀ (z : Fin s → ℂ) (hz : z ∈ W), (rootsA z hz).card = mA := fun z hz ↦
    hcardA_loc.apply_eq_of_isPreconnected (s := Set.univ) (x := ⟨z, hz⟩) (y := ⟨z_base, hz_base⟩)
      isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  have hcardB_eq : ∀ (z : Fin s → ℂ) (hz : z ∈ W), (rootsB z hz).card = mB := fun z hz ↦
    hcardB_loc.apply_eq_of_isPreconnected (s := Set.univ) (x := ⟨z, hz⟩) (y := ⟨z_base, hz_base⟩)
      isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  have hmA_pos : 0 < mA := by
    obtain ⟨yA, zA_pt, hyA_set, hzA_eq, hzA_Ug⟩ := hA_Ug_ne
    obtain ⟨zA, hzA, tA, htA, rfl⟩ := hfiberPt_surj yA zA_pt hzA_eq hzA_Ug
    rw [← hcardA_eq zA hzA]
    refine Finset.card_pos.mpr ⟨tA, ?_⟩
    simp only [rootsA, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval zA)).ne_zero, Polynomial.IsRoot.def,
      htA, ↓reduceDIte]
    exact ⟨trivial, hyA_set.2⟩
  have hmB_pos : 0 < mB := by
    obtain ⟨yB, zB_pt, hyB_set, hzB_eq, hzB_Ug⟩ := hB_Ug_ne
    obtain ⟨zB, hzB, tB, htB, rfl⟩ := hfiberPt_surj yB zB_pt hzB_eq hzB_Ug
    rw [← hcardB_eq zB hzB]
    refine Finset.card_pos.mpr ⟨tB, ?_⟩
    simp only [rootsB, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval zB)).ne_zero, Polynomial.IsRoot.def,
      htB, ↓reduceDIte]
    exact ⟨trivial, hyB_set.2⟩
  have hPC_growth : ∀ j : Fin m, ∃ (Cj : ℝ) (Dj : ℕ), 0 ≤ Cj ∧
      ∀ z : Fin s → ℂ, ‖MvPolynomial.eval z (PC.coeff j.val)‖ ≤ Cj * (1 + ‖z‖) ^ Dj :=
    fun j ↦ mvPolynomial_norm_le_polyGrowth (PC.coeff j.val)
  choose Cj Dj hCj_nonneg hCj_bd using hPC_growth
  let Croot : ℝ := 1 + ∑ j : Fin m, Cj j
  let Droot : ℕ := Finset.univ.sup Dj
  have hCroot_ge : 1 ≤ Croot := by
    have : 0 ≤ ∑ j : Fin m, Cj j := Finset.sum_nonneg fun j _ ↦ hCj_nonneg j
    dsimp only [Croot]; linarith
  have hroot_bd : ∀ (z : Fin s → ℂ) (t : ℂ), (PC.map (MvPolynomial.eval z)).eval t = 0 →
      ‖t‖ ≤ Croot * (1 + ‖z‖) ^ Droot := fun z t ht ↦ by
    have hcau := cauchy_root_bound (hPC_monic.map (MvPolynomial.eval z)) ht
    have hdeg_eq : (PC.map (MvPolynomial.eval z)).natDegree = m :=
      hPC_monic.natDegree_map (MvPolynomial.eval z)
    rw [hdeg_eq, ← Fin.sum_univ_eq_sum_range] at hcau
    have hge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hpow1 : 1 ≤ (1 + ‖z‖) ^ Droot := one_le_pow₀ hge1
    calc ‖t‖ ≤ 1 + ∑ j : Fin m, ‖(PC.map (MvPolynomial.eval z)).coeff j.val‖ := hcau
      _ = 1 + ∑ j : Fin m, ‖MvPolynomial.eval z (PC.coeff j.val)‖ := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_map]
      _ ≤ 1 + ∑ j : Fin m, Cj j * (1 + ‖z‖) ^ Droot := by
        gcongr with j _
        exact (hCj_bd j z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hge1 (Finset.le_sup (f := Dj) (Finset.mem_univ j))) (hCj_nonneg j))
      _ = 1 + (∑ j : Fin m, Cj j) * (1 + ‖z‖) ^ Droot := by rw [← Finset.sum_mul]
      _ ≤ 1 * (1 + ‖z‖) ^ Droot + (∑ j : Fin m, Cj j) * (1 + ‖z‖) ^ Droot := by linarith
      _ = Croot * (1 + ‖z‖) ^ Droot := by dsimp only [Croot]; ring
  obtain ⟨PA_alg, hPA_monic, hPA_deg, hPA_eq⟩ :=
    build_monic_poly_factor_of_holomorphic_roots gC hgC_ne PC Croot Droot hCroot_ge hroot_bd
      rootsA mA hcardA_eq
      (fun z hz t ht ↦ by
        simp only [rootsA, Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
          Polynomial.IsRoot.def] at ht; exact ht.1)
      (fun z₀ hz₀ ↦ by
        obtain ⟨r, hr, hsub, ρ, JA, _, hρ_cd, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
        exact ⟨r, hr, hsub, ρ, JA, hρ_cd, hρ_inj, fun z hz ↦ (hroots_eq z hz).1⟩)
  obtain ⟨PB_alg, hPB_monic, hPB_deg, hPB_eq⟩ :=
    build_monic_poly_factor_of_holomorphic_roots gC hgC_ne PC Croot Droot hCroot_ge hroot_bd
      rootsB mB hcardB_eq
      (fun z hz t ht ↦ by
        simp only [rootsB, Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
          Polynomial.IsRoot.def] at ht; exact ht.1)
      (fun z₀ hz₀ ↦ by
        obtain ⟨r, hr, hsub, ρ, _, JB, hρ_cd, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
        exact ⟨r, hr, hsub, ρ, JB, hρ_cd, hρ_inj, fun z hz ↦ (hroots_eq z hz).2⟩)
  have hprod_eval : ∀ z (hz : z ∈ W),
      ((PA_alg * PB_alg).map unliftMvPoly).map (MvPolynomial.eval z) =
        PC.map (MvPolynomial.eval z) := by
    intro z hz
    rw [Polynomial.map_mul, Polynomial.map_mul, hPA_eq z hz, hPB_eq z hz]
    have hdisj_AB : Disjoint (rootsA z hz) (rootsB z hz) := by
      rw [Finset.disjoint_left]; intro t htA htB
      simp only [rootsA, rootsB, Finset.mem_filter] at htA htB
      have ht0 : (PC.map (MvPolynomial.eval z)).eval t = 0 := by
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
          Polynomial.IsRoot.def] at htA
        exact htA.1
      simp only [ht0, ↓reduceDIte] at htA htB
      exact hAB_disj _ (hfiberPt_memUZ z hz t ht0) htA.2 htB.2
    have hunion_AB : rootsA z hz ∪ rootsB z hz = (PC.map (MvPolynomial.eval z)).roots.toFinset := by
      ext t; simp only [Finset.mem_union, rootsA, rootsB, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ht
        have ht0 : (PC.map (MvPolynomial.eval z)).eval t = 0 := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots
            (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def] at ht; exact ht
        rcases hcov (hfiberPt_memUZ z hz t ht0) with hA | hB
        · exact Or.inl ⟨ht, by simp [ht0, hA]⟩
        · exact Or.inr ⟨ht, by simp [ht0, hB]⟩
    rw [← Finset.prod_union hdisj_AB, hunion_AB]
    have hsep_z : (PC.map (MvPolynomial.eval z)).Separable := by
      have hmap := congrArg (Polynomial.map (MvPolynomial.eval z)) hcopC
      simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        Polynomial.map_C] at hmap
      refine ⟨Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * uC.map (MvPolynomial.eval z),
        Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * vC.map (MvPolynomial.eval z), ?_⟩
      calc Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * uC.map (MvPolynomial.eval z) *
              PC.map (MvPolynomial.eval z) +
            Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * vC.map (MvPolynomial.eval z) *
              (PC.map (MvPolynomial.eval z)).derivative
          = Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ *
              (uC.map (MvPolynomial.eval z) * PC.map (MvPolynomial.eval z) +
                vC.map (MvPolynomial.eval z) * (PC.map (MvPolynomial.eval z)).derivative) := by ring
        _ = Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ *
              Polynomial.C (MvPolynomial.eval z d₁C) := by rw [hmap]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (hW_d₁ z hz), map_one]
    have hnodup_z : (PC.map (MvPolynomial.eval z)).roots.Nodup := Polynomial.nodup_roots hsep_z
    have hcard_z : (PC.map (MvPolynomial.eval z)).roots.card =
        (PC.map (MvPolynomial.eval z)).natDegree :=
      ((IsAlgClosed.splits (PC.map (MvPolynomial.eval z))).natDegree_eq_card_roots).symm
    have hprod_ms : (∏ t ∈ (PC.map (MvPolynomial.eval z)).roots.toFinset,
          (Polynomial.X - Polynomial.C t)) =
        (Multiset.map (fun t ↦ Polynomial.X - Polynomial.C t)
          (PC.map (MvPolynomial.eval z)).roots).prod := by
      change ((PC.map (MvPolynomial.eval z)).roots.toFinset.val.map
        (fun t ↦ Polynomial.X - Polynomial.C t)).prod = _
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup_z]
    rw [hprod_ms]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (hPC_monic.map (MvPolynomial.eval z)) hcard_z
  have hP_fact : P = PA_alg * PB_alg := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change P.coeff k = (PA_alg * PB_alg).coeff k
    apply unliftMvPoly_injective
    have hmul0 :
        gC * (unliftMvPoly (P.coeff k) - unliftMvPoly ((PA_alg * PB_alg).coeff k)) = 0 := by
      apply MvPolynomial.funext; intro z; rw [map_zero, map_mul, map_sub]
      by_cases hz : z ∈ W
      · have h1 := congrArg (fun r : Polynomial ℂ ↦ r.coeff k) (hprod_eval z hz)
        simp only [Polynomial.coeff_map, PC] at h1; rw [h1, sub_self, mul_zero]
      · have hg0 : MvPolynomial.eval z gC = 0 := not_not.mp hz; rw [hg0, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hgC_ne)
  have hPF_fact : PF = PA_alg.map (algebraMap A F) * PB_alg.map (algebraMap A F) := by
    dsimp only [PF]; rw [hP_fact, Polynomial.map_mul]
  rcases hPF_irr.isUnit_or_isUnit hPF_fact with huA | huB
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huA
    rw [hPA_monic.natDegree_map, hPA_deg] at hdeg0; omega
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huB
    rw [hPB_monic.natDegree_map, hPB_deg] at hdeg0; omega

end SubvarietyConnectednessAndGlobalChernConn

-- === SECTION 7: Global Poincaré–Lelong Theorem and Unconditional Lefschetz (1, 1) ===

section GlobalPoincareLelongAndLefschetzOneOne

/-- Canonical `ℂ`-linear equivalence `((Fin d' → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] (Fin (d' + 1) → ℂ)`
joining tangential coordinates `w' : Fin d' → ℂ` and normal coordinate `z₁ : Fin 1 → ℂ`. -/
def prodFinOneEquiv (d' : ℕ) :
    ((Fin d' → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] (Fin (d' + 1) → ℂ) where
  toFun p := Fin.snoc (α := fun _ ↦ ℂ) p.1 (p.2 0)
  invFun w := (fun k : Fin d' ↦ w k.castSucc, fun _ : Fin 1 ↦ w (Fin.last d'))
  map_add' p q := by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  map_smul' c p := by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  left_inv p := by
    apply Prod.ext
    · funext k; simp
    · funext j; fin_cases j; simp
  right_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · change Continuous (fun p : (Fin d' → ℂ) × (Fin 1 → ℂ) ↦
        Fin.snoc (α := fun _ ↦ ℂ) p.1 (p.2 0) (Fin.last d'))
      simp_rw [Fin.snoc_last]
      exact (continuous_apply (0 : Fin 1)).comp continuous_snd
    · change Continuous (fun p : (Fin d' → ℂ) × (Fin 1 → ℂ) ↦
        Fin.snoc (α := fun _ ↦ ℂ) p.1 (p.2 0) k.castSucc)
      simp_rw [Fin.snoc_castSucc]
      exact (continuous_apply k).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun k ↦ continuous_apply k.castSucc).prodMk
      (continuous_pi fun _ ↦ continuous_apply (Fin.last d'))

private lemma prodFinOneEquiv_symm_mem_ball_iff {d' : ℕ} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (w : Fin (d' + 1) → ℂ) :
    (prodFinOneEquiv d').symm w ∈
        Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : Fin 1 → ℂ) r₂ ↔
      w ∈ (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂) := by
  have hfst : ((prodFinOneEquiv d').symm w).1 = (splitLastMeasurableEquiv d' w).1 := by
    funext k
    change w k.castSucc = w ((Fin.last d').succAbove k)
    rw [Fin.succAbove_last]
  have hsnd : (((prodFinOneEquiv d').symm w).2 ∈ Metric.ball (0 : Fin 1 → ℂ) r₂) ↔
      (splitLastMeasurableEquiv d' w).2 ∈ Metric.ball (0 : ℂ) r₂ := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, pi_norm_lt_iff hr₂]
    constructor
    · intro h; exact h 0
    · intro h j; fin_cases j; exact h
  simp only [Set.mem_preimage, Set.mem_prod, hfst, hsnd]

private lemma prodFinOneEquiv_symm_snoc {d' : ℕ} (w' : Fin d' → ℂ) :
    (prodFinOneEquiv d').symm (Fin.snoc (α := fun _ ↦ ℂ) w' 0) = (w', (0 : Fin 1 → ℂ)) := by
  apply Prod.ext
  · funext k; change Fin.snoc (α := fun _ ↦ ℂ) w' 0 k.castSucc = w' k; simp
  · funext j; fin_cases j; change Fin.snoc (α := fun _ ↦ ℂ) w' 0 (Fin.last d') = 0; simp

private lemma prodFinOneEquiv_ball_isOpen {d' : ℕ} (r₁ r₂ : ℝ) :
    IsOpen ((splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) r₁ ×ˢ Metric.ball (0 : ℂ) r₂)) := by
  have hEq_sp : (splitLastMeasurableEquiv d' : (Fin (d' + 1) → ℂ) → (Fin d' → ℂ) × ℂ) =
      fun x ↦ (fun k : Fin d' ↦ x k.castSucc, x (Fin.last d')) := by
    funext x; apply Prod.ext
    · funext k; change x ((Fin.last d').succAbove k) = x k.castSucc; rw [Fin.succAbove_last]
    · rfl
  have hcont : Continuous (splitLastMeasurableEquiv d') := by
    rw [hEq_sp]
    exact (continuous_pi fun k : Fin d' ↦ continuous_apply k.castSucc).prodMk
      (continuous_apply (Fin.last d'))
  exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hcont

/-- Shrink a `HolomorphicSubmanifoldChart` to smaller ball radii `(r₁', r₂')`. -/
private def shrinkHolomorphicSubmanifoldChart {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z)
    (r₁' r₂' : ℝ) (hr₁' : 0 < r₁') (hr₂' : 0 < r₂') (hle₁ : r₁' ≤ Φ.r₁) (hle₂ : r₂' ≤ Φ.r₂) :
    HolomorphicSubmanifoldChart d p toSpecC η z := by
  let B : Set ((Fin (d - p) → ℂ) × (Fin p → ℂ)) :=
    Metric.ball (0 : Fin (d - p) → ℂ) r₁' ×ˢ Metric.ball (0 : Fin p → ℂ) r₂'
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_sub : B ⊆ Φ.toOpenPartialHomeomorph.target := by
    rw [Φ.target_eq]
    exact Set.prod_mono (Metric.ball_subset_ball hle₁) (Metric.ball_subset_ball hle₂)
  let sOpen : Set (ComplexPoints toSpecC) := Φ.toOpenPartialHomeomorph.symm '' B
  have hsOpen_eq : sOpen = Φ.toOpenPartialHomeomorph.source ∩ Φ.toOpenPartialHomeomorph ⁻¹' B := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Φ.toOpenPartialHomeomorph.map_target (hB_sub hw), ?_⟩
      change Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm w) ∈ B
      rw [Φ.toOpenPartialHomeomorph.right_inv (hB_sub hw)]; exact hw
    · rintro ⟨hy, hyB⟩
      exact ⟨Φ.toOpenPartialHomeomorph y, hyB, Φ.toOpenPartialHomeomorph.left_inv hy⟩
  have hsOpen_isOpen : IsOpen sOpen := by
    rw [hsOpen_eq]
    exact Φ.toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
      Φ.toOpenPartialHomeomorph.open_source hB_open
  let eNew := Φ.toOpenPartialHomeomorph.restrOpen sOpen hsOpen_isOpen
  have hsrc : eNew.source = sOpen := by
    change Φ.toOpenPartialHomeomorph.source ∩ sOpen = sOpen
    exact Set.inter_eq_right.mpr fun _ ⟨w, hw, hweq⟩ ↦
      hweq ▸ Φ.toOpenPartialHomeomorph.map_target (hB_sub hw)
  have htgt : eNew.target = B := by
    change Φ.toOpenPartialHomeomorph.target ∩ Φ.toOpenPartialHomeomorph.symm ⁻¹' sOpen = B
    ext w; constructor
    · rintro ⟨hwt, ⟨w', hw', hww'⟩⟩
      have heq := congrArg Φ.toOpenPartialHomeomorph hww'
      rw [Φ.toOpenPartialHomeomorph.right_inv (hB_sub hw'),
        Φ.toOpenPartialHomeomorph.right_inv hwt] at heq
      exact heq ▸ hw'
    · intro hw; exact ⟨hB_sub hw, ⟨w, hw, rfl⟩⟩
  have hsrc_sub : eNew.source ⊆ Φ.toOpenPartialHomeomorph.source :=
    Set.inter_subset_left
  refine
    { toOpenPartialHomeomorph := eNew
      r₁ := r₁'
      r₂ := r₂'
      hr₁ := hr₁'
      hr₂ := hr₂'
      target_eq := htgt
      mem_source := by
        rw [hsrc, hsOpen_eq]
        exact ⟨Φ.mem_source, by
          change Φ.toOpenPartialHomeomorph z ∈ B
          rw [Φ.map_base]
          exact ⟨Metric.mem_ball_self hr₁', Metric.mem_ball_self hr₂'⟩⟩
      map_base := Φ.map_base
      disjoint_sing := Φ.disjoint_sing.mono_left hsrc_sub
      mem_subvariety_iff := fun y hy ↦ Φ.mem_subvariety_iff y (hsrc_sub hy)
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono hsrc_sub
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono (htgt ▸ hB_sub) }

/-- Biholomorphic change-of-variables formula for top `(2n)`-form integrals on open subsets of
`ℂ^n`: since every `ℂ`-linear map has non-negative real determinant `|det_ℂ|² ≥ 0`, orientation is
preserved identically! -/
private lemma integral_pullback_bihol {n : ℕ}
    {Ω V : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (ψ ψinv : (Fin n → ℂ) → (Fin n → ℂ))
    (hψ_cd : ContDiffOn ℂ ∞ ψ Ω)
    (hψ_maps : Set.MapsTo ψ Ω V) (hψinv_maps : Set.MapsTo ψinv V Ω)
    (hleft : ∀ w ∈ Ω, ψinv (ψ w) = w) (hright : ∀ y ∈ V, ψ (ψinv y) = y)
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ)) :
    (∫ y in V, α y (stdRealBasis n)) =
      ∫ w in Ω, ((α (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w)) (stdRealBasis n) := by
  have hψ_img : ψ '' Ω = V := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact hψ_maps hw
    · intro hy; exact ⟨ψinv y, hψinv_maps hy, hright y hy⟩
  have hψ_inj : Set.InjOn ψ Ω := fun w₁ hw₁ w₂ hw₂ h ↦ by
    rw [← hleft w₁ hw₁, ← hleft w₂ hw₂, h]
  have hψ_fd : ∀ w ∈ Ω, HasFDerivWithinAt ψ (fderiv ℝ ψ w) Ω w := fun w hw ↦
    (((hψ_cd.contDiffAt (hΩ.mem_nhds hw)).restrict_scalars ℝ).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← hψ_img,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.measurableSet hψ_fd
      hψ_inj]
  refine setIntegral_congr_fun hΩ.measurableSet fun w hw ↦ ?_
  have hψ_diffC : DifferentiableAt ℂ ψ w :=
    (hψ_cd.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hfd_eq : fderiv ℝ ψ w = (fderiv ℂ ψ w).restrictScalars ℝ :=
    (hψ_diffC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hdet_nn : 0 ≤ LinearMap.det (fderiv ℝ ψ w).toLinearMap := by
    rw [hfd_eq]
    have h1 : ((fderiv ℂ ψ w).restrictScalars ℝ).toLinearMap =
        (fderiv ℂ ψ w).toLinearMap.restrictScalars ℝ := rfl
    rw [h1, det_restrictScalars_complex]
    exact Complex.normSq_nonneg _
  have habs : |(fderiv ℝ ψ w).det| = LinearMap.det (fderiv ℝ ψ w).toLinearMap :=
    abs_of_nonneg hdet_nn
  rw [habs, Complex.real_smul, ← topAlt_compCLM_stdRealBasis (α (ψ w)) (fderiv ℝ ψ w)]
  rfl

/-- Global Hermitian squared norm `‖s(x)‖_h² = e^{-φ_a(x)} |s_a(x)|²` of a global holomorphic
section `s ∈ H⁰(M, L)`. -/
private def hermHolSectionNormSq {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L) (x : M) : ℝ :=
  Real.exp (-L.weight (L.covers x).choose x) * Complex.normSq (s.localVal (L.covers x).choose x)

private lemma hermHolSectionNormSq_eq {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L)
    (a : Fin L.numOpens) {x : M} (hx : x ∈ L.cover a) :
    hermHolSectionNormSq s x = Real.exp (-L.weight a x) * Complex.normSq (s.localVal a x) := by
  let b := (L.covers x).choose
  have hb : x ∈ L.cover b := (L.covers x).choose_spec
  change Real.exp (-L.weight b x) * Complex.normSq (s.localVal b x) = _
  rw [s.compat b a hb hx, map_mul, ← mul_assoc, L.metric_compat b a hb hx]

private lemma hermHolSectionNormSq_nonneg {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L) (x : M) :
    0 ≤ hermHolSectionNormSq s x :=
  mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)

private lemma hermHolSectionLogPlusEps_smooth {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L)
    {ε : ℝ} (hε : 0 < ε)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) :
    ContDiffOn ℝ ∞ ((fun x ↦ Real.log (hermHolSectionNormSq s x + ε)) ∘ e.symm) e.target := by
  intro w hw
  obtain ⟨a, ha⟩ := L.covers (e.symm w)
  let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover a : Set M)
  have hV_open : IsOpen V := e.isOpen_inter_preimage_symm (L.cover a).isOpen
  have hwV : w ∈ V := ⟨hw, ha⟩
  have hs_cdR : ContDiffOn ℝ ∞ (s.localVal a ∘ e.symm) V := (s.hol a e he).restrict_scalars ℝ
  have hns_cd : ContDiffOn ℝ ∞ (fun y ↦ Complex.normSq (s.localVal a (e.symm y))) V := by
    have hEq : (fun y ↦ Complex.normSq (s.localVal a (e.symm y))) =
        fun y ↦ (s.localVal a (e.symm y)).re * (s.localVal a (e.symm y)).re +
          (s.localVal a (e.symm y)).im * (s.localVal a (e.symm y)).im :=
      funext fun y ↦ Complex.normSq_apply _
    rw [hEq]
    have hre := Complex.reCLM.contDiff.comp_contDiffOn hs_cdR
    have him := Complex.imCLM.contDiff.comp_contDiffOn hs_cdR
    exact (hre.mul hre).add (him.mul him)
  have hexp_cd : ContDiffOn ℝ ∞ (fun y ↦ Real.exp (-L.weight a (e.symm y))) V :=
    Real.contDiff_exp.comp_contDiffOn (L.weight_smooth a e he).neg
  have hlog_cd : ContDiffOn ℝ ∞
      (fun y ↦ Real.log (Real.exp (-L.weight a (e.symm y)) *
        Complex.normSq (s.localVal a (e.symm y)) + ε)) V :=
    ((hexp_cd.mul hns_cd).add contDiffOn_const).log fun y _ ↦
      (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)) hε).ne'
  have hev : ((fun x ↦ Real.log (hermHolSectionNormSq s x + ε)) ∘ e.symm) =ᶠ[𝓝 w]
      fun y ↦ Real.log (Real.exp (-L.weight a (e.symm y)) *
        Complex.normSq (s.localVal a (e.symm y)) + ε) := by
    filter_upwards [hV_open.mem_nhds hwV] with y hy
    change Real.log (hermHolSectionNormSq s (e.symm y) + ε) = _
    rw [hermHolSectionNormSq_eq s a hy.2]
  exact ((hlog_cd.contDiffAt (hV_open.mem_nhds hwV)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Local chart identity for `Θ_L + d(localChernConn (log (‖s‖_h² + ε)))` on `L.cover a`:
`Θ_L + d(localChernConn G_ε) = extDeriv (localChernConn (log (|s_a|² + ε e^{φ_a})))`! -/
private lemma curvature_add_chernConn_logPlusEps_inChart {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L)
    {ε : ℝ} (hε : 0 < ε)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    (a : Fin L.numOpens) {w : Fin d → ℂ} (hw : w ∈ e.target) (ha : e.symm w ∈ L.cover a) :
    (L.curvatureForm + cinfExtDeriv d M 1
        (globalLocalChernConnForm d M (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
          (hermHolSectionLogPlusEps_smooth s hε))).inChart e he w =
      extDeriv (localChernConn (fun y ↦
        Real.log (Complex.normSq (s.localVal a (e.symm y)) +
          ε * Real.exp (L.weight a (e.symm y))))) w := by
  let G : M → ℝ := fun x ↦ Real.log (hermHolSectionNormSq s x + ε)
  have hG_sm := hermHolSectionLogPlusEps_smooth s hε
  rw [CInfDifferentialForm.inChart_add, L.curvatureForm_inChart_of_mem he a hw ha,
    cinfExtDeriv_globalLocalChernConnForm_inChart G hG_sm e he hw]
  let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover a : Set M)
  have hV_open : IsOpen V := e.isOpen_inter_preimage_symm (L.cover a).isOpen
  have hwV : w ∈ V := ⟨hw, ha⟩
  rw [← extDeriv_localChernConn_add hV_open (L.weight_smooth a e he)
    ((hG_sm e he).mono Set.inter_subset_left) hwV]
  have hev : localChernConn (fun y ↦ (L.weight a ∘ e.symm) y + (G ∘ e.symm) y) =ᶠ[𝓝 w]
      localChernConn (fun y ↦ Real.log (Complex.normSq (s.localVal a (e.symm y)) +
        ε * Real.exp (L.weight a (e.symm y)))) := by
    have hev_f : (fun y ↦ (L.weight a ∘ e.symm) y + (G ∘ e.symm) y) =ᶠ[𝓝 w]
        fun y ↦ Real.log (Complex.normSq (s.localVal a (e.symm y)) +
          ε * Real.exp (L.weight a (e.symm y))) := by
      filter_upwards [hV_open.mem_nhds hwV] with y hy
      change L.weight a (e.symm y) + Real.log (hermHolSectionNormSq s (e.symm y) + ε) = _
      rw [hermHolSectionNormSq_eq s a hy.2]
      have hpos1 : 0 < Real.exp (L.weight a (e.symm y)) := Real.exp_pos _
      have hpos2 : 0 < Real.exp (-L.weight a (e.symm y)) *
          Complex.normSq (s.localVal a (e.symm y)) + ε :=
        add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)) hε
      calc L.weight a (e.symm y) +
              Real.log (Real.exp (-L.weight a (e.symm y)) *
                Complex.normSq (s.localVal a (e.symm y)) + ε)
          = Real.log (Real.exp (L.weight a (e.symm y))) +
              Real.log (Real.exp (-L.weight a (e.symm y)) *
                Complex.normSq (s.localVal a (e.symm y)) + ε) := by rw [Real.log_exp]
        _ = Real.log (Real.exp (L.weight a (e.symm y)) *
              (Real.exp (-L.weight a (e.symm y)) *
                Complex.normSq (s.localVal a (e.symm y)) + ε)) :=
            (Real.log_mul hpos1.ne' hpos2.ne').symm
        _ = Real.log (Complex.normSq (s.localVal a (e.symm y)) +
              ε * Real.exp (L.weight a (e.symm y))) := by
            congr 1
            rw [mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
              mul_comm (Real.exp _)]
    filter_upwards [hev_f.eventuallyEq_nhds] with y hy
    ext v; rw [localChernConn_apply, localChernConn_apply, hy.fderiv_eq]
  exact hev.extDeriv_eq

/-- Nonemptiness of `Z_reg(ℂ) \ B(ℂ)` for any irreducible subvariety `closure {η}` and closed
`B ⊆ X` with `η ∉ B`. -/
private lemma nonempty_subvarietySmoothComplexPoints_sdiff_closed
    {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (B : Set X) (hB_closed : IsClosed B) (hη_notB : η ∉ B) :
    ∃ z : ComplexPoints toSpecC,
      z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η ∧ z.toSchemePoint ∉ B := by
  let Z := subvarietyScheme η
  let Zreg := subvarietySmoothLocus (toSpecC := toSpecC) η
  have hsm := (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).2.1
  have : Nonempty Zreg.toScheme :=
    ⟨⟨genericPoint Z, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecC) η⟩⟩
  obtain ⟨z0⟩ := nonempty_complexPoints_of_smooth (Zreg.ι ≫ subvarietyToSpecC toSpecC η)
    (d := d - p)
  have hy0_mem : ComplexPoints.map (Zreg.ι ≫ subvarietyIncl η) (by rw [Category.assoc]; rfl) z0 ∈
      subvarietySmoothComplexPoints (toSpecC := toSpecC) η := by
    refine ⟨?_, ?_⟩
    · rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage, ← range_subvarietyIncl η]
      exact ⟨Zreg.ι z0.toSchemePoint, rfl⟩
    · rintro ⟨w, hw_not, hw_eq⟩
      have heq : w = Zreg.ι z0.toSchemePoint :=
        (subvarietyIncl η).isClosedEmbedding.injective hw_eq
      subst heq
      exact hw_not z0.toSchemePoint.property
  let W : Z.Opens := ⟨(subvarietyIncl η) ⁻¹' Bᶜ, hB_closed.isOpen_compl.preimage
    (subvarietyIncl η).continuous⟩
  have hW_ne : (W : Set Z).Nonempty :=
    ⟨genericPoint Z, by
      change (subvarietyIncl η) (genericPoint Z) ∉ B
      rw [subvarietyIncl_genericPoint (toSpecC := toSpecC) η]
      exact hη_notB⟩
  have hUW_dense := (zariskiOpen_dense_in_subvarietySmoothComplexPoints (d := d) (p := p)
    (toSpecY := toSpecC) η hη W hW_ne).2
  have : Nonempty (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) := ⟨⟨_, hy0_mem⟩⟩
  obtain ⟨y, ⟨zZ, hzZ_eq, hzZ_W⟩⟩ := hUW_dense.nonempty
  refine ⟨y.val, y.prop, ?_⟩
  have hpt : (subvarietyIncl η) zZ.toSchemePoint = y.val.toSchemePoint := by
    rw [← hzZ_eq]; rfl
  rw [← hpt]; exact hzZ_W

/-- Standalone holomorphic pullback + `log |u|²` cancellation helper for Poincaré–Lelong. -/
private lemma extDeriv_localChernConn_pullback_factor {d' : ℕ}
    {Ω V : Set (Fin (d' + 1) → ℂ)} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (ψ : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ))
    (hψ_cd : ContDiffOn ℂ ∞ ψ Ω) (hψ_maps : Set.MapsTo ψ Ω V)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (g : (Fin (d' + 1) → ℂ) → ℂ) (φV : (Fin (d' + 1) → ℂ) → ℝ)
    (u : (Fin (d' + 1) → ℂ) → ℂ) (h : (Fin (d' + 1) → ℂ) → ℝ)
    (hg_cd : ContDiffOn ℝ ∞ g V) (hφV_cd : ContDiffOn ℝ ∞ φV V)
    (hu_hol : ContDiffOn ℂ ∞ u Ω) (hu_ne : ∀ q ∈ Ω, u q ≠ 0)
    (hg_fac : ∀ q ∈ Ω, g (ψ q) = (q (Fin.last d')) ^ n * u q)
    (hh_cd : ContDiffOn ℝ ∞ h Ω) (hh_pos : ∀ q ∈ Ω, 0 < h q)
    (hh_eq : ∀ q ∈ Ω, h q = Real.exp (φV (ψ q)) / Complex.normSq (u q))
    {w : Fin (d' + 1) → ℂ} (hw : w ∈ Ω) :
    (extDeriv (localChernConn (fun y ↦ Real.log (Complex.normSq (g y) + ε * Real.exp (φV y))))
        (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w) =
      extDeriv (localChernConn (fun q ↦
        Real.log (Complex.normSq (q (Fin.last d')) ^ n + ε * h q))) w := by
  let FV : (Fin (d' + 1) → ℂ) → ℝ :=
    fun y ↦ Real.log (Complex.normSq (g y) + ε * Real.exp (φV y))
  have hFV_cd : ContDiffOn ℝ ∞ FV V := by
    have hns : ContDiffOn ℝ ∞ (fun y ↦ Complex.normSq (g y)) V := by
      have hEq : (fun y ↦ Complex.normSq (g y)) =
          fun y ↦ (g y).re * (g y).re + (g y).im * (g y).im :=
        funext fun y ↦ Complex.normSq_apply _
      rw [hEq]
      exact ((Complex.reCLM.contDiff.comp_contDiffOn hg_cd).mul
        (Complex.reCLM.contDiff.comp_contDiffOn hg_cd)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hg_cd).mul
          (Complex.imCLM.contDiff.comp_contDiffOn hg_cd))
    exact (hns.add (contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn hφV_cd))).log
      fun y _ ↦ (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (mul_pos hε (Real.exp_pos _))).ne'
  have hconn_ev : localChernConn (FV ∘ ψ) =ᶠ[𝓝 w]
      fun q ↦ (localChernConn FV (ψ q)).compContinuousLinearMap (fderiv ℝ ψ q) := by
    filter_upwards [hΩ.mem_nhds hw] with q hq
    exact localChernConn_comp_holomorphic (φ := FV) (τ := ψ)
      ((hψ_cd.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))
      ((hFV_cd.contDiffAt (hV.mem_nhds (hψ_maps hq))).differentiableAt (by simp))
  have hconn_diff : DifferentiableAt ℝ (localChernConn FV) (ψ w) :=
    ((contDiffOn_localChernConn hV hFV_cd).contDiffAt
      (hV.mem_nhds (hψ_maps hw))).differentiableAt (by simp)
  have hψ_cdR : ContDiffAt ℝ 2 ψ w :=
    (((hψ_cd.restrict_scalars ℝ).contDiffAt (hΩ.mem_nhds hw)).of_le (by simp))
  change (extDeriv (localChernConn FV) (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w) = _
  rw [← extDeriv_pullback hconn_diff hψ_cdR (by simp), ← hconn_ev.extDeriv_eq]
  let f₁ : (Fin (d' + 1) → ℂ) → ℝ := fun q ↦ Real.log (Complex.normSq (u q))
  let f₂ : (Fin (d' + 1) → ℂ) → ℝ :=
    fun q ↦ Real.log (Complex.normSq (q (Fin.last d')) ^ n + ε * h q)
  have hsplit_ev : localChernConn (FV ∘ ψ) =ᶠ[𝓝 w] localChernConn (fun q ↦ f₁ q + f₂ q) := by
    have hf_ev : (FV ∘ ψ) =ᶠ[𝓝 w] fun q ↦ f₁ q + f₂ q := by
      filter_upwards [hΩ.mem_nhds hw] with q hq
      have hu_pos : 0 < Complex.normSq (u q) := Complex.normSq_pos.mpr (hu_ne q hq)
      have harg_pos : 0 < Complex.normSq (q (Fin.last d')) ^ n + ε * h q :=
        add_pos_of_nonneg_of_pos (pow_nonneg (Complex.normSq_nonneg _) n)
          (mul_pos hε (hh_pos q hq))
      dsimp only [Function.comp_apply, FV, f₁, f₂]
      rw [← Real.log_mul hu_pos.ne' harg_pos.ne', hg_fac q hq, map_mul, map_pow, hh_eq q hq]
      congr 1; field_simp [hu_pos.ne']
    filter_upwards [hf_ev.eventuallyEq_nhds] with q hq
    ext v; rw [localChernConn_apply, localChernConn_apply, hq.fderiv_eq]
  have hf₁_cd : ContDiffOn ℝ ∞ f₁ Ω := by
    have huR := hu_hol.restrict_scalars ℝ
    have hns : ContDiffOn ℝ ∞ (fun q ↦ Complex.normSq (u q)) Ω := by
      have hEq : (fun q ↦ Complex.normSq (u q)) =
          fun q ↦ (u q).re * (u q).re + (u q).im * (u q).im :=
        funext fun q ↦ Complex.normSq_apply _
      rw [hEq]
      exact ((Complex.reCLM.contDiff.comp_contDiffOn huR).mul
        (Complex.reCLM.contDiff.comp_contDiffOn huR)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn huR).mul
          (Complex.imCLM.contDiff.comp_contDiffOn huR))
    exact hns.log fun q hq ↦ (Complex.normSq_pos.mpr (hu_ne q hq)).ne'
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ Ω := by
    have hzL : ContDiff ℝ ∞ (fun q : Fin (d' + 1) → ℂ ↦ q (Fin.last d')) :=
      contDiff_apply ℝ _ (Fin.last d')
    have hnsL : ContDiff ℝ ∞ (fun q : Fin (d' + 1) → ℂ ↦ Complex.normSq (q (Fin.last d'))) := by
      have hEq : (fun q : Fin (d' + 1) → ℂ ↦ Complex.normSq (q (Fin.last d'))) =
          fun q ↦ (q (Fin.last d')).re * (q (Fin.last d')).re +
            (q (Fin.last d')).im * (q (Fin.last d')).im :=
        funext fun q ↦ Complex.normSq_apply _
      rw [hEq]
      exact ((Complex.reCLM.contDiff.comp hzL).mul (Complex.reCLM.contDiff.comp hzL)).add
        ((Complex.imCLM.contDiff.comp hzL).mul (Complex.imCLM.contDiff.comp hzL))
    exact ((hnsL.pow n).contDiffOn.add (contDiffOn_const.mul hh_cd)).log fun q hq ↦
      (add_pos_of_nonneg_of_pos (pow_nonneg (Complex.normSq_nonneg _) n)
        (mul_pos hε (hh_pos q hq))).ne'
  rw [hsplit_ev.extDeriv_eq, extDeriv_localChernConn_add hΩ hf₁_cd hf₂_cd hw,
    extDeriv_localChernConn_log_normSq_holomorphic hΩ (hu_hol.of_le (by simp)) hu_ne hw, zero_add]

/-- Local Poincaré–Lelong limit for a single compactly supported `(2d')`-form `η_M` supported
inside a chart ball disjoint from `{s = 0}`: the limit as `ε → 0⁺` is `0`! -/
private lemma poincare_lelong_local_zero {X : Scheme.{u}} {d' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (d' + 1) toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (L : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HermHolLineBundle (d' + 1) (ComplexPoints toSpecC))
    (s : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HolomorphicLineBundleSection L)
    (c : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin (d' + 1) → ℂ))
    (hc : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
          c ∈ atlas (Fin (d' + 1) → ℂ) (ComplexPoints toSpecC))
    (a : Fin L.numOpens) (z₀ : Fin (d' + 1) → ℂ) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball z₀ r ⊆ c.target)
    (hball_cov : ∀ y ∈ Metric.ball z₀ r, c.symm y ∈ L.cover a)
    (hball_ne : ∀ y ∈ Metric.ball z₀ r, s.localVal a (c.symm y) ≠ 0)
    (η_M : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
           letI := smoothProjectiveIsManifold (d' + 1) toSpecC
           CInfDifferentialForm (d' + 1) (ComplexPoints toSpecC) (2 * d'))
    (K : Set (ComplexPoints toSpecC)) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ c.symm '' Metric.ball z₀ r)
    (hη_supp : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
      letI := smoothProjectiveIsManifold (d' + 1) toSpecC
      ∀ (e' : OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin (d' + 1) → ℂ))
        (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) (ComplexPoints toSpecC))
        (w : Fin (d' + 1) → ℂ), w ∈ e'.target → e'.symm w ∉ K → η_M.inChart e' he' w = 0) :
    letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
    letI := smoothProjectiveIsManifold (d' + 1) toSpecC
    Filter.Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          manifoldIntegral (d' + 1) (ComplexPoints toSpecC)
            (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
              (cinfWedge (d' + 1) (ComplexPoints toSpecC) 2 (2 * d')
                (L.curvatureForm + cinfExtDeriv (d' + 1) (ComplexPoints toSpecC) 1
                  (globalLocalChernConnForm (d' + 1) (ComplexPoints toSpecC)
                    (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
                    (hermHolSectionLogPlusEps_smooth s hε)))
                η_M))
        else 0)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let _ := smoothProjectiveChartedSpace (d' + 1) toSpecC
  let _ := smoothProjectiveIsManifold (d' + 1) toSpecC
  let M := ComplexPoints toSpecC
  let Ω : Set (Fin (d' + 1) → ℂ) :=
    (splitLastMeasurableEquiv d') ⁻¹' (Metric.ball (0 : Fin d' → ℂ) r ×ˢ Metric.ball (0 : ℂ) r)
  have hΩ_eq_ball : Ω = Metric.ball (0 : Fin (d' + 1) → ℂ) r := by
    ext w
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    simp only [Ω, Set.mem_preimage, Set.mem_prod, Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff hr]
    constructor
    · rintro ⟨h1, h2⟩ j
      refine Fin.lastCases h2 (fun k ↦ ?_) j
      have hk := h1 k
      change ‖w ((Fin.last d').succAbove k)‖ < r at hk
      rwa [Fin.succAbove_last] at hk
    · intro h
      refine ⟨fun k ↦ ?_, h (Fin.last d')⟩
      change ‖w ((Fin.last d').succAbove k)‖ < r
      rw [Fin.succAbove_last]; exact h k.castSucc
  have hΩ_open : IsOpen Ω := hΩ_eq_ball ▸ Metric.isOpen_ball
  let ψ : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ) := fun w ↦ z₀ + w
  let ψinv : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ) := fun y ↦ y - z₀
  have hψ_maps : Set.MapsTo ψ Ω (Metric.ball z₀ r) := fun w hw ↦ by
    rw [hΩ_eq_ball, Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm]; simpa [ψ] using hw
  have hψinv_maps : Set.MapsTo ψinv (Metric.ball z₀ r) Ω := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [hΩ_eq_ball, Metric.mem_ball, dist_zero_right]; exact hy
  have hK_sub_c : K ⊆ c.source := fun x hx ↦ by
    rcases hK_sub hx with ⟨y, hy, rfl⟩; exact c.map_target (hball_sub hy)
  have hK_img_sub : ψinv '' (c '' K) ⊆ Ω := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rcases hK_sub hx with ⟨y, hy, rfl⟩
    rw [c.right_inv (hball_sub hy)]; exact hψinv_maps hy
  have hK_img_comp : IsCompact (ψinv '' (c '' K)) :=
    (hK_comp.image_of_continuousOn (c.continuousOn.mono hK_sub_c)).image
      (continuous_id.sub continuous_const)
  let η_loc : (Fin (d' + 1) → ℂ) → ((Fin (d' + 1) → ℂ) [⋀^Fin (2 * d')]→L[ℝ] ℂ) :=
    fun w ↦ if w ∈ Ω then η_M.inChart c hc (ψ w) else 0
  have hη_loc_supp : tsupport η_loc ⊆ ψinv '' (c '' K) := by
    refine closure_minimal (fun w hw ↦ ?_) hK_img_comp.isClosed
    rw [Function.mem_support] at hw
    have hwΩ : w ∈ Ω := by by_contra hnot; apply hw; simp [η_loc, hnot]
    have hmem_K : c.symm (ψ w) ∈ K := by
      by_contra hnot
      apply hw
      simp only [η_loc, hwΩ, ↓reduceIte]
      exact hη_supp c hc (ψ w) (hball_sub (hψ_maps hwΩ)) hnot
    exact ⟨ψ w, ⟨c.symm (ψ w), hmem_K, c.right_inv (hball_sub (hψ_maps hwΩ))⟩, by simp [ψ, ψinv]⟩
  have hη_loc_cs : HasCompactSupport η_loc :=
    hK_img_comp.of_isClosed_subset (isClosed_tsupport η_loc) hη_loc_supp
  have hη_loc_cd : ContDiff ℝ ∞ η_loc := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw : w ∈ Ω
    · have hcd : ContDiffAt ℝ ∞ (fun y ↦ η_M.inChart c hc (ψ y)) w :=
        ((η_M.contDiffOn c hc).contDiffAt (c.open_target.mem_nhds (hball_sub (hψ_maps hw)))).comp w
          (contDiffAt_const.add contDiffAt_id)
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hΩ_open.mem_nhds hw] with y hy; simp [η_loc, hy]
    · have hnot : w ∉ ψinv '' (c '' K) := fun h ↦ hw (hK_img_sub h)
      refine (contDiffAt_const
        (c := (0 : (Fin (d' + 1) → ℂ) [⋀^Fin (2 * d')]→L[ℝ] ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_img_comp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_loc_supp h)
  let u : (Fin (d' + 1) → ℂ) → ℂ := fun w ↦ s.localVal a (c.symm (ψ w))
  have hu_hol : ContDiffOn ℂ ∞ u Ω :=
    (s.hol a c hc).comp (contDiff_const.add contDiff_id).contDiffOn fun w hw ↦
      ⟨hball_sub (hψ_maps hw), hball_cov (ψ w) (hψ_maps hw)⟩
  have hu_ne : ∀ w ∈ Ω, u w ≠ 0 := fun w hw ↦ hball_ne (ψ w) (hψ_maps hw)
  let h_loc : (Fin (d' + 1) → ℂ) → ℝ :=
    fun w ↦ Real.exp (L.weight a (c.symm (ψ w))) / Complex.normSq (u w)
  have hh_cd : ContDiffOn ℝ ∞ h_loc Ω := by
    have hwt : ContDiffOn ℝ ∞ (fun w ↦ L.weight a (c.symm (ψ w))) Ω :=
      (L.weight_smooth a c hc).comp (contDiff_const.add contDiff_id).contDiffOn fun w hw ↦
        ⟨hball_sub (hψ_maps hw), hball_cov (ψ w) (hψ_maps hw)⟩
    have hns : ContDiffOn ℝ ∞ (fun w ↦ Complex.normSq (u w)) Ω := by
      have hEq : (fun w ↦ Complex.normSq (u w)) =
          fun w ↦ (u w).re * (u w).re + (u w).im * (u w).im :=
        funext fun w ↦ Complex.normSq_apply _
      rw [hEq]
      have huR := hu_hol.restrict_scalars ℝ
      exact ((Complex.reCLM.contDiff.comp_contDiffOn huR).mul
        (Complex.reCLM.contDiff.comp_contDiffOn huR)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn huR).mul
          (Complex.imCLM.contDiff.comp_contDiffOn huR))
    exact (Real.contDiff_exp.comp_contDiffOn hwt).div hns fun w hw ↦
      (Complex.normSq_pos.mpr (hu_ne w hw)).ne'
  have hh_pos : ∀ w ∈ Ω, 0 < h_loc w := fun w hw ↦
    div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr (hu_ne w hw))
  have hlim := poincare_lelong_euclidean_limit (d' := d') 0 hr hr h_loc Ω rfl hh_cd hh_pos
    η_loc hη_loc_cd hη_loc_cs (hη_loc_supp.trans hK_img_sub)
  simp only [Nat.cast_zero, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  simp only [hε_pos, ↓reduceDIte]
  let θ_ε := globalLocalChernConnForm (d' + 1) M (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
    (hermHolSectionLogPlusEps_smooth s hε_pos)
  let topForm := CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
    (cinfWedge (d' + 1) M 2 (2 * d') (L.curvatureForm + cinfExtDeriv (d' + 1) M 1 θ_ε) η_M)
  have htop_supp : ∀ (e' : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
      (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) M) (w : Fin (d' + 1) → ℂ),
      w ∈ e'.target → e'.symm w ∉ K → topForm.inChart e' he' w = 0 := by
    intro e' he' w hw hnotK
    dsimp only [topForm]
    rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hη_supp e' he' w hw hnotK]
    ext v; simp [altWedge_zero_right_form]
  rw [manifoldIntegral_eq_chartIntegral_of_support_subset hc topForm K hK_comp hK_sub_c htop_supp]
  dsimp only [chartIntegral]
  have hzero_out : ∀ y ∈ c.target \ Metric.ball z₀ r,
      topForm.inChart c hc y (stdRealBasis (d' + 1)) = 0 := by
    intro y ⟨hy_t, hy_nb⟩
    have hnotK : c.symm y ∉ K := fun hmem ↦ by
      rcases hK_sub hmem with ⟨y', hy', hsym⟩
      have heq := congrArg c hsym
      rw [c.right_inv (hball_sub hy'), c.right_inv hy_t] at heq
      exact hy_nb (heq ▸ hy')
    rw [htop_supp c hc y hy_t hnotK]; rfl
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero c.open_target.nullMeasurableSet hball_sub
    (Filter.Eventually.of_forall hzero_out)]
  rw [integral_pullback_bihol hΩ_open ψ ψinv (contDiff_const.add contDiff_id).contDiffOn
    hψ_maps hψinv_maps (fun w _ ↦ by simp [ψ, ψinv]) (fun y _ ↦ by simp [ψ, ψinv])]
  symm
  refine setIntegral_congr_fun hΩ_open.measurableSet fun w hw ↦ ?_
  have hfd_id : fderiv ℝ ψ w = ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ) :=
    ((hasFDerivAt_const z₀ w).add (hasFDerivAt_id w)).fderiv.trans (by simp)
  have hcomp_id : (topForm.inChart c hc (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w) =
      topForm.inChart c hc (ψ w) := by
    rw [hfd_id]; ext v; rfl
  rw [hcomp_id]
  dsimp only [topForm]
  rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
    curvature_add_chernConn_logPlusEps_inChart s hε_pos c hc a (hball_sub (hψ_maps hw))
      (hball_cov (ψ w) (hψ_maps hw))]
  simp only [η_loc, hw, ↓reduceIte]
  congr 3
  have hfac := extDeriv_localChernConn_pullback_factor hΩ_open Metric.isOpen_ball ψ
    (contDiff_const.add contDiff_id).contDiffOn hψ_maps 0 hε_pos
    (s.localVal a ∘ c.symm) (L.weight a ∘ c.symm) u h_loc
    (((s.hol a c hc).mono fun y hy ↦ ⟨hball_sub hy, hball_cov y hy⟩).restrict_scalars ℝ)
    ((L.weight_smooth a c hc).mono fun y hy ↦ ⟨hball_sub hy, hball_cov y hy⟩)
    hu_hol hu_ne (fun q _ ↦ by simp [u]) hh_cd hh_pos (fun _ _ ↦ rfl) hw
  rw [hfd_id] at hfac
  have hfac' : (extDeriv (localChernConn (fun y ↦ Real.log (Complex.normSq (s.localVal a (c.symm y))
      + ε * Real.exp (L.weight a (c.symm y))))) (ψ w)).compContinuousLinearMap
      (ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ)) =
      extDeriv (localChernConn (fun y ↦ Real.log (Complex.normSq (s.localVal a (c.symm y))
      + ε * Real.exp (L.weight a (c.symm y))))) (ψ w) := by ext v; rfl
  exact hfac'.symm.trans hfac

set_option maxHeartbeats 600000 in
-- Local chart pullback + Poincaré–Lelong Euclidean limit + subvariety integral identification.
/-- Local Poincaré–Lelong limit for a single compactly supported `(2d')`-form `η_M` supported
inside a `HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z` along which `s_a = z_{d'}^n · u`
(`u` holomorphic and nonvanishing): as `ε → 0⁺`,
`∫_M (Θ_L + d θ_ε) ∧ η_M → n · π · ∫_{Z_reg} ι_{Z_reg}^* η_M`! -/
private lemma poincare_lelong_local_subvariety {X : Scheme.{u}} {d' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (d' + 1) toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (L : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HermHolLineBundle (d' + 1) (ComplexPoints toSpecC))
    (s : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HolomorphicLineBundleSection L)
    (η : X) (hη : Order.coheight η = ((1 : ℕ) : ℕ∞))
    (z : ComplexPoints toSpecC)
    (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (Φ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z)
    (c : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin (d' + 1) → ℂ))
    (hc : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
          c ∈ atlas (Fin (d' + 1) → ℂ) (ComplexPoints toSpecC))
    (a : Fin L.numOpens)
    (hΦ_c : Φ.toOpenPartialHomeomorph.source ⊆ c.source)
    (hΦ_a : Φ.toOpenPartialHomeomorph.source ⊆ (L.cover a : Set _))
    (n : ℕ) (u : (Fin (d' + 1) → ℂ) → ℂ)
    (Ω : Set (Fin (d' + 1) → ℂ))
    (hΩ_eq : Ω = (splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂))
    (hu_hol : ContDiffOn ℂ ∞ u Ω)
    (hu_ne : ∀ w ∈ Ω, u w ≠ 0)
    (hu_fac : ∀ w ∈ Ω,
      s.localVal a (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
        (w (Fin.last d')) ^ n * u w)
    (η_M : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
           letI := smoothProjectiveIsManifold (d' + 1) toSpecC
           CInfDifferentialForm (d' + 1) (ComplexPoints toSpecC) (2 * d'))
    (K : Set (ComplexPoints toSpecC)) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Φ.toOpenPartialHomeomorph.source)
    (hη_supp : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
      letI := smoothProjectiveIsManifold (d' + 1) toSpecC
      ∀ (e' : OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin (d' + 1) → ℂ))
        (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) (ComplexPoints toSpecC))
        (w : Fin (d' + 1) → ℂ), w ∈ e'.target → e'.symm w ∉ K → η_M.inChart e' he' w = 0) :
    letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
    letI := smoothProjectiveIsManifold (d' + 1) toSpecC
    letI := isManifold_real_infty (d' + 1) (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η hη
    letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η hη
    letI := isManifold_real_infty ((d' + 1) - 1)
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    Filter.Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          manifoldIntegral (d' + 1) (ComplexPoints toSpecC)
            (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
              (cinfWedge (d' + 1) (ComplexPoints toSpecC) 2 (2 * d')
                (L.curvatureForm + cinfExtDeriv (d' + 1) (ComplexPoints toSpecC) 1
                  (globalLocalChernConnForm (d' + 1) (ComplexPoints toSpecC)
                    (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
                    (hermHolSectionLogPlusEps_smooth s hε)))
                η_M))
        else 0)
      (𝓝[>] 0)
      (𝓝 (((n : ℂ) * (Real.pi : ℂ)) *
        subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
          (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
            (2 * ((d' + 1) - 1)) (cinfFormEquivReal (d' + 1) (ComplexPoints toSpecC) (2 * d')
              η_M)))) := by
  classical
  let _ := smoothProjectiveChartedSpace (d' + 1) toSpecC
  let _ := smoothProjectiveIsManifold (d' + 1) toSpecC
  let _ := isManifold_real_infty (d' + 1) (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η hη
  let _ := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η hη
  let _ := isManifold_real_infty ((d' + 1) - 1)
    (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let M := ComplexPoints toSpecC
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  have hΩ_open : IsOpen Ω := hΩ_eq ▸ prodFinOneEquiv_ball_isOpen Φ.r₁ Φ.r₂
  -- Ambient biholomorphism `ψ : Ω → V := c '' Φ.source` with inverse `ψinv`:
  let V : Set (Fin (d' + 1) → ℂ) := c '' Φ.toOpenPartialHomeomorph.source
  have hV_eq : V = c.target ∩ c.symm ⁻¹' Φ.toOpenPartialHomeomorph.source := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c.map_source (hΦ_c hx), by
        change c.symm (c x) ∈ Φ.toOpenPartialHomeomorph.source
        rwa [c.left_inv (hΦ_c hx)]⟩
    · rintro ⟨hyt, hys⟩
      exact ⟨c.symm y, hys, c.right_inv hyt⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]; exact c.isOpen_inter_preimage_symm Φ.toOpenPartialHomeomorph.open_source
  have hV_sub_c : V ⊆ c.target := hV_eq ▸ Set.inter_subset_left
  let ψ : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ) :=
    fun w ↦ c (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))
  let ψinv : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ) :=
    fun y ↦ prodFinOneEquiv d' (Φ.toOpenPartialHomeomorph (c.symm y))
  have hw_tgt : ∀ w ∈ Ω, (prodFinOneEquiv d').symm w ∈ Φ.toOpenPartialHomeomorph.target :=
    fun w hw ↦ by
      rw [Φ.target_eq]
      exact (prodFinOneEquiv_symm_mem_ball_iff Φ.hr₂ w).mpr (hΩ_eq ▸ hw)
  have hψ_maps : Set.MapsTo ψ Ω V := fun w hw ↦
    ⟨Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w),
      Φ.toOpenPartialHomeomorph.map_target (hw_tgt w hw), rfl⟩
  have hψinv_maps : Set.MapsTo ψinv V Ω := fun y hy ↦ by
    rw [hV_eq] at hy
    rw [hΩ_eq, ← prodFinOneEquiv_symm_mem_ball_iff Φ.hr₂, ContinuousLinearEquiv.symm_apply_apply,
      ← Φ.target_eq]
    exact Φ.toOpenPartialHomeomorph.map_source hy.2
  have hleft : ∀ w ∈ Ω, ψinv (ψ w) = w := fun w hw ↦ by
    dsimp only [ψ, ψinv]
    have hmem : Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w) ∈
        Φ.toOpenPartialHomeomorph.source := Φ.toOpenPartialHomeomorph.map_target (hw_tgt w hw)
    rw [c.left_inv (hΦ_c hmem), Φ.toOpenPartialHomeomorph.right_inv (hw_tgt w hw),
      ContinuousLinearEquiv.apply_symm_apply]
  have hright : ∀ y ∈ V, ψ (ψinv y) = y := fun y hy ↦ by
    rw [hV_eq] at hy
    dsimp only [ψ, ψinv]
    rw [ContinuousLinearEquiv.symm_apply_apply, Φ.toOpenPartialHomeomorph.left_inv hy.2,
      c.right_inv hy.1]
  have hψ_cd : ContDiffOn ℂ ∞ ψ Ω := by
    intro w hw
    let p := (prodFinOneEquiv d').symm w
    have hp : p ∈ Φ.toOpenPartialHomeomorph.target := hw_tgt w hw
    have hx_src : Φ.toOpenPartialHomeomorph.symm p ∈ c.source :=
      hΦ_c (Φ.toOpenPartialHomeomorph.map_target hp)
    let c₀ := chartAt (Fin (d' + 1) → ℂ) (Φ.toOpenPartialHomeomorph.symm p)
    have hc₀ : c₀ ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ _
    have hmd := Φ.contMDiffOn_invFun p hp
    have hcd₀ : ContDiffAt ℂ ω (c₀ ∘ Φ.toOpenPartialHomeomorph.symm) p := by
      have h1 := (contMDiffWithinAt_iff.mp hmd).2
      have h2 : ContDiffWithinAt ℂ ω (c₀ ∘ Φ.toOpenPartialHomeomorph.symm)
          Φ.toOpenPartialHomeomorph.target p := by
        simpa [c₀, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id]
          using h1
      exact h2.contDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds hp)
    have htr_mem : c₀ (Φ.toOpenPartialHomeomorph.symm p) ∈ (c₀.symm.trans c).source :=
      ⟨c₀.map_source (mem_chart_source _ _), by
        change c₀.symm (c₀ (Φ.toOpenPartialHomeomorph.symm p)) ∈ c.source
        rwa [c₀.left_inv (mem_chart_source _ _)]⟩
    have htr_cd : ContDiffAt ℂ ω (c₀.symm.trans c) (c₀ (Φ.toOpenPartialHomeomorph.symm p)) := by
      have hcompat : ContDiffOn ℂ ω (c₀.symm.trans c) (c₀.symm.trans c).source := by
        intro t ht
        have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin (d' + 1) → ℂ))).compatible hc₀ hc).1 t
          ⟨by simpa using ht, ⟨t, rfl⟩⟩
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
          Set.inter_univ] using hmem
      exact hcompat.contDiffAt ((c₀.symm.trans c).open_source.mem_nhds htr_mem)
    have hcomp := (htr_cd.comp p hcd₀).comp w (prodFinOneEquiv d').symm.contDiff.contDiffAt
    have hev : ψ =ᶠ[𝓝 w] ((c₀.symm.trans c) ∘ (c₀ ∘ Φ.toOpenPartialHomeomorph.symm)) ∘
        (prodFinOneEquiv d').symm := by
      have hpre : (fun t ↦ Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t)) ⁻¹'
          c₀.source ∈ 𝓝 w := by
        have hcont_at : ContinuousAt
            (fun t ↦ Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t)) w :=
          ContinuousAt.comp (g := Φ.toOpenPartialHomeomorph.symm)
            (f := (prodFinOneEquiv d').symm)
            (Φ.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
              (Φ.toOpenPartialHomeomorph.open_target.mem_nhds hp))
            (prodFinOneEquiv d').symm.continuous.continuousAt
        exact hcont_at.preimage_mem_nhds (c₀.open_source.mem_nhds (mem_chart_source _ _))
      filter_upwards [hpre] with t ht
      change c (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t)) =
        c (c₀.symm (c₀ (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t))))
      rw [c₀.left_inv ht]
    exact ((hcomp.congr_of_eventuallyEq hev).of_le (by simp)).contDiffWithinAt
  have hψ_cdR : ContDiffOn ℝ ∞ ψ Ω := hψ_cd.restrict_scalars ℝ
  -- Pullback `η_loc := ψ^* η_M` supported in compact `K_Ω ⊆ Ω`:
  let K_Ω : Set (Fin (d' + 1) → ℂ) := ψinv '' (c '' K)
  have hK_sub_c : K ⊆ c.source := hK_sub.trans hΦ_c
  have hK_Ω_sub : K_Ω ⊆ Ω := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hψinv_maps ⟨x, hK_sub hx, rfl⟩
  have hK_Ω_comp : IsCompact K_Ω := by
    have hEq : K_Ω = (prodFinOneEquiv d') '' (Φ.toOpenPartialHomeomorph '' K) := by
      ext w; simp only [K_Ω, Set.mem_image, ψinv]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨Φ.toOpenPartialHomeomorph x, ⟨x, hx, rfl⟩, by rw [c.left_inv (hK_sub_c hx)]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨c x, ⟨x, hx, rfl⟩, by rw [c.left_inv (hK_sub_c hx)]⟩
    rw [hEq]
    exact (hK_comp.image_of_continuousOn
      (Φ.toOpenPartialHomeomorph.continuousOn_toFun.mono hK_sub)).image
      (prodFinOneEquiv d').continuous
  let η_loc : (Fin (d' + 1) → ℂ) → ((Fin (d' + 1) → ℂ) [⋀^Fin (2 * d')]→L[ℝ] ℂ) :=
    fun w ↦ if w ∈ Ω then (η_M.inChart c hc (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w) else 0
  have hη_loc_supp : tsupport η_loc ⊆ K_Ω := by
    refine closure_minimal (fun w hw ↦ ?_) hK_Ω_comp.isClosed
    rw [Function.mem_support] at hw
    have hwΩ : w ∈ Ω := by by_contra hnot; apply hw; simp [η_loc, hnot]
    have hmemK : c.symm (ψ w) ∈ K := by
      by_contra hnot
      apply hw
      simp only [η_loc, hwΩ, ↓reduceIte]
      rw [hη_supp c hc (ψ w) (hV_sub_c (hψ_maps hwΩ)) hnot]
      ext v; simp
    exact ⟨ψ w, ⟨c.symm (ψ w), hmemK, c.right_inv (hV_sub_c (hψ_maps hwΩ))⟩, hleft w hwΩ⟩
  have hη_loc_cs : HasCompactSupport η_loc :=
    hK_Ω_comp.of_isClosed_subset (isClosed_tsupport η_loc) hη_loc_supp
  have hη_loc_cd : ContDiff ℝ ∞ η_loc := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw : w ∈ Ω
    · have hη_ψ : ContDiffOn ℝ ∞ (fun q ↦ η_M.inChart c hc (ψ q)) Ω :=
        (η_M.contDiffOn c hc).comp hψ_cdR fun q hq ↦ hV_sub_c (hψ_maps hq)
      have hcomp_cd : ContDiffAt ℝ ∞
          (fun q ↦ (η_M.inChart c hc (ψ q)).compContinuousLinearMap (fderiv ℝ ψ q)) w :=
        (contDiffOn_compCLM_fderiv hΩ_open hψ_cdR hη_ψ).contDiffAt (hΩ_open.mem_nhds hw)
      refine hcomp_cd.congr_of_eventuallyEq ?_
      filter_upwards [hΩ_open.mem_nhds hw] with q hq; simp [η_loc, hq]
    · have hnot : w ∉ K_Ω := fun h ↦ hw (hK_Ω_sub h)
      refine (contDiffAt_const
        (c := (0 : (Fin (d' + 1) → ℂ) [⋀^Fin (2 * d')]→L[ℝ] ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_Ω_comp.isClosed.isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hq (hη_loc_supp h)
  -- Local positive smooth weight `h_loc w = exp(φ_a(Φ⁻¹ w)) / |u(w)|²`:
  let h_loc : (Fin (d' + 1) → ℂ) → ℝ :=
    fun w ↦ Real.exp (L.weight a (c.symm (ψ w))) / Complex.normSq (u w)
  have hh_cd : ContDiffOn ℝ ∞ h_loc Ω := by
    have hwt : ContDiffOn ℝ ∞ (fun w ↦ L.weight a (c.symm (ψ w))) Ω :=
      (L.weight_smooth a c hc).comp hψ_cdR fun w hw ↦
        ⟨hV_sub_c (hψ_maps hw), by
          have hy := hψ_maps hw
          rw [hV_eq] at hy
          exact hΦ_a hy.2⟩
    have hns : ContDiffOn ℝ ∞ (fun w ↦ Complex.normSq (u w)) Ω := by
      have hEq : (fun w ↦ Complex.normSq (u w)) =
          fun w ↦ (u w).re * (u w).re + (u w).im * (u w).im :=
        funext fun w ↦ Complex.normSq_apply _
      rw [hEq]
      have huR := hu_hol.restrict_scalars ℝ
      exact ((Complex.reCLM.contDiff.comp_contDiffOn huR).mul
        (Complex.reCLM.contDiff.comp_contDiffOn huR)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn huR).mul
          (Complex.imCLM.contDiff.comp_contDiffOn huR))
    exact (Real.contDiff_exp.comp_contDiffOn hwt).div hns fun w hw ↦
      (Complex.normSq_pos.mpr (hu_ne w hw)).ne'
  have hh_pos : ∀ w ∈ Ω, 0 < h_loc w := fun w hw ↦
    div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr (hu_ne w hw))
  -- Identify the tangential ball integral with `subvarietySmoothIntegral η hη (pullback η_M)`:
  have hsubvar_int_eq :
      (∫ w' in Metric.ball (0 : Fin d' → ℂ) Φ.r₁,
        η_loc (Fin.snoc (α := fun _ ↦ ℂ) w' 0)
          (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)) =
      subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
        (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
          (2 * ((d' + 1) - 1)) (cinfFormEquivReal (d' + 1) M (2 * d') η_M)) := by
    let eZ := subvarietySmoothTangentialChart hz Φ
    have heZ : eZ ∈ atlas (Fin ((d' + 1) - 1) → ℂ) Zreg := ⟨⟨z, hz⟩, Φ, rfl⟩
    let K_Z : Set Zreg := Subtype.val ⁻¹' K
    have hKZ_comp : IsCompact K_Z := by
      have himg : Subtype.val '' K_Z = K ∩ subvarietyComplexPoints toSpecC η := by
        ext x; constructor
        · rintro ⟨⟨y, hy_reg⟩, hyK, rfl⟩; exact ⟨hyK, hy_reg.1⟩
        · rintro ⟨hxK, hxZ⟩
          have hx_ns : x ∉ subvarietySingComplexPoints (toSpecC := toSpecC) η :=
            Set.disjoint_left.mp Φ.disjoint_sing (hK_sub hxK)
          exact ⟨⟨x, hxZ, hx_ns⟩, hxK, rfl⟩
      rw [Topology.IsInducing.isCompact_iff Topology.IsEmbedding.subtypeVal.isInducing, himg]
      exact hK_comp.inter_right (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η)
    have hKZ_sub : K_Z ⊆ eZ.source := fun y hy ↦ hK_sub hy
    let pbForm : RealCInfForm (Fin ((d' + 1) - 1) → ℂ) Zreg (2 * ((d' + 1) - 1)) :=
      subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
        (2 * ((d' + 1) - 1)) (cinfFormEquivReal (d' + 1) M (2 * d') η_M)
    have hpb_supp : ∀ (e' : OpenPartialHomeomorph Zreg (Fin ((d' + 1) - 1) → ℂ))
        (he' : e' ∈ atlas (Fin ((d' + 1) - 1) → ℂ) Zreg) (w' : Fin ((d' + 1) - 1) → ℂ),
        w' ∈ e'.target → e'.symm w' ∉ K_Z → pbForm.inChart e' he' w' = 0 := by
      intro e' he' w' hw' hnotKZ
      let ιG := subvarietySmoothGlobalInclusion (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
      let eX := chartAt (Fin (d' + 1) → ℂ) (e'.symm w').val
      have heX : eX ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ _
      have hyX : ιG.toFun (e'.symm w') ∈ eX.source := mem_chart_source _ _
      dsimp only [pbForm, subvarietySmoothPullbackForm]
      rw [realCInfPullbackForm_inChart_of_mem ιG _ he' heX hw' hyX]
      have hsymX : eX.symm (eX (ιG.toFun (e'.symm w'))) = (e'.symm w').val := eX.left_inv hyX
      have hzero : (cinfFormEquivReal (d' + 1) M (2 * d') η_M).inChart eX heX
          (eX (ιG.toFun (e'.symm w'))) = 0 :=
        hη_supp eX heX (eX (ιG.toFun (e'.symm w'))) (eX.map_source hyX) (hsymX ▸ hnotKZ)
      rw [hzero]; ext v; simp
    let pbCompact : CompactCInfForm (Fin ((d' + 1) - 1) → ℂ) Zreg (2 * ((d' + 1) - 1)) :=
      ⟨pbForm, ⟨K_Z, hKZ_comp, fun x hx e' he' hxe' ↦
        hpb_supp e' he' (e' x) (e'.map_source hxe') (by rwa [e'.left_inv hxe'])⟩⟩
    change _ = subvarietySmoothIntegral η hη pbCompact.val
    rw [subvarietySmoothIntegral_eq_compactManifoldIntegral η hη pbCompact,
      compactManifoldIntegral_eq_chartIntegral_of_support_subset heZ pbCompact hKZ_comp hKZ_sub
        hpb_supp]
    dsimp only [chartIntegral]
    change (∫ w' in Metric.ball (0 : Fin d' → ℂ) Φ.r₁,
        η_loc (Fin.snoc (α := fun _ ↦ ℂ) w' 0)
          (fun i ↦ Fin.snoc (α := fun _ ↦ ℂ) (stdRealBasis d' i) 0)) =
      ∫ w' in eZ.target, pbForm.inChart eZ heZ w' (stdRealBasis d')
    rw [subvarietySmoothTangentialChart_target hz Φ]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w' hw' ↦ ?_
    let ιG := subvarietySmoothGlobalInclusion (d := d' + 1) (p := 1) (toSpecC := toSpecC) η hη
    have hw'_tgt : w' ∈ eZ.target := by rw [subvarietySmoothTangentialChart_target hz Φ]; exact hw'
    have hmem_c : ιG.toFun (eZ.symm w') ∈ c.source := by
      have h1 : (eZ.symm w').val = Φ.toOpenPartialHomeomorph.symm (w', (0 : Fin 1 → ℂ)) :=
        subvarietySmoothTangentialChart_symm_val hz Φ hw'
      change (eZ.symm w').val ∈ c.source
      rw [h1]
      exact hΦ_c (Φ.toOpenPartialHomeomorph.map_target (by
        rw [Φ.target_eq]; exact ⟨hw', Metric.mem_ball_self Φ.hr₂⟩))
    have hsnoc_Ω : Fin.snoc (α := fun _ ↦ ℂ) w' 0 ∈ Ω := by
      rw [hΩ_eq, ← prodFinOneEquiv_symm_mem_ball_iff Φ.hr₂, prodFinOneEquiv_symm_snoc]
      exact ⟨hw', Metric.mem_ball_self Φ.hr₂⟩
    dsimp only [pbForm, subvarietySmoothPullbackForm]
    rw [realCInfPullbackForm_inChart_of_mem ιG _ heZ hc hw'_tgt hmem_c]
    let snocZeroR : (Fin d' → ℂ) →L[ℝ] (Fin (d' + 1) → ℂ) :=
      (snocCLM d').restrictScalars ℝ |>.comp
        ((ContinuousLinearMap.id ℝ (Fin d' → ℂ)).prod 0)
    have hsnoc_apply : ∀ v : Fin d' → ℂ, snocZeroR v = Fin.snoc (α := fun _ ↦ ℂ) v 0 := fun v ↦ rfl
    have hev_map : (c ∘ ιG.toFun ∘ eZ.symm) =ᶠ[𝓝 w'] (ψ ∘ snocZeroR) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw'] with u' hu'
      change c (eZ.symm u').val =
        c (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (Fin.snoc u' 0)))
      rw [subvarietySmoothTangentialChart_symm_val hz Φ hu', prodFinOneEquiv_symm_snoc]
    have hfd_comp : fderiv ℝ (c ∘ ιG.toFun ∘ eZ.symm) w' =
        (fderiv ℝ ψ (Fin.snoc (α := fun _ ↦ ℂ) w' 0)).comp snocZeroR := by
      rw [hev_map.fderiv_eq]
      have hψ_d : DifferentiableAt ℝ ψ (snocZeroR w') :=
        ((hψ_cdR.contDiffAt (hΩ_open.mem_nhds hsnoc_Ω)).differentiableAt (by simp))
      exact (hψ_d.hasFDerivAt.comp w' snocZeroR.hasFDerivAt).fderiv
    have hpt_eq : c (ιG.toFun (eZ.symm w')) = ψ (Fin.snoc (α := fun _ ↦ ℂ) w' 0) :=
      hev_map.self_of_nhds
    simp only [η_loc, hsnoc_Ω, ↓reduceIte, hpt_eq, hfd_comp,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  -- Apply `poincare_lelong_euclidean_limit` and identify the `ε`-integrals!
  have hlim := poincare_lelong_euclidean_limit (d' := d') n Φ.hr₁ Φ.hr₂ h_loc Ω hΩ_eq hh_cd hh_pos
    η_loc hη_loc_cd hη_loc_cs (hη_loc_supp.trans hK_Ω_sub)
  rw [hsubvar_int_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  simp only [hε_pos, ↓reduceDIte]
  let θ_ε := globalLocalChernConnForm (d' + 1) M (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
    (hermHolSectionLogPlusEps_smooth s hε_pos)
  let topForm := CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
    (cinfWedge (d' + 1) M 2 (2 * d') (L.curvatureForm + cinfExtDeriv (d' + 1) M 1 θ_ε) η_M)
  have htop_supp : ∀ (e' : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
      (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) M) (w : Fin (d' + 1) → ℂ),
      w ∈ e'.target → e'.symm w ∉ K → topForm.inChart e' he' w = 0 := by
    intro e' he' w hw hnotK
    dsimp only [topForm]
    rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hη_supp e' he' w hw hnotK]
    ext v; simp [altWedge_zero_right_form]
  rw [manifoldIntegral_eq_chartIntegral_of_support_subset hc topForm K hK_comp hK_sub_c htop_supp]
  dsimp only [chartIntegral]
  have hzero_out : ∀ y ∈ c.target \ V, topForm.inChart c hc y (stdRealBasis (d' + 1)) = 0 := by
    intro y ⟨hy_t, hy_nV⟩
    have hnotK : c.symm y ∉ K := fun hmem ↦ hy_nV ⟨c.symm y, hK_sub hmem, c.right_inv hy_t⟩
    rw [htop_supp c hc y hy_t hnotK]; rfl
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero c.open_target.nullMeasurableSet hV_sub_c
    (Filter.Eventually.of_forall hzero_out)]
  rw [integral_pullback_bihol hΩ_open ψ ψinv hψ_cd hψ_maps hψinv_maps hleft hright]
  symm
  refine setIntegral_congr_fun hΩ_open.measurableSet fun w hw ↦ ?_
  have hy_V : ψ w ∈ V := hψ_maps hw
  have hy_a : c.symm (ψ w) ∈ L.cover a := by
    rw [hV_eq] at hy_V; exact hΦ_a hy_V.2
  have hcast_comp :
      ((topForm.inChart c hc (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w))
        (stdRealBasis (d' + 1)) =
      (altDomCast (by omega : 2 + 2 * d' = 2 * (d' + 1))
        (altWedge
          (((L.curvatureForm + cinfExtDeriv (d' + 1) M 1 θ_ε).inChart c hc
            (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w))
          ((η_M.inChart c hc (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w))))
        (stdRealBasis (d' + 1)) := by
    dsimp only [topForm]
    rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart]
    have h1 := altWedge_compContinuousLinearMap
      ((L.curvatureForm + cinfExtDeriv (d' + 1) M 1 θ_ε).inChart c hc (ψ w))
      (η_M.inChart c hc (ψ w)) (fderiv ℝ ψ w)
    rw [← h1]; rfl
  rw [hcast_comp]
  simp only [η_loc, hw, ↓reduceIte]
  congr 3
  rw [curvature_add_chernConn_logPlusEps_inChart s hε_pos c hc a (hV_sub_c hy_V) hy_a]
  have hV_sub_a : V ⊆ c.target ∩ c.symm ⁻¹' (L.cover a : Set M) := fun y hy ↦ by
    rw [hV_eq] at hy; exact ⟨hy.1, hΦ_a hy.2⟩
  exact extDeriv_localChernConn_pullback_factor hΩ_open hV_open ψ hψ_cd hψ_maps n hε_pos
    (s.localVal a ∘ c.symm) (L.weight a ∘ c.symm) u h_loc
    (((s.hol a c hc).mono hV_sub_a).restrict_scalars ℝ)
    ((L.weight_smooth a c hc).mono hV_sub_a)
    hu_hol hu_ne (fun q hq ↦ by
      change s.localVal a (c.symm (ψ q)) = _
      rw [c.left_inv (hΦ_c (Φ.toOpenPartialHomeomorph.map_target (hw_tgt q hq)))]
      exact hu_fac q hq)
    hh_cd hh_pos (fun _ _ ↦ rfl) hw

/-- Local shrunk submanifold chart + holomorphic factorization datum around a smooth codim-1
point `z ∈ Z_{η,reg}(ℂ) \ B(ℂ)`. -/
private structure LocalFactorizationDatum {X : Scheme.{u}} {d' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (d' + 1) toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (L : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HermHolLineBundle (d' + 1) (ComplexPoints toSpecC))
    (s : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HolomorphicLineBundleSection L)
    (B : Set X) (S₁ : Finset X) (η : X) (z : ComplexPoints toSpecC) where
  Φ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z
  c : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
      OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin (d' + 1) → ℂ)
  hc : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
       c ∈ atlas (Fin (d' + 1) → ℂ) (ComplexPoints toSpecC)
  a : Fin L.numOpens
  hΦ_c : Φ.toOpenPartialHomeomorph.source ⊆ c.source
  hΦ_a : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         Φ.toOpenPartialHomeomorph.source ⊆ (L.cover a : Set (ComplexPoints toSpecC))
  hΦ_notB : ∀ y ∈ Φ.toOpenPartialHomeomorph.source, y.toSchemePoint ∉ B
  hΦ_disj : ∀ η' ∈ S₁, η' ≠ η →
    ∀ y ∈ Φ.toOpenPartialHomeomorph.source, y ∉ subvarietyComplexPoints toSpecC η'
  n : ℕ
  u : (Fin (d' + 1) → ℂ) → ℂ
  hu_hol : ContDiffOn ℂ ∞ u
    ((splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂))
  hu_spec : ∀ w ∈ (splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂),
    u w ≠ 0 ∧
    s.localVal a (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
      (w (Fin.last d')) ^ n * u w

set_option maxHeartbeats 1200000 in
-- Global Poincaré–Lelong theorem: irreducible decomposition + Zariski excision + local limits.
/-- **GLOBAL POINCARÉ–LELONG THEOREM FOR HOLOMORPHIC LINE-BUNDLE SECTIONS**
(`poincare_lelong_global_section`):
For EVERY irreducible smooth complex projective variety `X / Spec ℂ` of dimension `d' + 1`, EVERY
Hermitian holomorphic line bundle `L`, EVERY nonzero global holomorphic section `s ∈ H⁰(X(ℂ), L)`,
and EVERY proper Zariski-closed subset `Z_alg ⊊ X` containing `{s = 0}`, the Chern curvature class
`[Θ_L] ∈ H²_{dR,C^∞}(X(ℂ), ℂ)` equals `π · cl_1(div(s))`, where `div(s) = ∑_{η ∈ S₁} ord_η(s) [η]`
is the finite effective Weil divisor supported on the codimension-1 components `S₁` of `Z_alg`, with
each multiplicity `ord_η(s) ∈ ℕ` matching the exact local holomorphic vanishing order! -/
theorem poincare_lelong_global_section
    {X : Scheme.{u}} {d' : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (d' + 1) toSpecC] [IsProjectiveOverSpecC toSpecC]
    [IrreducibleSpace X]
    (L : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HermHolLineBundle (d' + 1) (ComplexPoints toSpecC))
    (s : letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
         letI := smoothProjectiveIsManifold (d' + 1) toSpecC
         HolomorphicLineBundleSection L)
    (Z_alg : Set X) (hZ_cl : IsClosed Z_alg) (hZ_ne : Z_alg ≠ Set.univ)
    (hZ_sup : ∀ x : ComplexPoints toSpecC, ¬ s.nonvanishingAt x → x.toSchemePoint ∈ Z_alg) :
    letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
    letI := smoothProjectiveIsManifold (d' + 1) toSpecC
    ∃ (S₁ : Finset X) (hS₁ : ∀ η ∈ S₁, Order.coheight η = ((1 : ℕ) : ℕ∞))
      (ord : X → ℕ),
      (∀ η ∈ S₁,
        ∃ (z : ComplexPoints toSpecC)
          (_hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          (Φ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z)
          (a : Fin L.numOpens) (_ha : Φ.toOpenPartialHomeomorph.source ⊆ (L.cover a : Set _))
          (u : (Fin (d' + 1) → ℂ) → ℂ),
          ContDiffOn ℂ ∞ u
            ((splitLastMeasurableEquiv d') ⁻¹'
              (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂)) ∧
          (∀ w ∈ (splitLastMeasurableEquiv d') ⁻¹'
              (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂),
            u w ≠ 0 ∧
            s.localVal a (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
              (w (Fin.last d')) ^ (ord η) * u w)) ∧
      (∀ η : X, Order.coheight η = ((1 : ℕ) : ℕ∞) → η ∈ Z_alg → η ∈ S₁) ∧
      (∀ η ∈ S₁, η ∈ Z_alg) ∧
      cinfDeRhamClass L.curvatureForm L.curvatureForm_closed =
        (Real.pi : ℂ) •
          (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm
            (complexificationMap _
              (∑ η ∈ S₁.attach,
                (ord η.val : ℚ) •
                  irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC)
                    η.val (hS₁ η.val η.prop))) := by
  classical
  let _ := smoothProjectiveChartedSpace (d' + 1) toSpecC
  let _ := smoothProjectiveIsManifold (d' + 1) toSpecC
  let _ := isManifold_real_infty (d' + 1) (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  have : IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian toSpecC
      isCompact_univ := (compactSpace_of_isProperToSpecC toSpecC).isCompact_univ }
  have : TopologicalSpace.NoetherianSpace X := inferInstance
  have : TopologicalSpace.NoetherianSpace ↥Z_alg := inferInstance
  -- Step 1: Decompose `Z_alg` into finitely many irreducible components, separating codim 1 (`S₁`)
  -- from the codimension-`≥ 2` bad locus `B`!
  have hZ_codim1 : ∀ x ∈ Z_alg, ((1 : ℕ) : ℕ∞) ≤ Order.coheight x := by
    intro x hx
    have hηX_not : genericPoint X ∉ Z_alg := fun hmem ↦ hZ_ne <|
      Set.eq_univ_of_subset (closure_minimal (Set.singleton_subset_iff.mpr hmem) hZ_cl)
        (by rw [genericPoint_spec X])
    have hspec : genericPoint X ⤳ x :=
      specializes_iff_mem_closure.mpr (by rw [genericPoint_spec X]; trivial)
    have hne : genericPoint X ≠ x := fun h ↦ hηX_not (h ▸ hx)
    have hlt : x < genericPoint X := lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hne (hspec.antisymm h).eq⟩
    have h1 : Order.coheight (genericPoint X) + 1 ≤ Order.coheight x :=
      Order.coheight_add_one_le hlt
    exact le_trans (by simp) h1
  let irrC : Finset (Set ↥Z_alg) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.toFinset
  have hcomp_gen : ∀ C : irrC,
      ∃ η : X, IsClosed (Subtype.val '' C.val) ∧ closure ({η} : Set X) = Subtype.val '' C.val := by
    intro C
    have hC_mem : C.val ∈ irreducibleComponents ↥Z_alg :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.mem_toFinset.mp C.prop
    have hC_irr : IsIrreducible (Subtype.val '' C.val) :=
      hC_mem.1.image Subtype.val continuous_subtypeVal.continuousOn
    have hC_cl : IsClosed (Subtype.val '' C.val) :=
      hZ_cl.isClosedEmbedding_subtypeVal.isClosedMap C.val
        (isClosed_of_mem_irreducibleComponents C.val hC_mem)
    obtain ⟨η, hη_gen⟩ := QuasiSober.sober hC_irr hC_cl
    exact ⟨η, hC_cl, hη_gen⟩
  let genPt : irrC → X := fun C ↦ (hcomp_gen C).choose
  have hgenPt_eq : ∀ C : irrC, closure ({genPt C} : Set X) = Subtype.val '' C.val :=
    fun C ↦ (hcomp_gen C).choose_spec.2
  have hgenPt_mem : ∀ C : irrC, genPt C ∈ Z_alg := fun C ↦ by
    have h1 : genPt C ∈ Subtype.val '' C.val :=
      hgenPt_eq C ▸ subset_closure (Set.mem_singleton _)
    rcases h1 with ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hZ_eq_union : Z_alg = ⋃ C : irrC, closure ({genPt C} : Set X) := by
    ext x; constructor
    · intro hx
      let Dx := irreducibleComponent (⟨x, hx⟩ : ↥Z_alg)
      have hDx_mem : Dx ∈ irrC :=
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.mem_toFinset.mpr
          (irreducibleComponent_mem_irreducibleComponents (⟨x, hx⟩ : ↥Z_alg))
      refine Set.mem_iUnion.mpr ⟨⟨Dx, hDx_mem⟩, ?_⟩
      rw [hgenPt_eq ⟨Dx, hDx_mem⟩]
      exact ⟨⟨x, hx⟩, mem_irreducibleComponent, rfl⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨C, hxC⟩
      rw [hgenPt_eq C] at hxC
      rcases hxC with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  let allGen : Finset X := Finset.univ.image genPt
  let S₁ : Finset X := allGen.filter fun η ↦ Order.coheight η = ((1 : ℕ) : ℕ∞)
  have hS₁ : ∀ η ∈ S₁, Order.coheight η = ((1 : ℕ) : ℕ∞) := fun η h ↦ (Finset.mem_filter.mp h).2
  have hS₁_memZ : ∀ η ∈ S₁, η ∈ Z_alg := fun η h ↦ by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨C, _, rfl⟩
    exact hgenPt_mem C
  have hS₁_complete : ∀ η : X, Order.coheight η = ((1 : ℕ) : ℕ∞) → η ∈ Z_alg → η ∈ S₁ := by
    intro η hη hηZ
    rw [hZ_eq_union] at hηZ
    rcases Set.mem_iUnion.mp hηZ with ⟨C, hηC⟩
    have hspec : genPt C ⤳ η := specializes_iff_mem_closure.mpr hηC
    have hge1 : ((1 : ℕ) : ℕ∞) ≤ Order.coheight (genPt C) := hZ_codim1 _ (hgenPt_mem C)
    have heq : genPt C = η := by
      by_contra hne
      have hlt : η < genPt C := lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hne (hspec.antisymm h).eq⟩
      have h1 : Order.coheight (genPt C) + 1 ≤ Order.coheight η := Order.coheight_add_one_le hlt
      rw [hη] at h1
      have h2 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := calc
        ((2 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 := by norm_cast
        _ ≤ Order.coheight (genPt C) + 1 := by gcongr
        _ ≤ ((1 : ℕ) : ℕ∞) := h1
      have : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp h2
      omega
    rw [← heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, heq ▸ hη⟩
  -- Build the codimension-`≥ 2` closed set `B`:
  let S_hi : Finset X := allGen.filter fun η ↦ Order.coheight η ≠ ((1 : ℕ) : ℕ∞)
  let B_hi : Set X := ⋃ η ∈ S_hi, closure ({η} : Set X)
  let B_sing : Set X := ⋃ η ∈ S₁, subvarietySingSet (toSpecC := toSpecC) η
  let B_inter : Set X :=
    ⋃ p ∈ (S₁ ×ˢ S₁).filter (fun p : X × X ↦ p.1 ≠ p.2),
      closure ({p.1} : Set X) ∩ closure ({p.2} : Set X)
  let B : Set X := B_hi ∪ B_sing ∪ B_inter
  have hB_closed : IsClosed B :=
    ((S_hi.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).union
      (S₁.finite_toSet.isClosed_biUnion fun η _ ↦
        isClosed_subvarietySingSet (toSpecC := toSpecC) η)).union
      (((S₁ ×ˢ S₁).filter (fun p : X × X ↦ p.1 ≠ p.2)).finite_toSet.isClosed_biUnion fun _ _ ↦
        isClosed_closure.inter isClosed_closure)
  have hB_codim2 : ∀ y ∈ B, ((2 : ℕ) : ℕ∞) ≤ Order.coheight y := by
    rintro y ((hy_hi | hy_sing) | hy_inter)
    · rcases Set.mem_iUnion₂.mp hy_hi with ⟨η, hη, hy_cl⟩
      have hη_mem : η ∈ Z_alg := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hη).1 with ⟨C, _, rfl⟩
        exact hgenPt_mem C
      have hge1 := hZ_codim1 η hη_mem
      have hne1 : Order.coheight η ≠ ((1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hη).2
      have hη_ge2 : ((2 : ℕ) : ℕ∞) ≤ Order.coheight η := by
        have hlt : ((1 : ℕ) : ℕ∞) < Order.coheight η := lt_of_le_of_ne hge1 hne1.symm
        exact Order.add_one_le_of_lt hlt
      by_cases hyη : y = η
      · rwa [hyη]
      · have hspec : η ⤳ y := specializes_iff_mem_closure.mpr hy_cl
        have hlt : y < η := lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hyη (hspec.antisymm h).eq.symm⟩
        exact le_trans hη_ge2 (le_trans (by simp) (Order.coheight_add_one_le hlt))
    · rcases Set.mem_iUnion₂.mp hy_sing with ⟨η, hη, hy_s⟩
      exact (subvariety_smoothLocus_relativeDimension (d := d' + 1) (toSpecC := toSpecC)
        η (hS₁ η hη)).2.2 y hy_s
    · rcases Set.mem_iUnion₂.mp hy_inter with ⟨⟨η₁, η₂⟩, hp, hy1, hy2⟩
      have hp' := Finset.mem_filter.mp hp
      have h1_mem : η₁ ∈ S₁ := (Finset.mem_product.mp hp'.1).1
      have h2_mem : η₂ ∈ S₁ := (Finset.mem_product.mp hp'.1).2
      have hne12 : η₁ ≠ η₂ := hp'.2
      have hy_ne1 : y ≠ η₁ := by
        intro heq; subst heq
        have hspec : η₂ ⤳ y := specializes_iff_mem_closure.mpr hy2
        have hlt : y < η₂ := lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hne12 (hspec.antisymm h).eq.symm⟩
        have hle := Order.coheight_add_one_le hlt
        rw [hS₁ y h1_mem, hS₁ η₂ h2_mem] at hle
        have : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp hle
        omega
      have hspec : η₁ ⤳ y := specializes_iff_mem_closure.mpr hy1
      have hlt : y < η₁ := lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hy_ne1 (hspec.antisymm h).eq.symm⟩
      have hle := Order.coheight_add_one_le hlt
      rwa [hS₁ η₁ h1_mem] at hle
  have hS₁_notB : ∀ η ∈ S₁, η ∉ B := fun η hη hmem ↦ by
    have hge2 := hB_codim2 η hmem
    rw [hS₁ η hη] at hge2
    have : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp hge2
    omega
  -- Every point `x ∈ Z_alg \ B` belongs to a UNIQUE `closure {η}` (`η ∈ S₁`), smoothly!
  have hZ_sdiff_B : ∀ x ∈ Z_alg, x ∉ B → ∃! η : X, η ∈ S₁ ∧ x ∈ closure ({η} : Set X) := by
    intro x hxZ hxB
    rw [hZ_eq_union] at hxZ
    rcases Set.mem_iUnion.mp hxZ with ⟨C, hxC⟩
    have hη_all : genPt C ∈ allGen := Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
    have hη_S₁ : genPt C ∈ S₁ := by
      by_contra hnot
      apply hxB
      left; left
      exact Set.mem_iUnion₂.mpr ⟨genPt C, Finset.mem_filter.mpr ⟨hη_all,
        fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hη_all, h1⟩)⟩, hxC⟩
    refine ⟨genPt C, ⟨hη_S₁, hxC⟩, ?_⟩
    rintro η' ⟨hη'_S₁, hxη'⟩
    by_contra hne
    apply hxB
    right
    refine Set.mem_iUnion₂.mpr ⟨(η', genPt C),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hη'_S₁, hη_S₁⟩, hne⟩, hxη', hxC⟩
  -- Step 2: For EVERY `η ∈ S₁` and EVERY `z ∈ Z_{η,reg}(ℂ) \ B(ℂ)`, build a shrunk submanifold
  -- chart `Φ` avoiding `B(ℂ)` and all other `Z_{η'}(ℂ)` inside a single ambient chart `c` and
  -- bundle open `L.cover a`, together with a local holomorphic factorization `s_a = z_{d'}^n · u`!
  have hlocal_fact : ∀ (η : X) (_hη : η ∈ S₁) (z : ComplexPoints toSpecC)
      (_hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (_hzB : z.toSchemePoint ∉ B),
      Nonempty (LocalFactorizationDatum L s B S₁ η z) := by
    intro η hη z hz hzB
    obtain ⟨Φ₀⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d' + 1) (p := 1)
      (toSpecC := toSpecC) η (hS₁ η hη) z hz
    let c := chartAt (Fin (d' + 1) → ℂ) z
    have hc : c ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ z
    obtain ⟨a, ha⟩ := L.covers z
    let BadOth : Set M := (ComplexPoints.toSchemePoint ⁻¹' B) ∪
      ⋃ η' ∈ S₁.erase η, subvarietyComplexPoints toSpecC η'
    have hBadOth_cl : IsClosed BadOth :=
      (hB_closed.preimage (continuous_toSchemePoint_of_isProjective toSpecC)).union
        ((S₁.erase η).finite_toSet.isClosed_biUnion fun η' _ ↦
          isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η')
    have hz_notBad : z ∉ BadOth := by
      rintro (hz1 | hz2)
      · exact hzB hz1
      · rcases Set.mem_iUnion₂.mp hz2 with ⟨η', hη', hzη'⟩
        have hη'_ne : η' ≠ η := (Finset.mem_erase.mp hη').1
        have hη'_S₁ : η' ∈ S₁ := (Finset.mem_erase.mp hη').2
        have hzη : z.toSchemePoint ∈ closure ({η} : Set X) := by
          have := hz.1; rwa [subvarietyComplexPoints_eq_preimage] at this
        have hzη'_cl : z.toSchemePoint ∈ closure ({η'} : Set X) := by
          rwa [subvarietyComplexPoints_eq_preimage] at hzη'
        exact hzB (Or.inr (Set.mem_iUnion₂.mpr ⟨(η', η),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hη'_S₁, hη⟩, hη'_ne⟩, hzη'_cl, hzη⟩))
    let W_good : Set M := c.source ∩ (L.cover a : Set M) ∩ BadOthᶜ
    have hW_open : IsOpen W_good :=
      (c.open_source.inter (L.cover a).isOpen).inter hBadOth_cl.isOpen_compl
    have hz_W : z ∈ W_good := ⟨⟨mem_chart_source _ z, ha⟩, hz_notBad⟩
    have hcont0 : ContinuousAt Φ₀.toOpenPartialHomeomorph.symm (0, 0) :=
      Φ₀.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        (Φ₀.toOpenPartialHomeomorph.open_target.mem_nhds (by
          rw [Φ₀.target_eq]; exact ⟨Metric.mem_ball_self Φ₀.hr₁, Metric.mem_ball_self Φ₀.hr₂⟩))
    have hsym0 : Φ₀.toOpenPartialHomeomorph.symm (0, 0) = z := by
      rw [← Φ₀.map_base, Φ₀.toOpenPartialHomeomorph.left_inv Φ₀.mem_source]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont0.preimage_mem_nhds (hW_open.mem_nhds (hsym0.symm ▸ hz_W)))
    let r' : ℝ := min (min Φ₀.r₁ Φ₀.r₂) (δ / 2)
    have hr'_pos : 0 < r' := lt_min (lt_min Φ₀.hr₁ Φ₀.hr₂) (half_pos hδ_pos)
    have hr'_le1 : r' ≤ Φ₀.r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hr'_le2 : r' ≤ Φ₀.r₂ := (min_le_left _ _).trans (min_le_right _ _)
    let Φ := shrinkHolomorphicSubmanifoldChart Φ₀ r' r' hr'_pos hr'_pos hr'_le1 hr'_le2
    have hΦ_W : Φ.toOpenPartialHomeomorph.source ⊆ W_good := by
      intro y hy
      have hy_t : Φ.toOpenPartialHomeomorph y ∈
          Metric.ball (0 : Fin ((d' + 1) - 1) → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : Fin 1 → ℂ) Φ.r₂ := by
        rw [← Φ.target_eq]; exact Φ.toOpenPartialHomeomorph.map_source hy
      have hdist : dist (Φ.toOpenPartialHomeomorph y) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hr_lt : r' < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
        exact ⟨lt_trans (Metric.mem_ball.mp hy_t.1) hr_lt,
          lt_trans (Metric.mem_ball.mp hy_t.2) hr_lt⟩
      have hmem := hδ_sub (Metric.mem_ball.mpr hdist)
      have hsym_eq : Φ₀.toOpenPartialHomeomorph.symm (Φ.toOpenPartialHomeomorph y) = y :=
        Φ.toOpenPartialHomeomorph.left_inv hy
      rwa [Set.mem_preimage, hsym_eq] at hmem
    have hΦ_c : Φ.toOpenPartialHomeomorph.source ⊆ c.source := fun y hy ↦ (hΦ_W hy).1.1
    have hΦ_a : Φ.toOpenPartialHomeomorph.source ⊆ (L.cover a : Set M) := fun y hy ↦ (hΦ_W hy).1.2
    have hΦ_notB : ∀ y ∈ Φ.toOpenPartialHomeomorph.source, y.toSchemePoint ∉ B :=
      fun y hy hmem ↦ (hΦ_W hy).2 (Or.inl hmem)
    have hΦ_disj : ∀ η' ∈ S₁, η' ≠ η →
        ∀ y ∈ Φ.toOpenPartialHomeomorph.source, y ∉ subvarietyComplexPoints toSpecC η' :=
      fun η' hη' hne y hy hmem ↦
        (hΦ_W hy).2 (Or.inr (Set.mem_iUnion₂.mpr ⟨η', Finset.mem_erase.mpr ⟨hne, hη'⟩, hmem⟩))
    let Ω : Set (Fin (d' + 1) → ℂ) :=
      (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂)
    let f_loc : (Fin (d' + 1) → ℂ) → ℂ :=
      fun w ↦ s.localVal a (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))
    have hf_hol : ContDiffOn ℂ ∞ f_loc Ω := by
      have hw_tgt : ∀ w ∈ Ω, (prodFinOneEquiv d').symm w ∈ Φ.toOpenPartialHomeomorph.target :=
        fun w hw ↦ by
          rw [Φ.target_eq]; exact (prodFinOneEquiv_symm_mem_ball_iff Φ.hr₂ w).mpr hw
      let ψ : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ) :=
        fun w ↦ c (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))
      have hψ_cd : ContDiffOn ℂ ∞ ψ Ω := by
        intro w hw
        let p := (prodFinOneEquiv d').symm w
        have hp := hw_tgt w hw
        let c₀ := chartAt (Fin (d' + 1) → ℂ) (Φ.toOpenPartialHomeomorph.symm p)
        have hc₀ : c₀ ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ _
        have hcd₀ : ContDiffAt ℂ ω (c₀ ∘ Φ.toOpenPartialHomeomorph.symm) p := by
          have h1 := (contMDiffWithinAt_iff.mp (Φ.contMDiffOn_invFun p hp)).2
          have h2 : ContDiffWithinAt ℂ ω (c₀ ∘ Φ.toOpenPartialHomeomorph.symm)
              Φ.toOpenPartialHomeomorph.target p := by
            simpa [c₀, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
              modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
              OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id]
              using h1
          exact h2.contDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds hp)
        have htr_mem : c₀ (Φ.toOpenPartialHomeomorph.symm p) ∈ (c₀.symm.trans c).source :=
          ⟨c₀.map_source (mem_chart_source _ _), by
            change c₀.symm (c₀ (Φ.toOpenPartialHomeomorph.symm p)) ∈ c.source
            rw [c₀.left_inv (mem_chart_source _ _)]
            exact hΦ_c (Φ.toOpenPartialHomeomorph.map_target hp)⟩
        have htr_cd : ContDiffAt ℂ ω (c₀.symm.trans c) (c₀ (Φ.toOpenPartialHomeomorph.symm p)) := by
          have hcompat : ContDiffOn ℂ ω (c₀.symm.trans c) (c₀.symm.trans c).source := by
            intro t ht
            have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin (d' + 1) → ℂ))).compatible hc₀ hc).1 t
              ⟨by simpa using ht, ⟨t, rfl⟩⟩
            simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
              Set.inter_univ] using hmem
          exact hcompat.contDiffAt ((c₀.symm.trans c).open_source.mem_nhds htr_mem)
        have hcomp := (htr_cd.comp p hcd₀).comp w (prodFinOneEquiv d').symm.contDiff.contDiffAt
        have hev : ψ =ᶠ[𝓝 w] ((c₀.symm.trans c) ∘ (c₀ ∘ Φ.toOpenPartialHomeomorph.symm)) ∘
            (prodFinOneEquiv d').symm := by
          have hcont_at : ContinuousAt
              (fun t ↦ Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t)) w :=
            (Φ.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
              (Φ.toOpenPartialHomeomorph.open_target.mem_nhds hp)).comp
              (prodFinOneEquiv d').symm.continuous.continuousAt
          filter_upwards [hcont_at.preimage_mem_nhds
            (c₀.open_source.mem_nhds (mem_chart_source _ _))] with t ht
          change c (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t)) =
            c (c₀.symm (c₀ (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm t))))
          rw [c₀.left_inv ht]
        exact ((hcomp.congr_of_eventuallyEq hev).of_le (by simp)).contDiffWithinAt
      have hf_eq : Set.EqOn f_loc ((s.localVal a ∘ c.symm) ∘ ψ) Ω := fun w hw ↦ by
        dsimp only [f_loc, ψ, Function.comp_apply]
        rw [c.left_inv (hΦ_c (Φ.toOpenPartialHomeomorph.map_target (hw_tgt w hw)))]
      exact ((s.hol a c hc).comp hψ_cd fun w hw ↦ by
        have hx := Φ.toOpenPartialHomeomorph.map_target (hw_tgt w hw)
        exact ⟨c.map_source (hΦ_c hx), by
          change c.symm (c (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))) ∈
            (L.cover a : Set M)
          rw [c.left_inv (hΦ_c hx)]; exact hΦ_a hx⟩).congr hf_eq
    have hf_ne : ∀ w ∈ Ω, w (Fin.last d') ≠ 0 → f_loc w ≠ 0 := by
      intro w hw hwL h0
      have hw_t : (prodFinOneEquiv d').symm w ∈ Φ.toOpenPartialHomeomorph.target := by
        rw [Φ.target_eq]; exact (prodFinOneEquiv_symm_mem_ball_iff Φ.hr₂ w).mpr hw
      let y := Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)
      have hy_src : y ∈ Φ.toOpenPartialHomeomorph.source :=
        Φ.toOpenPartialHomeomorph.map_target hw_t
      have hy_van : ¬ s.nonvanishingAt y := by
        rw [s.nonvanishingAt_iff (hΦ_a hy_src), not_not]; exact h0
      have hy_Z : y.toSchemePoint ∈ Z_alg := hZ_sup y hy_van
      obtain ⟨η', ⟨hη'_S₁, hy_cl⟩, _⟩ := hZ_sdiff_B y.toSchemePoint hy_Z (hΦ_notB y hy_src)
      have hy_inZ' : y ∈ subvarietyComplexPoints toSpecC η' := by
        rw [subvarietyComplexPoints_eq_preimage]; exact hy_cl
      have hη'_eq : η' = η := by
        by_contra hne; exact hΦ_disj η' hη'_S₁ hne y hy_src hy_inZ'
      subst hη'_eq
      have h2 := (Φ.mem_subvariety_iff y hy_src).mp hy_inZ'
      rw [Φ.toOpenPartialHomeomorph.right_inv hw_t] at h2
      exact hwL (congrFun h2 0)
    obtain ⟨n, u, hu_hol, hu_ne, hu_fac⟩ :=
      exists_holomorphic_factorization_lastCoord_complex Φ.hr₁ Φ.hr₂ Ω rfl f_loc hf_hol hf_ne
    exact ⟨{
      Φ := Φ, c := c, hc := hc, a := a, hΦ_c := hΦ_c, hΦ_a := hΦ_a,
      hΦ_notB := hΦ_notB, hΦ_disj := hΦ_disj, n := n, u := u, hu_hol := hu_hol,
      hu_spec := fun w hw ↦ ⟨hu_ne w hw, hu_fac w hw⟩ }⟩
  -- Step 3: Local constancy + preconnectedness of `Z_{η,reg}(ℂ) \ B(ℂ)` makes the vanishing order
  -- `ord η` INDEPENDENT of the point `z ∈ Z_{η,reg}(ℂ) \ B(ℂ)` and chart `Φ`!
  have hord_unique : ∀ (η : X) (hη : η ∈ S₁)
      {z₁ z₂ : ComplexPoints toSpecC}
      (hz₁ : z₁ ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (hz₂ : z₂ ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (Φ₁ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z₁)
      (Φ₂ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z₂)
      (a₁ a₂ : Fin L.numOpens)
      (hΦ₁_a : Φ₁.toOpenPartialHomeomorph.source ⊆ (L.cover a₁ : Set M))
      (hΦ₂_a : Φ₂.toOpenPartialHomeomorph.source ⊆ (L.cover a₂ : Set M))
      (n₁ n₂ : ℕ) (u₁ u₂ : (Fin (d' + 1) → ℂ) → ℂ),
      ContDiffOn ℂ ∞ u₁ ((splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ₁.r₁ ×ˢ Metric.ball (0 : ℂ) Φ₁.r₂)) →
      ContDiffOn ℂ ∞ u₂ ((splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ₂.r₁ ×ˢ Metric.ball (0 : ℂ) Φ₂.r₂)) →
      (∀ w ∈ (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ₁.r₁ ×ˢ Metric.ball (0 : ℂ) Φ₁.r₂),
        u₁ w ≠ 0 ∧ s.localVal a₁ (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
          (w (Fin.last d')) ^ n₁ * u₁ w) →
      (∀ w ∈ (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ₂.r₁ ×ˢ Metric.ball (0 : ℂ) Φ₂.r₂),
        u₂ w ≠ 0 ∧ s.localVal a₂ (Φ₂.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
          (w (Fin.last d')) ^ n₂ * u₂ w) →
      (∃ y : ComplexPoints toSpecC,
        y ∈ subvarietyComplexPoints toSpecC η ∧
        y ∈ Φ₁.toOpenPartialHomeomorph.source ∧ y ∈ Φ₂.toOpenPartialHomeomorph.source) →
      n₁ = n₂ := by
    intro η _ z₁ z₂ _ _ Φ₁ Φ₂ a₁ a₂ hΦ₁_a hΦ₂_a n₁ n₂ u₁ u₂ hu₁_hol hu₂_hol hu₁ hu₂
      ⟨y, hyZ, hy1, hy2⟩
    let p₁ := Φ₁.toOpenPartialHomeomorph y
    have hp₁_snd : p₁.2 = 0 := (Φ₁.mem_subvariety_iff y hy1).mp hyZ
    let w'₀ : Fin d' → ℂ := p₁.1
    have hw'₀_ball : w'₀ ∈ Metric.ball (0 : Fin d' → ℂ) Φ₁.r₁ := by
      have ht := Φ₁.toOpenPartialHomeomorph.map_source hy1
      rw [Φ₁.target_eq] at ht; exact ht.1
    let γ : ℂ → Fin (d' + 1) → ℂ := fun t ↦ Fin.snoc (α := fun _ ↦ ℂ) w'₀ t
    have hγ_cd_all : ContDiff ℂ ω γ := by
      refine contDiff_pi.mpr fun i ↦ ?_
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · have hEq : (fun t : ℂ ↦ γ t (Fin.last d')) = id := funext fun t ↦ by simp [γ]
        rw [hEq]; exact contDiff_id
      · have hEq : (fun t : ℂ ↦ γ t k.castSucc) = fun _ ↦ w'₀ k := funext fun t ↦ by simp [γ]
        rw [hEq]; exact contDiff_const
    have hγ_cont_all : Continuous γ := hγ_cd_all.continuous
    have hγ_symm : ∀ t : ℂ, (prodFinOneEquiv d').symm (γ t) = (w'₀, fun _ : Fin 1 ↦ t) := fun t ↦ by
      apply Prod.ext
      · funext k; change γ t k.castSucc = w'₀ k; simp [γ]
      · funext j; fin_cases j; change γ t (Fin.last d') = t; simp [γ]
    have hγ0_eq : (prodFinOneEquiv d').symm (γ 0) = (w'₀, (0 : Fin 1 → ℂ)) := by
      rw [hγ_symm 0]; rfl
    have hγ0_mem : Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ 0)) = y := by
      have hp_eq : (prodFinOneEquiv d').symm (γ 0) = p₁ := by
        rw [hγ0_eq]
        apply Prod.ext
        · rfl
        · exact hp₁_snd.symm
      rw [hp_eq, Φ₁.toOpenPartialHomeomorph.left_inv hy1]
    have h0t : (prodFinOneEquiv d').symm (γ 0) ∈ Φ₁.toOpenPartialHomeomorph.target := by
      rw [Φ₁.target_eq, hγ0_eq]; exact ⟨hw'₀_ball, Metric.mem_ball_self Φ₁.hr₂⟩
    have hγ_cont : ContinuousAt
        (fun t ↦ Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))) 0 :=
      ContinuousAt.comp (g := Φ₁.toOpenPartialHomeomorph.symm)
        (f := fun t ↦ (prodFinOneEquiv d').symm (γ t))
        (Φ₁.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
          (Φ₁.toOpenPartialHomeomorph.open_target.mem_nhds h0t))
        ((prodFinOneEquiv d').symm.continuous.comp hγ_cont_all).continuousAt
    let W_t : Set ℂ :=
      Metric.ball (0 : ℂ) Φ₁.r₂ ∩
        (fun t ↦ Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))) ⁻¹'
          Φ₂.toOpenPartialHomeomorph.source
    have hWt_nhds : W_t ∈ 𝓝 (0 : ℂ) :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self Φ₁.hr₂))
        (hγ_cont.preimage_mem_nhds (Φ₂.toOpenPartialHomeomorph.open_source.mem_nhds
          (hγ0_mem.symm ▸ hy2)))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hWt_nhds
    let τ : ℂ → Fin (d' + 1) → ℂ := fun t ↦
      prodFinOneEquiv d' (Φ₂.toOpenPartialHomeomorph
        (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))))
    have hγ_Ω₁ : ∀ t ∈ Metric.ball (0 : ℂ) δ, γ t ∈ (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ₁.r₁ ×ˢ Metric.ball (0 : ℂ) Φ₁.r₂) := fun t ht ↦ by
      rw [← prodFinOneEquiv_symm_mem_ball_iff Φ₁.hr₂, hγ_symm t]
      refine ⟨hw'₀_ball, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff Φ₁.hr₂]
      intro _
      have hdt := Metric.mem_ball.mp (hδ_sub ht).1
      rwa [dist_zero_right] at hdt
    have hγ_tgt₁ : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        (prodFinOneEquiv d').symm (γ t) ∈ Φ₁.toOpenPartialHomeomorph.target := fun t ht ↦ by
      rw [Φ₁.target_eq]; exact (prodFinOneEquiv_symm_mem_ball_iff Φ₁.hr₂ (γ t)).mpr (hγ_Ω₁ t ht)
    have hτ_Ω₂ : ∀ t ∈ Metric.ball (0 : ℂ) δ, τ t ∈ (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ₂.r₁ ×ˢ Metric.ball (0 : ℂ) Φ₂.r₂) := fun t ht ↦ by
      rw [← prodFinOneEquiv_symm_mem_ball_iff Φ₂.hr₂, ContinuousLinearEquiv.symm_apply_apply]
      have hm := Φ₂.toOpenPartialHomeomorph.map_source (hδ_sub ht).2
      rwa [Φ₂.target_eq] at hm
    let ζ : ℂ → ℂ := fun t ↦ (τ t) (Fin.last d')
    have hτ_hol : ContDiffOn ℂ ω τ (Metric.ball (0 : ℂ) δ) := by
      intro t ht
      have htr_cd := submanifoldChart_transition_contDiffAt Φ₁ Φ₂
        ((prodFinOneEquiv d').symm (γ t)) (hγ_tgt₁ t ht) (hδ_sub ht).2
      have hγ_cd : ContDiffAt ℂ ω (fun s : ℂ ↦ (prodFinOneEquiv d').symm (γ s)) t :=
        (prodFinOneEquiv d').symm.contDiff.contDiffAt.comp t hγ_cd_all.contDiffAt
      exact ((prodFinOneEquiv d').contDiff.contDiffAt.comp _
        (htr_cd.comp t hγ_cd)).contDiffWithinAt
    have hζ_hol : ContDiffOn ℂ ω ζ (Metric.ball (0 : ℂ) δ) :=
      (contDiff_apply ℂ _ (Fin.last d')).comp_contDiffOn hτ_hol
    have hζ_zero_iff : ∀ t ∈ Metric.ball (0 : ℂ) δ, ζ t = 0 ↔ t = 0 := by
      intro t ht
      have h1 := hγ_tgt₁ t ht
      let x := Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))
      have hx1 : x ∈ Φ₁.toOpenPartialHomeomorph.source := Φ₁.toOpenPartialHomeomorph.map_target h1
      have hx2 : x ∈ Φ₂.toOpenPartialHomeomorph.source := (hδ_sub ht).2
      have hiff1 := Φ₁.mem_subvariety_iff x hx1
      have hiff2 := Φ₂.mem_subvariety_iff x hx2
      rw [Φ₁.toOpenPartialHomeomorph.right_inv h1] at hiff1
      have hζ_eq : ζ t = (Φ₂.toOpenPartialHomeomorph x).2 0 := by
        change Fin.snoc (α := fun _ ↦ ℂ) (Φ₂.toOpenPartialHomeomorph x).1
          ((Φ₂.toOpenPartialHomeomorph x).2 0) (Fin.last d') = _
        simp
      have hL : ζ t = 0 ↔ (Φ₂.toOpenPartialHomeomorph x).2 = 0 := by
        rw [hζ_eq]; constructor
        · intro h0; funext j; fin_cases j; exact h0
        · intro h0; exact congrFun h0 0
      have hR : t = 0 ↔ ((prodFinOneEquiv d').symm (γ t)).2 = 0 := by
        rw [hγ_symm t]; constructor
        · intro h0; funext j; fin_cases j; exact h0
        · intro h0; exact congrFun h0 0
      exact hL.trans (hiff2.symm.trans (hiff1.trans hR.symm))
    -- Biholomorphic transition preserves `z_{d'} = 0`, so its normal derivative `deriv ζ 0 ≠ 0`:
    have hζ_deriv_ne : deriv ζ 0 ≠ 0 := by
      have hp1 := hγ_tgt₁ 0 (Metric.mem_ball_self hδ_pos)
      let T : (Fin d' → ℂ) × (Fin 1 → ℂ) → (Fin d' → ℂ) × (Fin 1 → ℂ) :=
        fun q ↦ Φ₂.toOpenPartialHomeomorph (Φ₁.toOpenPartialHomeomorph.symm q)
      let Tinv : (Fin d' → ℂ) × (Fin 1 → ℂ) → (Fin d' → ℂ) × (Fin 1 → ℂ) :=
        fun q ↦ Φ₁.toOpenPartialHomeomorph (Φ₂.toOpenPartialHomeomorph.symm q)
      have hT_cd : ContDiffAt ℂ ω T (w'₀, (0 : Fin 1 → ℂ)) :=
        hγ0_eq ▸ submanifoldChart_transition_contDiffAt Φ₁ Φ₂ _ hp1
          (hδ_sub (Metric.mem_ball_self hδ_pos)).2
      have hTinv_cd : ContDiffAt ℂ ω Tinv (T (w'₀, (0 : Fin 1 → ℂ))) := by
        have hq2 : T (w'₀, (0 : Fin 1 → ℂ)) ∈ Φ₂.toOpenPartialHomeomorph.target :=
          Φ₂.toOpenPartialHomeomorph.map_source
            (hγ0_eq ▸ (hδ_sub (Metric.mem_ball_self hδ_pos)).2)
        have hq1 : Φ₂.toOpenPartialHomeomorph.symm (T (w'₀, (0 : Fin 1 → ℂ))) ∈
            Φ₁.toOpenPartialHomeomorph.source := by
          dsimp only [T]
          rw [Φ₂.toOpenPartialHomeomorph.left_inv
            (hγ0_eq ▸ (hδ_sub (Metric.mem_ball_self hδ_pos)).2)]
          exact Φ₁.toOpenPartialHomeomorph.map_target (hγ0_eq ▸ hp1)
        exact submanifoldChart_transition_contDiffAt Φ₂ Φ₁ _ hq2 hq1
      have hT_tang : ∀ v : Fin d' → ℂ, (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)) (v, 0)).2 = 0 := by
        intro v
        let line : ℂ → (Fin d' → ℂ) × (Fin 1 → ℂ) := fun s ↦ (w'₀ + s • v, (0 : Fin 1 → ℂ))
        let g : ℂ → (Fin 1 → ℂ) := fun s ↦ (T (line s)).2
        have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
          have hcont_l : ContinuousAt line 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
              |>.continuousAt
          have hmem_s : Φ₁.toOpenPartialHomeomorph.symm ⁻¹' Φ₂.toOpenPartialHomeomorph.source ∩
              Φ₁.toOpenPartialHomeomorph.target ∈ 𝓝 (w'₀, (0 : Fin 1 → ℂ)) :=
            Filter.inter_mem
              ((Φ₁.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
                (Φ₁.toOpenPartialHomeomorph.open_target.mem_nhds (hγ0_eq ▸ hp1))).preimage_mem_nhds
                (Φ₂.toOpenPartialHomeomorph.open_source.mem_nhds
                  (hγ0_eq ▸ (hδ_sub (Metric.mem_ball_self hδ_pos)).2)))
              (Φ₁.toOpenPartialHomeomorph.open_target.mem_nhds (hγ0_eq ▸ hp1))
          have hl0 : line 0 = (w'₀, (0 : Fin 1 → ℂ)) := by simp [line]
          filter_upwards [hcont_l.preimage_mem_nhds (hl0.symm ▸ hmem_s)] with s hs
          let q := Φ₁.toOpenPartialHomeomorph.symm (line s)
          have hq1 : q ∈ Φ₁.toOpenPartialHomeomorph.source :=
            Φ₁.toOpenPartialHomeomorph.map_target hs.2
          have hqZ : q ∈ subvarietyComplexPoints toSpecC η :=
            (Φ₁.mem_subvariety_iff q hq1).mpr (by
              rw [Φ₁.toOpenPartialHomeomorph.right_inv hs.2])
          exact (Φ₂.mem_subvariety_iff q hs.1).mp hqZ
        let Lline : ℂ →L[ℂ] (Fin d' → ℂ) × (Fin 1 → ℂ) :=
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).prod 0
        have hline_fd : HasFDerivAt line Lline 0 := by
          have h1 := ((hasFDerivAt_const (𝕜 := ℂ) w'₀ (0 : ℂ)).fun_add
            ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const v)).prodMk
            (hasFDerivAt_const (𝕜 := ℂ) (0 : Fin 1 → ℂ) (0 : ℂ))
          simpa [line, Lline] using h1
        have hT_fd : HasFDerivAt T (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ))) (line 0) := by
          simpa [line] using (hT_cd.differentiableAt (by simp)).hasFDerivAt
        have hcomp_fd : HasFDerivAt g
            (((ContinuousLinearMap.snd ℂ (Fin d' → ℂ) (Fin 1 → ℂ)).comp
              (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)))).comp Lline) 0 :=
          ((ContinuousLinearMap.snd ℂ (Fin d' → ℂ) (Fin 1 → ℂ)).hasFDerivAt.comp
            (line 0) hT_fd).comp 0 hline_fd
        have h0_fd := (hcomp_fd.congr_of_eventuallyEq hg_ev.symm).unique (hasFDerivAt_const 0 0)
        have hval := congrArg (fun L ↦ L (1 : ℂ)) h0_fd
        simpa [Lline] using hval
      have hT_inv : (fderiv ℂ Tinv (T (w'₀, (0 : Fin 1 → ℂ)))).comp
          (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ))) = ContinuousLinearMap.id ℂ _ := by
        have hev : Tinv ∘ T =ᶠ[𝓝 (w'₀, (0 : Fin 1 → ℂ))] id := by
          have hmem : Φ₁.toOpenPartialHomeomorph.symm ⁻¹' Φ₂.toOpenPartialHomeomorph.source ∩
              Φ₁.toOpenPartialHomeomorph.target ∈ 𝓝 (w'₀, (0 : Fin 1 → ℂ)) :=
            Filter.inter_mem
              ((Φ₁.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
                (Φ₁.toOpenPartialHomeomorph.open_target.mem_nhds (hγ0_eq ▸ hp1))).preimage_mem_nhds
                (Φ₂.toOpenPartialHomeomorph.open_source.mem_nhds
                  (hγ0_eq ▸ (hδ_sub (Metric.mem_ball_self hδ_pos)).2)))
              (Φ₁.toOpenPartialHomeomorph.open_target.mem_nhds (hγ0_eq ▸ hp1))
          filter_upwards [hmem] with q hq
          dsimp only [Function.comp_apply, Tinv, T, id]
          rw [Φ₂.toOpenPartialHomeomorph.left_inv hq.1, Φ₁.toOpenPartialHomeomorph.right_inv hq.2]
        have hcomp := ((hTinv_cd.differentiableAt (by simp)).hasFDerivAt.comp _
          (hT_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev.symm
        exact hcomp.unique (hasFDerivAt_id _)
      intro hζ0
      have hT_e : (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)) (0, fun _ ↦ 1)).2 = 0 := by
        funext j; fin_cases j
        change (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)) (0, fun _ ↦ 1)).2 0 = 0
        let line2 : ℂ → (Fin d' → ℂ) × (Fin 1 → ℂ) := fun s ↦ (w'₀, fun _ : Fin 1 ↦ s)
        let Lline2 : ℂ →L[ℂ] (Fin d' → ℂ) × (Fin 1 → ℂ) :=
          (0 : ℂ →L[ℂ] (Fin d' → ℂ)).prod
            (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ)
        have hline2_fd : HasFDerivAt line2 Lline2 0 :=
          (hasFDerivAt_const w'₀ 0).prodMk (hasFDerivAt_pi.mpr fun _ ↦ hasFDerivAt_id 0)
        have hT_fd2 : HasFDerivAt T (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ))) (line2 0) :=
          (hT_cd.differentiableAt (by simp)).hasFDerivAt
        have hproj : HasFDerivAt
            (fun p : (Fin d' → ℂ) × (Fin 1 → ℂ) ↦ p.2 0)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
              (ContinuousLinearMap.snd ℂ (Fin d' → ℂ) (Fin 1 → ℂ)))
            (T (line2 0)) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
            (ContinuousLinearMap.snd ℂ (Fin d' → ℂ) (Fin 1 → ℂ))).hasFDerivAt
        have hcomp := (hproj.comp (line2 0) hT_fd2).comp 0 hline2_fd
        have hζ_eq : (fun s ↦ (T (line2 s)).2 0) = ζ := by
          funext s
          have hsn : ζ s = (Φ₂.toOpenPartialHomeomorph
              (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ s)))).2 0 := by
            change Fin.snoc (α := fun _ ↦ ℂ)
              (Φ₂.toOpenPartialHomeomorph
                (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ s)))).1
              ((Φ₂.toOpenPartialHomeomorph
                (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ s)))).2 0)
              (Fin.last d') = _
            exact Fin.snoc_last _ _
          rw [hsn, hγ_symm s]
        change HasFDerivAt (fun s ↦ (T (line2 s)).2 0) _ 0 at hcomp
        rw [hζ_eq] at hcomp
        have hval := hcomp.hasDerivAt.deriv
        have hval1 : (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
            (ContinuousLinearMap.snd ℂ (Fin d' → ℂ) (Fin 1 → ℂ))).comp
            (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)))).comp Lline2 (1 : ℂ) =
            (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)) (0, fun _ ↦ 1)).2 0 := rfl
        rw [← hval1, ← hval, hζ0]
      have hT_all : ∀ p : (Fin d' → ℂ) × (Fin 1 → ℂ),
          (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ)) p).2 = 0 := by
        intro ⟨v, w⟩
        have hdecomp : (v, w) = (v, 0) + (w 0) • ((0 : Fin d' → ℂ), fun _ : Fin 1 ↦ (1 : ℂ)) := by
          apply Prod.ext
          · simp
          · funext j; fin_cases j; simp
        rw [hdecomp, map_add, map_smul, Prod.snd_add, Prod.smul_snd, hT_tang v, hT_e, smul_zero,
          add_zero]
      have hsurj : Function.Surjective (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ))) := by
        have hinj : Function.Injective (fderiv ℂ T (w'₀, (0 : Fin 1 → ℂ))) := by
          intro a b hab
          have h1 := congrArg (fun L ↦ L a) hT_inv
          have h2 := congrArg (fun L ↦ L b) hT_inv
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
          rw [← h1, ← h2, hab]
        exact LinearMap.surjective_of_injective hinj
      obtain ⟨p, hp⟩ := hsurj (0, fun _ ↦ 1)
      have h0 := hT_all p
      rw [hp] at h0
      exact one_ne_zero (congrFun h0 0)
    let ψ₁ : ℂ → ℂ := fun t ↦ u₁ (γ t)
    let ψ₂ : ℂ → ℂ := fun t ↦
      L.trans a₁ a₂ (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))) *
        u₂ (τ t)
    have hlim_ratio : Filter.Tendsto (fun t : ℂ ↦ (ζ t / t) ^ n₂ * (ψ₂ t / ψ₁ t))
        (𝓝[≠] 0) (𝓝 ((deriv ζ 0) ^ n₂ * (ψ₂ 0 / ψ₁ 0))) := by
      have hζ0 : ζ 0 = 0 := (hζ_zero_iff 0 (Metric.mem_ball_self hδ_pos)).mpr rfl
      have hslope : Filter.Tendsto (fun t : ℂ ↦ ζ t / t) (𝓝[≠] 0) (𝓝 (deriv ζ 0)) := by
        have hd := ((hζ_hol.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hδ_pos))).differentiableAt (by simp)).hasDerivAt
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd
        simpa [hζ0, div_eq_inv_mul] using h1
      have hψ₁_cont : ContinuousAt ψ₁ 0 :=
        (hu₁_hol.continuousOn.continuousAt
          ((prodFinOneEquiv_ball_isOpen Φ₁.r₁ Φ₁.r₂).mem_nhds
            (hγ_Ω₁ 0 (Metric.mem_ball_self hδ_pos)))).comp hγ_cont_all.continuousAt
      have hψ₁_ne0 : ψ₁ 0 ≠ 0 := (hu₁ (γ 0) (hγ_Ω₁ 0 (Metric.mem_ball_self hδ_pos))).1
      have htr_cont : ContinuousAt
          (fun t ↦ L.trans a₁ a₂
            (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t)))) 0 := by
        let cy := chartAt (Fin (d' + 1) → ℂ) y
        have hcy : cy ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ y
        have htr_y := (L.trans_hol a₁ a₂ cy hcy).continuousOn.continuousAt
          ((cy.isOpen_inter_preimage_symm ((L.cover a₁).isOpen.inter (L.cover a₂).isOpen)).mem_nhds
            ⟨cy.map_source (mem_chart_source _ y), by
              change cy.symm (cy y) ∈ (L.cover a₁ : Set M) ∩ (L.cover a₂ : Set M)
              rw [cy.left_inv (mem_chart_source _ y)]; exact ⟨hΦ₁_a hy1, hΦ₂_a hy2⟩⟩)
        have hcy_cont : ContinuousAt
            (fun t ↦ cy (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t)))) 0 :=
          (cy.continuousOn_toFun.continuousAt (cy.open_source.mem_nhds
            (hγ0_mem.symm ▸ mem_chart_source _ y))).comp hγ_cont
        have hev : (fun t ↦ L.trans a₁ a₂
            (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t)))) =ᶠ[𝓝 0]
            fun t ↦ (L.trans a₁ a₂ ∘ cy.symm)
              (cy (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t)))) := by
          filter_upwards [hγ_cont.preimage_mem_nhds
            (cy.open_source.mem_nhds (hγ0_mem.symm ▸ mem_chart_source _ y))] with t ht
          change L.trans a₁ a₂ _ = L.trans a₁ a₂ (cy.symm (cy _))
          rw [cy.left_inv ht]
        have htr_y' : ContinuousAt (L.trans a₁ a₂ ∘ cy.symm)
            (cy (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ 0)))) := by
          rwa [hγ0_mem]
        exact (ContinuousAt.comp (g := L.trans a₁ a₂ ∘ cy.symm)
          (f := fun t ↦ cy (Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))))
          htr_y' hcy_cont).congr hev.symm
      have hu₂_cont : ContinuousAt (fun t ↦ u₂ (τ t)) 0 :=
        (hu₂_hol.continuousOn.continuousAt
          ((prodFinOneEquiv_ball_isOpen Φ₂.r₁ Φ₂.r₂).mem_nhds
            (hτ_Ω₂ 0 (Metric.mem_ball_self hδ_pos)))).comp
          ((hτ_hol.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))))
      have hψ₂_cont : ContinuousAt ψ₂ 0 := htr_cont.mul hu₂_cont
      exact (hslope.pow n₂).mul ((hψ₂_cont.div hψ₁_cont hψ₁_ne0).tendsto.mono_left
        nhdsWithin_le_nhds)
    have hpow_eq_ev : (fun t : ℂ ↦ t ^ n₁ / t ^ n₂) =ᶠ[𝓝[≠] 0]
        fun t ↦ (ζ t / t) ^ n₂ * (ψ₂ t / ψ₁ t) := by
      filter_upwards [nhdsWithin_le_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)),
        self_mem_nhdsWithin] with t ht ht0
      have ht_ne : t ≠ 0 := ht0
      have h1 := hu₁ (γ t) (hγ_Ω₁ t ht)
      have h2 := hu₂ (τ t) (hτ_Ω₂ t ht)
      let x := Φ₁.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (γ t))
      have hx1 : x ∈ Φ₁.toOpenPartialHomeomorph.source :=
        Φ₁.toOpenPartialHomeomorph.map_target (hγ_tgt₁ t ht)
      have hx2 : x ∈ Φ₂.toOpenPartialHomeomorph.source := (hδ_sub ht).2
      have hcomp := s.compat a₁ a₂ (hΦ₁_a hx1) (hΦ₂_a hx2)
      have hx_eq2 : Φ₂.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm (τ t)) = x := by
        dsimp only [τ]
        rw [ContinuousLinearEquiv.symm_apply_apply, Φ₂.toOpenPartialHomeomorph.left_inv hx2]
      have hLHS : s.localVal a₁ x = t ^ n₁ * ψ₁ t := by
        have := h1.2; simpa [x, γ, ψ₁] using this
      have hRHS : s.localVal a₂ x = (ζ t) ^ n₂ * u₂ (τ t) := by
        have := h2.2; rwa [hx_eq2] at this
      rw [hLHS, hRHS] at hcomp
      have hψ₁_ne : ψ₁ t ≠ 0 := h1.1
      have htn2_ne : t ^ n₂ ≠ 0 := pow_ne_zero n₂ ht_ne
      rw [div_pow]
      have hprod : t ^ n₁ * ψ₁ t = (ζ t) ^ n₂ * ψ₂ t := by dsimp only [ψ₂]; rw [hcomp]; ring
      field_simp [hψ₁_ne, htn2_ne]
      linear_combination hprod
    have hlim_pow : Filter.Tendsto (fun t : ℂ ↦ t ^ n₁ / t ^ n₂) (𝓝[≠] 0)
        (𝓝 ((deriv ζ 0) ^ n₂ * (ψ₂ 0 / ψ₁ 0))) := hlim_ratio.congr' hpow_eq_ev.symm
    have hlim_ne0 : (deriv ζ 0) ^ n₂ * (ψ₂ 0 / ψ₁ 0) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero n₂ hζ_deriv_ne) (div_ne_zero ?_ ?_)
      · refine mul_ne_zero ?_ (hu₂ (τ 0) (hτ_Ω₂ 0 (Metric.mem_ball_self hδ_pos))).1
        rw [hγ0_mem]; exact L.trans_ne_zero a₁ a₂ (hΦ₁_a hy1) (hΦ₂_a hy2)
      · exact (hu₁ (γ 0) (hγ_Ω₁ 0 (Metric.mem_ball_self hδ_pos))).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv : Filter.Tendsto (fun t : ℂ ↦ (t ^ n₁ / t ^ n₂)⁻¹) (𝓝[≠] 0)
          (𝓝 ((deriv ζ 0) ^ n₂ * (ψ₂ 0 / ψ₁ 0))⁻¹) := hlim_pow.inv₀ hlim_ne0
      have hzero : Filter.Tendsto (fun t : ℂ ↦ t ^ (n₂ - n₁)) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun t : ℂ ↦ t ^ (n₂ - n₁)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (n₂ - n₁))) :=
          (continuous_pow (n₂ - n₁)).tendsto 0
        rw [zero_pow (by omega : n₂ - n₁ ≠ 0)] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hev_inv : (fun t : ℂ ↦ (t ^ n₁ / t ^ n₂)⁻¹) =ᶠ[𝓝[≠] 0] fun t ↦ t ^ (n₂ - n₁) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        rw [inv_div]; exact (pow_sub₀ t ht_ne (le_of_lt hlt)).symm
      exact inv_ne_zero hlim_ne0 (tendsto_nhds_unique (hinv.congr' hev_inv) hzero)
    · have hzero : Filter.Tendsto (fun t : ℂ ↦ t ^ (n₁ - n₂)) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun t : ℂ ↦ t ^ (n₁ - n₂)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (n₁ - n₂))) :=
          (continuous_pow (n₁ - n₂)).tendsto 0
        rw [zero_pow (by omega : n₁ - n₂ ≠ 0)] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hev_sub : (fun t : ℂ ↦ t ^ n₁ / t ^ n₂) =ᶠ[𝓝[≠] 0] fun t ↦ t ^ (n₁ - n₂) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        exact (pow_sub₀ t ht_ne (le_of_lt hgt)).symm
      exact hlim_ne0 (tendsto_nhds_unique (hlim_pow.congr' hev_sub) hzero)
  -- Define `ord η` using a basepoint `z_η ∈ Z_{η,reg}(ℂ) \ B(ℂ)` and show every other point gives
  -- the exact same `ord η` by `isPreconnected_subvarietySmoothComplexPoints_sdiff_closed`!
  have hbase_pt : ∀ η : S₁, ∃ z : ComplexPoints toSpecC,
      z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val ∧ z.toSchemePoint ∉ B :=
    fun η ↦ nonempty_subvarietySmoothComplexPoints_sdiff_closed (d := d' + 1) (p := 1)
      (toSpecC := toSpecC) η.val (hS₁ η.val η.prop) B hB_closed (hS₁_notB η.val η.prop)
  let baseDat : ∀ (η : X) (hη : η ∈ S₁), LocalFactorizationDatum L s B S₁ η
      (hbase_pt ⟨η, hη⟩).choose := fun η hη ↦
    Classical.choice (hlocal_fact η hη (hbase_pt ⟨η, hη⟩).choose
      (hbase_pt ⟨η, hη⟩).choose_spec.1 (hbase_pt ⟨η, hη⟩).choose_spec.2)
  let ord : X → ℕ := fun η ↦ if hη : η ∈ S₁ then (baseDat η hη).n else 0
  have hord_const : ∀ (η : X) (hη : η ∈ S₁) (z : ComplexPoints toSpecC)
      (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (hzB : z.toSchemePoint ∉ B)
      (Φ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η z) (a : Fin L.numOpens)
      (_hΦ_a : Φ.toOpenPartialHomeomorph.source ⊆ (L.cover a : Set M))
      (n : ℕ) (u : (Fin (d' + 1) → ℂ) → ℂ),
      ContDiffOn ℂ ∞ u ((splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂)) →
      (∀ w ∈ (splitLastMeasurableEquiv d') ⁻¹'
        (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂),
        u w ≠ 0 ∧ s.localVal a (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
          (w (Fin.last d')) ^ n * u w) →
      n = ord η := by
    intro η hη z hz hzB Φ a hΦ_a n u hu_hol hu
    let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
    let U_Z : Set Zreg := {y : Zreg | y.val.toSchemePoint ∉ B}
    have hUZ_conn : IsPreconnected U_Z :=
      isPreconnected_subvarietySmoothComplexPoints_sdiff_closed (d := d' + 1) (p := 1)
        (toSpecC := toSpecC) η (hS₁ η hη) B hB_closed (hS₁_notB η hη)
    let datAt : ∀ (y : Zreg), y.val.toSchemePoint ∉ B → LocalFactorizationDatum L s B S₁ η y.val :=
      fun y hyB ↦ Classical.choice (hlocal_fact η hη y.val y.prop hyB)
    let locOrd : Zreg → ℕ := fun y ↦ if hyB : y.val.toSchemePoint ∉ B then (datAt y hyB).n else 0
    have hloc_const : ∀ y : Zreg, y ∈ U_Z → ∀ᶠ y' in 𝓝 y, locOrd y' = locOrd y := by
      intro y hyB
      let dy := datAt y hyB
      have hy_nbhd : Subtype.val ⁻¹' dy.Φ.toOpenPartialHomeomorph.source ∈ 𝓝 y :=
        (dy.Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal).mem_nhds
          dy.Φ.mem_source
      filter_upwards [hy_nbhd] with y' hy'
      have hyB' : y.val.toSchemePoint ∉ B := hyB
      have hy'B : y'.val.toSchemePoint ∉ B := dy.hΦ_notB y'.val hy'
      let dy' := datAt y' hy'B
      change (if h : y'.val.toSchemePoint ∉ B then (datAt y' h).n else 0) =
        (if h : y.val.toSchemePoint ∉ B then (datAt y h).n else 0)
      rw [dite_eq_left hy'B, dite_eq_left hyB']
      exact hord_unique η hη y'.prop y.prop dy'.Φ dy.Φ dy'.a dy.a dy'.hΦ_a dy.hΦ_a
        dy'.n dy.n dy'.u dy.u dy'.hu_hol dy.hu_hol dy'.hu_spec dy.hu_spec
        ⟨y'.val, y'.prop.1, dy'.Φ.mem_source, hy'⟩
    let z₀ := (hbase_pt ⟨η, hη⟩).choose
    have hz₀ : z₀ ∈ Zreg := (hbase_pt ⟨η, hη⟩).choose_spec.1
    have hz₀B : z₀.toSchemePoint ∉ B := (hbase_pt ⟨η, hη⟩).choose_spec.2
    have hconst_UZ : locOrd ⟨z, hz⟩ = locOrd ⟨z₀, hz₀⟩ := by
      let Aset : Set Zreg := {y : Zreg | locOrd y = locOrd ⟨z₀, hz₀⟩}
      let Bset : Set Zreg := {y : Zreg | locOrd y ≠ locOrd ⟨z₀, hz₀⟩}
      have hU_open : IsOpen U_Z :=
        hB_closed.isOpen_compl.preimage
          ((continuous_toSchemePoint_of_isProjective toSpecC).comp continuous_subtypeVal)
      have hAU_open : IsOpen (U_Z ∩ Aset) := by
        rw [isOpen_iff_mem_nhds]; rintro y ⟨hyU, hyA⟩
        filter_upwards [hU_open.mem_nhds hyU, hloc_const y hyU] with y' hy'U hy'eq
        exact ⟨hy'U, hy'eq.trans hyA⟩
      have hBU_open : IsOpen (U_Z ∩ Bset) := by
        rw [isOpen_iff_mem_nhds]; rintro y ⟨hyU, hyB'⟩
        filter_upwards [hU_open.mem_nhds hyU, hloc_const y hyU] with y' hy'U hy'eq
        exact ⟨hy'U, fun h0 ↦ hyB' (hy'eq.symm.trans h0)⟩
      by_contra hne
      have hcov : U_Z ⊆ (U_Z ∩ Aset) ∪ (U_Z ∩ Bset) := fun y hy ↦ by
        by_cases h : locOrd y = locOrd ⟨z₀, hz₀⟩
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      have hdisj := hUZ_conn (U_Z ∩ Aset) (U_Z ∩ Bset) hAU_open hBU_open hcov
        ⟨⟨z₀, hz₀⟩, hz₀B, hz₀B, rfl⟩ ⟨⟨z, hz⟩, hzB, hzB, hne⟩
      rcases hdisj with ⟨y, _, ⟨_, hA⟩, ⟨_, hB'⟩⟩
      exact hB' hA
    have hmatch_z : n = locOrd ⟨z, hz⟩ := by
      simp only [locOrd, hzB]
      let dz := datAt ⟨z, hz⟩ hzB
      exact hord_unique η hη hz hz Φ dz.Φ a dz.a hΦ_a dz.hΦ_a n dz.n u dz.u hu_hol
        dz.hu_hol hu dz.hu_spec ⟨z, hz.1, Φ.mem_source, dz.Φ.mem_source⟩
    have hmatch_z0 : locOrd ⟨z₀, hz₀⟩ = ord η := by
      simp only [locOrd, hz₀B, ord, hη, ↓reduceDIte]
      let dz0 := datAt ⟨z₀, hz₀⟩ hz₀B
      let db := baseDat η hη
      exact hord_unique η hη hz₀ hz₀ dz0.Φ db.Φ dz0.a db.a dz0.hΦ_a db.hΦ_a dz0.n db.n
        dz0.u db.u dz0.hu_hol db.hu_hol dz0.hu_spec db.hu_spec
        ⟨z₀, hz₀.1, dz0.Φ.mem_source, db.Φ.mem_source⟩
    exact hmatch_z.trans (hconst_UZ.trans hmatch_z0)
  -- Step 4: Return `(S₁, hS₁, ord)` and prove the global cohomology identity via Poincaré duality!
  refine ⟨S₁, hS₁, ord, ?_, hS₁_complete, hS₁_memZ, ?_⟩
  · intro η hη
    let z₀ := (hbase_pt ⟨η, hη⟩).choose
    have hz₀ := (hbase_pt ⟨η, hη⟩).choose_spec.1
    have hz₀B := (hbase_pt ⟨η, hη⟩).choose_spec.2
    let db := baseDat η hη
    have hn_eq : db.n = ord η := hord_const η hη z₀ hz₀ hz₀B db.Φ db.a db.hΦ_a db.n db.u
      db.hu_hol db.hu_spec
    exact ⟨z₀, hz₀, db.Φ, db.a, db.hΦ_a, db.u, db.hu_hol, fun w hw ↦
      ⟨(db.hu_spec w hw).1, hn_eq ▸ (db.hu_spec w hw).2⟩⟩
  · -- Prove equality in `CInfDeRhamCohomology (d' + 1) M 2` by pairing against arbitrary `[α]`!
    apply cinfDeRhamPoincarePairing_nondegenerate (n := d' + 1) (k := 2) (by omega)
      (smoothProjective_kahlerMetric (d := d' + 1) (toSpecC := toSpecC))
    apply LinearMap.ext; intro x_α
    obtain ⟨⟨α, hα_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x_α
    -- Lift `[α]` to a compactly supported closed `(2d')`-form `β_c` on `U := X(ℂ) \ B(ℂ)`!
    let U : Opens M := ⟨{x : M | x.toSchemePoint ∉ B},
      hB_closed.isOpen_compl.preimage (continuous_toSchemePoint_of_isProjective toSpecC)⟩
    obtain ⟨γ_U, hγ_U⟩ := exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed
      (d := d' + 1) (c := 2) (k := 2) (toSpecC := toSpecC) B hB_closed hB_codim2 U rfl
      (by omega) (by omega) (cinfDeRhamClass α hα_cl)
    obtain ⟨⟨β_c, hβ_c_cl⟩, hβ_c_mk⟩ := Submodule.Quotient.mk_surjective _ γ_U
    let β_ext_real : RealCInfForm (Fin (d' + 1) → ℂ) M (2 * (d' + 1) - 2) :=
      (compactCInfExtendByZeroForm (Fin (d' + 1) → ℂ) U (2 * (d' + 1) - 2) β_c).val
    let β_ext : CInfDifferentialForm (d' + 1) M (2 * (d' + 1) - 2) :=
      (cinfFormEquivReal (d' + 1) M (2 * (d' + 1) - 2)).symm β_ext_real
    have hβ_ext_cl : cinfExtDeriv (d' + 1) M (2 * (d' + 1) - 2) β_ext = 0 := by
      have h1 := congrArg Subtype.val
        (compactCInfExtDeriv_extendByZeroForm (E := Fin (d' + 1) → ℂ) U
          (k := 2 * (d' + 1) - 2) β_c)
      have h2 : compactCInfExtDeriv (Fin (d' + 1) → ℂ) U (2 * (d' + 1) - 2) β_c = 0 := hβ_c_cl
      rw [h2, map_zero] at h1
      apply (cinfFormEquivReal (d' + 1) M (2 * (d' + 1) - 2 + 1)).injective
      rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply, map_zero]
      exact h1
    have hβ_coh_eq : cinfDeRhamClass β_ext hβ_ext_cl = cinfDeRhamClass α hα_cl := by
      apply (cinfDeRhamEquivReal (d' + 1) M (2 * (d' + 1) - 2)).injective
      rw [← hγ_U, ← hβ_c_mk]; rfl
    change deRhamPoincarePairing _ _ _ _ (cinfDeRhamClass α hα_cl) =
      deRhamPoincarePairing _ _ _ _ (cinfDeRhamClass α hα_cl)
    rw [← hβ_coh_eq]
    obtain ⟨K_U, hKU_comp, hKU_supp⟩ := β_c.prop
    let K : Set M := Subtype.val '' K_U
    have hK_comp : IsCompact K := hKU_comp.image continuous_subtypeVal
    have hK_subU : K ⊆ (U : Set M) := by rintro _ ⟨u, _, rfl⟩; exact u.prop
    have hβ_supp : ∀ (e' : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
        (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) M) (w : Fin (d' + 1) → ℂ),
        w ∈ e'.target → e'.symm w ∉ K → β_ext.inChart e' he' w = 0 := by
      intro e' he' w hw hnotK
      change (compactCInfExtendByZeroForm (Fin (d' + 1) → ℂ) U (2 * (d' + 1) - 2) β_c).val.inChart
        e' he' w = 0
      by_cases hmemU : e'.symm w ∈ (U : Set M)
      · let β_cf : CompactCInfForm (Fin (d' + 1) → ℂ) U (2 * (d' + 1) - 2) := β_c
        change (compactCInfExtendByZeroForm (Fin (d' + 1) → ℂ) U
          (2 * (d' + 1) - 2) β_cf).val.inChart e' he' w = 0
        rw [compactCInfExtendByZeroForm_inChart_of_mem U β_cf he' hw hmemU]
        let u : U := ⟨e'.symm w, hmemU⟩
        have hu_not : u ∉ K_U := fun h ↦ hnotK ⟨u, h, rfl⟩
        let eU := (chartAt (Fin (d' + 1) → ℂ) u.val).subtypeRestr ⟨u⟩
        have heU : eU ∈ atlas (Fin (d' + 1) → ℂ) U := chart_mem_atlas _ u
        have h0 : β_cf.val.inChart eU heU (eU u) = 0 :=
          hKU_supp u hu_not eU heU (mem_chart_source _ u)
        dsimp only
        rw [h0]
        ext v; simp
      · exact compactCInfExtendByZeroForm_inChart_of_notMem U β_c he' hmemU
    -- Build a finite open cover of compact `K ⊆ U` by "zero" balls and "subvariety" charts!
    have hpt_open : ∀ x ∈ K,
        ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
          (((∀ y ∈ W, y.toSchemePoint ∉ Z_alg) ∧
            ∃ (c : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
              (_hc : c ∈ atlas (Fin (d' + 1) → ℂ) M) (a : Fin L.numOpens)
              (z₀ : Fin (d' + 1) → ℂ) (r : ℝ) (_hr : 0 < r),
              Metric.ball z₀ r ⊆ c.target ∧ W = c.symm '' Metric.ball z₀ r ∧
              (∀ y ∈ Metric.ball z₀ r, c.symm y ∈ L.cover a ∧ s.localVal a (c.symm y) ≠ 0)) ∨
          (∃ (η : X) (_hη : η ∈ S₁)
            (hx : x ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
            (Φ : HolomorphicSubmanifoldChart (d' + 1) 1 toSpecC η x)
            (c : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
            (_hc : c ∈ atlas (Fin (d' + 1) → ℂ) M) (a : Fin L.numOpens)
            (u : (Fin (d' + 1) → ℂ) → ℂ),
            W = Φ.toOpenPartialHomeomorph.source ∧
            Φ.toOpenPartialHomeomorph.source ⊆ c.source ∧
            Φ.toOpenPartialHomeomorph.source ⊆ (L.cover a : Set M) ∧
            (∀ η' ∈ S₁, η' ≠ η → ∀ y ∈ W, y ∉ subvarietyComplexPoints toSpecC η') ∧
            ContDiffOn ℂ ∞ u ((splitLastMeasurableEquiv d') ⁻¹'
              (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂)) ∧
            (∀ w ∈ (splitLastMeasurableEquiv d') ⁻¹'
              (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂),
              u w ≠ 0 ∧
              s.localVal a (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)) =
                (w (Fin.last d')) ^ (ord η) * u w))) := by
      intro x hxK
      have hxB : x.toSchemePoint ∉ B := hK_subU hxK
      by_cases hxZ : x.toSchemePoint ∈ Z_alg
      · obtain ⟨η, ⟨hη_S₁, hx_cl⟩, _⟩ := hZ_sdiff_B x.toSchemePoint hxZ hxB
        have hx_reg : x ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := by
          refine ⟨by rw [subvarietyComplexPoints_eq_preimage]; exact hx_cl, fun hsing ↦ hxB ?_⟩
          left; right; exact Set.mem_iUnion₂.mpr ⟨η, hη_S₁, hsing⟩
        obtain ⟨dx⟩ := hlocal_fact η hη_S₁ x hx_reg hxB
        have hn_eq : dx.n = ord η := hord_const η hη_S₁ x hx_reg hxB dx.Φ dx.a dx.hΦ_a dx.n dx.u
          dx.hu_hol dx.hu_spec
        exact ⟨dx.Φ.toOpenPartialHomeomorph.source, dx.Φ.toOpenPartialHomeomorph.open_source,
          dx.Φ.mem_source, Or.inr ⟨η, hη_S₁, hx_reg, dx.Φ, dx.c, dx.hc, dx.a, dx.u, rfl, dx.hΦ_c,
            dx.hΦ_a, dx.hΦ_disj, dx.hu_hol, fun w hw ↦
              ⟨(dx.hu_spec w hw).1, hn_eq ▸ (dx.hu_spec w hw).2⟩⟩⟩
      · let c := chartAt (Fin (d' + 1) → ℂ) x
        have hc : c ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ x
        obtain ⟨a, ha⟩ := L.covers x
        let V_x : Set (Fin (d' + 1) → ℂ) :=
          c.target ∩ c.symm ⁻¹' ((L.cover a : Set M) ∩ (ComplexPoints.toSchemePoint ⁻¹' Z_alg)ᶜ)
        have hVx_open : IsOpen V_x :=
          c.isOpen_inter_preimage_symm ((L.cover a).isOpen.inter
            (hZ_cl.preimage (continuous_toSchemePoint_of_isProjective toSpecC)).isOpen_compl)
        have hx_Vx : c x ∈ V_x :=
          ⟨c.map_source (mem_chart_source _ x), by
            change c.symm (c x) ∈ (L.cover a : Set M) ∩ (ComplexPoints.toSchemePoint ⁻¹' Z_alg)ᶜ
            rw [c.left_inv (mem_chart_source _ x)]; exact ⟨ha, hxZ⟩⟩
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVx_open (c x) hx_Vx
        have hball_t : Metric.ball (c x) r ⊆ c.target := hr_sub.trans Set.inter_subset_left
        let W : Set M := c.symm '' Metric.ball (c x) r
        have hW_eq : W = c.source ∩ c ⁻¹' Metric.ball (c x) r := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨c.map_target (hball_t hw), by
              change c (c.symm w) ∈ Metric.ball (c x) r
              rw [c.right_inv (hball_t hw)]; exact hw⟩
          · rintro ⟨hy_s, hy_b⟩; exact ⟨c y, hy_b, c.left_inv hy_s⟩
        have hW_open : IsOpen W := by
          rw [hW_eq]
          exact c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
        refine ⟨W, hW_open,
          ⟨c x, Metric.mem_ball_self hr_pos, c.left_inv (mem_chart_source _ x)⟩,
          Or.inl ⟨fun y hy ↦ by rcases hy with ⟨w, hw, rfl⟩; exact (hr_sub hw).2.2,
            c, hc, a, c x, r, hr_pos, hball_t, rfl, fun w hw ↦
              ⟨(hr_sub hw).2.1, fun h0 ↦ (hr_sub hw).2.2 (hZ_sup (c.symm w)
                (by rw [s.nonvanishingAt_iff (hr_sub hw).2.1, not_not]; exact h0))⟩⟩⟩
    choose W_x hWx_open hxWx hWx_spec using hpt_open
    obtain ⟨tK, htK_cov⟩ := hK_comp.elim_finite_subcover
      (fun x : K ↦ W_x x.val x.prop) (fun x ↦ hWx_open x.val x.prop)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxWx x hx⟩)
    let m := tK.card
    let eFin : Fin m ≃ tK := (Fintype.equivFinOfCardEq (Fintype.card_coe tK)).symm
    let W_cov : Fin (m + 1) → Set M :=
      Fin.snoc (fun j : Fin m ↦ W_x (eFin j).val.val (eFin j).val.prop) Kᶜ
    have hW_open : ∀ j : Fin (m + 1), IsOpen (W_cov j) := fun j ↦
      Fin.lastCases (by simp [W_cov, hK_comp.isClosed.isOpen_compl])
        (fun i ↦ by simp [W_cov, hWx_open]) j
    have hW_univ : (Set.univ : Set M) ⊆ ⋃ j : Fin (m + 1), W_cov j := by
      intro x _
      by_cases hxK : x ∈ K
      · obtain ⟨y, hy_tK, hxy⟩ := Set.mem_iUnion₂.mp (htK_cov hxK)
        refine Set.mem_iUnion.mpr ⟨(eFin.symm ⟨y, hy_tK⟩).castSucc, ?_⟩
        simpa [W_cov] using hxy
      · refine Set.mem_iUnion.mpr ⟨Fin.last m, ?_⟩
        simp [W_cov, hxK]
    obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
      (𝓘(ℝ, Fin (d' + 1) → ℂ)) isClosed_univ W_cov hW_open hW_univ
    have hρ_cd : ∀ (j : Fin (m + 1)) (e : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ)),
        e ∈ atlas (Fin (d' + 1) → ℂ) M → ContDiffOn ℝ ∞ ((ρ j) ∘ e.symm) e.target := by
      intro j e he w hw
      let y := e.symm w
      let c₀ := chartAt (Fin (d' + 1) → ℂ) y
      have hc₀ : c₀ ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ _
      have hfx : ContDiffOn ℝ ∞ ((ρ j) ∘ c₀.symm) c₀.target := by
        have h0 := (contMDiff_iff.mp (ρ j).contMDiff).2 y (ρ j y)
        simpa [c₀, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          PartialEquiv.trans_source, PartialEquiv.trans_target, Set.preimage_id, Set.inter_univ,
          Set.univ_inter] using h0
      have htr : ContDiffOn ℝ ∞ (e.symm.trans c₀) (e.symm.trans c₀).source :=
        (chartTransition_contDiffOn_real he hc₀).of_le (by simp)
      have hmem_tr : w ∈ (e.symm.trans c₀).source :=
        ⟨hw, by change e.symm w ∈ c₀.source; exact mem_chart_source _ _⟩
      have hev : ((ρ j) ∘ e.symm) =ᶠ[𝓝 w] ((ρ j) ∘ c₀.symm) ∘ (e.symm.trans c₀) := by
        filter_upwards [(e.symm.trans c₀).open_source.mem_nhds hmem_tr] with t ht
        change ρ j (e.symm t) = ρ j (c₀.symm (c₀ (e.symm t)))
        have ht2 : e.symm t ∈ c₀.source := ht.2
        rw [c₀.left_inv ht2]
      exact (((hfx.contDiffAt (c₀.open_target.mem_nhds (c₀.map_source (mem_chart_source _ _)))).comp
        w (htr.contDiffAt ((e.symm.trans c₀).open_source.mem_nhds hmem_tr))).congr_of_eventuallyEq
          hev).contDiffWithinAt
    let β_piece : Fin m → CInfDifferentialForm (d' + 1) M (2 * d') :=
      fun j ↦ cinfSmulFun (ρ j.castSucc) (hρ_cd j.castSucc) β_ext
    have hβ_sum : β_ext = ∑ j : Fin m, β_piece j := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · rw [CInfDifferentialForm.inChart_sum]
        simp_rw [β_piece, cinfSmulFun_inChart_of_mem _ _ e he hw]
        rw [← Finset.sum_smul]
        by_cases hwK : e.symm w ∈ K
        · have hlast0 : ρ (Fin.last m) (e.symm w) = 0 := by
            by_contra hne
            have hmem : e.symm w ∈ Kᶜ := by
              simpa [W_cov] using hρ_sub (Fin.last m) (subset_tsupport _ hne)
            exact hmem hwK
          have hsum1 : ∑ j : Fin m, (ρ j.castSucc (e.symm w) : ℂ) = 1 := by
            have h1 := ρ.sum_eq_one (Set.mem_univ (e.symm w))
            rw [finsum_eq_sum_of_fintype, Fin.sum_univ_castSucc, hlast0, add_zero] at h1
            have h2 := congrArg (Complex.ofReal) h1
            simpa [Complex.ofReal_sum] using h2
          rw [hsum1, one_smul]
        · rw [hβ_supp e he w hw hwK, smul_zero]
      · rw [β_ext.zero_outside e he w hw, CInfDifferentialForm.inChart_sum]
        symm; exact Finset.sum_eq_zero fun j _ ↦ (β_piece j).zero_outside e he w hw
    -- Compute the `ε → 0⁺` limit for each piece `j : Fin m` and match with the `S₁` sum!
    have hpiece_tend : ∀ j : Fin m,
        Filter.Tendsto
          (fun ε : ℝ ↦
            if hε : 0 < ε then
              manifoldIntegral (d' + 1) M
                (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
                  (cinfWedge (d' + 1) M 2 (2 * d')
                    (L.curvatureForm + cinfExtDeriv (d' + 1) M 1
                      (globalLocalChernConnForm (d' + 1) M
                        (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
                        (hermHolSectionLogPlusEps_smooth s hε)))
                    (β_piece j)))
            else 0)
          (𝓝[>] 0)
          (𝓝 (∑ η ∈ S₁.attach, ((ord η.val : ℂ) * (Real.pi : ℂ)) *
            letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
            letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
            letI := isManifold_real_infty ((d' + 1) - 1)
              (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
            subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop)
              (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
                (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
                (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j))))) := by
      intro j
      let K_j : Set M := tsupport (ρ j.castSucc)
      have hKj_comp : IsCompact K_j := (isClosed_tsupport _).isCompact
      have hKj_sub : K_j ⊆ W_x (eFin j).val.val (eFin j).val.prop := by
        have := hρ_sub j.castSucc; simpa [W_cov] using this
      have hβj_supp : ∀ (e' : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
          (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) M) (w : Fin (d' + 1) → ℂ),
          w ∈ e'.target → e'.symm w ∉ K_j → (β_piece j).inChart e' he' w = 0 := by
        intro e' he' w hw hnot
        rw [cinfSmulFun_inChart_of_mem _ _ e' he' hw,
          image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_smul]
      have hkill_pb : ∀ (η : S₁),
          (∀ y ∈ K_j, y ∉ subvarietyComplexPoints toSpecC η.val) →
          letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
          letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
          letI := isManifold_real_infty ((d' + 1) - 1)
            (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
          subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
            (hS₁ η.val η.prop)
            (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
              (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j))) = 0 := by
        intro η hdisj
        let _ := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
        let _ := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
        let _ := isManifold_real_infty ((d' + 1) - 1)
          (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
        have hpb0 : subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
            (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
            (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)) = 0 := by
          apply RealCInfForm.ext; intro cZ hcZ w'
          by_cases hw' : w' ∈ cZ.target
          · let ιG := subvarietySmoothGlobalInclusion (d := d' + 1) (p := 1)
              (toSpecC := toSpecC) η.val (hS₁ η.val η.prop)
            let eX := chartAt (Fin (d' + 1) → ℂ) (cZ.symm w').val
            have heX : eX ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ _
            have hyX : ιG.toFun (cZ.symm w') ∈ eX.source := mem_chart_source _ _
            dsimp only [subvarietySmoothPullbackForm]
            rw [realCInfPullbackForm_inChart_of_mem ιG _ hcZ heX hw' hyX]
            have hnotK : eX.symm (eX (ιG.toFun (cZ.symm w'))) ∉ K_j := fun h ↦ by
              rw [eX.left_inv hyX] at h; exact hdisj _ h (cZ.symm w').prop.1
            have h0 : (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)).inChart eX heX
                (eX (ιG.toFun (cZ.symm w'))) = 0 :=
              hβj_supp eX heX _ (eX.map_source hyX) hnotK
            rw [h0]; ext v; simp
          · rw [(subvarietySmoothPullbackForm _ _ _ _).zero_outside cZ hcZ w' hw']; rfl
        rw [hpb0]
        let P := canonicalSubvarietyChartPartition (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
        change ∑' k : P.idx, subvarietyChartTermInt P k 0 = 0
        have hz : ∀ k : P.idx, subvarietyChartTermInt P k 0 = 0 := fun k ↦ by
          dsimp only [subvarietyChartTermInt]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ by
            change _ * (0 : ℂ) = 0; ring
        rw [show (fun k : P.idx ↦ subvarietyChartTermInt P k 0) = fun _ ↦ 0 from funext hz,
          tsum_zero]
      rcases hWx_spec (eFin j).val.val (eFin j).val.prop with
        ⟨hdisjZ, c, hc, a, z₀, r, hr, hbt, hWeq, hbcov⟩ |
        ⟨η₀, hη₀_S₁, hx_reg, Φ, c, hc, a, u, hWeq, hΦ_c, hΦ_a, hΦ_disj, hu_hol, hu⟩
      · have hsum0 : (∑ η ∈ S₁.attach, ((ord η.val : ℂ) * (Real.pi : ℂ)) *
            letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
            letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
            letI := isManifold_real_infty ((d' + 1) - 1)
              (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
            subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop)
              (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
                (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
                (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)))) = 0 :=
          Finset.sum_eq_zero fun η _ ↦ by
            rw [hkill_pb η fun y hy hmem ↦ by
              rw [subvarietyComplexPoints_eq_preimage] at hmem
              have hyZ : y.toSchemePoint ∈ Z_alg :=
                closure_minimal (Set.singleton_subset_iff.mpr (hS₁_memZ η.val η.prop)) hZ_cl hmem
              exact hdisjZ y (hKj_sub hy) hyZ, mul_zero]
        rw [hsum0]
        exact poincare_lelong_local_zero L s c hc a z₀ hr hbt (fun y hy ↦ (hbcov y hy).1)
          (fun y hy ↦ (hbcov y hy).2) (β_piece j) K_j hKj_comp (hWeq ▸ hKj_sub) hβj_supp
      · have hsum_single : (∑ η ∈ S₁.attach, ((ord η.val : ℂ) * (Real.pi : ℂ)) *
            letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
            letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
            letI := isManifold_real_infty ((d' + 1) - 1)
              (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
            subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop)
              (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
                (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
                (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)))) =
          ((ord η₀ : ℂ) * (Real.pi : ℂ)) *
            letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η₀ (hS₁ η₀ hη₀_S₁)
            letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η₀ (hS₁ η₀ hη₀_S₁)
            letI := isManifold_real_infty ((d' + 1) - 1)
              (subvarietySmoothComplexPoints (toSpecC := toSpecC) η₀)
            subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η₀
              (hS₁ η₀ hη₀_S₁)
              (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η₀
                (hS₁ η₀ hη₀_S₁) (2 * ((d' + 1) - 1))
                (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j))) := by
          rw [Finset.sum_eq_single ⟨η₀, hη₀_S₁⟩]
          · intro η _ hne
            have hne' : η.val ≠ η₀ := fun h ↦ hne (Subtype.ext h)
            rw [hkill_pb η fun y hy ↦ hΦ_disj η.val η.prop hne' y (hKj_sub hy), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        rw [hsum_single]
        exact poincare_lelong_local_subvariety L s η₀ (hS₁ η₀ hη₀_S₁) (eFin j).val.val hx_reg Φ c hc
          a hΦ_c hΦ_a (ord η₀) u _ rfl hu_hol (fun w hw ↦ (hu w hw).1) (fun w hw ↦ (hu w hw).2)
          (β_piece j) K_j hKj_comp (hWeq ▸ hKj_sub) hβj_supp
    -- Sum `hpiece_tend` over `j : Fin m` and compare with the constant LHS `⟨[Θ_L], [β_ext]⟩`!
    have hsum_tend : Filter.Tendsto (fun ε : ℝ ↦ ∑ j : Fin m,
        if hε : 0 < ε then
          manifoldIntegral (d' + 1) M
            (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
              (cinfWedge (d' + 1) M 2 (2 * d')
                (L.curvatureForm + cinfExtDeriv (d' + 1) M 1
                  (globalLocalChernConnForm (d' + 1) M
                    (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
                    (hermHolSectionLogPlusEps_smooth s hε)))
                (β_piece j)))
        else 0) (𝓝[>] 0) (𝓝 (∑ j : Fin m, ∑ η ∈ S₁.attach,
          (ord η.val : ℂ) * (Real.pi : ℂ) *
            subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop)
              (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
                (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
                (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j))))) := by
      have hgen : ∀ (t : Finset (Fin m)),
          Filter.Tendsto (fun ε : ℝ ↦ ∑ j ∈ t,
            if hε : 0 < ε then
              manifoldIntegral (d' + 1) M
                (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
                  (cinfWedge (d' + 1) M 2 (2 * d')
                    (L.curvatureForm + cinfExtDeriv (d' + 1) M 1
                      (globalLocalChernConnForm (d' + 1) M
                        (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
                        (hermHolSectionLogPlusEps_smooth s hε)))
                    (β_piece j)))
            else 0) (𝓝[>] 0) (𝓝 (∑ j ∈ t, ∑ η ∈ S₁.attach,
              (ord η.val : ℂ) * (Real.pi : ℂ) *
                subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
                  (hS₁ η.val η.prop)
                  (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
                    (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
                    (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j))))) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert j₀ t' hj₀ iht =>
          simp only [Finset.sum_insert hj₀]
          exact (hpiece_tend j₀).add iht
      exact hgen Finset.univ
    have hLHS_const : (fun ε : ℝ ↦ ∑ j : Fin m,
        if hε : 0 < ε then
          manifoldIntegral (d' + 1) M
            (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
              (cinfWedge (d' + 1) M 2 (2 * d')
                (L.curvatureForm + cinfExtDeriv (d' + 1) M 1
                  (globalLocalChernConnForm (d' + 1) M
                    (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
                    (hermHolSectionLogPlusEps_smooth s hε)))
                (β_piece j)))
        else 0) =ᶠ[𝓝[>] 0]
        fun _ ↦ deRhamPoincarePairing (d' + 1) M (by omega : 2 ≤ 2 * (d' + 1))
          (cinfDeRhamClass L.curvatureForm L.curvatureForm_closed)
          (cinfDeRhamClass β_ext hβ_ext_cl) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      simp only [hε_pos, ↓reduceDIte]
      let θ_ε := globalLocalChernConnForm (d' + 1) M
        (fun x ↦ Real.log (hermHolSectionNormSq s x + ε))
        (hermHolSectionLogPlusEps_smooth s hε_pos)
      have hzero_stokes : manifoldIntegral (d' + 1) M
          (CInfDifferentialForm.castDeg (by omega : 2 + 2 * d' = 2 * (d' + 1))
            (cinfWedge (d' + 1) M 2 (2 * d') (cinfExtDeriv (d' + 1) M 1 θ_ε) β_ext)) = 0 :=
        manifoldIntegral_wedge_extDeriv_globalLocalChernConnForm_eq_zero (by omega) _ _
          β_ext hβ_ext_cl
      rw [← map_sum, ← map_sum, ← cinfWedge_sum_right, ← hβ_sum, cinfWedge_add_left, map_add,
        map_add, hzero_stokes, add_zero]
      exact (deRhamPoincarePairing_cinfDeRhamClass (by omega) L.curvatureForm
        L.curvatureForm_closed β_ext hβ_ext_cl).symm
    have hRHS_eq :
        (∑ j : Fin m, ∑ η ∈ S₁.attach, ((ord η.val : ℂ) * (Real.pi : ℂ)) *
          letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
          letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
          letI := isManifold_real_infty ((d' + 1) - 1)
            (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
          subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
            (hS₁ η.val η.prop)
            (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
              (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)))) =
        deRhamPoincarePairing (d' + 1) M (by omega : 2 ≤ 2 * (d' + 1))
          ((Real.pi : ℂ) •
            (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm
              (complexificationMap _
                (∑ η ∈ S₁.attach,
                  (ord η.val : ℚ) •
                    irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC)
                      η.val (hS₁ η.val η.prop))))
          (cinfDeRhamClass β_ext hβ_ext_cl) := by
      rw [Finset.sum_comm]
      have hsm : ∀ (q : ℚ) (v : RationalSingularCohomology (TopCat.of M) 2),
          complexificationMap _ (q • v) = ((q : ℚ) : ℂ) • complexificationMap _ v := fun q v ↦ by
        change (1 : ℂ) ⊗ₜ[ℚ] (q • v) = ((q : ℚ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Rat.smul_def, smul_eq_mul]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, map_sum, map_sum,
        LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [hsm, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        Rat.cast_natCast]
      have hterm_eq :
          letI := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
          letI := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
          letI := isManifold_real_infty ((d' + 1) - 1)
            (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
          (∑ j : Fin m, subvarietySmoothIntegral (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
            (hS₁ η.val η.prop)
            (subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC) η.val
              (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
              (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)))) =
          deRhamPoincarePairing (d' + 1) M (by omega : 2 ≤ 2 * (d' + 1))
            ((smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm
              (complexificationMap _
                (irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC)
                  η.val (hS₁ η.val η.prop))))
            (cinfDeRhamClass β_ext hβ_ext_cl) := by
        let _ := subvarietySmoothChartedSpace (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
        let _ := subvarietySmoothIsManifold (d' + 1) 1 toSpecC η.val (hS₁ η.val η.prop)
        let _ := isManifold_real_infty ((d' + 1) - 1)
          (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
        let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val
        let K_Z : Set Zreg := Subtype.val ⁻¹' K
        have hKZ_comp : IsCompact K_Z := by
          have himg : Subtype.val '' K_Z = K ∩ subvarietyComplexPoints toSpecC η.val := by
            ext x; constructor
            · rintro ⟨⟨y, hy_reg⟩, hyK, rfl⟩; exact ⟨hyK, hy_reg.1⟩
            · rintro ⟨hxK, hxZ⟩
              have hx_ns : x ∉ subvarietySingComplexPoints (toSpecC := toSpecC) η.val := fun h ↦
                hK_subU hxK (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨η.val, η.prop, h⟩)))
              exact ⟨⟨x, hxZ, hx_ns⟩, hxK, rfl⟩
          rw [Topology.IsInducing.isCompact_iff Topology.IsEmbedding.subtypeVal.isInducing, himg]
          exact hK_comp.inter_right (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η.val)
        have hmk_cpct : ∀ (γ : CInfDifferentialForm (d' + 1) M (2 * d')),
            (∀ (e' : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
              (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) M) (w : Fin (d' + 1) → ℂ),
              w ∈ e'.target → e'.symm w ∉ K → γ.inChart e' he' w = 0) →
            ∃ γc : CompactCInfForm (Fin ((d' + 1) - 1) → ℂ) Zreg (2 * ((d' + 1) - 1)),
              γc.val = subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC)
                η.val (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
                (cinfFormEquivReal (d' + 1) M (2 * d') γ) := by
          intro γ hγ_s
          refine ⟨⟨subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC)
            η.val (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
            (cinfFormEquivReal (d' + 1) M (2 * d') γ), ⟨K_Z, hKZ_comp, ?_⟩⟩, rfl⟩
          intro z hnotKZ e' he' hz_src
          let ιG := subvarietySmoothGlobalInclusion (d := d' + 1) (p := 1) (toSpecC := toSpecC)
            η.val (hS₁ η.val η.prop)
          let eX := chartAt (Fin (d' + 1) → ℂ) z.val
          have heX : eX ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ _
          have hyX : ιG.toFun (e'.symm (e' z)) ∈ eX.source := by
            rw [e'.left_inv hz_src]; exact mem_chart_source _ _
          dsimp only [subvarietySmoothPullbackForm]
          rw [realCInfPullbackForm_inChart_of_mem ιG _ he' heX (e'.map_source hz_src) hyX]
          have h0 : (cinfFormEquivReal (d' + 1) M (2 * d') γ).inChart eX heX
              (eX (ιG.toFun (e'.symm (e' z)))) = 0 :=
            hγ_s eX heX _ (eX.map_source hyX) (by
              rw [eX.left_inv hyX, e'.left_inv hz_src]; exact hnotKZ)
          rw [h0]; ext v; simp
        have hpiece_K : ∀ j : Fin m, ∀ (e' : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
            (he' : e' ∈ atlas (Fin (d' + 1) → ℂ) M) (w : Fin (d' + 1) → ℂ),
            w ∈ e'.target → e'.symm w ∉ K → (β_piece j).inChart e' he' w = 0 := by
          intro j e' he' w hw hnot
          rw [cinfSmulFun_inChart_of_mem _ _ e' he' hw, hβ_supp e' he' w hw hnot, smul_zero]
        let pieceC : Fin m → CompactCInfForm (Fin ((d' + 1) - 1) → ℂ) Zreg (2 * ((d' + 1) - 1)) :=
          fun j ↦ (hmk_cpct (β_piece j) (hpiece_K j)).choose
        have hpieceC_val : ∀ j : Fin m, (pieceC j).val =
            subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC)
              η.val (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
              (cinfFormEquivReal (d' + 1) M (2 * d') (β_piece j)) :=
          fun j ↦ (hmk_cpct (β_piece j) (hpiece_K j)).choose_spec
        have hsum_val : (∑ j : Fin m, pieceC j).val =
            subvarietySmoothPullbackForm (d := d' + 1) (p := 1) (toSpecC := toSpecC)
              η.val (hS₁ η.val η.prop) (2 * ((d' + 1) - 1))
              (cinfFormEquivReal (d' + 1) M (2 * d') β_ext) := by
          rw [Submodule.coe_sum]
          simp_rw [hpieceC_val]
          rw [← map_sum, ← map_sum, ← hβ_sum]
        rw [irreducibleCycleClass_pairing_eq_integral (d := d' + 1) (p := 1) (toSpecC := toSpecC)
          η.val (hS₁ η.val η.prop) β_ext hβ_ext_cl]
        have hcast_rfl : realCInfCastDeg (by omega : 2 * (d' + 1) - 2 * 1 = 2 * (d' + 1 - 1))
            (cinfFormEquivReal (d' + 1) M (2 * (d' + 1) - 2 * 1) β_ext) =
            cinfFormEquivReal (d' + 1) M (2 * d') β_ext :=
          realCInfCastDeg_rfl _
        rw [hcast_rfl, ← hsum_val, subvarietySmoothIntegral_eq_compactManifoldIntegral η.val
          (hS₁ η.val η.prop), map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hpieceC_val j, subvarietySmoothIntegral_eq_compactManifoldIntegral η.val
          (hS₁ η.val η.prop)]
      rw [hterm_eq]; ring
    rw [hRHS_eq] at hsum_tend
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hLHS_const.symm) hsum_tend

/-- **Explicit Global Holomorphic Section of `𝒪_X(1) = HermHolLineBundle.hyperplane e`**
(`linearHyperplaneSection`):
for any vector of linear coefficients `a : Fin (e.ambientDim + 1) → ℂ`, restricts the linear form
`∑_m a_m X_m` to `X(ℂ)` as a global section `s_a ∈ H⁰(X(ℂ), 𝒪_X(1))`! -/
def linearHyperplaneSection {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (a : Fin (e.ambientDim + 1) → ℂ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    HolomorphicLineBundleSection (HermHolLineBundle.hyperplane (d := d) e) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let N := e.ambientDim
  let f := (e.holomorphicImmersion (d := d)).toHolomorphicMap
  refine
    { localVal := fun i x ↦
        ∑ m : Fin (N + 1),
          a m * (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ)
            (projSpaceOpenChart.{u} N i (f.toFun x))) m
      hol := fun i c hc ↦ ?_
      compat := fun i j {x} hi hj ↦ ?_ }
  · intro w hw
    let y := c.symm w
    have hy_src : f.toFun y ∈ (projSpaceOpenChart.{u} N i).source := hw.2
    have hcd_f : ContDiffAt ℂ ∞ (projSpaceOpenChart.{u} N i ∘ f.toFun ∘ c.symm) w :=
      ((f.contDiffOn_inCharts hc ⟨i, rfl⟩).contDiffAt
        ((c.isOpen_inter_preimage_symm ((projSpaceOpenChart.{u} N i).open_source.preimage
          f.contMDiff.continuous)).mem_nhds ⟨hw.1, hy_src⟩)).of_le (by simp)
    let i' : Fin (N + 1) := i
    have hcd_lin : ContDiff ℂ ∞ (fun v : Fin N → ℂ ↦
        ∑ m : Fin (N + 1), a m * (Fin.insertNth (α := fun _ ↦ ℂ) i' (1 : ℂ) v) m) := by
      refine ContDiff.sum fun m _ ↦ contDiff_const.mul ?_
      refine Fin.succAboveCases i' ?_ ?_ m
      · have hEq : (fun v : Fin N → ℂ ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i' (1 : ℂ) v) i') =
            fun _ ↦ (1 : ℂ) := funext fun v ↦ by simp
        rw [hEq]; exact contDiff_const
      · intro k
        have hEq : (fun v : Fin N → ℂ ↦
            (Fin.insertNth (α := fun _ ↦ ℂ) i' (1 : ℂ) v) (i'.succAbove k)) =
            fun v ↦ v k := funext fun v ↦ by simp
        rw [hEq]; exact contDiff_apply ℂ (fun _ : Fin N ↦ ℂ) k
    exact (hcd_lin.contDiffAt.comp w hcd_f).contDiffWithinAt
  · let i' : Fin (N + 1) := i
    let j' : Fin (N + 1) := j
    let ci := projSpaceOpenChart.{u} N i'
    let cj := projSpaceOpenChart.{u} N j'
    let wi := ci (f.toFun x)
    let wj := cj (f.toFun x)
    let vi : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i' (1 : ℂ) wi
    let vj : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) j' (1 : ℂ) wj
    have hi' : f.toFun x ∈ ci.source := hi
    have hj' : f.toFun x ∈ cj.source := hj
    have hij : wi ∈ (ci.symm.trans cj).source :=
      ⟨ci.map_source hi', by change ci.symm (ci (f.toFun x)) ∈ cj.source; rwa [ci.left_inv hi']⟩
    obtain ⟨hvj, hwj_eq⟩ := projSpaceOpenChart_transition_eq i' j' hij
    have hwj_val : wj = fun r ↦ vi (j'.succAbove r) / vi j' := by
      have h1 : (ci.symm.trans cj) wi = wj := by
        change cj (ci.symm (ci (f.toFun x))) = cj (f.toFun x); rw [ci.left_inv hi']
      rw [← h1]; exact hwj_eq
    have hv_rel : ∀ m : Fin (N + 1), vi m = vi j' * vj m := fun m ↦ by
      by_cases hmj : m = j'
      · rw [hmj]; simp [vj]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmj
        have hvjr : vj (j'.succAbove r) = vi (j'.succAbove r) / vi j' := by
          dsimp only [vj]; rw [Fin.insertNth_apply_succAbove, hwj_val]
        rw [hvjr]
        exact (mul_div_cancel₀ _ hvj).symm
    change ∑ m : Fin (N + 1), a m * vi m = vi j' * ∑ m : Fin (N + 1), a m * vj m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [hv_rel m]; ring

/-- **UNCONDITIONAL OFFICIAL LEFSCHETZ `(1, 1)` THEOREM ON EVERY SMOOTH COMPLEX PROJECTIVE VARIETY**
(`clay_lefschetz_one_one_unconditional`):
For **EVERY** smooth complex projective variety `X / Spec ℂ` of **ANY** dimension `d : ℕ` (with
ZERO extra hypotheses, ZERO free fields, ZERO custom axioms, and ZERO incomplete steps), every
canonical rational `(1, 1)` Hodge class `α ∈ Hdg¹(X)` is the canonical rational cycle class of a
Weil divisor `D ∈ Z¹(X)_ℚ`: `ClayLefschetzOneOne d toSpecC` holds unconditionally! -/
theorem clay_lefschetz_one_one_unconditional
    {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    ClayLefschetzOneOne d toSpecC := by
  cases d with
  | zero => exact satisfiesClayHodgeConjectureAt_of_gt_dim 0 toSpecC Nat.zero_lt_one
  | succ d' =>
    refine satisfiesClayHodgeConjectureAt_of_irreducible (d := d' + 1) (p := 1)
      (toSpecC := toSpecC) ?_
    intro Y toSpecY _ hprojY _
    classical
    let _ := smoothProjectiveChartedSpace (d' + 1) toSpecY
    let _ := smoothProjectiveIsManifold (d' + 1) toSpecY
    let M := ComplexPoints toSpecY
    intro α hα
    let α' : RationalSingularCohomology (TopCat.of M) 2 := α
    -- Step 1: Realize `m • α'` (`m > 0`) as the Chern curvature class `[Θ_L] / π` of a Hermitian
    -- holomorphic line bundle `L` on `Y(ℂ)` (Phase 26B-1)!
    obtain ⟨m, hm_pos, L, hL_curv⟩ := exists_hermHolLineBundle_of_hodgeClass_one (d := d' + 1)
      (toSpecC := toSpecY) (α := α') hα
    -- Step 2: Pick a complex point `p₀ ∈ Y(ℂ)` and produce a nonzero global holomorphic section
    -- `s₁ ∈ H⁰(Y(ℂ), L ⊗ 𝒪_Y(k))` nonvanishing at `p₀` (Phase 26B-2/3 Hörmander–Kodaira)!
    let e : ProjectiveEmbedding toSpecY := Classical.choice hprojY.exists_closedImmersion
    obtain ⟨p₀⟩ := nonempty_complexPoints_of_smooth toSpecY (d := d' + 1)
    let H := HermHolLineBundle.hyperplane (d := d' + 1) e
    obtain ⟨k, s₁, hs₁_p₀⟩ := exists_nonzero_holomorphic_section_twist (d := d' + 1) e L p₀
    -- Step 3: Build a nonzero hyperplane section `s_H ∈ H⁰(Y(ℂ), 𝒪_Y(1))` nonvanishing at `p₀`!
    obtain ⟨i₀, hi₀⟩ := H.covers p₀
    let i₀' : Fin (e.ambientDim + 1) := i₀
    let s_H : HolomorphicLineBundleSection H :=
      linearHyperplaneSection (d := d' + 1) e (Pi.single i₀' (1 : ℂ))
    have hsH_p₀ : s_H.nonvanishingAt p₀ := by
      refine ⟨i₀, hi₀, ?_⟩
      change (∑ m' : Fin (e.ambientDim + 1),
        (Pi.single i₀' (1 : ℂ) : Fin (e.ambientDim + 1) → ℂ) m' *
          (Fin.insertNth (α := fun _ ↦ ℂ) i₀' (1 : ℂ)
            (projSpaceOpenChart.{u} e.ambientDim i₀'
              ((e.holomorphicImmersion (d := d' + 1)).toHolomorphicMap.toFun p₀))) m') ≠ 0
      rw [Finset.sum_eq_single i₀']
      · simp
      · intro m' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    -- Step 4: Chow's algebraicity theorem + Global Poincaré–Lelong for `(L ⊗ H^k, s₁)` and
    -- `(H, s_H)`!
    obtain ⟨Z₁, hZ₁_cl, hZ₁_ne, hZ₁_sup⟩ :=
      exists_properZariskiClosed_superset_zeroLocus (L.tensor (H.pow k)) s₁ ⟨p₀, hs₁_p₀⟩
    obtain ⟨S₁, hS₁, ord₁, _, _, _, hPL₁⟩ :=
      poincare_lelong_global_section (L.tensor (H.pow k)) s₁ Z₁ hZ₁_cl hZ₁_ne hZ₁_sup
    obtain ⟨Z_H, hZH_cl, hZH_ne, hZH_sup⟩ :=
      exists_properZariskiClosed_superset_zeroLocus H s_H ⟨p₀, hsH_p₀⟩
    obtain ⟨S_H, hSH, ord_H, _, _, _, hPL_H⟩ :=
      poincare_lelong_global_section H s_H Z_H hZH_cl hZH_ne hZH_sup
    -- Step 5: Assemble the rational Weil divisors `D₁, D_H ∈ Z¹(Y)_ℚ` and cancel `π`!
    let D₁ : RationalCodimCycle Y 1 :=
      ∑ η ∈ S₁.attach, singleCodimCycle η.val (hS₁ η.val η.prop) (ord₁ η.val : ℚ)
    let D_H : RationalCodimCycle Y 1 :=
      ∑ η ∈ S_H.attach, singleCodimCycle η.val (hSH η.val η.prop) (ord_H η.val : ℚ)
    have hcl_D₁ : smoothProjective_canonicalCycleClassMap (d := d' + 1) (toSpecC := toSpecY) 1 D₁ =
        ∑ η ∈ S₁.attach, (ord₁ η.val : ℚ) •
          irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecY) η.val
            (hS₁ η.val η.prop) := by
      dsimp only [D₁]; rw [map_sum]
      exact Finset.sum_congr rfl fun η _ ↦ smoothProjective_canonicalCycleClassMap_single _ _ _
    have hcl_DH : smoothProjective_canonicalCycleClassMap (d := d' + 1) (toSpecC := toSpecY) 1 D_H =
        ∑ η ∈ S_H.attach, (ord_H η.val : ℚ) •
          irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecY) η.val
            (hSH η.val η.prop) := by
      dsimp only [D_H]; rw [map_sum]
      exact Finset.sum_congr rfl fun η _ ↦ smoothProjective_canonicalCycleClassMap_single _ _ _
    -- Compare `[Θ_{L ⊗ H^k}] = [Θ_L] + k • [Θ_H]` in `H²_{dR}(Y(ℂ), ℂ)`:
    have hcurv_add :
        cinfDeRhamClass (L.tensor (H.pow k)).curvatureForm
            (L.tensor (H.pow k)).curvatureForm_closed =
          cinfDeRhamClass L.curvatureForm L.curvatureForm_closed +
            (k : ℂ) • cinfDeRhamClass H.curvatureForm H.curvatureForm_closed := by
      change Submodule.Quotient.mk _ =
        Submodule.Quotient.mk _ + (k : ℂ) • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change (L.tensor (H.pow k)).curvatureForm = L.curvatureForm + (k : ℂ) • H.curvatureForm
      rw [HermHolLineBundle.curvatureForm_tensor, HermHolLineBundle.curvatureForm_pow]
    have hL_dR : cinfDeRhamClass L.curvatureForm L.curvatureForm_closed =
        (Real.pi : ℂ) • (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecY) 2).symm
          (complexificationMap _ ((m : ℚ) • α')) := by
      apply (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecY) 2).injective
      rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
      apply (smoothProjective_singularToSmoothSingular_bijective (d := d' + 1)
        (toSpecC := toSpecY) 2).1
      rw [map_smul, ← hL_curv]
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc := (exists_goodCover_smoothProjective
        (d := d' + 1) (toSpecC := toSpecY)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular (d' + 1) M 2)
        (singularToSmoothSingular_bijective_of_goodCover 2 hgc)).apply_symm_apply _
    rw [← hcl_D₁] at hPL₁
    rw [← hcl_DH] at hPL_H
    rw [hPL₁, hL_dR, hPL_H] at hcurv_add
    have hsm_k : ((k : ℂ) • (Real.pi : ℂ) •
        (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecY) 2).symm
          (complexificationMap _ (smoothProjective_canonicalCycleClassMap (d := d' + 1)
            (toSpecC := toSpecY) 1 D_H))) =
        (Real.pi : ℂ) • (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecY) 2).symm
          (complexificationMap _ ((k : ℚ) • smoothProjective_canonicalCycleClassMap (d := d' + 1)
            (toSpecC := toSpecY) 1 D_H)) := by
      have h1 : complexificationMap _ ((k : ℚ) • smoothProjective_canonicalCycleClassMap
          (d := d' + 1) (toSpecC := toSpecY) 1 D_H) =
          (k : ℂ) • complexificationMap _ (smoothProjective_canonicalCycleClassMap (d := d' + 1)
            (toSpecC := toSpecY) 1 D_H) := by
        change (1 : ℂ) ⊗ₜ[ℚ] ((k : ℚ) • _) = (k : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] _)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Rat.smul_def, smul_eq_mul, Rat.cast_natCast]
      rw [h1, LinearEquiv.map_smul, smul_comm]
    rw [hsm_k, ← smul_add, ← LinearEquiv.map_add, ← LinearMap.map_add] at hcurv_add
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcancel := smul_right_injective _ hpi_ne hcurv_add
    have hQ_eq := complexificationMap_injective _
      ((smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecY) 2).symm.injective hcancel)
    refine ⟨(m : ℚ)⁻¹ • (D₁ - (k : ℚ) • D_H), ?_⟩
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    change smoothProjective_canonicalCycleClassMap (d := d' + 1) (toSpecC := toSpecY) 1
      ((m : ℚ)⁻¹ • (D₁ - (k : ℚ) • D_H)) = α'
    rw [map_smul, map_sub, map_smul, hQ_eq, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ hmQ, one_smul]

end GlobalPoincareLelongAndLefschetzOneOne

end HodgeConjecture.Cohomology

