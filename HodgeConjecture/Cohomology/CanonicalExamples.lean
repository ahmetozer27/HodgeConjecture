/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Statement.ClayHodgeConjecture
public import HodgeConjecture.Legacy.LegacyHodgePackage

/-!
# Concrete Canonical `SmoothProjectiveHodgePackage` Instances for `ℙ^N_ℂ` (`ℙ¹_ℂ`, `ℙ²_ℂ`)

This module constructs genuine, non-vacuous `SmoothProjectiveHodgePackage.{u}` instances for EVERY
complex projective space `ℙ^N_ℂ` (`N : ℕ`) using ALL canonical Phase 18–24 definitions:
- `hodgePiece`: `smoothProjective_canonicalPureHodgeStructureEven (d := N)` (Phase 22),
- `cycleClassMap`: `smoothProjective_canonicalCycleClassMap (d := N)` (Phase 24),
- `traceTop`: `smoothProjective_canonicalTraceTop (d := N)` (Phase 23),
- `lefschetzStep`: derived canonically as `(projSpaceIdEmbedding N).canonicalLefschetzStep`
  (Phase 18),
- `hyperplaneIntersectStep`: explicit linear-subspace hyperplane intersection
  `projSpaceHyperplaneIntersectStep N p` mapping cycles along the standard flag
  `L_{N, 0} ⊃ L_{N, 1} ⊃ ... ⊃ L_{N, N}`.

In particular, this module provides the concrete vacuity-exclusion benchmarks for `ℙ¹_ℂ` and
`ℙ²_ℂ`:
- `projSpace1HodgePackage` (`ℙ¹_ℂ`) and `projSpace2HodgePackage` (`ℙ²_ℂ`),
- `projSpace1_finrank_H2`:
  `Module.finrank ℚ (RationalSingularCohomology projSpace1HodgePackage.{u}.analyticSpace 2) = 1`,
- `projSpace1_pointCycle_cycleClassMap_ne_zero`: an explicit point cycle on `ℙ¹_ℂ` has nonzero
  image under `projSpace1HodgePackage.cycleClassMap 1` (with `traceTop = 1`),
- `projSpace1_anyPoint_cycleClassMap_ne_zero`: EVERY complex point `pt : ℙ¹_ℂ(ℂ)` defines a
  codimension-1 point cycle whose image under `cycleClassMap 1` is nonzero (with `traceTop = 1`),
- `projSpace2_finrank_even` and `projSpace2_cycleClassMap_ne_zero`,
- `satisfiesHodgeConjecture_projSpaceHodgePackage`: unconditional full Hodge Conjecture on
  `projSpaceHodgePackage.{u} N` for every `N : ℕ`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Statement
  HodgeConjecture.Legacy
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

-- === BÖLÜM 1: `ℙ^N_ℂ` Hiperdüzlem Kesişim Operatörü ve Kanonik Paket İnşası ===

/-- `ℚ`-linear embedding `q ↦ q • [η]` into `RationalCodimCycle X p` for a fixed codimension-`p`
point `η : X`. -/
def singleCodimCycleHom {X : Scheme.{u}} {p : ℕ} (η : X)
    (hη : Order.coheight η = (p : ℕ∞)) : ℚ →ₗ[ℚ] RationalCodimCycle X p where
  toFun q := singleCodimCycle η hη q
  map_add' q₁ q₂ := by
    classical
    apply Subtype.ext; ext x
    change Function.locallyFinsuppWithin.single η (q₁ + q₂) x =
      Function.locallyFinsuppWithin.single η q₁ x +
      Function.locallyFinsuppWithin.single η q₂ x
    by_cases hx : x = η <;> simp [Function.locallyFinsuppWithin.single_apply, hx]
  map_smul' r q := by
    classical
    apply Subtype.ext; ext x
    change Function.locallyFinsuppWithin.single η (r * q) x =
      r * Function.locallyFinsuppWithin.single η q x
    by_cases hx : x = η <;> simp [Function.locallyFinsuppWithin.single_apply, hx]

/-- For `p ≤ N`, the canonical `ℚ`-linear isomorphism
`ℚ ≃ₗ[ℚ] H^{2p}_sing(ℙ^N_ℂ(ℂ), ℚ)` sending `1 ↦ cl_p([L_{N, p}])`. -/
def projSpaceEvenCohomEquivRat (N p : ℕ) (hp : p ≤ N) :
    ℚ ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * p) :=
  let V :=
    RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * p)
  let η := projLinearSubspacePoint.{u} N p
  let hη := projLinearSubspacePoint_coheight.{u} N p hp
  let v : V :=
    irreducibleCycleClass (d := N) (p := p) (toSpecC := projSpaceToSpecC.{u} N) η hη
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ V v) (by
    have hv : v ≠ 0 :=
      irreducibleCycleClass_ne_zero (d := N) (p := p) (toSpecC := projSpaceToSpecC.{u} N) η hη
    have hfin1 : Module.finrank ℚ V = 1 := by
      rw [projSpace_rationalSingularCohomology_finrank.{u} N (2 * p)]
      have hev : Even (2 * p) ∧ 2 * p ≤ 2 * N := ⟨⟨p, by omega⟩, by omega⟩
      simp [hev]
    have : Module.Finite ℚ V :=
      smoothProjective_rationalSingularCohomology_finite (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) (2 * p)
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      change q₁ • v = q₂ • v at hq
      have hsub : (q₁ - q₂) • v = 0 := by rw [sub_smul, hq, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact (hv h0).elim
    · intro α
      have hspan_top : Submodule.span ℚ ({v} : Set V) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hfin1.symm)
      have hmem : α ∈ Submodule.span ℚ ({v} : Set V) := by rw [hspan_top]; trivial
      exact Submodule.mem_span_singleton.mp hmem)

/-- **Canonical Step-by-Step Hyperplane Intersection on `ℙ^N_ℂ`**
(`projSpaceHyperplaneIntersectStep`):
for `p + 1 ≤ N`, maps `z ∈ Z^p(ℙ^N_ℂ)_ℚ` to the unique rational multiple of the standard linear
subspace `[L_{N, p+1}]` whose cycle class equals `L_e(cl_p(z)) ∈ H^{2(p+1)}_sing(ℙ^N_ℂ(ℂ), ℚ)`.
For `p + 1 > N`, returns `0` (matching `H^{2(p+1)}_sing(ℙ^N_ℂ(ℂ), ℚ) = 0`). -/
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

theorem projSpace_cycleClassMap_hyperplaneIntersectStep (N p : ℕ)
    (z : RationalCodimCycle (ProjSpaceComplex.{u} N) p) :
    smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) (p + 1)
        (projSpaceHyperplaneIntersectStep.{u} N p z) =
      (projSpaceIdEmbedding.{u} N).canonicalLefschetzStep p
        (smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) p
          z) := by
  dsimp only [projSpaceHyperplaneIntersectStep]
  split_ifs with hp
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, singleCodimCycleHom,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [smoothProjective_canonicalCycleClassMap_single (d := N)
      (toSpecC := projSpaceToSpecC.{u} N)
      (projLinearSubspacePoint.{u} N (p + 1))
      (projLinearSubspacePoint_coheight.{u} N (p + 1) hp)]
    exact (projSpaceEvenCohomEquivRat.{u} N (p + 1) hp).apply_symm_apply _
  · have : Subsingleton (RationalSingularCohomology
        (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * (p + 1))) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) (by omega : 2 * N < 2 * (p + 1))
    exact Subsingleton.elim _ _

/-- Helper: relating `lefschetzToTopCanonical` and `canonicalLefschetzPow`. -/
private lemma lefschetzToTopCanonical_comp_pow {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (d p k : ℕ)
    (hpk : p + k ≤ d)
    (α : RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)) :
    e.lefschetzToTopCanonical d (p + k) (e.canonicalLefschetzPow p k α) =
      e.lefschetzToTopCanonical d p α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change e.lefschetzToTopCanonical d (p + k + 1)
        (e.canonicalLefschetzStep (p + k) (e.canonicalLefschetzPow p k α)) =
      e.lefschetzToTopCanonical d p α
    have hstep := LinearMap.congr_fun
      (e.lefschetzToTopCanonical_step d (p + k) (by omega : p + k + 1 ≤ d))
      (e.canonicalLefschetzPow p k α)
    exact hstep.trans (ih (by omega))

/-- Helper: `cohomCast` commute with `lefschetzToTopCanonical d d`. -/
private lemma lefschetzToTopCanonical_zero_eq_pow {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (d : ℕ)
    (α : RationalSingularCohomology (complexPointsTop toSpecC) (2 * 0)) :
    e.lefschetzToTopCanonical d 0 α =
      cohomCast (by omega : 2 * (0 + d) = 2 * d) (e.canonicalLefschetzPow 0 d α) := by
  have h1 := lefschetzToTopCanonical_comp_pow e d 0 d (by omega) α
  have hcast : ∀ {a : ℕ} (ha : a = d)
      (β : RationalSingularCohomology (complexPointsTop toSpecC) (2 * a)),
      e.lefschetzToTopCanonical d a β = cohomCast (congrArg (2 * ·) ha) β := by
    rintro _ rfl β
    rw [e.lefschetzToTopCanonical_dim]
    rfl
  exact h1.symm.trans (hcast (by omega : 0 + d = d) (e.canonicalLefschetzPow 0 d α))

/-- Helper: compatibility of iterated hyperplane intersection with `lefschetzToTopCanonical`. -/
private lemma projSpace_cycleClassMap_hyperplaneIntersectToTop (N p : ℕ) (hp : p ≤ N)
    (z : RationalCodimCycle (ProjSpaceComplex.{u} N) p) :
    smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) N
        (hyperplaneIntersectToTopOf (projSpaceHyperplaneIntersectStep.{u} N) N p z) =
      (projSpaceIdEmbedding.{u} N).lefschetzToTopCanonical N p
        (smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) p
          z) := by
  suffices h : ∀ (k p : ℕ) (hk : N - p = k) (hp : p ≤ N)
      (z : RationalCodimCycle (ProjSpaceComplex.{u} N) p),
      smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) N
          (hyperplaneIntersectToTopOf (projSpaceHyperplaneIntersectStep.{u} N) N p z) =
        (projSpaceIdEmbedding.{u} N).lefschetzToTopCanonical N p
          (smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) p
            z) from h (N - p) p rfl hp z
  intro k
  induction k with
  | zero =>
    intro p hk hp z
    obtain rfl : p = N := by omega
    rw [hyperplaneIntersectToTopOf_dim, (projSpaceIdEmbedding.{u} p).lefschetzToTopCanonical_dim]
    rfl
  | succ k ih =>
    intro p hk hp z
    have hp1 : p + 1 ≤ N := by omega
    rw [← hyperplaneIntersectToTopOf_step (projSpaceHyperplaneIntersectStep.{u} N) N p hp1,
      ← (projSpaceIdEmbedding.{u} N).lefschetzToTopCanonical_step N p hp1]
    simp only [LinearMap.comp_apply]
    rw [ih (p + 1) (by omega) hp1 (projSpaceHyperplaneIntersectStep.{u} N p z),
      projSpace_cycleClassMap_hyperplaneIntersectStep.{u} N p z]

/-- **Concrete Canonical `SmoothProjectiveHodgePackage` for Complex Projective Space `ℙ^N_ℂ`**
(`∀ N : ℕ`), populated with ALL Phase 18–24 zero-free-field canonical definitions! -/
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

/-- **Compatibility Bridge (`Legacy.SmoothProjectiveHodgePackage` ↔ Official Zero-Free-Field
`ClayHodgeConjecture`)**: whenever a legacy package `X` populates `hodgePiece p` and
`cycleClassMap p` with the canonical Phase 22–24 definitions,
`Legacy.SatisfiesHodgeConjectureAt X p` agrees with
`Statement.SatisfiesClayHodgeConjectureAt X.dim X.toSpecC p`. -/
theorem satisfiesHodgeConjectureAt_iff_clay_of_canonical (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ)
    (hhodge : X.hodgePiece p =
      (smoothProjective_canonicalPureHodgeStructureEven (d := X.dim) (toSpecC := X.toSpecC)
        p).hodgePiece)
    (hcycle : X.cycleClassMap p =
      smoothProjective_canonicalCycleClassMap (d := X.dim) (toSpecC := X.toSpecC) p) :
    SatisfiesHodgeConjectureAt X p ↔ SatisfiesClayHodgeConjectureAt X.dim X.toSpecC p := by
  have hhdg : (X.cohomology p).hodgeClasses =
      (smoothProjective_canonicalPureHodgeStructureEven (d := X.dim) (toSpecC := X.toSpecC)
        p).hodgeClasses := by
    ext α
    change complexificationMap _ α ∈ X.hodgePiece p (p : ℤ) ↔
      complexificationMap _ α ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := X.dim) (toSpecC := X.toSpecC)
          p).hodgePiece (p : ℤ)
    rw [hhodge]
    rfl
  constructor
  · intro h α hα
    rw [← hhdg] at hα
    rcases h α hα with ⟨z, hz⟩
    exact ⟨z, by rw [← hcycle]; exact hz⟩
  · intro h α hα
    rw [hhdg] at hα
    rcases h α hα with ⟨z, hz⟩
    exact ⟨z, by rw [hcycle]; exact hz⟩

/-- Unconditional full packaged Hodge Conjecture on `projSpaceHodgePackage.{u} N` for EVERY `N`. -/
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

/-- Helper: every `ℂ`-point `pt` of `ℙ¹_ℂ` has scheme point of exact coheight `1`. -/
theorem projSpace1_complexPoint_coheight (pt : ComplexPoints (projSpaceToSpecC.{u} 1)) :
    Order.coheight pt.toSchemePoint = ((1 : ℕ) : ℕ∞) := by
  have htop :
      ⨆ i : Fin 2, Proj.basicOpen (projGrading.{u} 1) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (projGrading.{u} 1) MvPolynomial.X
      (fun i ↦ ⟨1, mem_projGrading_X 1 i⟩) (adjoin_X_eq_top.{u} 1)
  have hmem_top : pt.toSchemePoint ∈
      ⨆ i : Fin 2, Proj.basicOpen (projGrading.{u} 1) (MvPolynomial.X i) := by
    rw [htop]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem_top
  let U := projBasicOpen.{u} 1 i
  have hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} 1) (MvPolynomial.X i)
      (mem_projGrading_X 1 i) Nat.zero_lt_one
  let eAway : CommRingCat.of
      (HomogeneousLocalization.Away (projGrading.{u} 1) (MvPolynomial.X i)) ≅
      Γ(ProjSpaceComplex.{u} 1, U) :=
    Proj.basicOpenIsoAway (projGrading.{u} 1) (MvPolynomial.X i)
      (mem_projGrading_X 1 i) Nat.zero_lt_one
  let j₀ : { j : Fin 2 // j ≠ i } := ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩
  have hj₀_uniq : ∀ j : { j : Fin 2 // j ≠ i }, j = j₀ := fun ⟨j, hj⟩ ↦ by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    exact Subtype.ext hk.symm
  let ePolyMv : Polynomial (ULift.{u} ℂ) ≃+*
      MvPolynomial { j : Fin 2 // j ≠ i } (ULift.{u} ℂ) :=
    { toFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j₀)
      invFun := MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
      left_inv := fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | monomial n a =>
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Polynomial.C_mul_X_pow_eq_monomial]
      right_inv := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | mul_X p j hp =>
          rw [map_mul, map_mul, hp, hj₀_uniq j, MvPolynomial.eval₂Hom_X',
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      map_mul' := map_mul _
      map_add' := map_add _ }
  let ePoly : Polynomial (ULift.{u} ℂ) ≃+* Γ(ProjSpaceComplex.{u} 1, U) :=
    (ePolyMv.trans (mvPolyEquivAway.{u} 1 i)).trans eAway.commRingCatIsoToRingEquiv
  let fOpen : Spec (CommRingCat.of (Polynomial (ULift.{u} ℂ))) ⟶ ProjSpaceComplex.{u} 1 :=
    Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom) ≫ hU.fromSpec
  have : IsIso (CommRingCat.ofHom ePoly.symm.toRingHom) :=
    (ePoly.symm.toCommRingCatIso).isIso_hom
  have : IsOpenImmersion hU.fromSpec :=
    inferInstanceAs (IsOpenImmersion (hU.isoSpec.inv ≫ U.ι))
  have : IsOpenImmersion fOpen :=
    IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom)) hU.fromSpec
  let qU : Spec Γ(ProjSpaceComplex.{u} 1, U) := hU.primeIdealOf ⟨pt.toSchemePoint, hi⟩
  let q : Spec (CommRingCat.of (Polynomial (ULift.{u} ℂ))) :=
    (Spec.map (CommRingCat.ofHom ePoly.toRingHom)) qU
  have hfq : fOpen q = pt.toSchemePoint := by
    change hU.fromSpec ((Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom))
      ((Spec.map (CommRingCat.ofHom ePoly.toRingHom)) qU)) = pt.toSchemePoint
    have hcomp :
        Spec.map (CommRingCat.ofHom ePoly.toRingHom) ≫
          Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom) = 𝟙 _ := by
      rw [← Spec.map_comp]
      have hring : CommRingCat.ofHom ePoly.symm.toRingHom ≫ CommRingCat.ofHom ePoly.toRingHom =
          𝟙 Γ(ProjSpaceComplex.{u} 1, U) := by
        apply CommRingCat.hom_ext; ext x; exact ePoly.apply_symm_apply x
      rw [hring]
      exact Spec.map_id _
    have hq_id : (Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom))
        ((Spec.map (CommRingCat.ofHom ePoly.toRingHom)) qU) = qU := by
      change (Spec.map (CommRingCat.ofHom ePoly.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom)) qU = qU
      rw [hcomp]; rfl
    rw [hq_id]
    exact hU.fromSpec_primeIdealOf ⟨pt.toSchemePoint, hi⟩
  have hco : Order.coheight pt.toSchemePoint = q.asIdeal.height := by
    rw [← hfq, coheight_eq_of_isOpenImmersion fOpen,
      ← idealHeight_eq_coheight (CommRingCat.of (Polynomial (ULift.{u} ℂ))) q]
  rw [hco]
  -- `q.asIdeal` is a nonzero prime ideal in the PID `ℂ[X]`, hence maximal of height `1`!
  have : q.asIdeal.IsPrime := q.isPrime
  have hne_bot : q.asIdeal ≠ ⊥ := by
    intro hbot
    have : IsProper (pt.val ≫ projSpaceToSpecC.{u} 1) := by rw [pt.property]; infer_instance
    have : IsProper pt.val := IsProper.of_comp pt.val (projSpaceToSpecC.{u} 1)
    have hrange : Set.range pt.val.base = {pt.toSchemePoint} := by
      ext y
      exact ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, Subsingleton.elim s default]; rfl,
        fun hy ↦ ⟨default, hy.symm⟩⟩
    have hclosed_pt : IsClosed ({pt.toSchemePoint} : Set (ProjSpaceComplex.{u} 1)) := by
      rw [← hrange]
      exact pt.val.isClosedMap.isClosed_range
    have hclosed_q : IsClosed ({q} : Set (Spec (CommRingCat.of (Polynomial (ULift.{u} ℂ))))) := by
      have hpre : fOpen ⁻¹' ({pt.toSchemePoint} : Set (ProjSpaceComplex.{u} 1)) = {q} := by
        ext r
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hr ↦ fOpen.isOpenEmbedding.injective (hr.trans hfq.symm),
          fun hr ↦ hr ▸ hfq⟩
      rw [← hpre]
      exact hclosed_pt.preimage fOpen.continuous
    have hmax : q.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hclosed_q
    rw [hbot] at hmax
    have hX_ne_top : (Ideal.span {Polynomial.X} : Ideal (Polynomial (ULift.{u} ℂ))) ≠ ⊤ := by
      intro h1
      have hmem1 : (1 : Polynomial (ULift.{u} ℂ)) ∈ Ideal.span {Polynomial.X} := by
        rw [h1]; trivial
      rcases Ideal.mem_span_singleton.mp hmem1 with ⟨p, hp⟩
      have h0 := congrArg (Polynomial.eval 0) hp
      simp at h0
    have hbot_eq := hmax.eq_of_le hX_ne_top bot_le
    have hX_mem : (Polynomial.X : Polynomial (ULift.{u} ℂ)) ∈ (⊥ : Ideal _) := by
      rw [hbot_eq]; exact Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX_mem)
  have hge : ((1 : ℕ) : ℕ∞) ≤ q.asIdeal.height := by
    have : (⊥ : Ideal (Polynomial (ULift.{u} ℂ))).IsPrime := Ideal.isPrime_bot
    have hlt : (⊥ : Ideal (Polynomial (ULift.{u} ℂ))) < q.asIdeal :=
      bot_lt_iff_ne_bot.mpr hne_bot
    calc ((1 : ℕ) : ℕ∞) = 0 + 1 := rfl
      _ ≤ (⊥ : Ideal (Polynomial (ULift.{u} ℂ))).height + 1 := by gcongr; exact zero_le
      _ ≤ q.asIdeal.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hle : q.asIdeal.height ≤ ((1 : ℕ) : ℕ∞) := by
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal q.asIdeal
    have hkrull := Ideal.height_le_spanRank_toENat q.asIdeal q.isPrime.ne_top
    have hsr : q.asIdeal.spanRank ≤ (1 : Cardinal) := by
      rw [hg]
      simpa using Submodule.spanRank_span_le_card ({g} : Set (Polynomial (ULift.{u} ℂ)))
    calc q.asIdeal.height ≤ q.asIdeal.spanRank.toENat := hkrull
      _ ≤ (1 : Cardinal).toENat := OrderHomClass.mono Cardinal.toENat hsr
      _ = ((1 : ℕ) : ℕ∞) := by simp
  exact le_antisymm hle hge

/-- **Universal Non-Vanishing for ANY Point Cycle on `ℙ¹_ℂ`**:
for EVERY complex point `pt : ℙ¹_ℂ(ℂ)`, the point cycle `1 • [pt] ∈ Z¹(ℙ¹_ℂ)_ℚ` has nonzero image
under `projSpace1HodgePackage.cycleClassMap 1`! -/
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

/-- **Vacuity Exclusion Check 4 (`ℙ²_ℂ` Even Cohomology Dimensions)**:
`dim_ℚ H^{2p}_sing(ℂℙ², ℚ) = 1` for every `p ≤ 2` (`H⁰`, `H²`, `H⁴`). -/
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

end HodgeConjecture.Cohomology
