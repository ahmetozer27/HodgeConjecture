/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.LefschetzOneOne
public import HodgeConjecture.Research.VoisinSpread

/-!
# Track 2: Voisin Decomposition of the Diagonal, Unramified Cohomology & Fourfold Primitivity

This file formalizes Claire Voisin's diagonal-decomposition and unramified-cohomology obstruction
framework directly on the official zero-free-field Clay target (`SatisfiesClayHodgeConjectureAt`):

1. **Cohomological Decomposition of the Diagonal** (`DiagonalSupportPackage`):
   Factors every canonical Hodge class `α ∈ Hdg^p(X)` through a codimension-`q` Hodge class on a
   lower-dimensional smooth projective support variety `Y / Spec ℂ`.
2. **Voisin Coniveau Algebraicity Transfer** (`clayHodgeConjectureAt_of_diagonal_support` &
   `clayHodgeConjectureAt_of_diagonal_support_dim_le_three`).
3. **Unramified Cohomology Obstruction Dichotomy** (`UnramifiedCohomologyObstruction`,
   `refutes_hodge_and_diagonal_of_unramified_obstruction`).
4. **Smooth Projective Fourfold Primitive Reduction** (`FourfoldPrimitiveSplitting`,
   `fourfold_hodge_iff_primitive_algebraic`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement

universe u

-- === BÖLÜM 1: Voisin Köşegen Ayrışması ve Alt-Çeşit Desteği Paketi ===

/-- **Voisin Diagonal Support Package (Zero-Free-Field)**: models a cohomological decomposition
of the diagonal on `X / Spec ℂ` at codimension `p`, factoring every canonical Hodge class
`α ∈ Hdg^p(X)` through a codimension-`q` Hodge class on a smooth projective support variety `Y`. -/
structure DiagonalSupportPackage {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p q : ℕ) where
  /-- Supporting proper subvariety scheme `Y`. -/
  supportScheme : Scheme.{u}
  /-- Complex dimension of `Y`. -/
  supportDim : ℕ
  /-- Structural morphism `Y ⟶ Spec ℂ`. -/
  supportToSpecC : supportScheme ⟶ SpecComplex.{u}
  [supportSmooth : SmoothOfRelativeDimension supportDim supportToSpecC]
  [supportProj : IsProjectiveOverSpecC supportToSpecC]
  /-- Gysin pushforward on rational algebraic cycles `Z^q(Y)_ℚ →ₗ[ℚ] Z^p(X)_ℚ`. -/
  pushCycles :
    RationalCodimCycle supportScheme q →ₗ[ℚ] RationalCodimCycle X p
  /-- Gysin pushforward on cohomology `H^{2q}(Y, ℚ) →ₗ[ℚ] H^{2p}(X, ℚ)`. -/
  pushCohom :
    RationalSingularCohomology (TopCat.of (ComplexPoints supportToSpecC)) (2 * q) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)
  /-- Compatibility with canonical cycle class maps: `cl_p(i_* z) = i_*(cl_q z)`. -/
  comm_cycleClass :
    ∀ z,
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p (pushCycles z) =
        pushCohom (smoothProjective_canonicalCycleClassMap (d := supportDim)
          (toSpecC := supportToSpecC) q z)
  /-- Diagonal support surjectivity on `Hdg^p(X)`: every Hodge class lifts to `Hdg^q(Y)`. -/
  lifts_hodge :
    ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses,
      ∃ β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := supportDim)
        (toSpecC := supportToSpecC) q).hodgeClasses, pushCohom β = α

attribute [instance] DiagonalSupportPackage.supportSmooth DiagonalSupportPackage.supportProj

/-- **Voisin Coniveau Algebraicity Theorem (Zero-Free-Field)**: If `X / Spec ℂ` admits a diagonal
support package through `Y` and `Y` satisfies `SatisfiesClayHodgeConjectureAt` at `q`, then `X`
satisfies `SatisfiesClayHodgeConjectureAt d toSpecC p`! -/
theorem clayHodgeConjectureAt_of_diagonal_support
    {X : Scheme.{u}} {d p q : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (D : DiagonalSupportPackage d toSpecC p q)
    (hY : SatisfiesClayHodgeConjectureAt D.supportDim D.supportToSpecC q) :
    SatisfiesClayHodgeConjectureAt d toSpecC p := by
  intro α hα
  rcases D.lifts_hodge α hα with ⟨β, hβ, hEq⟩
  rcases hY β hβ with ⟨z, hz⟩
  refine ⟨D.pushCycles z, ?_⟩
  rw [D.comm_cycleClass z, hz, hEq]

/-- **Threefold Diagonal Collapse Corollary (Zero-Free-Field)**: If `X / Spec ℂ` admits a Voisin
diagonal support package through a variety `Y` of dimension `≤ 3` equipped with
`ClayClassicalHodgeAxioms`, then `SatisfiesClayHodgeConjectureAt d toSpecC p` holds! -/
theorem clayHodgeConjectureAt_of_diagonal_support_dim_le_three
    {X : Scheme.{u}} {d p q : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (D : DiagonalSupportPackage d toSpecC p q)
    (axY : ClayClassicalHodgeAxioms D.supportDim D.supportToSpecC)
    (hdimY : D.supportDim ≤ 3) :
    SatisfiesClayHodgeConjectureAt d toSpecC p :=
  clayHodgeConjectureAt_of_diagonal_support D
    (clayHodgeConjecture_of_dim_le_three D.supportDim D.supportToSpecC axY hdimY q)

-- === BÖLÜM 2: Dallanmamış Kohomoloji (Unramified Cohomology) Engel İkiliği ===

/-- **Unramified Cohomology Obstruction** (Colliot-Thélène–Voisin pattern, zero-free-field):
a `ℚ`-linear invariant `nrEval : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] NRTarget` vanishing on every canonical
algebraic cycle class. -/
structure UnramifiedCohomologyObstruction {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) where
  /-- Target space modeling rationalized unramified cohomology obstruction values. -/
  NRTarget : Type u
  [nrGroup : AddCommGroup NRTarget]
  [nrModule : Module ℚ NRTarget]
  /-- Evaluation map `H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] NRTarget`. -/
  nrEval : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) →ₗ[ℚ] NRTarget
  /-- Vanishes identically on canonical algebraic cycle classes. -/
  vanishes_on_algebraic :
    ∀ z : RationalCodimCycle X p,
      nrEval (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z) = 0

attribute [instance] UnramifiedCohomologyObstruction.nrGroup
attribute [instance] UnramifiedCohomologyObstruction.nrModule

/-- Convert an `UnramifiedCohomologyObstruction` into a `ClayAlgebraicObstructionInvariant`. -/
def UnramifiedCohomologyObstruction.toObstructionInvariant
    {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (U : UnramifiedCohomologyObstruction d toSpecC p) :
    ClayAlgebraicObstructionInvariant d toSpecC p where
  Target := U.NRTarget
  eval := U.nrEval
  vanishes_on_algebraic := U.vanishes_on_algebraic

/-- **Voisin Simultaneous Refutation Theorem (Zero-Free-Field)**:
If an unramified cohomology obstruction `U` is nonzero on a single canonical Hodge class
`α ∈ Hdg^p(X)`, then:
1. `¬ SatisfiesClayHodgeConjectureAt d toSpecC p`, AND
2. `X` CANNOT admit ANY Voisin diagonal support package through ANY variety `Y` satisfying
   `SatisfiesClayHodgeConjectureAt` at `q`! -/
theorem refutes_hodge_and_diagonal_of_unramified_obstruction
    {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (U : UnramifiedCohomologyObstruction d toSpecC p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (hne : U.nrEval α ≠ 0) :
    (¬ SatisfiesClayHodgeConjectureAt d toSpecC p) ∧
      ∀ (q : ℕ) (D : DiagonalSupportPackage d toSpecC p q),
        ¬ SatisfiesClayHodgeConjectureAt D.supportDim D.supportToSpecC q := by
  have hfail : ¬ SatisfiesClayHodgeConjectureAt d toSpecC p :=
    not_satisfiesClayHodgeConjectureAt_of_obstruction U.toObstructionInvariant hα hne
  refine ⟨hfail, fun q D hY ↦ hfail (clayHodgeConjectureAt_of_diagonal_support D hY)⟩

-- === BÖLÜM 3: Projektif 4-Katlılarda (X_d ⊂ ℙ⁵, d ≥ 5) İlkel (Primitive) Ayrışma İndirgemesi ===

/-- **Fourfold Primitive Cohomology Splitting** (`H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)`, zero-free-field):
Packages a smooth projective fourfold `X / Spec ℂ` (`d = 4`) whose middle cohomology splits into
the algebraic hyperplane-square line `ℚ · h²` and the primitive cohomology subspace `primitive`. -/
structure FourfoldPrimitiveSplitting {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] where
  /-- Dimension `4` hypothesis. -/
  dim_eq_four : d = 4
  /-- Hyperplane square class `h² ∈ Alg²(X) ⊆ Hdg²(X)`. -/
  hyperplaneSq : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4
  /-- `h²` is algebraic (intersection of two hyperplane sections). -/
  hyperplaneSq_algebraic : hyperplaneSq ∈ canonicalAlgebraicClasses d toSpecC 2
  /-- Primitive cohomology subspace `P⁴(X) ≤ H⁴_sing(X(ℂ), ℚ)`. -/
  primitive : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4)
  /-- Direct-sum decomposition `H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)`. -/
  isCompl_span_primitive : IsCompl (Submodule.span ℚ {hyperplaneSq}) primitive

/-- **Fourfold Primitive Hodge Reduction Theorem (Zero-Free-Field)**:
For ANY smooth projective fourfold `X / Spec ℂ`, `SatisfiesClayHodgeConjectureAt d toSpecC 2`
holds **if and only if** every primitive Hodge class in `P⁴(X) ∩ Hdg²(X)` is algebraic! -/
theorem fourfold_hodge_iff_primitive_algebraic
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (F : FourfoldPrimitiveSplitting d toSpecC) :
    SatisfiesClayHodgeConjectureAt d toSpecC 2 ↔
      F.primitive ⊓ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 2).hodgeClasses ≤ canonicalAlgebraicClasses d toSpecC 2 := by
  constructor
  · intro hHC α hα
    exact hHC α hα.2
  · intro hPrim α hα
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 4 := α
    have htop : Submodule.span ℚ {F.hyperplaneSq} ⊔ F.primitive = ⊤ :=
      F.isCompl_span_primitive.sup_eq_top
    have hmem : α' ∈ Submodule.span ℚ {F.hyperplaneSq} ⊔ F.primitive := by
      rw [htop]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, huSpan, v, hvPrim, huv⟩
    have huAlg : u ∈ canonicalAlgebraicClasses d toSpecC 2 := by
      rw [Submodule.mem_span_singleton] at huSpan
      rcases huSpan with ⟨c, rfl⟩
      exact (canonicalAlgebraicClasses d toSpecC 2).smul_mem c F.hyperplaneSq_algebraic
    have huHodge : u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 2).hodgeClasses :=
      canonicalAlgebraicClasses_le_hodgeClasses d toSpecC 2 huAlg
    have hvHodge : v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 2).hodgeClasses := by
      have hα' : u + v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecC) 2).hodgeClasses := huv.symm ▸ hα
      have hsub := (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) 2).hodgeClasses.sub_mem hα' huHodge
      have hv_eq : u + v - u = v := add_sub_cancel_left u v
      change (u + v) - u ∈ _ at hsub
      rwa [hv_eq] at hsub
    have hvAlg : v ∈ canonicalAlgebraicClasses d toSpecC 2 := hPrim ⟨hvPrim, hvHodge⟩
    have hsum : u + v ∈ canonicalAlgebraicClasses d toSpecC 2 :=
      (canonicalAlgebraicClasses d toSpecC 2).add_mem huAlg hvAlg
    rcases hsum with ⟨z, hz⟩
    exact ⟨z, hz.trans huv⟩

end HodgeConjecture.Research
