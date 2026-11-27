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

This file formalizes Claire Voisin's modern diagonal-decomposition and unramified-cohomology
obstruction framework for smooth projective fourfolds (such as high-degree hypersurfaces
`X_d ⊂ ℙ⁵`, `d ≥ 5`):

1. **Cohomological Decomposition of the Diagonal** (`DiagonalSupportPackage`):
   Models a decomposition `Δ_X = X × pt + Z` where `Z` is supported on a proper closed subvariety
   `Y ⊂ X` of dimension `dim Y`, factoring cohomology classes of codimension `p` through
   codimension `q` classes on `Y`.
2. **Voisin Coniveau Algebraicity Transfer** (`hodgeConjectureAt_of_diagonal_support` &
   `hodgeConjectureAt_of_diagonal_support_dim_le_three`):
   If `X` admits a diagonal decomposition supported on a variety `Y` satisfying Hodge at `q`
   (automatically true whenever `dim Y ≤ 3` by Phase 2's `hodgeConjecture_of_dim_le_three`!),
   then `X` satisfies `SatisfiesHodgeConjectureAt X p`!
3. **Unramified Cohomology Obstruction Dichotomy** (`UnramifiedCohomologyObstruction`,
   `refutes_hodge_and_diagonal_of_unramified_obstruction`):
   A Colliot-Thélène–Voisin unramified cohomology obstruction vanishing on algebraic classes
   simultaneously refutes `SatisfiesHodgeConjectureAt X p` AND rules out any diagonal decomposition
   supported on a Hodge-satisfying subvariety `Y`!
4. **Smooth Projective Fourfold Primitive Reduction** (`FourfoldPrimitiveSplitting`,
   `fourfold_hodge_iff_primitive_algebraic`):
   Splits `H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)` (hyperplane square + primitive cohomology) and proves that
   the Hodge Conjecture for a smooth projective fourfold reduces strictly to primitive Hodge
   classes `P⁴(X) ∩ Hdg²(X)`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Legacy HodgeConjecture.Cohomology

universe u

-- === BÖLÜM 1: Voisin Köşegen Ayrışması ve Alt-Çeşit Desteği Paketi ===

/-- **Voisin Diagonal Support Package**: models a cohomological decomposition of the diagonal on
`X` at codimension `p`, factoring every Hodge class `α ∈ Hdg^p(X)` through a codimension-`q`
Hodge class on a lower-dimensional smooth projective support variety `Y` via a compatible Gysin
pushforward `(pushCycles, pushCohom)`. -/
structure DiagonalSupportPackage (X : SmoothProjectiveHodgePackage.{u}) (p q : ℕ) where
  /-- Supporting proper subvariety `Y` (e.g., a divisor or threefold `dim Y ≤ 3`). -/
  supportVar : SmoothProjectiveHodgePackage.{u}
  /-- Gysin pushforward on rational algebraic cycles `Z^q(Y)_ℚ →ₗ[ℚ] Z^p(X)_ℚ`. -/
  pushCycles :
    RationalCodimCycle supportVar.scheme q →ₗ[ℚ] RationalCodimCycle X.scheme p
  /-- Gysin pushforward on cohomology `H^{2q}(Y, ℚ) →ₗ[ℚ] H^{2p}(X, ℚ)`. -/
  pushCohom :
    (supportVar.cohomology q).carrier →ₗ[ℚ] (X.cohomology p).carrier
  /-- Compatibility with cycle class maps: `cl_p(i_* z) = i_*(cl_q z)`. -/
  comm_cycleClass :
    ∀ z, X.cycleClassMap p (pushCycles z) = pushCohom (supportVar.cycleClassMap q z)
  /-- Diagonal support surjectivity on `Hdg^p(X)`: every Hodge class lifts to `Hdg^q(Y)`. -/
  lifts_hodge :
    ∀ α ∈ (X.cohomology p).hodgeClasses,
      ∃ β ∈ (supportVar.cohomology q).hodgeClasses, pushCohom β = α

/-- **Voisin Coniveau Algebraicity Theorem**: If `X` admits a diagonal support package through `Y`
and `Y` satisfies the Hodge Conjecture at `q`, then `X` satisfies
`SatisfiesHodgeConjectureAt X p`! -/
theorem hodgeConjectureAt_of_diagonal_support
    {X : SmoothProjectiveHodgePackage.{u}} {p q : ℕ}
    (D : DiagonalSupportPackage.{u} X p q)
    (hY : SatisfiesHodgeConjectureAt D.supportVar q) :
    SatisfiesHodgeConjectureAt X p := by
  intro α hα
  rcases D.lifts_hodge α hα with ⟨β, hβ, hEq⟩
  rcases hY β hβ with ⟨z, hz⟩
  refine ⟨D.pushCycles z, ?_⟩
  rw [D.comm_cycleClass z, hz, hEq]

/-- **Threefold Diagonal Collapse Corollary**: If a fourfold (or higher-dimensional variety) `X`
admits a Voisin diagonal support package through a variety `Y` of dimension `≤ 3` (with classical
Hodge axioms on `Y`), then `SatisfiesHodgeConjectureAt X p` holds AUTOMATICALLY by our Phase 2
theorem `hodgeConjecture_of_dim_le_three`! -/
theorem hodgeConjectureAt_of_diagonal_support_dim_le_three
    {X : SmoothProjectiveHodgePackage.{u}} {p q : ℕ}
    (D : DiagonalSupportPackage.{u} X p q)
    (axY : ClassicalHodgeAxioms D.supportVar)
    (hdimY : D.supportVar.dim ≤ 3) :
    SatisfiesHodgeConjectureAt X p :=
  hodgeConjectureAt_of_diagonal_support D (hodgeConjecture_of_dim_le_three D.supportVar axY hdimY q)

-- === BÖLÜM 2: Dallanmamış Kohomoloji (Unramified Cohomology) Engel İkiliği ===

/-- **Unramified Cohomology Obstruction** (Colliot-Thélène–Voisin pattern): a `ℚ`-linear invariant
`nrEval : H^{2p}(X, ℚ) →ₗ[ℚ] NRTarget` vanishing on every algebraic cycle class. -/
structure UnramifiedCohomologyObstruction (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Target space modeling rationalized unramified cohomology obstruction values. -/
  NRTarget : Type u
  [nrGroup : AddCommGroup NRTarget]
  [nrModule : Module ℚ NRTarget]
  /-- Evaluation map `H^{2p}(X, ℚ) →ₗ[ℚ] NRTarget`. -/
  nrEval : (X.cohomology p).carrier →ₗ[ℚ] NRTarget
  /-- Vanishes identically on algebraic cycle classes. -/
  vanishes_on_algebraic : ∀ z : RationalCodimCycle X.scheme p, nrEval (X.cycleClassMap p z) = 0

attribute [instance] UnramifiedCohomologyObstruction.nrGroup
attribute [instance] UnramifiedCohomologyObstruction.nrModule

/-- Convert an `UnramifiedCohomologyObstruction` into an `AlgebraicObstructionInvariant`. -/
def UnramifiedCohomologyObstruction.toObstructionInvariant
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (U : UnramifiedCohomologyObstruction.{u} X p) : AlgebraicObstructionInvariant X p where
  Target := U.NRTarget
  eval := U.nrEval
  vanishes_on_algebraic := U.vanishes_on_algebraic

/-- **Voisin Simultaneous Refutation Theorem**:
If an unramified cohomology obstruction `U` is nonzero on a single Hodge class `α ∈ Hdg^p(X)`,
then:
1. `¬ SatisfiesHodgeConjectureAt X p` (genuine counterexample to Hodge!), AND
2. `X` CANNOT admit ANY Voisin diagonal support package through ANY variety `Y` satisfying
   the Hodge Conjecture at `q` (in particular, NO diagonal decomposition through any threefold)! -/
theorem refutes_hodge_and_diagonal_of_unramified_obstruction
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (U : UnramifiedCohomologyObstruction.{u} X p)
    {α : (X.cohomology p).carrier}
    (hα : α ∈ (X.cohomology p).hodgeClasses)
    (hne : U.nrEval α ≠ 0) :
    (¬ SatisfiesHodgeConjectureAt X p) ∧
      ∀ (q : ℕ) (D : DiagonalSupportPackage.{u} X p q),
        ¬ SatisfiesHodgeConjectureAt D.supportVar q := by
  have hfail : ¬ SatisfiesHodgeConjectureAt X p :=
    not_satisfiesHodgeConjectureAt_of_obstruction U.toObstructionInvariant hα hne
  refine ⟨hfail, fun q D hY ↦ hfail (hodgeConjectureAt_of_diagonal_support D hY)⟩

-- === BÖLÜM 3: Projektif 4-Katlılarda (X_d ⊂ ℙ⁵, d ≥ 5) İlkel (Primitive) Ayrışma İndirgemesi ===

/-- **Fourfold Primitive Cohomology Splitting** (`H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)`):
Packages a smooth projective fourfold `X` (`dim X = 4`) whose middle cohomology splits into the
algebraic hyperplane-square line `ℚ · h²` and the primitive cohomology subspace `primitive`. -/
structure FourfoldPrimitiveSplitting (X : SmoothProjectiveHodgePackage.{u}) where
  /-- Dimension `4` hypothesis. -/
  dim_eq_four : X.dim = 4
  /-- Hyperplane square class `h² ∈ Alg²(X) ⊆ Hdg²(X)`. -/
  hyperplaneSq : (X.cohomology 2).carrier
  /-- `h²` is algebraic (intersection of two hyperplane sections). -/
  hyperplaneSq_algebraic : hyperplaneSq ∈ X.algebraicClasses 2
  /-- Primitive cohomology subspace `P⁴(X) ≤ H⁴(X, ℚ)`. -/
  primitive : Submodule ℚ (X.cohomology 2).carrier
  /-- Direct-sum decomposition `H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)`. -/
  isCompl_span_primitive : IsCompl (Submodule.span ℚ {hyperplaneSq}) primitive

/-- **Fourfold Primitive Hodge Reduction Theorem**:
For ANY smooth projective fourfold `X` (such as a smooth degree `d ≥ 5` hypersurface `X_d ⊂ ℙ⁵`),
`SatisfiesHodgeConjectureAt X 2` holds **if and only if** every primitive Hodge class in
`P⁴(X) ∩ Hdg²(X)` is algebraic! -/
theorem fourfold_hodge_iff_primitive_algebraic
    {X : SmoothProjectiveHodgePackage.{u}}
    (F : FourfoldPrimitiveSplitting.{u} X) :
    SatisfiesHodgeConjectureAt X 2 ↔
      F.primitive ⊓ (X.cohomology 2).hodgeClasses ≤ X.algebraicClasses 2 := by
  constructor
  · intro hHC α hα
    exact hHC α hα.2
  · intro hPrim α hα
    have htop : Submodule.span ℚ {F.hyperplaneSq} ⊔ F.primitive = ⊤ :=
      F.isCompl_span_primitive.sup_eq_top
    have hmem : α ∈ Submodule.span ℚ {F.hyperplaneSq} ⊔ F.primitive := by
      rw [htop]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, huSpan, v, hvPrim, rfl⟩
    have huAlg : u ∈ X.algebraicClasses 2 := by
      rw [Submodule.mem_span_singleton] at huSpan
      rcases huSpan with ⟨c, rfl⟩
      exact (X.algebraicClasses 2).smul_mem c F.hyperplaneSq_algebraic
    have huHodge : u ∈ (X.cohomology 2).hodgeClasses :=
      X.algebraicClasses_le_hodgeClasses 2 huAlg
    have hvHodge : v ∈ (X.cohomology 2).hodgeClasses := by
      have hsub := (X.cohomology 2).hodgeClasses.sub_mem hα huHodge
      simpa using hsub
    have hvAlg : v ∈ X.algebraicClasses 2 := hPrim ⟨hvPrim, hvHodge⟩
    exact (X.algebraicClasses 2).add_mem huAlg hvAlg

end HodgeConjecture.Research
