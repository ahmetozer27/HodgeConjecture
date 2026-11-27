/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Legacy.LegacyHodgePackage
public import HodgeConjecture.Research.DeformationObstructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Track 3: Graded Hodge Ring, Hodge Defect Module `Δ^p(X)`, and Symmetry Representation Theory

This file opens the **3rd independent research track** — purely algebraic, representation-theoretic,
and invariant-theoretic — focused on the **Hodge Defect Module**
`Δ^p(X) := Hdg^p(X) ⧸ Alg^p(X)` and symmetry actions on `Hdg^p(X)`:

1. **Hodge Defect Module** `HodgeDefect X p` and exact criteria:
   - `satisfiesHodgeConjectureAt_iff_hodgeDefect_subsingleton`:
     `SatisfiesHodgeConjectureAt X p ↔ Subsingleton (HodgeDefect X p)`.
   - `hodgeDefect_finrank_add`:
     `dim_ℚ Alg^p(X) + dim_ℚ Δ^p(X) = dim_ℚ Hdg^p(X)`.
2. **Symmetry Group / Correspondence Action & Irreducible "All-or-Nothing" Dichotomy**:
   - `HodgeSymmetryAction I X p`: linear symmetries `T_i : H^{2p}(X, ℚ) →ₗ[ℚ] H^{2p}(X, ℚ)`
     preserving both `Hdg^p(X)` and `Alg^p(X)` (e.g., `Aut(X)`, monodromy, Mumford–Tate).
   - **All-or-Nothing Theorem** (`irreducible_summand_all_or_nothing`): for every irreducible
     subspace `M ≤ Hdg^p(X)`, EITHER `M ≤ Alg^p(X)` OR `Disjoint M (Alg^p(X))`!
   - **Single-Witness Algebraicity Lift** (`algebraic_of_single_nonzero_in_irreducible`):
     exhibiting JUST ONE nonzero algebraic class inside an irreducible summand `M` forces the
     **ENTIRE** summand `M` to be algebraic!
   - **Defect Dimension Lower Bound** (`finrank_le_hodgeDefect_of_disjoint`):
     if an irreducible summand `M` is disjoint from `Alg^p(X)`, then `M` embeds injectively into
     `Δ^p(X)`, giving `dim_ℚ M ≤ dim_ℚ Δ^p(X)`!
3. **Graded Hodge Ring Subalgebra Generation Criterion** (`hodgeRing_algebraic_of_generators`):
   if the algebraic classes form a subalgebra `Alg• ≤ Hdg•` containing a ring-generating set `S`,
   then `Alg• = ⊤`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture.Legacy

universe u v

-- === BÖLÜM 1: Hodge Kusur Modülü Δ^p(X) = Hdg^p(X) / Alg^p(X) ===

/-- Algebraic classes viewed as a `ℚ`-submodule of `Hdg^p(X)`. -/
def algebraicInHodge (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    Submodule ℚ (X.cohomology p).hodgeClasses :=
  (X.algebraicClasses p).comap (X.cohomology p).hodgeClasses.subtype

/-- The **Hodge Defect Module** `Δ^p(X) := Hdg^p(X) ⧸ Alg^p(X)`.
The Hodge Conjecture at `(X, p)` holds if and only if `Δ^p(X) = 0`. -/
abbrev HodgeDefect (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) : Type _ :=
  (X.cohomology p).hodgeClasses ⧸ algebraicInHodge X p

/-- Canonical quotient projection `Hdg^p(X) →ₗ[ℚ] Δ^p(X)`. -/
def hodgeDefectProj (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    (X.cohomology p).hodgeClasses →ₗ[ℚ] HodgeDefect X p :=
  (algebraicInHodge X p).mkQ

/-- Exact characterization: `SatisfiesHodgeConjectureAt X p` holds if and only if the Hodge
defect module `Δ^p(X)` is trivial (`Subsingleton`). -/
theorem satisfiesHodgeConjectureAt_iff_hodgeDefect_subsingleton
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    SatisfiesHodgeConjectureAt X p ↔ Subsingleton (HodgeDefect X p) := by
  rw [satisfiesHodgeConjectureAt_iff_algebraicClasses_eq, Submodule.Quotient.subsingleton_iff]
  constructor
  · intro heq
    rw [eq_top_iff]
    intro ⟨α, hα⟩ _
    change α ∈ X.algebraicClasses p
    rw [heq]
    exact hα
  · intro htop
    refine le_antisymm (X.algebraicClasses_le_hodgeClasses p) ?_
    intro α hα
    have hmem : (⟨α, hα⟩ : (X.cohomology p).hodgeClasses) ∈ algebraicInHodge X p := by
      rw [htop]
      trivial
    exact hmem

/-- Exact dimension identity for the Hodge defect module:
`dim_ℚ Alg^p(X) + dim_ℚ Δ^p(X) = dim_ℚ Hdg^p(X)`. -/
theorem hodgeDefect_finrank_add (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    Module.finrank ℚ (algebraicInHodge X p) + Module.finrank ℚ (HodgeDefect X p) =
      Module.finrank ℚ (X.cohomology p).hodgeClasses := by
  rw [add_comm]
  exact Submodule.finrank_quotient_add_finrank (algebraicInHodge X p)

-- === BÖLÜM 2: Simetri Etkisi ve İndirgenemez "Ya Hep Ya Hiç" İkiliği ===

/-- A family of linear symmetries `T_i` on `H^{2p}(X, ℚ)` preserving both `Hdg^p(X)` and
`Alg^p(X)` (e.g., automorphisms `Aut(X)`, monodromy, or algebraic self-correspondences). -/
structure HodgeSymmetryAction (I : Type v) (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Symmetry operators indexed by `I`. -/
  op : I → ((X.cohomology p).carrier →ₗ[ℚ] (X.cohomology p).carrier)
  /-- Each symmetry preserves Hodge classes. -/
  preserves_hodge : ∀ i, ∀ α ∈ (X.cohomology p).hodgeClasses,
    op i α ∈ (X.cohomology p).hodgeClasses
  /-- Each symmetry preserves algebraic cycle classes. -/
  preserves_algebraic : ∀ i, ∀ α ∈ X.algebraicClasses p,
    op i α ∈ X.algebraicClasses p

/-- A `ℚ`-subspace `M ≤ H^{2p}(X, ℚ)` is invariant under the symmetry family `A`. -/
def HodgeSymmetryAction.IsInvariant {I : Type v} {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (A : HodgeSymmetryAction I X p) (M : Submodule ℚ (X.cohomology p).carrier) : Prop :=
  ∀ i, ∀ α ∈ M, A.op i α ∈ M

/-- A nonzero invariant subspace `M ≤ Hdg^p(X)` is **symmetry-irreducible** if its only
`A`-invariant subspaces are `⊥` and `M`. -/
def HodgeSymmetryAction.IsIrreducible {I : Type v} {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (A : HodgeSymmetryAction I X p) (M : Submodule ℚ (X.cohomology p).carrier) : Prop :=
  M ≤ (X.cohomology p).hodgeClasses ∧
    A.IsInvariant M ∧
    M ≠ ⊥ ∧
    ∀ N : Submodule ℚ (X.cohomology p).carrier, N ≤ M → A.IsInvariant N → N = ⊥ ∨ N = M

/-- **Irreducible All-or-Nothing Dichotomy Theorem**:
For ANY symmetry-irreducible subspace `M ≤ Hdg^p(X)`, EITHER every class in `M` is algebraic
(`M ≤ Alg^p(X)`), OR NO nonzero class in `M` is algebraic (`Disjoint M (Alg^p(X))`)! -/
theorem irreducible_summand_all_or_nothing
    {I : Type v} {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (A : HodgeSymmetryAction I X p)
    {M : Submodule ℚ (X.cohomology p).carrier}
    (hM : A.IsIrreducible M) :
    M ≤ X.algebraicClasses p ∨ Disjoint M (X.algebraicClasses p) := by
  have hInv : A.IsInvariant (M ⊓ X.algebraicClasses p) := by
    intro i α ⟨hαM, hαAlg⟩
    exact ⟨hM.2.1 i α hαM, A.preserves_algebraic i α hαAlg⟩
  rcases hM.2.2.2 (M ⊓ X.algebraicClasses p) inf_le_left hInv with hbot | heq
  · right
    exact disjoint_iff.mpr hbot
  · left
    rw [← heq]
    exact inf_le_right

/-- **Single-Witness Algebraicity Lift**:
If `M ≤ Hdg^p(X)` is symmetry-irreducible and contains JUST ONE nonzero algebraic class `α ≠ 0`,
then the **ENTIRE** irreducible subspace `M` consists of algebraic classes (`M ≤ Alg^p(X)`)! -/
theorem algebraic_of_single_nonzero_in_irreducible
    {I : Type v} {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (A : HodgeSymmetryAction I X p)
    {M : Submodule ℚ (X.cohomology p).carrier}
    (hM : A.IsIrreducible M)
    (hWitness : ∃ α ∈ M, α ≠ 0 ∧ α ∈ X.algebraicClasses p) :
    M ≤ X.algebraicClasses p := by
  rcases irreducible_summand_all_or_nothing A hM with hle | hdisj
  · exact hle
  · rcases hWitness with ⟨α, hαM, hα0, hαAlg⟩
    exact absurd ((Submodule.disjoint_def.mp hdisj) α hαM hαAlg) hα0

/-- **Defect Injection & Dimension Lower Bound**:
If `M ≤ Hdg^p(X)` is disjoint from `Alg^p(X)`, then the restriction of the quotient map
`Hdg^p(X) → Δ^p(X)` to `M` is injective, forcing `dim_ℚ M ≤ dim_ℚ Δ^p(X)`! -/
theorem finrank_le_hodgeDefect_of_disjoint
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    {M : Submodule ℚ (X.cohomology p).carrier}
    (hM_hodge : M ≤ (X.cohomology p).hodgeClasses)
    (hdisj : Disjoint M (X.algebraicClasses p)) :
    Module.finrank ℚ M ≤ Module.finrank ℚ (HodgeDefect X p) := by
  let incl : M →ₗ[ℚ] (X.cohomology p).hodgeClasses :=
    LinearMap.codRestrict (X.cohomology p).hodgeClasses M.subtype (fun x ↦ hM_hodge x.property)
  let projM : M →ₗ[ℚ] HodgeDefect X p := (hodgeDefectProj X p).comp incl
  have hinj : Function.Injective projM := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨α, hαM⟩ hker
    rw [LinearMap.mem_ker] at hker
    change (algebraicInHodge X p).mkQ ⟨α, hM_hodge hαM⟩ = 0 at hker
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
    have hαAlg : α ∈ X.algebraicClasses p := hker
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hdisj) α hαM hαAlg
  exact LinearMap.finrank_le_finrank_of_injective hinj

-- === BÖLÜM 3: Dereceli Hodge Halkası Alt-Cebir Üreteç Kriteri ===

/-- **Graded Hodge Ring Generation Criterion**:
Inside any `ℚ`-algebra `R` modeling the Hodge ring `Hdg•(X)` under cup product, if the algebraic
subalgebra `AlgSub : Subalgebra ℚ R` contains a ring-generating set `S` (`Algebra.adjoin ℚ S = ⊤`),
then `AlgSub = ⊤` (every cup-product polynomial of generators is algebraic). -/
theorem hodgeRing_algebraic_of_generators
    {R : Type u} [Ring R] [Algebra ℚ R]
    (AlgSub : Subalgebra ℚ R)
    (S : Set R)
    (hgen : Algebra.adjoin ℚ S = ⊤)
    (halg : S ⊆ (AlgSub : Set R)) :
    AlgSub = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← hgen]
  exact Algebra.adjoin_le halg

-- === BÖLÜM 4: Sıfır-Serbest-Alanlı Resmi Clay Hodge Kusur Modülü Δ^p_Clay(X) ===

/-- Canonical algebraic classes viewed as a `ℚ`-submodule of canonical `Hdg^p(X)`. -/
def clayAlgebraicInHodge {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    Submodule ℚ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses :=
  (canonicalAlgebraicClasses d toSpecC p).comap
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses.subtype

/-- **Zero-Free-Field Clay Hodge Defect Module** `Δ^p_Clay(X) := Hdg^p(X) ⧸ im(cl_p)`. -/
abbrev ClayHodgeDefect {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) : Type _ :=
  (smoothProjective_canonicalPureHodgeStructureEven (d := d)
    (toSpecC := toSpecC) p).hodgeClasses ⧸ clayAlgebraicInHodge d toSpecC p

/-- Canonical quotient projection `Hdg^p(X) →ₗ[ℚ] Δ^p_Clay(X)`. -/
def clayHodgeDefectProj {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses →ₗ[ℚ] ClayHodgeDefect d toSpecC p :=
  (clayAlgebraicInHodge d toSpecC p).mkQ

/-- **Zero-Free-Field Hodge Defect Characterization**:
`SatisfiesClayHodgeConjectureAt d toSpecC p` holds **if and only if** `ClayHodgeDefect d toSpecC p`
is trivial (`Subsingleton`)! -/
theorem satisfiesClayHodgeConjectureAt_iff_clayHodgeDefect_subsingleton {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    SatisfiesClayHodgeConjectureAt d toSpecC p ↔ Subsingleton (ClayHodgeDefect d toSpecC p) := by
  rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq, Submodule.Quotient.subsingleton_iff]
  constructor
  · intro heq
    rw [eq_top_iff]
    intro ⟨α, hα⟩ _
    change α ∈ canonicalAlgebraicClasses d toSpecC p
    rw [heq]
    exact hα
  · intro htop
    refine le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p) ?_
    intro α hα
    have hmem :
        (⟨α, hα⟩ : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecC) p).hodgeClasses) ∈ clayAlgebraicInHodge d toSpecC p := by
      rw [htop]
      trivial
    exact hmem

/-- Exact dimension identity for the zero-free-field Clay Hodge defect module:
`dim_ℚ Alg^p_Clay(X) + dim_ℚ Δ^p_Clay(X) = dim_ℚ Hdg^p_Clay(X)`. -/
theorem clayHodgeDefect_finrank_add {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    Module.finrank ℚ (clayAlgebraicInHodge d toSpecC p) +
        Module.finrank ℚ (ClayHodgeDefect d toSpecC p) =
      Module.finrank ℚ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses := by
  rw [add_comm]
  exact Submodule.finrank_quotient_add_finrank (clayAlgebraicInHodge d toSpecC p)

end HodgeConjecture.Research
