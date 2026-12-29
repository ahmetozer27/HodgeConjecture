/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.ConiveauStarStructureTheory
public import HodgeConjecture.DefectAlgebra.GeometricCorrespondenceInstance
public import HodgeConjecture.Research.ProjProductAllDimClayHodge

/-!
# Phase 44D-2: Geometric Defect Algebra Bridge, Unconditional `e_Ph = 0` Witnesses, and Matrix Benchmark Models

This module connects the full `ConiveauStarAlgebra` structure theory established in
`HodgeConjecture/DefectAlgebra/ConiveauStarStructureTheory.lean` **without adding any new `structure`**
(`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`) directly to the genuine
`geometricConiveauStarAlgebra e` object on the official zero-free-field `ClayMillenniumHodgeConjecture`,
and constructs concrete noncommutative benchmark models:

1. **Section 1 — Geometric Peirce 4-Block, Central/Bridgeable Decomposition & Symmetry Collapse**:
   - `geometric_peirce_fourBlock_and_central_split`: Exact 4-block Peirce dimension identity and
     orthogonal central/bridgeable decomposition `e_Ph = z_Ph + e_br` on `geometricConiveauStarAlgebra e`
     for every smooth projective `X^{2m}` and embedding `e`.
   - `fourfold_clayHodge_of_central_and_bridgeable_zero`: On every irreducible 4-fold,
     `z_Ph = 0 ∧ e_br = 0 → SatisfiesClayHodgeConjecture 4 toSpecX`.
   - `geometric_automorphism_preserves_rightIdeal_left`: Every `End_ℚ(V)` operator preserving the
     subspace `coniveauOnePrimitiveHodge e` preserves `primConiveauRightIdeal e` **from the left**.
   - `geometric_symmetry_amplified_phantom_collapse` &
     `geometric_irreducible_symmetry_phantom_collapse`: Under an irreducible symmetry representation, a
     single nonzero coniveau-1 class forces `e_Ph = 0`, `P = ⊥`, and full Clay Hodge on 4-folds!
2. **Section 2 — Unconditional `e_Ph = 0` Geometric `DefectAlgebra` Witnesses from Phases 43A & 44B**:
   - `geometric_defectAlgebra_zero_of_coniveauOne_eq_top`: On every `2m`-fold with `N^1_sm H^{2m}(X) = ⊤`,
     `e_Ph = 0`, `z_Ph = 0`, `e_br = 0`, `tr(e_Ph) = 0`, `P = ⊥`, `R = ⊤`.
   - `prod_projLine_geometric_phantomIdempotent_eq_zero`: Unconditional `e_Ph = 0` on `B^{2m+1} × ℙ¹`
     for every `m ≥ 1` (`d = 4, 6, 8, ...`) and every `B^{2m+1}`!
   - `dominated_by_prod_projLine_geometric_phantomIdempotent_eq_zero`: Unconditional `e_Ph = 0` on
     every `X^{2(m+1)}` dominated by `B^{2m+1} × ℙ¹`!
   - `fermatQuartic_prod_projLine_sq_defectAlgebra_zero`: On the concrete zero-assumption 4-fold
     `(X_4^2 × ℙ¹) × ℙ¹`, for every embedding `e_Ph = 0, z_Ph = 0, e_br = 0` + Clay Hodge!
3. **Section 3 — Concrete Noncommutative Matrix & Künneth Benchmark Models**:
   - `purePhantomScalarModel` (`ℚ, R = ⊥`): purely central phantom (`z_Ph = 1`, `e_br = 0`).
   - `zeroPhantomScalarModel` (`ℚ, R = ⊤`): zero phantom (`e_Ph = 0`, `P = ⊥`).
   - `matrix2BridgeableModel` (`M_2(ℚ), R = e_11 M_2(ℚ)`): **`z_Ph = 0`, `e_br = e_22 ≠ 0`**,
     exact 4-block Peirce dimensions `4 = 1 + 2·1 + 1`!
   - `matrix2PlusScalarMixedModel` (`M_2(ℚ) × ℚ`): **both `z_Ph ≠ 0` and `e_br ≠ 0` simultaneously**
     (`tr(e_Ph) = 2 = 1 + 1`)!
   - `tensorKillConcreteWitness` (`M_2(ℚ) ⊗ ℚ_0`): **`P = ⊥`, `e_Ph = 0` Künneth collapse** in the
     tensor product of the nonzero-phantom algebra `M_2(ℚ)` with a zero-phantom factor!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Matrix TensorProduct

universe u

-- === SECTION 1: Geometric Peirce 4-Block, Central/Bridgeable Decomposition & Symmetry Collapse ===

section GeometricPeirceAndSymmetry

variable {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]

/-- **GEOMETRIC PEIRCE 4-BLOCK AND CENTRAL/BRIDGEABLE DECOMPOSITION
(`geometric_peirce_fourBlock_and_central_split`)**:
For every smooth projective `2m`-fold `X / Spec ℂ` and embedding `e`,
on `A := geometricConiveauStarAlgebra e`:
1. Exact 4-block dimension identity `dim Hdg = dim(L ⊓ R) + 2·dim(R ⊓ L⊥) + dim P`;
2. `e_Ph = z_Ph + e_br`, `z_Ph * e_br = 0`, `tr(e_Ph) = tr(z_Ph) + tr(e_br)`;
3. `e_Ph = 0 ↔ z_Ph = 0 ∧ e_br = 0`! -/
theorem geometric_peirce_fourBlock_and_central_split (e : ProjectiveEmbedding toSpecX) :
    let A := geometricConiveauStarAlgebra (m := m) e
    Module.finrank ℚ A.hdgSub =
      Module.finrank ℚ A.peirce11 + 2 * Module.finrank ℚ A.peirce12 +
        Module.finrank ℚ A.phantomSector ∧
    A.phantomIdempotent = A.centralPhantomIdempotent + A.bridgeablePhantomIdempotent ∧
    A.centralPhantomIdempotent * A.bridgeablePhantomIdempotent = 0 ∧
    A.hdgTr A.phantomIdempotent =
      A.hdgTr A.centralPhantomIdempotent + A.hdgTr A.bridgeablePhantomIdempotent ∧
    (A.phantomIdempotent = 0 ↔
      A.centralPhantomIdempotent = 0 ∧ A.bridgeablePhantomIdempotent = 0) := by
  intro A
  have hdec := A.central_and_bridgeable_phantom_decomp
  exact ⟨A.peirce_fourBlock_finrank_eq, hdec.2.2.2.2.1.1, hdec.2.2.1.1,
    hdec.2.2.2.2.1.2.1, hdec.2.2.2.2.2.2.2⟩

/-- **OFFICIAL CLAY HODGE ON 4-FOLDS FROM CENTRAL + BRIDGEABLE VANISHING
(`fourfold_clayHodge_of_central_and_bridgeable_zero`)**:
For every irreducible 4-fold `X / Spec ℂ` and embedding `e`, if both `z_Ph = 0` and `e_br = 0`,
then the full official `SatisfiesClayHodgeConjecture 4 toSpecX` holds unconditionally! -/
theorem fourfold_clayHodge_of_central_and_bridgeable_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hz : (geometricConiveauStarAlgebra (m := 2) e).centralPhantomIdempotent = 0)
    (hb : (geometricConiveauStarAlgebra (m := 2) e).bridgeablePhantomIdempotent = 0) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  let A := geometricConiveauStarAlgebra (m := 2) e
  have he0 : A.phantomIdempotent = 0 :=
    A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mpr ⟨hz, hb⟩
  exact fourfold_clayHodge_of_geometric_phantomIdempotent_zero e he0

/-- **GEOMETRIC AUTOMORPHISM LEFT-PRESERVATION LAW**
(`geometric_automorphism_preserves_rightIdeal_left`):
Every operator `u ∈ End_ℚ(P^{2m}(X) ∩ Hdg^m(X))` preserving the subspace `coniveauOnePrimitiveHodge e`
(in particular, the cohomological action of any `X`-automorphism or coniveau-preserving algebraic correspondence)
preserves `rightIdeal` inside `geometricConiveauStarAlgebra e` **from the left**! -/
theorem geometric_automorphism_preserves_rightIdeal_left (e : ProjectiveEmbedding toSpecX)
    (u : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e))
    (hu : ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e, u v ∈ coniveauOnePrimitiveHodge (m := m) e) :
    let A := geometricConiveauStarAlgebra (m := m) e
    ∀ r ∈ A.rightIdeal, (⟨u, trivial⟩ : A.hdgSub) * r ∈ A.rightIdeal := by
  intro A r hr v
  let f : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) := r.val
  exact hu (f v) (hr v)

/-- **GEOMETRIC SYMMETRY-AMPLIFIED PHANTOM COLLAPSE
(`geometric_symmetry_amplified_phantom_collapse`)**:
If a subalgebra of operators `S ≤ End_ℚ(V)` preserving the subspace `coniveauOnePrimitiveHodge e`
generates a right-invertible element in the span `S · R`, then `e_Ph = 0`, `P = ⊥`, and `R = ⊤`! -/
theorem geometric_symmetry_amplified_phantom_collapse (e : ProjectiveEmbedding toSpecX)
    (S : Subalgebra ℚ (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hS : ∀ s ∈ S, ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e,
      (show Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) from s.val) v ∈
        coniveauOnePrimitiveHodge (m := m) e)
    (hUnit : ∃ x ∈ Submodule.span ℚ
      {y : (geometricConiveauStarAlgebra (m := m) e).hdgSub |
        ∃ s ∈ S, ∃ r ∈ (geometricConiveauStarAlgebra (m := m) e).rightIdeal, y = s * r},
      ∃ u : (geometricConiveauStarAlgebra (m := m) e).hdgSub, x * u = 1) :
    let A := geometricConiveauStarAlgebra (m := m) e
    A.phantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧ A.rightIdeal = ⊤ := by
  let A := geometricConiveauStarAlgebra (m := m) e
  exact A.phantom_vanishes_of_leftInvariant_subalg_generates_unit S
    (fun s hs r hr v ↦
      let f : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) := r.val
      hS s hs (f v) (hr v)) hUnit

/-- **SINGLE-CLASS PHANTOM COLLAPSE UNDER AN IRREDUCIBLE SYMMETRY REPRESENTATION
(`geometric_irreducible_symmetry_phantom_collapse`)**:
If a symmetry subalgebra `S ≤ End_ℚ(P^{2m}(X) ∩ Hdg^m(X))` preserves `coniveauOnePrimitiveHodge e`,
acts irreducibly on `V = P^{2m}(X) ∩ Hdg^m(X)`, and `coniveauOnePrimitiveHodge e ≠ ⊥`
(even a single nonzero coniveau-1 primitive Hodge class!):
1. `coniveauOnePrimitiveHodge e = ⊤`;
2. `A.phantomIdempotent = 0`, `A.centralPhantomIdempotent = 0`,
   `A.bridgeablePhantomIdempotent = 0`, `A.phantomSector = ⊥`, `A.rightIdeal = ⊤`! -/
theorem geometric_irreducible_symmetry_phantom_collapse (e : ProjectiveEmbedding toSpecX)
    (S : Subalgebra ℚ (Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e)))
    (hPres : ∀ s ∈ S, ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e,
      s v ∈ coniveauOnePrimitiveHodge (m := m) e)
    (hIrred : ∀ W : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e),
      (∀ s ∈ S, ∀ w ∈ W, s w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNe : coniveauOnePrimitiveHodge (m := m) e ≠ ⊥) :
    let A := geometricConiveauStarAlgebra (m := m) e
    coniveauOnePrimitiveHodge (m := m) e = ⊤ ∧
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.rightIdeal = ⊤ := by
  intro A
  have htop : coniveauOnePrimitiveHodge (m := m) e = ⊤ := by
    rcases hIrred (coniveauOnePrimitiveHodge (m := m) e) hPres with hbot | htop
    · exact absurd hbot hNe
    · exact htop
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v; rw [htop]; trivial
  have hbot := A.phantomSector_eq_bot_iff
  have he0 : A.phantomIdempotent = 0 := hbot.2.2.1.mpr h1R
  have hzb := A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp he0
  exact ⟨htop, he0, hzb.1, hzb.2, hbot.1.mpr he0, hbot.2.2.2.1.mp h1R⟩

end GeometricPeirceAndSymmetry

-- === SECTION 2: Unconditional e_Ph = 0 Geometric DefectAlgebra Witnesses from Phases 43A & 44B ===

section UnconditionalGeometricZeroDefect

/-- **UNIVERSAL `N^1_sm = ⊤ → DefectAlgebra = 0` BRIDGE
(`geometric_defectAlgebra_zero_of_coniveauOne_eq_top`)**:
For **EVERY** smooth projective `2m`-fold `X / Spec ℂ` satisfying
`smoothConiveauSubspace 1 (2 * m) m toSpecX = ⊤` and **EVERY** embedding `e`, all phantom invariants
(`e_Ph, z_Ph, e_br, tr(e_Ph), P`) on `geometricConiveauStarAlgebra e` vanish identically! -/
theorem geometric_defectAlgebra_zero_of_coniveauOne_eq_top {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (hTop : smoothConiveauSubspace 1 (2 * m) m toSpecX = ⊤) :
    let A := geometricConiveauStarAlgebra (m := m) e
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ := by
  intro A
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v
    change v.val ∈ smoothConiveauOneMiddleSubspace m toSpecX
    rw [← smoothConiveauSubspace_one_middle_eq m toSpecX, hTop]
    trivial
  have hbot := A.phantomSector_eq_bot_iff
  have he0 : A.phantomIdempotent = 0 := hbot.2.2.1.mpr h1R
  have hzb := A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp he0
  exact ⟨he0, hzb.1, hzb.2, hbot.1.mpr he0, hbot.2.1.mp he0, hbot.2.2.2.1.mp h1R⟩

/-- **UNCONDITIONAL `e_Ph = 0` THEOREM FOR `B^{2m+1} × ℙ¹` IN ALL EVEN DIMENSIONS
(`prod_projLine_geometric_phantomIdempotent_eq_zero`)**:
For every `m ≥ 1` (`d = 2(m+1) = 4, 6, 8, ...`), every smooth projective `B^{2m+1}`, and every embedding `e`,
`(geometricConiveauStarAlgebra (m := m + 1) e).phantomIdempotent = 0`! -/
theorem prod_projLine_geometric_phantomIdempotent_eq_zero {B : Scheme.{u}} {m : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m + 1) toSpecB] [IsProjectiveOverSpecC toSpecB]
    (e : ProjectiveEmbedding (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))) :
    let A := geometricConiveauStarAlgebra (m := m + 1) e
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ :=
  geometric_defectAlgebra_zero_of_coniveauOne_eq_top (m := m + 1) e
    (prod_projLine_coniveauOne_eq_top toSpecB)

/-- **UNCONDITIONAL `e_Ph = 0` FOR EVERY DOMINATED `2(m+1)`-FOLD
(`dominated_by_prod_projLine_geometric_phantomIdempotent_eq_zero`)**:
For every `m ≥ 1`, EVERY `X^{2(m+1)}` admitting a morphism from `B^{2m+1} × ℙ¹` with
`h_*(1) = deg • 1` (`deg ≠ 0`), and every embedding `e`, `geometricConiveauStarAlgebra (m := m + 1) e`
has zero phantom! -/
theorem dominated_by_prod_projLine_geometric_phantomIdempotent_eq_zero {B X : Scheme.{u}} {m : ℕ}
    {toSpecB : B ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m + 1) toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension (2 * (m + 1)) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} 1) ⟶ X)
    (hh : h ≫ toSpecX = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (e : ProjectiveEmbedding toSpecX) :
    let A := geometricConiveauStarAlgebra (m := m + 1) e
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ :=
  geometric_defectAlgebra_zero_of_coniveauOne_eq_top (m := m + 1) e
    (dominated_by_prod_projLine_coniveauOne_eq_top h hh deg hdeg hdom)

/-- **CONCRETE ZERO-ASSUMPTION DEFECT ALGEBRA VANISHING WITNESS FOR `(X_4^2 × ℙ¹) × ℙ¹`
(`fermatQuartic_prod_projLine_sq_defectAlgebra_zero`)**:
For the concrete non-rational 4-fold `(X_4^2 × ℙ¹) × ℙ¹`, there exists at least one projective embedding,
and for **EVERY** embedding `e`, `e_Ph = 0, z_Ph = 0, e_br = 0, tr(e_Ph) = 0, P = ⊥` and the full
official `SatisfiesClayHodgeConjecture 4` hold unconditionally! -/
theorem fermatQuartic_prod_projLine_sq_defectAlgebra_zero :
    let toSpecB := fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1)
    let toSpecW := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
    let _ : SmoothOfRelativeDimension (2 * 2) toSpecW :=
      (inferInstance : SmoothOfRelativeDimension 4 toSpecW)
    Nonempty (ProjectiveEmbedding toSpecW) ∧
    SatisfiesClayHodgeConjecture 4 toSpecW ∧
    ∀ e : ProjectiveEmbedding toSpecW,
      let A := geometricConiveauStarAlgebra (m := 2) e
      A.phantomIdempotent = 0 ∧
      A.centralPhantomIdempotent = 0 ∧
      A.bridgeablePhantomIdempotent = 0 ∧
      A.phantomSector = ⊥ ∧
      A.hdgTr A.phantomIdempotent = 0 := by
  intro toSpecB toSpecW _
  let _ : SmoothOfRelativeDimension (2 * 1 + 1) toSpecB :=
    (inferInstance : SmoothOfRelativeDimension 3 toSpecB)
  refine ⟨IsProjectiveOverSpecC.exists_closedImmersion (toSpecC := toSpecW),
    fermatQuartic_prod_projLine_sq_clayHodge.{u}, fun e ↦ ?_⟩
  have hcon : smoothConiveauSubspace 1 (2 * 2) 2 toSpecW = ⊤ :=
    prod_projLine_coniveauOne_eq_top (m := 1) toSpecB
  have h := geometric_defectAlgebra_zero_of_coniveauOne_eq_top (m := 2) e hcon
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end UnconditionalGeometricZeroDefect

-- === SECTION 3: Concrete Noncommutative Matrix & Künneth Benchmark Models ===

section ConcreteBenchmarkModels

/-- Salt-merkezî hayalet skaler modeli: `ℚ`, `star = id`, `tr = id`, `R = ⊥` (`z_Ph = 1`). -/
def purePhantomScalarModel : ConiveauStarAlgebra.{0} where
  carrier := ℚ
  starOp := LinearMap.id
  star_one := rfl
  star_mul := fun x y ↦ mul_comm x y
  star_involutive := fun _ ↦ rfl
  tr := LinearMap.id
  tr_mul_comm := fun x y ↦ mul_comm x y
  tr_star := fun _ ↦ rfl
  hdgSub := ⊤
  hdg_star_closed := fun _ ↦ trivial
  tr_pos_def := fun {_} _ hne ↦ mul_self_pos.mpr hne
  rightIdeal := ⊥
  rightIdeal_mul_right := fun {r} a hr ↦ by
    rw [Submodule.mem_bot] at hr ⊢; rw [hr, zero_mul]

/-- Zero-phantom scalar model: `ℚ`, `star = id`, `tr = id`, `R = ⊤` (`e_Ph = 0, P = ⊥`). -/
def zeroPhantomScalarModel : ConiveauStarAlgebra.{0} where
  carrier := ℚ
  starOp := LinearMap.id
  star_one := rfl
  star_mul := fun x y ↦ mul_comm x y
  star_involutive := fun _ ↦ rfl
  tr := LinearMap.id
  tr_mul_comm := fun x y ↦ mul_comm x y
  tr_star := fun _ ↦ rfl
  hdgSub := ⊤
  hdg_star_closed := fun _ ↦ trivial
  tr_pos_def := fun {_} _ hne ↦ mul_self_pos.mpr hne
  rightIdeal := ⊤
  rightIdeal_mul_right := fun _ _ ↦ trivial

/-- **PURE-CENTRAL PHANTOM SCALAR MODEL VERIFICATION (`purePhantomScalarModel_props`)**:
`e_Ph = 1 ≠ 0`, `z_Ph = 1 ≠ 0`, `e_br = 0`, `tr(e_Ph) = 1`, `P ≠ ⊥`! -/
theorem purePhantomScalarModel_props :
    let A := purePhantomScalarModel
    A.phantomIdempotent = 1 ∧
    A.centralPhantomIdempotent = 1 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.hdgTr A.phantomIdempotent = 1 ∧
    A.phantomSector ≠ ⊥ := by
  intro A
  have hc0 : A.coniveauIdempotent = 0 := by
    have h := A.phantomIdempotent_properties.2.2.2.2.1
    change A.coniveauIdempotent ∈ (⊥ : Submodule ℚ A.hdgSub) at h
    exact (Submodule.mem_bot ℚ).mp h
  have hp1 : A.phantomIdempotent = 1 := by
    have h := A.coniveauIdempotent_add_phantomIdempotent
    rwa [hc0, zero_add] at h
  have hJ_bot : A.twoSidedConiveauIdeal = ⊥ := by
    apply le_antisymm _ bot_le
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, r, hr, rfl⟩
    change r ∈ (⊥ : Submodule ℚ A.hdgSub) at hr
    rw [(Submodule.mem_bot ℚ).mp hr, mul_zero]; rfl
  have hzc0 : A.centralConiveauIdempotent = 0 := by
    have h : A.centralConiveauIdempotent ∈ A.twoSidedConiveauIdeal :=
      (A.rightIdealProj_spec A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right).2.2.1
    rw [hJ_bot, Submodule.mem_bot] at h
    exact h
  have hzP1 : A.centralPhantomIdempotent = 1 := by
    change 1 - A.centralConiveauIdempotent = 1
    rw [hzc0, sub_zero]
  have heBr0 : A.bridgeablePhantomIdempotent = 0 := by
    change A.phantomIdempotent - A.centralPhantomIdempotent = 0
    rw [hp1, hzP1, sub_self]
  have htr1 : A.hdgTr A.phantomIdempotent = 1 := by rw [hp1]; rfl
  have hPne : A.phantomSector ≠ ⊥ := by
    intro hbot
    have h0 := A.phantomSector_eq_bot_iff.1.mp hbot
    rw [hp1] at h0
    have h10 : (1 : ℚ) = 0 := congrArg Subtype.val h0
    norm_num at h10
  exact ⟨hp1, hzP1, heBr0, htr1, hPne⟩

/-- **ZERO-PHANTOM SCALAR MODEL VERIFICATION (`zeroPhantomScalarModel_props`)**:
`e_Ph = 0`, `z_Ph = 0`, `e_br = 0`, `tr(e_Ph) = 0`, `P = ⊥`! -/
theorem zeroPhantomScalarModel_props :
    let A := zeroPhantomScalarModel
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.phantomSector = ⊥ := by
  intro A
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := trivial
  have hbot := A.phantomSector_eq_bot_iff
  have he0 : A.phantomIdempotent = 0 := hbot.2.2.1.mpr h1R
  have hzb := A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp he0
  exact ⟨he0, hzb.1, hzb.2, hbot.2.1.mp he0, hbot.1.mpr he0⟩

/-- **NONCOMMUTATIVE BRIDGEABLE `M_2(ℚ)` MODEL (`matrix2BridgeableModel`)**:
Transpose involution, matrix trace, and single-row right ideal `R = e_11 M_2(ℚ)`
(`M 1 0 = 0 ∧ M 1 1 = 0`) on `M_2(ℚ)`. In this model, `e_Ph = e_22 ≠ 0` yet `z_Ph = 0`, `e_br = e_22 ≠ 0`! -/
def matrix2BridgeableModel : ConiveauStarAlgebra.{0} where
  carrier := Matrix (Fin 2) (Fin 2) ℚ
  finiteDim := Module.Finite.of_injective
    (show Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] (Fin 2 → Fin 2 → ℚ) from
      { toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
    (fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  starOp :=
    { toFun := fun M ↦ Mᵀ
      map_add' := fun M N ↦ Matrix.transpose_add M N
      map_smul' := fun q M ↦ Matrix.transpose_smul q M }
  star_one := Matrix.transpose_one
  star_mul := fun M N ↦ Matrix.transpose_mul M N
  star_involutive := fun M ↦ Matrix.transpose_transpose M
  tr :=
    { toFun := fun M ↦ Matrix.trace M
      map_add' := fun M N ↦ Matrix.trace_add M N
      map_smul' := fun q M ↦ Matrix.trace_smul q M }
  tr_mul_comm := fun M N ↦ Matrix.trace_mul_comm M N
  tr_star := fun M ↦ Matrix.trace_transpose M
  hdgSub := ⊤
  hdg_star_closed := fun _ ↦ trivial
  tr_pos_def := fun {M} _ hne ↦ by
    change 0 < Matrix.trace (Mᵀ * M)
    have hcalc : Matrix.trace (Mᵀ * M) =
        M 0 0 * M 0 0 + M 1 0 * M 1 0 + M 0 1 * M 0 1 + M 1 1 * M 1 1 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hcalc]
    have h00 : 0 ≤ M 0 0 * M 0 0 := mul_self_nonneg _
    have h10 : 0 ≤ M 1 0 * M 1 0 := mul_self_nonneg _
    have h01 : 0 ≤ M 0 1 * M 0 1 := mul_self_nonneg _
    have h11 : 0 ≤ M 1 1 * M 1 1 := mul_self_nonneg _
    have hex : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i j; fin_cases i <;> fin_cases j <;> simp [hall]
    rcases hex with h | h | h | h <;> linarith [mul_self_pos.mpr h]
  rightIdeal :=
    { carrier := {M | M.val 1 0 = 0 ∧ M.val 1 1 = 0}
      add_mem' := fun {M N} hM hN ↦
        ⟨by change M.val 1 0 + N.val 1 0 = 0; rw [hM.1, hN.1, add_zero],
         by change M.val 1 1 + N.val 1 1 = 0; rw [hM.2, hN.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q {M} hM ↦
        ⟨by change q * M.val 1 0 = 0; rw [hM.1, mul_zero],
         by change q * M.val 1 1 = 0; rw [hM.2, mul_zero]⟩ }
  rightIdeal_mul_right := fun {M} N hM ↦ by
    refine ⟨?_, ?_⟩
    · change (M.val * N.val) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2]; ring
    · change (M.val * N.val) 1 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2]; ring

/-- Standard matrix units `E_{ij}` on `M_2(ℚ)`. -/
def stdMatE (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℚ) else 0

/-- Auxiliary matrix units `E_{ij}` (in `matrix2BridgeableModel.hdgSub`). -/
def matE (i j : Fin 2) : matrix2BridgeableModel.hdgSub :=
  ⟨stdMatE i j, trivial⟩

/-- **NONCOMMUTATIVE `M_2(ℚ)` BRIDGEABLE PHANTOM & PEIRCE `4 = 1 + 2·1 + 1` THEOREM
(`matrix2BridgeableModel_exact_structure`)**:
On `matrix2BridgeableModel`:
1. `e_Ph = E_{11} ≠ 0`, `tr(e_Ph) = 1`;
2. **`z_Ph = 0`** (central phantom ZERO) and **`e_br = E_{11} ≠ 0`** (100% bridgeable);
3. Exact 4-block Peirce dimensions:
   `dim(Hdg) = 4`, `dim(B₁₁) = 1`, `dim(B₁₂) = 1`, `dim(B₂₁) = 1`, `dim(P) = 1`! -/
theorem matrix2BridgeableModel_exact_structure :
    let A := matrix2BridgeableModel
    A.phantomIdempotent = matE 1 1 ∧
    A.phantomIdempotent ≠ 0 ∧
    A.hdgTr A.phantomIdempotent = 1 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = matE 1 1 ∧
    A.bridgeablePhantomIdempotent ≠ 0 ∧
    A.phantomSector ≠ ⊥ ∧
    Module.finrank ℚ A.hdgSub = 4 ∧
    Module.finrank ℚ A.peirce11 = 1 ∧
    Module.finrank ℚ A.peirce12 = 1 ∧
    Module.finrank ℚ A.peirce21 = 1 ∧
    Module.finrank ℚ A.phantomSector = 1 := by
  intro A
  -- 1. Identify `e_con = E_{00}` and `e_Ph = E_{11}`:
  have hsum : matE 0 0 + matE 1 1 = (1 : A.hdgSub) := by
    apply Subtype.ext
    change stdMatE 0 0 + stdMatE 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ)
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [stdMatE, Matrix.add_apply]
  have hc_R : matE 0 0 ∈ A.rightIdeal := ⟨by simp [matE, stdMatE], by simp [matE, stdMatE]⟩
  have hp_P : matE 1 1 ∈ A.phantomSector := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
    rw [A.starInner_add_left]
    let Ml : Matrix (Fin 2) (Fin 2) ℚ := l.val
    let Mr : Matrix (Fin 2) (Fin 2) ℚ := r.val
    let M11 : Matrix (Fin 2) (Fin 2) ℚ := stdMatE 1 1
    have hl' : Ml 0 1 = 0 ∧ Ml 1 1 = 0 := by
      have h := (A.mem_leftIdeal_iff l).mp hl
      exact ⟨h.1, h.2⟩
    have hr' : Mr 1 0 = 0 ∧ Mr 1 1 = 0 := ⟨hr.1, hr.2⟩
    have h1 : A.starInner l (matE 1 1) = 0 := by
      change Matrix.trace (Mlᵀ * M11) = 0
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, M11, stdMatE, hl'.2]
    have h2 : A.starInner r (matE 1 1) = 0 := by
      change Matrix.trace (Mrᵀ * M11) = 0
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, M11, stdMatE, hr'.2]
    rw [h1, h2, add_zero]
  have hp_eq : A.phantomIdempotent = matE 1 1 := by
    have hdisj := (A.isCompl_starOrtho A.coniveauSum).disjoint
    have hdiff : A.coniveauIdempotent - matE 0 0 = -(A.phantomIdempotent - matE 1 1) := by
      have h1 := A.coniveauIdempotent_add_phantomIdempotent
      have h2 := congrArg₂ (· - ·) h1 hsum
      simp only [sub_self] at h2
      have h3 : (A.coniveauIdempotent - matE 0 0) + (A.phantomIdempotent - matE 1 1) = 0 := by
        rw [← h2]; abel
      exact eq_neg_of_add_eq_zero_left h3
    have hC : A.coniveauIdempotent - matE 0 0 ∈ A.coniveauSum :=
      Submodule.sub_mem _ A.coniveauIdempotent_mem_coniveauSum (Submodule.mem_sup_right hc_R)
    have hP : A.coniveauIdempotent - matE 0 0 ∈ A.phantomSector := by
      rw [hdiff]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ A.phantomIdempotent_mem_phantomSector hp_P)
    have h0 := (Submodule.disjoint_def.mp hdisj) _ hC hP
    rw [h0] at hdiff
    exact sub_eq_zero.mp (neg_eq_zero.mp hdiff.symm)
  have he11_ne : matE 1 1 ≠ 0 := fun h0 ↦ by
    have h : (show Matrix (Fin 2) (Fin 2) ℚ from (matE 1 1).val) 1 1 = 0 := by rw [h0]; rfl
    simp [matE, stdMatE] at h
  have htr1 : A.hdgTr A.phantomIdempotent = 1 := by
    rw [hp_eq]
    change Matrix.trace (stdMatE 1 1) = 1
    simp [Matrix.trace, stdMatE]
  -- 2. Show `1 ∈ J` (`1 = 1 * E_{00} + E_{10} * E_{01}`), hence `z_Ph = 0` and `e_br = E_{11}`!
  have h1J : (1 : A.hdgSub) ∈ A.twoSidedConiveauIdeal := by
    have h01_R : matE 0 1 ∈ A.rightIdeal := ⟨by simp [matE, stdMatE], by simp [matE, stdMatE]⟩
    have hmul : matE 1 0 * matE 0 1 = matE 1 1 := by
      apply Subtype.ext
      change stdMatE 1 0 * stdMatE 0 1 = stdMatE 1 1
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [stdMatE, Matrix.mul_apply]
    have ht1 : matE 0 0 ∈ A.twoSidedConiveauIdeal := A.rightIdeal_le_twoSidedConiveauIdeal hc_R
    have ht2 : matE 1 1 ∈ A.twoSidedConiveauIdeal := by
      rw [← hmul]
      exact Submodule.subset_span ⟨matE 1 0, matE 0 1, h01_R, rfl⟩
    rw [← hsum]
    exact Submodule.add_mem _ ht1 ht2
  have hzP0 : A.centralPhantomIdempotent = 0 :=
    A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.1.mpr h1J
  have heBr_eq : A.bridgeablePhantomIdempotent = matE 1 1 := by
    change A.phantomIdempotent - A.centralPhantomIdempotent = matE 1 1
    rw [hp_eq, hzP0, sub_zero]
  have hPne : A.phantomSector ≠ ⊥ := fun hbot ↦
    he11_ne (hp_eq ▸ A.phantomSector_eq_bot_iff.1.mp hbot)
  -- 3. Exact 4-block Peirce dimensions (`4 = 1 + 1 + 1 + 1`):
  have hdim_Hdg : Module.finrank ℚ A.hdgSub = 4 := by
    let eLin : A.hdgSub ≃ₗ[ℚ] (Fin 2 × Fin 2 → ℚ) :=
      { toFun := fun M p ↦ M.val p.1 p.2
        invFun := fun f ↦ ⟨Matrix.of fun i j ↦ f (i, j), trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun M ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
        right_inv := fun f ↦ funext fun ⟨_, _⟩ ↦ rfl }
    rw [eLin.finrank_eq, Module.finrank_fintype_fun_eq_card]
    decide
  have hcon_eq : A.coniveauIdempotent = matE 0 0 := by
    have h1 := A.coniveauIdempotent_add_phantomIdempotent
    rw [hp_eq] at h1
    have h2 := congrArg₂ (· - ·) h1 hsum
    simp only [sub_self] at h2
    have h3 : A.coniveauIdempotent - matE 0 0 = 0 := by
      calc A.coniveauIdempotent - matE 0 0
          = (A.coniveauIdempotent + matE 1 1) - (matE 0 0 + matE 1 1) := by abel
        _ = 0 := h2
    exact sub_eq_zero.mp h3
  have hchar := A.peirce_fourBlock_characterization
  have hspan_block : ∀ (i j : Fin 2) (W : Submodule ℚ A.hdgSub),
      (∀ x : A.hdgSub, x ∈ W ↔ ∃ a : A.hdgSub, x = matE i i * a * matE j j) →
      Module.finrank ℚ W = 1 := by
    intro i j W hW
    have hEq : W = Submodule.span ℚ {matE i j} := by
      ext x
      rw [hW x, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        let M : Matrix (Fin 2) (Fin 2) ℚ := a.val
        refine ⟨M i j, ?_⟩
        apply Subtype.ext
        change (M i j) • stdMatE i j = stdMatE i i * M * stdMatE j j
        apply Matrix.ext; intro r c
        fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
          simp [stdMatE, Matrix.smul_apply, Matrix.mul_apply]
      · rintro ⟨q, rfl⟩
        refine ⟨q • matE i j, ?_⟩
        apply Subtype.ext
        change q • stdMatE i j = stdMatE i i * (q • stdMatE i j) * stdMatE j j
        apply Matrix.ext; intro r c
        fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
          simp [stdMatE, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hne : matE i j ≠ 0 := fun h0 ↦ by
      have h : (show Matrix (Fin 2) (Fin 2) ℚ from (matE i j).val) i j = 0 := by rw [h0]; rfl
      simp [matE, stdMatE] at h
    rw [hEq, finrank_span_singleton hne]
  have hdim11 : Module.finrank ℚ A.peirce11 = 1 :=
    hspan_block 0 0 A.peirce11 (fun x ↦ by simpa only [hcon_eq] using hchar.1 x)
  have hdim12 : Module.finrank ℚ A.peirce12 = 1 :=
    hspan_block 0 1 A.peirce12 (fun x ↦ by simpa only [hcon_eq, hp_eq] using hchar.2.1 x)
  have hdim21 : Module.finrank ℚ A.peirce21 = 1 :=
    hspan_block 1 0 A.peirce21 (fun x ↦ by simpa only [hcon_eq, hp_eq] using hchar.2.2.1 x)
  have hdim22 : Module.finrank ℚ A.phantomSector = 1 :=
    hspan_block 1 1 A.peirce22 (fun x ↦ by simpa only [hp_eq] using hchar.2.2.2 x)
  exact ⟨hp_eq, hp_eq ▸ he11_ne, htr1, hzP0, heBr_eq, heBr_eq ▸ he11_ne, hPne,
    hdim_Hdg, hdim11, hdim12, hdim21, hdim22⟩

/-- **MIXED CENTRAL + BRIDGEABLE MODEL (`matrix2PlusScalarMixedModel`)**:
The product algebra `M_2(ℚ) × ℚ` simultaneously exhibits **both `z_Ph ≠ 0` and `e_br ≠ 0`**! -/
def matrix2PlusScalarMixedModel : ConiveauStarAlgebra.{0} :=
  ConiveauStarAlgebra.prod matrix2BridgeableModel purePhantomScalarModel

/-- **SIMULTANEOUS NONZERO CENTRAL AND BRIDGEABLE PHANTOM WITNESS
(`matrix2PlusScalarMixedModel_both_nonzero`)**:
On `matrix2PlusScalarMixedModel`:
1. `z_Ph ≠ 0` (`tr(z_Ph) = 1`),
2. `e_br ≠ 0` (`tr(e_br) = 1`),
3. `tr(e_Ph) = 2 = 1 + 1` (`e_Ph` is neither purely central nor purely bridgeable)! -/
theorem matrix2PlusScalarMixedModel_both_nonzero :
    let M := matrix2PlusScalarMixedModel
    M.centralPhantomIdempotent ≠ 0 ∧
    M.bridgeablePhantomIdempotent ≠ 0 ∧
    M.hdgTr M.centralPhantomIdempotent = 1 ∧
    M.hdgTr M.bridgeablePhantomIdempotent = 1 ∧
    M.hdgTr M.phantomIdempotent = 2 := by
  intro M
  have hP := ConiveauStarAlgebra.prod_phantom_iff matrix2BridgeableModel purePhantomScalarModel
  have hM2 := matrix2BridgeableModel_exact_structure
  have hQ := purePhantomScalarModel_props
  have htr_ePh : M.hdgTr M.phantomIdempotent = 2 := by
    have h : M.hdgTr M.phantomIdempotent =
        matrix2BridgeableModel.hdgTr matrix2BridgeableModel.phantomIdempotent +
          purePhantomScalarModel.hdgTr purePhantomScalarModel.phantomIdempotent := hP.2.1
    rw [hM2.2.2.1, hQ.2.2.2.1] at h
    linarith
  -- Identify `z_con = (1, 0)` and `z_Ph = (0, 1)` on `M_2(ℚ) × ℚ`:
  let zCon : M.hdgSub := ⟨(1, 0), ⟨trivial, trivial⟩⟩
  let zPh : M.hdgSub := ⟨(0, 1), ⟨trivial, trivial⟩⟩
  have hzCon_star : M.hdgStar zCon = zCon :=
    Subtype.ext (Prod.ext Matrix.transpose_one rfl)
  have hzCon_sq : zCon * zCon = zCon :=
    Subtype.ext (Prod.ext (one_mul 1) (zero_mul 0))
  have hzCon_J : zCon ∈ M.twoSidedConiveauIdeal := by
    let e00 : M.hdgSub := ⟨((matE 0 0).val, 0), ⟨trivial, trivial⟩⟩
    let e01 : M.hdgSub := ⟨((matE 0 1).val, 0), ⟨trivial, trivial⟩⟩
    let e10 : M.hdgSub := ⟨((matE 1 0).val, 0), ⟨trivial, trivial⟩⟩
    have h00_R : e00 ∈ M.rightIdeal :=
      ⟨⟨by change (stdMatE 0 0) 1 0 = 0; simp [stdMatE],
        by change (stdMatE 0 0) 1 1 = 0; simp [stdMatE]⟩, rfl⟩
    have h01_R : e01 ∈ M.rightIdeal :=
      ⟨⟨by change (stdMatE 0 1) 1 0 = 0; simp [stdMatE],
        by change (stdMatE 0 1) 1 1 = 0; simp [stdMatE]⟩, rfl⟩
    have hsum : e00 + e10 * e01 = zCon := by
      apply Subtype.ext; apply Prod.ext
      · change stdMatE 0 0 + stdMatE 1 0 * stdMatE 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ)
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [stdMatE, Matrix.add_apply, Matrix.mul_apply]
      · change (0 : ℚ) + 0 * 0 = 0; ring
    rw [← hsum]
    exact Submodule.add_mem _ (M.rightIdeal_le_twoSidedConiveauIdeal h00_R)
      (Submodule.subset_span ⟨e10, e01, h01_R, rfl⟩)
  have hJ_snd_zero : ∀ x ∈ M.twoSidedConiveauIdeal, x.val.2 = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ y.val.2 = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, r, hr, rfl⟩
      have hr2 : r.val.2 = 0 := congrArg Subtype.val ((Submodule.mem_bot ℚ).mp hr.2)
      change a.val.2 * r.val.2 = 0
      rw [hr2, mul_zero]
    · rfl
    · intro u v _ _ hu hv; change u.val.2 + v.val.2 = 0; rw [hu, hv, add_zero]
    · intro q u _ hu
      exact mul_eq_zero_of_right q (show (u.val.2 : ℚ) = 0 from hu)
  have hJ_char : ∀ x : M.hdgSub, x ∈ M.twoSidedConiveauIdeal ↔ ∃ a : M.hdgSub, x = zCon * a := by
    intro x
    constructor
    · intro hx
      refine ⟨x, Subtype.ext (Prod.ext (one_mul _).symm ?_)⟩
      change x.val.2 = 0 * x.val.2
      rw [zero_mul, hJ_snd_zero x hx]
    · rintro ⟨a, rfl⟩; exact M.twoSidedConiveauIdeal_mul_right a hzCon_J
  have hzCon_eq : M.centralConiveauIdempotent = zCon :=
    ((M.rightIdealProj_spec M.twoSidedConiveauIdeal
      M.twoSidedConiveauIdeal_mul_right).2.2.2.2.2.2 zCon hzCon_star hzCon_sq hJ_char).symm
  have hzPh_eq : M.centralPhantomIdempotent = zPh := by
    change 1 - M.centralConiveauIdempotent = zPh
    rw [hzCon_eq]
    apply Subtype.ext; apply Prod.ext
    · change (1 : Matrix (Fin 2) (Fin 2) ℚ) - 1 = 0; simp
    · change (1 : ℚ) - 0 = 1; norm_num
  have htr_zPh : M.hdgTr M.centralPhantomIdempotent = 1 := by
    rw [hzPh_eq]
    change Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℚ) + (1 : ℚ) = 1
    simp
  have htr_eBr : M.hdgTr M.bridgeablePhantomIdempotent = 1 := by
    have hadd := M.central_and_bridgeable_phantom_decomp.2.2.2.2.1.2.1
    linarith
  have hzPh_ne : M.centralPhantomIdempotent ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at htr_zPh; norm_num at htr_zPh
  have heBr_ne : M.bridgeablePhantomIdempotent ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at htr_eBr; norm_num at htr_eBr
  exact ⟨hzPh_ne, heBr_ne, htr_zPh, htr_eBr, htr_ePh⟩

/-- **CONCRETE KÜNNETH TENSOR COLLAPSE WITNESS (`tensorKillConcreteWitness`)**:
In the Künneth tensor product of `M_2(ℚ)` (nonzero phantom, `tr(e_Ph) = 1`) and `ℚ_0` (zero phantom),
the phantom sector collapses completely: `P(M_2 ⊗ ℚ_0) = ⊥`, `e_Ph = 0`, `tr(e_Ph) = 0`! -/
theorem tensorKillConcreteWitness :
    let T := ConiveauStarAlgebra.tensorProd matrix2BridgeableModel zeroPhantomScalarModel
    matrix2BridgeableModel.phantomSector ≠ ⊥ ∧
    zeroPhantomScalarModel.phantomSector = ⊥ ∧
    T.phantomSector = ⊥ ∧
    T.phantomIdempotent = 0 ∧
    T.hdgTr T.phantomIdempotent = 0 := by
  intro T
  have hM2 := matrix2BridgeableModel_exact_structure
  have hZ := zeroPhantomScalarModel_props
  have hT_bot : T.phantomSector = ⊥ :=
    (ConiveauStarAlgebra.tensorProd_phantom_iff matrix2BridgeableModel
      zeroPhantomScalarModel).mpr (Or.inr hZ.2.2.2.2)
  have hT_e0 : T.phantomIdempotent = 0 := T.phantomSector_eq_bot_iff.1.mp hT_bot
  have hT_tr0 : T.hdgTr T.phantomIdempotent = 0 := T.phantomSector_eq_bot_iff.2.1.mp hT_e0
  exact ⟨hM2.2.2.2.2.2.2.1, hZ.2.2.2.2, hT_bot, hT_e0, hT_tr0⟩

end ConcreteBenchmarkModels

end HodgeConjecture.DefectAlgebra
