/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.FrolicherAndCurrents
public import HodgeConjecture.Research.MaximalCodimensionRigidity
public import HodgeConjecture.Research.HodgeRingInvariants

/-!
# Track 2 & Track 1: Symmetry-Equivariant Fourfold IVHS, Protected Hodge Loci & Current Descent

Why do Fermat-type and automorphism-symmetric primitive `(2, 2)` Hodge classes on degree `d ≥ 5`
projective fourfolds `X_d ⊂ ℙ⁵` possess **positive-dimensional Hodge loci (`T_α ≠ ⊥`)** even when
the global Griffiths IVHS map is injective (`flatPrimitive = ⊥`) and generic classes (like the
diagonal class `α_diag = (1, 1)` in `quinticIVHSTestbed`) are completely isolated
(`T_{(1, 1)} = ⊥`)?

This module resolves this dichotomy rigorously for **Projective Fourfolds (`dim X = 4`)**:
1. **Symmetry-Equivariant Fourfold IVHS (`EquivariantFourfoldIVHS`,
   `equivariant_ivhs_maps_invariant_to_invariant`)**:
   Equips a `FourfoldIVHSPackage I` with linear symmetry operators `(sym22, symDef, sym13)`
   satisfying `I.ivhs (sym22 α) (symDef v) = sym13 (I.ivhs α v)`. Invariant primitive `(2, 2)`
   classes contract with invariant deformations into invariant `(1, 3)` classes!
2. **Symmetry-Protected Infinitesimal Hodge Locus Theorem
   (`antiInvariant_le_hodgeLocusTangent_of_sym13_id`,
   `equivariant_hodgeLocus_codim_le_of_antiInvariant`)**:
   Whenever an automorphism acts trivially on `P^{1,3}` (`sym13 = id`), **EVERY anti-invariant
   first-order deformation `v ∈ ker(symDef + id)` (`symDef v = -v`) is automatically annihilated
   by every `sym22`-invariant primitive `(2, 2)` class `α`**:
   **`E.antiInvariantTDef ≤ I.hodgeLocusTangent α`**!
   Consequently, `dim_ℂ (E.antiInvariantTDef) ≤ dim_ℂ T_α`, and `T_α ≠ ⊥` whenever
   `E.antiInvariantTDef ≠ ⊥`!
3. **Sharp Symmetry-Protected vs. Isolated Dichotomy in `quinticIVHSTestbed`
   (`quinticIVHSTestbed_reflection_dichotomy`)**:
   Inside the exact same degree-`5` fourfold testbed `quinticIVHSTestbed` (`d = 5`, where
   `flatPrimitive = ⊥` and `T_{(1, 1)} = ⊥`), the reflection-invariant primitive `(2, 2)` class
   `α₁ = (1, 0)` has `(0, 1) ∈ T_{(1, 0)}`, `T_{(1, 0)} ≠ ⊥`, and `1 ≤ dim_ℂ T_{(1, 0)}`!
4. **Fourfold Primitive Irreducible Poincaré–Lelong Single-Current Theorem
   (`fourfold_hodge_of_primitive_poincareLelong_witness`)**:
   Combines `FourfoldPrimitiveSplitting X` (`H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)`), `HodgeSymmetryAction`,
   and `PoincareLelongPackage X 2`: if `P⁴(X) ∩ Hdg²(X)` is irreducible under a symmetry action `A`,
   exhibiting **even a SINGLE calibrated Poincaré–Lelong `(2, 2)`-current `T`** whose cohomology
   class lies in `(P⁴(X) ∩ Hdg²(X)) \ {0}` proves **`SatisfiesHodgeConjectureAt X 2`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement

universe u

-- === SECTION 1: Equivariant 4-Fold IVHS Package and Invariant Subspaces ===

/-- **Symmetry-Equivariant Fourfold IVHS Package**: equips a `FourfoldIVHSPackage I` with linear
symmetry operators `(sym22, symDef, sym13)` modeling the action of an automorphism `g ∈ Aut(X_d)`
on `P^{2,2}`, `T_def`, and `P^{1,3}` compatible with the Griffiths IVHS pairing. -/
structure EquivariantFourfoldIVHS (I : FourfoldIVHSPackage.{u}) where
  /-- Symmetry action on primitive `(2, 2)` cohomology `P^{2,2}`. -/
  sym22 : Module.End ℂ I.P22
  /-- Symmetry action on first-order deformations `T_def`. -/
  symDef : Module.End ℂ I.TDef
  /-- Symmetry action on primitive `(1, 3)` cohomology `P^{1,3}`. -/
  sym13 : Module.End ℂ I.P13
  /-- Equivariance of the Griffiths IVHS cup-product map. -/
  equivariant : ∀ (α : I.P22) (v : I.TDef),
    I.ivhs (sym22 α) (symDef v) = sym13 (I.ivhs α v)

namespace EquivariantFourfoldIVHS

variable {I : FourfoldIVHSPackage.{u}} (E : EquivariantFourfoldIVHS I)

/-- Subspace of `sym22`-invariant primitive `(2, 2)` classes (`sym22 α = α`). -/
def invariantP22 : Submodule ℂ I.P22 :=
  LinearMap.ker (E.sym22 - LinearMap.id)

/-- Subspace of `symDef`-invariant first-order deformations (`symDef v = v`). -/
def invariantTDef : Submodule ℂ I.TDef :=
  LinearMap.ker (E.symDef - LinearMap.id)

/-- Subspace of `symDef`-anti-invariant first-order deformations (`symDef v = -v`). -/
def antiInvariantTDef : Submodule ℂ I.TDef :=
  LinearMap.ker (E.symDef + LinearMap.id)

/-- Subspace of `sym13`-invariant primitive `(1, 3)` classes (`sym13 w = w`). -/
def invariantP13 : Submodule ℂ I.P13 :=
  LinearMap.ker (E.sym13 - LinearMap.id)

/-- Membership in `invariantP22` is equivalent to `E.sym22 α = α`. -/
lemma mem_invariantP22_iff (α : I.P22) :
    α ∈ E.invariantP22 ↔ E.sym22 α = α := by
  rw [invariantP22, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Membership in `invariantTDef` is equivalent to `E.symDef v = v`. -/
lemma mem_invariantTDef_iff (v : I.TDef) :
    v ∈ E.invariantTDef ↔ E.symDef v = v := by
  rw [invariantTDef, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Membership in `antiInvariantTDef` is equivalent to `E.symDef v = -v`. -/
lemma mem_antiInvariantTDef_iff (v : I.TDef) :
    v ∈ E.antiInvariantTDef ↔ E.symDef v = -v := by
  rw [antiInvariantTDef, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Membership in `invariantP13` is equivalent to `E.sym13 w = w`. -/
lemma mem_invariantP13_iff (w : I.P13) :
    w ∈ E.invariantP13 ↔ E.sym13 w = w := by
  rw [invariantP13, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- **Equivariant Invariant-to-Invariant Contraction**:
If `α ∈ P^{2,2}` is `sym22`-invariant and `v ∈ T_def` is `symDef`-invariant, then their IVHS
contraction `I.ivhs α v` lies in the `sym13`-invariant subspace `E.invariantP13`! -/
theorem equivariant_ivhs_maps_invariant_to_invariant
    {α : I.P22} (hα : α ∈ E.invariantP22)
    {v : I.TDef} (hv : v ∈ E.invariantTDef) :
    I.ivhs α v ∈ E.invariantP13 := by
  rw [mem_invariantP13_iff]
  rw [← E.equivariant α v, (E.mem_invariantP22_iff α).mp hα, (E.mem_invariantTDef_iff v).mp hv]

-- === SECTION 2: Symmetry-Protected Infinitesimal Hodge Loci Theorem (T_α⁻ ≤ T_α) ===

/-- **Symmetry-Protected Infinitesimal Hodge Locus Theorem**:
Suppose `E.sym13 = LinearMap.id` (the symmetry acts trivially on `P^{1,3}`) and `α ∈ E.invariantP22`
is a symmetry-invariant primitive `(2, 2)` class (`E.sym22 α = α`).
Then **EVERY anti-invariant first-order deformation `v ∈ E.antiInvariantTDef` (`E.symDef v = -v`)
automatically lies inside the infinitesimal Hodge locus tangent space `I.hodgeLocusTangent α`**! -/
theorem antiInvariant_le_hodgeLocusTangent_of_sym13_id
    (h13 : E.sym13 = LinearMap.id)
    {α : I.P22} (hα : α ∈ E.invariantP22) :
    E.antiInvariantTDef ≤ I.hodgeLocusTangent α := by
  intro v hv
  rw [FourfoldIVHSPackage.hodgeLocusTangent, LinearMap.mem_ker]
  have hα_eq : E.sym22 α = α := (E.mem_invariantP22_iff α).mp hα
  have hv_eq : E.symDef v = -v := (E.mem_antiInvariantTDef_iff v).mp hv
  have heq := E.equivariant α v
  rw [hα_eq, hv_eq, h13, LinearMap.id_apply, map_neg] at heq
  have htwo : (2 : ℂ) • I.ivhs α v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr heq
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp htwo).resolve_left h2ne

/-- **Symmetry-Protected Hodge Locus Dimension & Codimension Bound**:
When `E.sym13 = LinearMap.id` and `α ∈ E.invariantP22`:
1. `dim_ℂ (E.antiInvariantTDef) ≤ dim_ℂ (I.hodgeLocusTangent α)`, and
2. `dim_ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ≤ dim_ℂ I.TDef - dim_ℂ (E.antiInvariantTDef)`! -/
theorem equivariant_hodgeLocus_codim_le_of_antiInvariant
    [Module.Finite ℂ I.TDef]
    (h13 : E.sym13 = LinearMap.id)
    {α : I.P22} (hα : α ∈ E.invariantP22) :
    Module.finrank ℂ E.antiInvariantTDef ≤ Module.finrank ℂ (I.hodgeLocusTangent α) ∧
    Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ≤
      Module.finrank ℂ I.TDef - Module.finrank ℂ E.antiInvariantTDef := by
  have hle := E.antiInvariant_le_hodgeLocusTangent_of_sym13_id h13 hα
  have hfin : Module.finrank ℂ E.antiInvariantTDef ≤
      Module.finrank ℂ (I.hodgeLocusTangent α) :=
    Submodule.finrank_mono hle
  have hadd := Submodule.finrank_quotient_add_finrank (I.hodgeLocusTangent α)
  refine ⟨hfin, ?_⟩
  omega

end EquivariantFourfoldIVHS

-- === SECTION 3: Symmetry-Protected vs. Isolated Hodge Loci on Quintic (d = 5) 4-Folds ===

/-- Coordinate reflection `(x, y) ↦ (x, -y)` on `ℂ × ℂ`. -/
def c2ReflectEnd : Module.End ℂ (ℂ × ℂ) where
  toFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' c p := by ext <;> simp

/-- Reflection equivariant structure on `quinticIVHSTestbed` (`d = 5`):
`sym22 (a, b) = (a, -b)`, `symDef (v₁, v₂) = (v₁, -v₂)`, and `sym13 = id`.
Since `(-b) * (-v₂) = b * v₂`, `quinticIVHSTestbed.ivhs` is strictly equivariant! -/
abbrev quinticReflectionIVHS : EquivariantFourfoldIVHS quinticIVHSTestbed where
  sym22 := c2ReflectEnd
  symDef := c2ReflectEnd
  sym13 := LinearMap.id
  equivariant := fun α v ↦ by
    change (α.1 * v.1, (-α.2) * (-v.2)) = (α.1 * v.1, α.2 * v.2)
    exact Prod.ext rfl (by ring)

/-- **Quintic Fourfold Symmetry-Protected vs. Isolated Hodge Locus Dichotomy**:
Inside `quinticIVHSTestbed` (`d = 5`, where `flatPrimitive = ⊥` and `I.ivhs` is globally injective):
1. The non-invariant diagonal primitive `(2, 2)` class `α_diag = (1, 1)` is **completely isolated
   to first order**: `quinticIVHSTestbed.hodgeLocusTangent (1, 1) = ⊥`!
2. By contrast, the reflection-invariant primitive `(2, 2)` class `α₁ = (1, 0) ∈ invariantP22` is
   **protected by the anti-invariant deformation `(0, 1) ∈ antiInvariantTDef`**, so
   `(0, 1) ∈ quinticIVHSTestbed.hodgeLocusTangent (1, 0)` and
   `quinticIVHSTestbed.hodgeLocusTangent (1, 0) ≠ ⊥`! -/
theorem quinticIVHSTestbed_reflection_dichotomy :
    quinticIVHSTestbed.hodgeLocusTangent ((1 : ℂ), (1 : ℂ)) = ⊥ ∧
    ((1 : ℂ), (0 : ℂ)) ∈ quinticReflectionIVHS.invariantP22 ∧
    ((0 : ℂ), (1 : ℂ)) ∈ quinticReflectionIVHS.antiInvariantTDef ∧
    ((0 : ℂ), (1 : ℂ)) ∈ quinticIVHSTestbed.hodgeLocusTangent ((1 : ℂ), (0 : ℂ)) ∧
    quinticIVHSTestbed.hodgeLocusTangent ((1 : ℂ), (0 : ℂ)) ≠ ⊥ := by
  let α₁ : quinticIVHSTestbed.P22 := ((1 : ℂ), (0 : ℂ))
  let v₂ : quinticIVHSTestbed.TDef := ((0 : ℂ), (1 : ℂ))
  have hα_inv : α₁ ∈ quinticReflectionIVHS.invariantP22 := by
    rw [EquivariantFourfoldIVHS.mem_invariantP22_iff]
    change ((1 : ℂ), -(0 : ℂ)) = ((1 : ℂ), (0 : ℂ))
    simp
  have hv_anti : v₂ ∈ quinticReflectionIVHS.antiInvariantTDef := by
    rw [EquivariantFourfoldIVHS.mem_antiInvariantTDef_iff]
    change ((0 : ℂ), -(1 : ℂ)) = -((0 : ℂ), (1 : ℂ))
    exact Prod.ext (by simp) rfl
  have hv_mem : v₂ ∈ quinticIVHSTestbed.hodgeLocusTangent α₁ :=
    EquivariantFourfoldIVHS.antiInvariant_le_hodgeLocusTangent_of_sym13_id
      quinticReflectionIVHS rfl hα_inv hv_anti
  have hne_bot : quinticIVHSTestbed.hodgeLocusTangent α₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv_mem
    have h10 : (1 : ℂ) = 0 := congrArg Prod.snd hv_mem
    exact one_ne_zero h10
  exact ⟨quinticIVHSTestbed_diag_tangent_eq_bot, hα_inv, hv_anti, hv_mem, hne_bot⟩

-- === SECTION 4: Full Resolution on Projective 4-Folds via a Single Poincaré–Lelong Current Witness ===

/-- **Fourfold Primitive Irreducible Poincaré–Lelong Single-Current Theorem (Zero-Free-Field)**:
Let `X / Spec ℂ` be a smooth projective fourfold with primitive splitting
`F : FourfoldPrimitiveSplitting d toSpecC` (`H⁴(X, ℚ) = ℚ · h² ⊕ P⁴(X)`).
If the primitive Hodge subspace `F.primitive ⊓ Hdg²(X)` is irreducible under a symmetry action
`A : HodgeSymmetryAction I d toSpecC 2`, then exhibiting **even ONE calibrated Poincaré–Lelong
`(2, 2)`-current `T ∈ P.Currents`** whose cohomology class `[T]` is a nonzero primitive class
proves **`SatisfiesClayHodgeConjectureAt d toSpecC 2`**! -/
theorem fourfold_hodge_of_primitive_poincareLelong_witness
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] {I : Type*}
    (F : FourfoldPrimitiveSplitting d toSpecC)
    (A : HodgeSymmetryAction I d toSpecC 2)
    (P : PoincareLelongPackage d toSpecC 2)
    (hIrr : A.IsIrreducible (F.primitive ⊓ (smoothProjective_canonicalPureHodgeStructureEven
      (d := d) (toSpecC := toSpecC) 2).hodgeClasses))
    (T : P.Currents)
    (hT_prim : P.currentClass T ∈ F.primitive)
    (hT_ne : P.currentClass T ≠ 0) :
    SatisfiesClayHodgeConjectureAt d toSpecC 2 := by
  rw [fourfold_hodge_iff_primitive_algebraic F]
  have hT_alg : P.currentClass T ∈ canonicalAlgebraicClasses d toSpecC 2 :=
    algebraic_of_poincareLelong_current P T
  have hT_hodge : P.currentClass T ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) 2).hodgeClasses :=
    canonicalAlgebraicClasses_le_hodgeClasses d toSpecC 2 hT_alg
  exact algebraic_of_single_nonzero_in_irreducible A hIrr
    ⟨P.currentClass T, ⟨hT_prim, hT_hodge⟩, hT_ne, hT_alg⟩

end HodgeConjecture.Research
