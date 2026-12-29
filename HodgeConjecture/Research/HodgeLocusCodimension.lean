/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HypersurfaceJacobian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Track 2: Griffiths–Voisin Hodge Locus Codimension Bounds & Cubic vs. Quintic Sharp Contrast

This file proves the quantitative **Noether–Lefschetz / Hodge Locus Codimension Upper Bounds**
from `FourfoldIVHSPackage` (modeled on Griffiths–Green–Voisin's infinitesimal Hodge locus theory
for smooth projective fourfolds `X_d ⊂ ℙ⁵`):

1. **Fundamental Hodge Locus Codimension Bound (`hodgeLocus_codim_le_finrank_P13`)**:
   For ANY smooth fourfold IVHS package `I` and ANY primitive `(2, 2)` class `α ∈ P^{2,2}`, the
   infinitesimal codimension of the Hodge locus `T_α = ker(ivhs α) ⊆ T_def` satisfies:
   **`dim_ℂ (T_def ⧸ T_α) ≤ dim_ℂ P^{1,3}`**!
2. **Cubic Fourfold Hassett Divisor Theorem (`cubic_hodgeLocus_codim_le_one`)**:
   Whenever `dim_ℂ P^{1,3} = 1` (smooth cubic fourfolds `X₃ ⊂ ℙ⁵`, K3-type!), EVERY primitive
   Hodge class `α` has Hodge locus codimension `≤ 1` (Hassett's Noether–Lefschetz divisors `𝒞_d`!).
3. **Positive Codimension Lower Bound Under IVHS Injectivity (`hodgeLocus_codim_pos_of_ivhs_inj`)**:
   When `I.ivhs` is injective (very general degree `d ≥ 4`), EVERY nonzero `α ∈ P^{2,2}` has
   strictly positive Hodge locus codimension **`1 ≤ dim_ℂ (T_def ⧸ T_α) ≤ dim_ℂ P^{1,3}`**!
4. **Simultaneous Hodge Locus Intersection Subadditivity (`hodgeLocus_inter_codim_le_add`)**:
   For any two primitive classes `α, β ∈ P^{2,2}`, the intersection `T_α ⊓ T_β` satisfies
   **`dim_ℂ (T_def ⧸ (T_α ⊓ T_β)) ≤ dim_ℂ (T_def ⧸ T_α) + dim_ℂ (T_def ⧸ T_β)`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

universe u

-- === SECTION 1: Griffiths–Voisin Hodge Loci Codimension Upper Bound (codim T_α ≤ dim P^{1,3}) ===

/-- **Fundamental Infinitesimal Hodge Locus Codimension Bound**:
For ANY finite-dimensional fourfold IVHS package `I` and ANY primitive `(2, 2)` class `α ∈ P^{2,2}`,
the codimension of the infinitesimal Hodge locus `T_α = ker(ivhs α)` inside `T_def` is bounded
above by `dim_ℂ P^{1,3}`:
`Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ≤ Module.finrank ℂ I.P13`! -/
theorem hodgeLocus_codim_le_finrank_P13 (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.P13] (α : I.P22) :
    Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ≤ Module.finrank ℂ I.P13 := by
  let f : I.TDef →ₗ[ℂ] I.P13 := I.ivhs α
  have hEq : Module.finrank ℂ (I.TDef ⧸ LinearMap.ker f) =
      Module.finrank ℂ (LinearMap.range f) :=
    (LinearMap.quotKerEquivRange f).finrank_eq
  change Module.finrank ℂ (I.TDef ⧸ LinearMap.ker f) ≤ Module.finrank ℂ I.P13
  rw [hEq]
  exact Submodule.finrank_le (LinearMap.range f)

/-- **Hassett Divisor Codimension Theorem (Cubic Fourfolds, `h^{3,1} = 1`)**:
Whenever `dim_ℂ P^{1,3} = 1` (such as ANY smooth cubic fourfold `X₃ ⊂ ℙ⁵`!), the infinitesimal
Hodge locus of EVERY primitive `(2, 2)` class `α` has codimension `≤ 1` (at most a divisor in
moduli)! -/
theorem cubic_hodgeLocus_codim_le_one (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.P13]
    (h13 : Module.finrank ℂ I.P13 = 1) (α : I.P22) :
    Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ≤ 1 := by
  have h := hodgeLocus_codim_le_finrank_P13 I α
  omega

/-- **Two-Sided Hodge Locus Codimension Sandwich Under IVHS Rigidity**:
When `I.ivhs` is injective (e.g., very general quartic/quintic fourfolds `d ≥ 4`), EVERY nonzero
primitive class `α ≠ 0` satisfies the exact sandwich bound:
`1 ≤ dim_ℂ (T_def ⧸ T_α) ≤ dim_ℂ P^{1,3}`! -/
theorem hodgeLocus_codim_sandwich_of_ivhs_inj (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.TDef] [Module.Finite ℂ I.P13]
    (hinj : Function.Injective I.ivhs) {α : I.P22} (hα : α ≠ 0) :
    1 ≤ Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ∧
      Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) ≤ Module.finrank ℂ I.P13 := by
  refine ⟨?_, hodgeLocus_codim_le_finrank_P13 I α⟩
  have hlt : I.hodgeLocusTangent α < ⊤ := (ivhs_rigidity_of_injective I hinj).2 α hα
  have hfin_lt : Module.finrank ℂ (I.hodgeLocusTangent α) < Module.finrank ℂ I.TDef := by
    rw [← finrank_top ℂ I.TDef]
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hadd := Submodule.finrank_quotient_add_finrank (I.hodgeLocusTangent α)
  omega

-- === SECTION 2: Codimension Subadditivity for Intersection of Multiple Hodge Loci ===

/-- **Hodge Locus Intersection Codimension Subadditivity**:
For any two primitive `(2, 2)` classes `α, β ∈ P^{2,2}`, the codimension of the simultaneous
infinitesimal Hodge locus `T_α ⊓ T_β` is at most the sum of their individual codimensions:
`dim_ℂ (T_def ⧸ (T_α ⊓ T_β)) ≤ dim_ℂ (T_def ⧸ T_α) + dim_ℂ (T_def ⧸ T_β)`! -/
theorem hodgeLocus_inter_codim_le_add (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.TDef] (α β : I.P22) :
    Module.finrank ℂ (I.TDef ⧸ (I.hodgeLocusTangent α ⊓ I.hodgeLocusTangent β)) ≤
      Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) +
      Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent β) := by
  let qα := (I.hodgeLocusTangent α).mkQ
  let qβ := (I.hodgeLocusTangent β).mkQ
  let prodMap : I.TDef →ₗ[ℂ]
      ((I.TDef ⧸ I.hodgeLocusTangent α) × (I.TDef ⧸ I.hodgeLocusTangent β)) :=
    qα.prod qβ
  have hker : LinearMap.ker prodMap = I.hodgeLocusTangent α ⊓ I.hodgeLocusTangent β := by
    ext v
    change (qα v, qβ v) = 0 ↔
      v ∈ I.hodgeLocusTangent α ∧ v ∈ I.hodgeLocusTangent β
    simp only [Prod.mk_eq_zero, qα, qβ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hEq : Module.finrank ℂ (I.TDef ⧸ (I.hodgeLocusTangent α ⊓ I.hodgeLocusTangent β)) =
      Module.finrank ℂ (LinearMap.range prodMap) := by
    rw [← hker]
    exact (LinearMap.quotKerEquivRange prodMap).finrank_eq
  rw [hEq]
  calc
    Module.finrank ℂ (LinearMap.range prodMap)
        ≤ Module.finrank ℂ
            ((I.TDef ⧸ I.hodgeLocusTangent α) × (I.TDef ⧸ I.hodgeLocusTangent β)) :=
          Submodule.finrank_le _
    _ = Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) +
          Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent β) :=
          Module.finrank_prod

/-- **Corollary**: The simultaneous Hodge locus of two classes `α, β ∈ P^{2,2}` has codimension
at most `2 * dim_ℂ P^{1,3}`. -/
theorem hodgeLocus_inter_codim_le_two_mul_P13 (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.TDef] [Module.Finite ℂ I.P13] (α β : I.P22) :
    Module.finrank ℂ (I.TDef ⧸ (I.hodgeLocusTangent α ⊓ I.hodgeLocusTangent β)) ≤
      2 * Module.finrank ℂ I.P13 := by
  have h1 := hodgeLocus_inter_codim_le_add I α β
  have h2 := hodgeLocus_codim_le_finrank_P13 I α
  have h3 := hodgeLocus_codim_le_finrank_P13 I β
  omega

end HodgeConjecture.Research
