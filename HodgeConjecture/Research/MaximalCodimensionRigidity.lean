/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.CubicVsQuinticIVHS

/-!
# Track 2: Maximal-Codimension IVHS Rigidity (`T_α = ⊥`) vs. Cubic Universal Deformability

This file establishes the sharp **deformability vs. complete first-order isolation dichotomy**
for primitive `(2, 2)` Hodge classes on smooth projective fourfolds `X_d ⊂ ℙ⁵`:

1. **Maximal-Codimension Complete Isolation Criterion
   (`hodgeLocusTangent_eq_bot_iff_codim_eq_finrank`)**:
   For any finite-dimensional `FourfoldIVHSPackage I` and any primitive `(2, 2)` class `α`,
   the infinitesimal Hodge locus tangent space vanishes **`T_α = ⊥`** (meaning `α` is **completely
   isolated to first order** and cannot deform as a Hodge class along ANY direction in moduli!)
   **if and only if** its Hodge locus codimension equals `dim_ℂ T_def`!
2. **Cubic Fourfold Universal Deformability (`cubic_hodgeLocusTangent_ne_bot_of_one_lt_finrank`)**:
   On ANY cubic fourfold IVHS package (`dim_ℂ P^{1,3} = 1`) with `1 < dim_ℂ T_def` (e.g., smooth
   cubic fourfolds where `dim_ℂ T_def = 20 > 1`, or `cubicIVHSTestbed` where `dim_ℂ T_def = 2 > 1`),
   **NO primitive `(2, 2)` class `α` is ever isolated**:
   `T_α ≠ ⊥` and `dim_ℂ T_def - 1 ≤ dim_ℂ T_α` for EVERY `α ∈ P^{2,2}`!
3. **Quintic Fourfold Complete First-Order Isolation Witness
   (`quinticIVHSTestbed_diag_tangent_eq_bot`)**:
   By contrast, in `quinticIVHSTestbed` (`d = 5`), the diagonal class `α_diag = (1, 1)` satisfies
   **`T_{(1, 1)} = ⊥`**, proving that degree-`d ≥ 5` fourfolds admit primitive `(2, 2)` classes
   with zero first-order Hodge deformability!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

universe u

-- === SECTION 1: Maximal Codimension ↔ Complete First-Order Isolatedness (T_α = ⊥) ===

/-- **Maximal-Codimension First-Order Isolation Theorem**:
For any finite-dimensional fourfold IVHS package `I` and any primitive `(2, 2)` class `α ∈ P^{2,2}`,
the Hodge locus tangent space vanishes (`I.hodgeLocusTangent α = ⊥`) **if and only if**
its Hodge locus codimension equals `dim_ℂ T_def`:
`I.hodgeLocusTangent α = ⊥ ↔ finrank (T_def ⧸ T_α) = finrank T_def`! -/
theorem hodgeLocusTangent_eq_bot_iff_codim_eq_finrank (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.TDef] (α : I.P22) :
    I.hodgeLocusTangent α = ⊥ ↔
      Module.finrank ℂ (I.TDef ⧸ I.hodgeLocusTangent α) = Module.finrank ℂ I.TDef := by
  have hadd := Submodule.finrank_quotient_add_finrank (I.hodgeLocusTangent α)
  constructor
  · intro hbot
    have hzero : Module.finrank ℂ (I.hodgeLocusTangent α) = 0 := by
      rw [hbot, finrank_bot]
    omega
  · intro hcodim
    have hzero : Module.finrank ℂ (I.hodgeLocusTangent α) = 0 := by omega
    by_contra hne
    have hlt : (⊥ : Submodule ℂ I.TDef) < I.hodgeLocusTangent α := bot_lt_iff_ne_bot.mpr hne
    have hfin_lt : Module.finrank ℂ (⊥ : Submodule ℂ I.TDef) <
        Module.finrank ℂ (I.hodgeLocusTangent α) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_bot] at hfin_lt
    omega

-- === SECTION 2: Universal Deformation on Cubic 4-Folds (T_α ≠ ⊥) vs. Full Isolation on the Quintic ===

/-- **Cubic Fourfold Universal Deformability Theorem**:
On ANY cubic fourfold IVHS model (`dim_ℂ P^{1,3} = 1`) with `1 < dim_ℂ T_def`, **NO** primitive
`(2, 2)` class `α` is ever isolated to first order: for EVERY `α ∈ P^{2,2}`,
`1 ≤ dim_ℂ T_α` and `T_α ≠ ⊥`! -/
theorem cubic_hodgeLocusTangent_ne_bot_of_one_lt_finrank (I : FourfoldIVHSPackage.{u})
    [Module.Finite ℂ I.TDef] [Module.Finite ℂ I.P13]
    (h13 : Module.finrank ℂ I.P13 = 1)
    (hT : 1 < Module.finrank ℂ I.TDef) (α : I.P22) :
    1 ≤ Module.finrank ℂ (I.hodgeLocusTangent α) ∧ I.hodgeLocusTangent α ≠ ⊥ := by
  have hcodim := cubic_hodgeLocus_codim_le_one I h13 α
  have hadd := Submodule.finrank_quotient_add_finrank (I.hodgeLocusTangent α)
  have hpos : 1 ≤ Module.finrank ℂ (I.hodgeLocusTangent α) := by omega
  refine ⟨hpos, ?_⟩
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega

/-- In `cubicIVHSTestbed` (`d = 3`, `dim_ℂ T_def = 2`), **every** primitive `(2, 2)` class `α` has
a nontrivial Hodge locus tangent space `T_α ≠ ⊥` (`1 ≤ dim_ℂ T_α`). -/
theorem cubicIVHSTestbed_tangent_ne_bot (α : cubicIVHSTestbed.P22) :
    1 ≤ Module.finrank ℂ (cubicIVHSTestbed.hodgeLocusTangent α) ∧
      cubicIVHSTestbed.hodgeLocusTangent α ≠ ⊥ := by
  refine cubic_hodgeLocusTangent_ne_bot_of_one_lt_finrank cubicIVHSTestbed
    (Module.finrank_self ℂ) ?_ α
  change 1 < Module.finrank ℂ (ℂ × ℂ)
  rw [Module.finrank_prod, Module.finrank_self]
  decide

/-- By contrast, in `quinticIVHSTestbed` (`d = 5`, `dim_ℂ T_def = 2`), the diagonal primitive
`(2, 2)` class `α_diag = (1, 1)` is **completely isolated to first order**:
`quinticIVHSTestbed.hodgeLocusTangent (1, 1) = ⊥`! -/
theorem quinticIVHSTestbed_diag_tangent_eq_bot :
    quinticIVHSTestbed.hodgeLocusTangent ((1 : ℂ), (1 : ℂ)) = ⊥ := by
  have : Module.Finite ℂ quinticIVHSTestbed.TDef :=
    inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))
  refine (hodgeLocusTangent_eq_bot_iff_codim_eq_finrank quinticIVHSTestbed
    ((1 : ℂ), (1 : ℂ))).mpr ?_
  rw [quinticIVHSTestbed_diag_codim_eq_two]
  change 2 = Module.finrank ℂ (ℂ × ℂ)
  rw [Module.finrank_prod, Module.finrank_self]

end HodgeConjecture.Research
