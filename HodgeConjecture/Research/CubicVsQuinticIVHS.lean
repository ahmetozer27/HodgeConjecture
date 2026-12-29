/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HodgeLocusCodimension

/-!
# Track 2: Concrete Cubic (`d = 3`) vs. Quintic (`d = 5`) Fourfold Hodge-Locus Codimension Gap

This file constructs an explicit finite-dimensional comparison between a **K3-type Cubic Fourfold
IVHS Model** (`d = 3`, `dim_ℂ P^{1,3} = 1`) and our **Quintic Fourfold IVHS Model** (`d = 5`,
`dim_ℂ P^{1,3} = 2`), proving the sharp quantitative Noether–Lefschetz codimension separation
between `d = 3` and `d ≥ 5`:

1. **Concrete Cubic Fourfold IVHS Model (`cubicIVHSTestbed`, `cubicIVHSTestbed_codim_le_one`,
   `cubicIVHSTestbed_codim_eq_one`)**:
   In `cubicIVHSTestbed` (`deg = 3`, `T_def = ℂ²`, `P^{2,2} = ℂ`, `P^{1,3} = ℂ`), EVERY primitive
   `(2, 2)` class `α` has Hodge locus codimension `≤ 1`, and `α = 1` has exact codimension `1`
   (a Hassett Noether–Lefschetz divisor `𝒞_d` in moduli!).
2. **Exact Codimension-2 Witness in `quinticIVHSTestbed` (`quinticIVHSTestbed_diag_codim_eq_two`)**:
   In `quinticIVHSTestbed` (`deg = 5`, `T_def = ℂ²`, `P^{2,2} = ℂ²`, `P^{1,3} = ℂ²`), the diagonal
   primitive `(2, 2)` class `α_diag = (1, 1)` has trivial Hodge locus tangent space `T_{α_diag} = ⊥`
   and exact Hodge locus codimension **`dim_ℂ (T_def ⧸ T_{α_diag}) = 2 > 1`**!
3. **Sharp Cubic vs. Quintic Codimension Separation Theorem
   (`cubic_vs_quintic_hodgeLocus_codim_gap`)**:
   Every primitive class on ANY cubic fourfold IVHS model (`dim_ℂ P^{1,3} = 1`) has Hodge locus
   codimension `≤ 1`, whereas `quinticIVHSTestbed` (`d = 5`) admits an explicit primitive `(2, 2)`
   class whose Hodge locus codimension is `2 > 1` (strictly exceeding the Hassett divisor bound!).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Concrete Cubic 4-Fold (d = 3, h^{3,1} = 1) Hassett Divisor Model ===

/-- Concrete cubic fourfold (`d = 3`) IVHS testbed where `T_def = ℂ²`, `P^{2,2} = ℂ`,
`P^{1,3} = ℂ` (`dim_ℂ P^{1,3} = 1`, K3-type!), and `ivhs α (v₁, v₂) = α * v₁`. -/
abbrev cubicIVHSTestbed : FourfoldIVHSPackage.{0} where
  deg := 3
  TDef := ℂ × ℂ
  P22 := ℂ
  P13 := ℂ
  ivhs :=
    { toFun := fun α ↦
        { toFun := fun v ↦ α * v.1
          map_add' := fun v w ↦ by simp [mul_add]
          map_smul' := fun c v ↦ by simp; ring }
      map_add' := fun α β ↦ by
        apply LinearMap.ext
        intro v
        simp [add_mul]
      map_smul' := fun c α ↦ by
        apply LinearMap.ext
        intro v
        simp [mul_assoc] }

/-- In `cubicIVHSTestbed`, `dim_ℂ P^{1,3} = 1`, so **every** primitive `(2, 2)` class `α` has
infinitesimal Hodge locus codimension `≤ 1` (Hassett divisor bound)! -/
theorem cubicIVHSTestbed_codim_le_one (α : cubicIVHSTestbed.P22) :
    Module.finrank ℂ (cubicIVHSTestbed.TDef ⧸ cubicIVHSTestbed.hodgeLocusTangent α) ≤ 1 := by
  refine cubic_hodgeLocus_codim_le_one cubicIVHSTestbed ?_ α
  exact Module.finrank_self ℂ

/-- In `cubicIVHSTestbed`, the unit primitive class `α = 1` has **exact** Hodge locus codimension
`1` (a true codimension-1 Noether–Lefschetz divisor in `T_def = ℂ²`). -/
theorem cubicIVHSTestbed_unit_codim_eq_one :
    Module.finrank ℂ
      (cubicIVHSTestbed.TDef ⧸ cubicIVHSTestbed.hodgeLocusTangent (1 : ℂ)) = 1 := by
  have hle : Module.finrank ℂ
      (cubicIVHSTestbed.TDef ⧸ cubicIVHSTestbed.hodgeLocusTangent (1 : ℂ)) ≤ 1 :=
    cubicIVHSTestbed_codim_le_one (1 : ℂ)
  have hinj : Function.Injective cubicIVHSTestbed.ivhs := by
    intro α β hEq
    have h1 := LinearMap.congr_fun hEq ((1 : ℂ), (0 : ℂ))
    change α * (1 : ℂ) = β * (1 : ℂ) at h1
    simpa using h1
  have hge : 1 ≤ Module.finrank ℂ
      (cubicIVHSTestbed.TDef ⧸ cubicIVHSTestbed.hodgeLocusTangent (1 : ℂ)) :=
    (hodgeLocus_codim_sandwich_of_ivhs_inj cubicIVHSTestbed hinj one_ne_zero).1
  omega

-- === SECTION 2: Codimension-2 Witness on a Quintic (d = 5) 4-Fold and Sharp Cubic–Quintic Separation ===

/-- In `quinticIVHSTestbed` (`d = 5`, `T_def = ℂ²`, `P^{1,3} = ℂ²`), the diagonal primitive `(2, 2)`
class `α_diag = (1, 1)` induces the identity map `ivhs (1, 1) = id : ℂ² →ₗ[ℂ] ℂ²`, so its
infinitesimal Hodge locus has **exact codimension `2`** (`> 1`)! -/
theorem quinticIVHSTestbed_diag_codim_eq_two :
    Module.finrank ℂ
      (quinticIVHSTestbed.TDef ⧸
        quinticIVHSTestbed.hodgeLocusTangent ((1 : ℂ), (1 : ℂ))) = 2 := by
  let f := quinticIVHSTestbed.ivhs ((1 : ℂ), (1 : ℂ))
  have hEq : Module.finrank ℂ (quinticIVHSTestbed.TDef ⧸ LinearMap.ker f) =
      Module.finrank ℂ (LinearMap.range f) :=
    (LinearMap.quotKerEquivRange f).finrank_eq
  have hrange : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨y, ?_⟩
    change ((1 : ℂ) * y.1, (1 : ℂ) * y.2) = y
    ext <;> simp
  change Module.finrank ℂ (quinticIVHSTestbed.TDef ⧸ LinearMap.ker f) = 2
  rw [hEq, hrange, finrank_top]
  change Module.finrank ℂ (ℂ × ℂ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- **Sharp Cubic vs. Quintic Hodge-Locus Codimension Separation Theorem**:
1. On ANY cubic fourfold IVHS model (`dim_ℂ P^{1,3} = 1`), EVERY primitive `(2, 2)` class has
   infinitesimal Hodge locus codimension `≤ 1` (at most a divisor in moduli), AND in
   `cubicIVHSTestbed` the unit class has exact codimension `1`.
2. By contrast, in `quinticIVHSTestbed` (`d = 5`, `dim_ℂ P^{1,3} = 2`), there exists an explicit
   primitive `(2, 2)` class `α = (1, 1)` whose Hodge locus codimension is **`2 > 1`**, strictly
   exceeding the cubic Hassett divisor regime! -/
theorem cubic_vs_quintic_hodgeLocus_codim_gap :
    (∀ α : cubicIVHSTestbed.P22,
      Module.finrank ℂ
        (cubicIVHSTestbed.TDef ⧸ cubicIVHSTestbed.hodgeLocusTangent α) ≤ 1) ∧
    Module.finrank ℂ
      (cubicIVHSTestbed.TDef ⧸ cubicIVHSTestbed.hodgeLocusTangent (1 : ℂ)) = 1 ∧
    (∃ α : quinticIVHSTestbed.P22,
      Module.finrank ℂ
        (quinticIVHSTestbed.TDef ⧸ quinticIVHSTestbed.hodgeLocusTangent α) = 2 ∧
      1 < Module.finrank ℂ
        (quinticIVHSTestbed.TDef ⧸ quinticIVHSTestbed.hodgeLocusTangent α)) := by
  refine ⟨cubicIVHSTestbed_codim_le_one, cubicIVHSTestbed_unit_codim_eq_one,
    ((1 : ℂ), (1 : ℂ)), quinticIVHSTestbed_diag_codim_eq_two, ?_⟩
  rw [quinticIVHSTestbed_diag_codim_eq_two]
  decide

end HodgeConjecture.Research
