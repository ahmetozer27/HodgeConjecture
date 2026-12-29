/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.DolbeaultKahlerPackage
public import HodgeConjecture.Research.Obstructions

/-!
# Serre GAGA & Chow Analytic-to-Algebraic Cycle Bridge (Zero-Free-Field Clay Target)

This module connects the Dolbeault–Kähler harmonic infrastructure (`DolbeaultKahlerPackage.lean`)
to algebraic cycles on smooth complex projective varieties `X / Spec ℂ` via **Chow's Theorem**
(1949) and **Serre's GAGA (1956)** directly on the official zero-free-field target
`SatisfiesClayHodgeConjectureAt`:

1. **`ChowGAGAPackage d toSpecC p`**:
   On any smooth complex projective `X / Spec ℂ`, Chow–GAGA surjectivity
   `Z^p_alg(X)_ℚ ↠ Z^p_an(X^an)_ℚ` identifies
   `canonicalAlgebraicClasses d toSpecC p = range(cl_p^an)`
   (`algebraicClasses_eq_range_clAn_of_chowGAGA`) and reduces
   `SatisfiesClayHodgeConjectureAt d toSpecC p` to the **Analytic Hodge Conjecture**
   (`satisfiesClayHodgeConjectureAt_iff_analytic_surjective`).
2. **Non-Projective Kähler GAGA Separation (`KahlerChowGAGAPackage`,
   `no_surjective_chowGAGA_on_nonProjectiveTorus`)**:
   Proves that NO surjective analytic-GAGA bridge can exist on the non-projective compact Kähler
   2-torus `nonProjectiveTorusModel`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cycles
  HodgeConjecture.Statement HodgeConjecture.Research

universe u

-- === SECTION 1: Serre GAGA and Chow Analytic–Algebraic Cycle Bridge ===

/-- **Zero-Free-Field Chow–GAGA Analytic-to-Algebraic Cycle Bridge** at codimension `p` on a smooth
complex projective variety `toSpecC : X ⟶ Spec ℂ`:
packages the space of rational closed complex analytic cycles `Z^p_an(X^an)_ℚ`, the analytification
functor `Z ↦ Z^an`, the analytic fundamental class map `cl_p^an`, compatibility
`cl_p^an ∘ an = smoothProjective_canonicalCycleClassMap p`, and **Chow's Theorem / Serre GAGA
surjectivity** (`an` is surjective!). -/
structure ChowGAGAPackage {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) where
  /-- Rational closed complex analytic cycles of codimension `p` on `X^an`. -/
  AnalyticCycles : Type u
  [analyticGroup : AddCommGroup AnalyticCycles]
  [analyticModule : Module ℚ AnalyticCycles]
  /-- Analytification functor `Z ↦ Z^an` from algebraic to analytic cycles. -/
  analytification : RationalCodimCycle X p →ₗ[ℚ] AnalyticCycles
  /-- Analytic fundamental class / Poincaré–Lelong cycle class map `cl_p^an`. -/
  clAn : AnalyticCycles →ₗ[ℚ]
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)
  /-- Compatibility: `cl_p^an(Z^an) = cl_p(Z)`. -/
  clAn_comp_analytification :
    clAn.comp analytification =
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p
  /-- **Chow's Theorem (1949) & Serre GAGA (1956)**: every closed analytic cycle on a projective
  variety is the analytification of an algebraic cycle! -/
  chow_surjective : Function.Surjective analytification

attribute [instance] ChowGAGAPackage.analyticGroup ChowGAGAPackage.analyticModule

/-- **Chow–GAGA Cycle Class Equality (`canonicalAlgebraicClasses = range(cl_p^an)`)**:
On any smooth complex projective `X / Spec ℂ` equipped with a `ChowGAGAPackage d toSpecC p`, the
subspace of canonical algebraic cycle classes equals the subspace of analytic cycle classes! -/
theorem algebraicClasses_eq_range_clAn_of_chowGAGA
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {p : ℕ} (G : ChowGAGAPackage d toSpecC p) :
    canonicalAlgebraicClasses d toSpecC p = LinearMap.range G.clAn := by
  ext v
  simp only [canonicalAlgebraicClasses, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨G.analytification c, ?_⟩
    have h := LinearMap.congr_fun G.clAn_comp_analytification c
    simpa using h
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := G.chow_surjective z
    refine ⟨c, ?_⟩
    have h := LinearMap.congr_fun G.clAn_comp_analytification c
    simpa using h.symm

/-- **GAGA Reduction of the Official Clay Hodge Conjecture to the Analytic Hodge Conjecture**:
In the presence of a `ChowGAGAPackage d toSpecC p`, `SatisfiesClayHodgeConjectureAt d toSpecC p`
holds **if and only if** every canonical rational Hodge class `v ∈ Hdg^p(X)` is the fundamental
class of a closed complex **analytic** cycle `z ∈ Z^p_an(X^an)_ℚ` (`cl_p^an(z) = v`)! -/
theorem satisfiesClayHodgeConjectureAt_iff_analytic_surjective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {p : ℕ} (G : ChowGAGAPackage d toSpecC p) :
    SatisfiesClayHodgeConjectureAt d toSpecC p ↔
      ∀ v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses,
        ∃ z : G.AnalyticCycles, G.clAn z = v := by
  constructor
  · intro hHodge v hv
    obtain ⟨c, hc⟩ := hHodge v hv
    refine ⟨G.analytification c, ?_⟩
    have h := LinearMap.congr_fun G.clAn_comp_analytification c
    rw [← hc]
    simpa using h
  · intro hAn v hv
    obtain ⟨z, hz⟩ := hAn v hv
    obtain ⟨c, rfl⟩ := G.chow_surjective z
    refine ⟨c, ?_⟩
    have h := LinearMap.congr_fun G.clAn_comp_analytification c
    rw [← hz]
    simpa using h.symm

-- === SECTION 2: GAGA Separation on a Non-Projective Kähler Torus ===

/-- **Kähler Analytic-to-Cycle Bridge** on a local `CompactKahlerModel` `M` at codimension `p`. -/
structure KahlerChowGAGAPackage (M : CompactKahlerModel.{u}) (p : ℕ) where
  /-- Rational closed complex analytic cycles of codimension `p` on `M`. -/
  AnalyticCycles : Type u
  [analyticGroup : AddCommGroup AnalyticCycles]
  [analyticModule : Module ℚ AnalyticCycles]
  /-- Cycle comparison map `M.CycleSpace p →ₗ[ℚ] AnalyticCycles`. -/
  analytification : M.CycleSpace p →ₗ[ℚ] AnalyticCycles
  /-- Analytic fundamental class map `cl_p^an`. -/
  clAn : AnalyticCycles →ₗ[ℚ] (M.cohomology p).carrier
  /-- Compatibility: `cl_p^an ∘ analytification = M.cycleClassMap p`. -/
  clAn_comp_analytification : clAn.comp analytification = M.cycleClassMap p
  /-- Chow–GAGA surjectivity hypothesis. -/
  chow_surjective : Function.Surjective analytification

attribute [instance] KahlerChowGAGAPackage.analyticGroup KahlerChowGAGAPackage.analyticModule

/-- **Non-Projective Kähler Counterexample GAGA Separation**:
On the non-projective compact Kähler 2-torus counterexample `nonProjectiveTorusModel`, NO
`KahlerChowGAGAPackage` at codimension `1` can have an analytic cycle class map surjecting onto
`Hdg¹(T)` — isolating **Chow–GAGA projectivity** as the exact dividing line! -/
theorem no_surjective_chowGAGA_on_nonProjectiveTorus
    (G : KahlerChowGAGAPackage nonProjectiveTorusModel 1) :
    ¬ (∀ v ∈ (nonProjectiveTorusModel.cohomology 1).hodgeClasses,
        ∃ z : G.AnalyticCycles, G.clAn z = v) := by
  intro hAn
  have hHodge1 : SatisfiesKahlerHodgeAt nonProjectiveTorusModel 1 := by
    intro v hv
    obtain ⟨z, hz⟩ := hAn v hv
    obtain ⟨c, rfl⟩ := G.chow_surjective z
    refine ⟨c, ?_⟩
    have h := LinearMap.congr_fun G.clAn_comp_analytification c
    rw [← hz]
    simpa using h.symm
  exact not_satisfiesKahlerHodgeAt_nonProjectiveTorus hHodge1

end HodgeConjecture.Cohomology
