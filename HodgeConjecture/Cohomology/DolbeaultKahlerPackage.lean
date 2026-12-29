/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.ComplexGeometry

/-!
# Dolbeault Double Complex, Kähler Laplacian Identities & Bigraded Harmonic Decomposition

This clean, self-contained module provides the core differential-geometric package abstractions
used across `Cohomology/` (`ExteriorBidegreeDolbeault`, `HodgeStarAndHarmonics`,
`KahlerIdentities`, `DeRhamDolbeaultGAGA`, and `FrolicherAndCurrents`), with zero legacy
dependencies:

1. **Dolbeault Double Complex (`DolbeaultComplexPackage`, `deRhamD_sq_eq_zero`,
   `biclosed_le_deRhamClosed`)**: `d = ∂ + ∂̄` with `d² = 0` and `ker ∂ ⊓ ker ∂̄ ≤ ker d`.
2. **Fundamental Kähler Laplacian Theorem (`KahlerLaplacianPackage`,
   `kahler_laplacianDeRham_eq_add_and_two_dbar`, `kahler_harmonic_deRham_eq_dolbeault`)**:
   `Δ_d = Δ_∂ + Δ_{∂̄} = 2 Δ_{∂̄} = 2 Δ_∂` and `ker Δ_d = ker Δ_{∂̄} = ker Δ_∂`.
3. **Bigraded Kähler Harmonic Decomposition & Frölicher `E_1`-Degeneration
   (`BigradedKahlerHarmonicPackage`, `frolicher_harmonic_bidegree_proj_mem`)**:
   bidegree projections `π_{p,q}` preserve de Rham and Dolbeault harmonic forms.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

universe u

-- === SECTION 1: Dolbeault Double Complex (∂, ∂̄) and de Rham Differential (d = ∂ + ∂̄, d² = 0) ===

/-- **Dolbeault Double Complex Package**: models the space of complex differential forms on an
integrable complex manifold equipped with `∂` and `∂̄` satisfying `∂² = 0`, `∂̄² = 0`, and
`∂ ∂̄ + ∂̄ ∂ = 0`. -/
structure DolbeaultComplexPackage where
  /-- Space of complex differential forms `A•,•(X)`. -/
  Forms : Type u
  [formsGroup : AddCommGroup Forms]
  [formsModule : Module ℂ Forms]
  /-- Holomorphic exterior differential `∂`. -/
  del : Module.End ℂ Forms
  /-- Antiholomorphic (Dolbeault) differential `∂̄`. -/
  dbar : Module.End ℂ Forms
  /-- `∂² = 0`. -/
  del_sq : del.comp del = 0
  /-- `∂̄² = 0`. -/
  dbar_sq : dbar.comp dbar = 0
  /-- Integrability anticommutation `∂ ∂̄ + ∂̄ ∂ = 0`. -/
  del_dbar_anticomm : del.comp dbar + dbar.comp del = 0

attribute [instance] DolbeaultComplexPackage.formsGroup DolbeaultComplexPackage.formsModule

/-- The total **de Rham exterior derivative** `d := ∂ + ∂̄`. -/
def DolbeaultComplexPackage.deRhamD (D : DolbeaultComplexPackage.{u}) :
    Module.End ℂ D.Forms :=
  D.del + D.dbar

/-- **Integrability Theorem (`d² = 0`)**:
In any `DolbeaultComplexPackage`, the total de Rham differential `d = ∂ + ∂̄` satisfies
`d ∘ d = 0`! -/
theorem deRhamD_sq_eq_zero (D : DolbeaultComplexPackage.{u}) :
    D.deRhamD.comp D.deRhamD = 0 := by
  dsimp [DolbeaultComplexPackage.deRhamD]
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, D.del_sq, D.dbar_sq,
    zero_add, add_zero, D.del_dbar_anticomm]

/-- Every form that is both `∂`-closed and `∂̄`-closed is automatically de Rham `d`-closed:
`ker ∂ ⊓ ker ∂̄ ≤ ker d`. -/
theorem biclosed_le_deRhamClosed (D : DolbeaultComplexPackage.{u}) :
    LinearMap.ker D.del ⊓ LinearMap.ker D.dbar ≤ LinearMap.ker D.deRhamD := by
  intro ω hω
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hω
  rw [LinearMap.mem_ker, DolbeaultComplexPackage.deRhamD, LinearMap.add_apply,
    hω.1, hω.2, add_zero]

-- === SECTION 2: Fundamental Kähler Laplacian Identity (Δ_d = 2 Δ_{∂̄}) and Harmonic Form Equality ===

/-- **Kähler Laplacian Package**: extends `DolbeaultComplexPackage` with formal adjoints `∂*`, `∂̄*`
satisfying the Kähler cross-vanishing relations `∂ ∂̄* + ∂̄* ∂ = 0`, `∂̄ ∂* + ∂* ∂̄ = 0`
(consequences of `[Λ, ∂̄] = -i ∂*`) and the Kähler Laplacian equality `Δ_∂ = Δ_{∂̄}`. -/
structure KahlerLaplacianPackage extends DolbeaultComplexPackage.{u} where
  /-- Formal `L²` adjoint `∂*` of `∂`. -/
  delStar : Module.End ℂ Forms
  /-- Formal `L²` adjoint `∂̄*` of `∂̄`. -/
  dbarStar : Module.End ℂ Forms
  /-- First Kähler cross-vanishing identity `∂ ∂̄* + ∂̄* ∂ = 0`. -/
  del_dbarStar_anticomm : del.comp dbarStar + dbarStar.comp del = 0
  /-- Second Kähler cross-vanishing identity `∂̄ ∂* + ∂* ∂̄ = 0`. -/
  dbar_delStar_anticomm : dbar.comp delStar + delStar.comp dbar = 0
  /-- Kähler metric Laplacian identity `Δ_∂ = Δ_{∂̄}`. -/
  laplacian_del_eq_dbar :
    (del.comp delStar + delStar.comp del) = (dbar.comp dbarStar + dbarStar.comp dbar)

/-- Total de Rham formal adjoint `d* := ∂* + ∂̄*`. -/
def KahlerLaplacianPackage.deRhamDStar (K : KahlerLaplacianPackage.{u}) :
    Module.End ℂ K.Forms :=
  K.delStar + K.dbarStar

/-- The `∂`-Laplacian `Δ_∂ := ∂ ∂* + ∂* ∂`. -/
def KahlerLaplacianPackage.laplacianDel (K : KahlerLaplacianPackage.{u}) :
    Module.End ℂ K.Forms :=
  K.del.comp K.delStar + K.delStar.comp K.del

/-- The Dolbeault `∂̄`-Laplacian `Δ_{∂̄} := ∂̄ ∂̄* + ∂̄* ∂̄`. -/
def KahlerLaplacianPackage.laplacianDbar (K : KahlerLaplacianPackage.{u}) :
    Module.End ℂ K.Forms :=
  K.dbar.comp K.dbarStar + K.dbarStar.comp K.dbar

/-- The de Rham `d`-Laplacian `Δ_d := d d* + d* d`. -/
def KahlerLaplacianPackage.laplacianDeRham (K : KahlerLaplacianPackage.{u}) :
    Module.End ℂ K.Forms :=
  K.toDolbeaultComplexPackage.deRhamD.comp K.deRhamDStar +
    K.deRhamDStar.comp K.toDolbeaultComplexPackage.deRhamD

/-- **FUNDAMENTAL KÄHLER LAPLACIAN THEOREM (`Δ_d = Δ_∂ + Δ_{∂̄} = 2 Δ_{∂̄} = 2 Δ_∂`)**:
On any Kähler manifold package, the cross terms `(∂ ∂̄* + ∂̄* ∂)` and `(∂̄ ∂* + ∂* ∂̄)` cancel to
zero, so the de Rham Laplacian equals twice the Dolbeault Laplacian! -/
theorem kahler_laplacianDeRham_eq_add_and_two_dbar (K : KahlerLaplacianPackage.{u}) :
    K.laplacianDeRham = K.laplacianDel + K.laplacianDbar ∧
    K.laplacianDeRham = (2 : ℂ) • K.laplacianDbar ∧
    K.laplacianDeRham = (2 : ℂ) • K.laplacianDel := by
  have hsum : K.laplacianDeRham = K.laplacianDel + K.laplacianDbar := by
    dsimp [KahlerLaplacianPackage.laplacianDeRham, KahlerLaplacianPackage.laplacianDel,
      KahlerLaplacianPackage.laplacianDbar, KahlerLaplacianPackage.deRhamDStar,
      DolbeaultComplexPackage.deRhamD]
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    have hrearr :
        (K.del.comp K.delStar + K.dbar.comp K.delStar +
          (K.del.comp K.dbarStar + K.dbar.comp K.dbarStar)) +
        (K.delStar.comp K.del + K.dbarStar.comp K.del +
          (K.delStar.comp K.dbar + K.dbarStar.comp K.dbar)) =
        (K.del.comp K.delStar + K.delStar.comp K.del) +
        (K.dbar.comp K.dbarStar + K.dbarStar.comp K.dbar) +
        (K.del.comp K.dbarStar + K.dbarStar.comp K.del) +
        (K.dbar.comp K.delStar + K.delStar.comp K.dbar) := by
      abel
    rw [hrearr, K.del_dbarStar_anticomm, K.dbar_delStar_anticomm, add_zero, add_zero]
  have hEq : K.laplacianDel = K.laplacianDbar := K.laplacian_del_eq_dbar
  have h2dbar : K.laplacianDeRham = (2 : ℂ) • K.laplacianDbar := by
    rw [hsum, hEq, ← two_smul ℂ K.laplacianDbar]
  have h2del : K.laplacianDeRham = (2 : ℂ) • K.laplacianDel := by
    rw [hsum, ← hEq, ← two_smul ℂ K.laplacianDel]
  exact ⟨hsum, h2dbar, h2del⟩

/-- **Kähler Harmonic de Rham = Dolbeault Theorem (`ker Δ_d = ker Δ_{∂̄} = ker Δ_∂`)**:
On any Kähler manifold package, a differential form is de Rham harmonic (`Δ_d ω = 0`) if and only
if it is Dolbeault harmonic (`Δ_{∂̄} ω = 0`), if and only if it is `∂`-harmonic (`Δ_∂ ω = 0`)! -/
theorem kahler_harmonic_deRham_eq_dolbeault (K : KahlerLaplacianPackage.{u}) :
    LinearMap.ker K.laplacianDeRham = LinearMap.ker K.laplacianDbar ∧
    LinearMap.ker K.laplacianDeRham = LinearMap.ker K.laplacianDel := by
  obtain ⟨_, h2dbar, h2del⟩ := kahler_laplacianDeRham_eq_add_and_two_dbar K
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  constructor
  · ext ω
    simp only [LinearMap.mem_ker, h2dbar, LinearMap.smul_apply, smul_eq_zero, htwo, false_or]
  · ext ω
    simp only [LinearMap.mem_ker, h2del, LinearMap.smul_apply, smul_eq_zero, htwo, false_or]

-- === SECTION 3: Bigraded Kähler Harmonic Decomposition and Frölicher E₁-Degeneration ===

/-- **Bigraded Kähler Harmonic Package**: extends `KahlerLaplacianPackage` with bidegree projection
operators `bidegreeProj p q : Forms →ₗ[ℂ] Forms` (`π_{p,q} : A• → A^{p,q}`) that are idempotent
(`π_{p,q}² = π_{p,q}`) and commute with the Dolbeault Laplacian `Δ_{∂̄}`. -/
structure BigradedKahlerHarmonicPackage extends KahlerLaplacianPackage.{u} where
  /-- Bidegree projection operator `π_{p,q} : A• → A^{p,q}`. -/
  bidegreeProj : ℕ → ℕ → Module.End ℂ Forms
  /-- Idempotency `π_{p,q} ∘ π_{p,q} = π_{p,q}`. -/
  bidegreeProj_idem : ∀ p q, (bidegreeProj p q).comp (bidegreeProj p q) = bidegreeProj p q
  /-- Commutation of `π_{p,q}` with the Dolbeault Laplacian `Δ_{∂̄}`. -/
  bidegreeProj_comm_laplacianDbar :
    ∀ p q,
      (bidegreeProj p q).comp toKahlerLaplacianPackage.laplacianDbar =
        toKahlerLaplacianPackage.laplacianDbar.comp (bidegreeProj p q)

/-- **Frölicher Harmonic Bidegree Preservation Theorem**:
In any `BigradedKahlerHarmonicPackage`, if `ω` is a de Rham harmonic form
(`ω ∈ ker Δ_d`), then for **every** bidegree `(p, q)`, its `(p, q)`-component `π_{p,q}(ω)` is
simultaneously **Dolbeault harmonic** (`∈ ker Δ_{∂̄}`), **`∂`-harmonic** (`∈ ker Δ_∂`), AND
**de Rham harmonic** (`∈ ker Δ_d`)! -/
theorem frolicher_harmonic_bidegree_proj_mem (B : BigradedKahlerHarmonicPackage.{u})
    (p q : ℕ) {ω : B.Forms} (hω : ω ∈ LinearMap.ker B.laplacianDeRham) :
    B.bidegreeProj p q ω ∈ LinearMap.ker B.laplacianDbar ∧
    B.bidegreeProj p q ω ∈ LinearMap.ker B.laplacianDel ∧
    B.bidegreeProj p q ω ∈ LinearMap.ker B.laplacianDeRham := by
  obtain ⟨hEqDbar, hEqDel⟩ := kahler_harmonic_deRham_eq_dolbeault B.toKahlerLaplacianPackage
  have hω_dbar : B.laplacianDbar ω = 0 := by
    rw [hEqDbar] at hω
    exact hω
  have hproj_dbar : B.bidegreeProj p q ω ∈ LinearMap.ker B.laplacianDbar := by
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun (B.bidegreeProj_comm_laplacianDbar p q) ω
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, hω_dbar, map_zero]
  have hproj_deRham : B.bidegreeProj p q ω ∈ LinearMap.ker B.laplacianDeRham := by
    rw [hEqDbar]
    exact hproj_dbar
  have hproj_del : B.bidegreeProj p q ω ∈ LinearMap.ker B.laplacianDel := by
    rw [← hEqDel]
    exact hproj_deRham
  exact ⟨hproj_dbar, hproj_del, hproj_deRham⟩

end HodgeConjecture.Cohomology
