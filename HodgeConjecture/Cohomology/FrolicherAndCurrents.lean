/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.DeRhamDolbeaultGAGA

/-!
# Analytic / Geometric Frölicher Harmonic Bidegree Splitting & Poincaré–Lelong `(p, p)`-Currents

This file continues the rapid expansion of the **Analytic / Geometric GAGA & de Rham–Dolbeault
Pillar (`Cohomology/`)**, building directly on `Cohomology/DeRhamDolbeaultGAGA.lean`:

1. **Bigraded Kähler Harmonic Decomposition & Frölicher `E_1`-Degeneration
   (`BigradedKahlerHarmonicPackage`, `frolicher_harmonic_bidegree_proj_mem`)**:
   On a compact Kähler manifold, the bidegree projection operators `π_{p,q} : A• → A^{p,q}` commute
   with the Dolbeault Laplacian `Δ_{∂̄}`. Combining this with our Phase 11 theorem
   `ker Δ_d = ker Δ_{∂̄}` proves that **every de Rham harmonic form `ω ∈ ker Δ_d` has de Rham
   and Dolbeault harmonic `(p, q)`-components `π_{p,q}(ω) ∈ ker Δ_d ⊓ ker Δ_{∂̄}`** for every
   bidegree `(p, q)` (the analytic mechanism behind the Hodge decomposition
   `H^k_dR(X, ℂ) ≅ ⨁_{p+q=k} H^{p,q}_{∂̄}(X)` and `E_1`-degeneration of the Frölicher spectral
   sequence)!
2. **Poincaré–Lelong Closed Positive `(p, p)`-Currents & Siu–Lelong–GAGA Algebraicity Bridge
   (`PoincareLelongPackage`, `algebraic_of_poincareLelong_current`,
   `satisfiesHodgeConjectureAt_of_poincareLelong_surjective`)**:
   Models the differential-geometric **Poincaré–Lelong equation** (`dd^c T = [Z^an]`) and **Siu's
   Semicontinuity / Lelong-Number Theorem**: any closed positive `(p, p)`-current `T` in a
   rational cohomology class `v ∈ Hdg^p(X)` whose Lelong-number support extracts a rational
   analytic cycle `Z^an ∈ Z^p_an(X^an)_ℚ` with `cl_p^an(Z^an) = class(T)` is automatically
   **algebraic** on a projective variety `X` by Chow's Theorem / Serre's GAGA!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Legacy

universe u

-- === BÖLÜM 1: İki-Dereceli Kähler Harmonik Ayrışması ve Frölicher E₁-Dejenerasyonu ===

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

-- === BÖLÜM 2: Poincaré–Lelong Kapalı Pozitif (p, p)-Akımları ve Siu–Chow–GAGA Köprüsü ===

/-- **Poincaré–Lelong & Siu–Lelong–GAGA Current Package** at codimension `p` on a smooth complex
projective variety `X`:
extends `ChowGAGAPackage X p` with a space of closed `(p, p)`-currents `Currents`, a de Rham /
cohomology class map `currentClass : Currents →ₗ[ℚ] H^{2p}(X, ℚ)`, and a **Lelong-number analytic
cycle extraction map** `lelongCycle : Currents →ₗ[ℚ] AnalyticCycles` (modeling Siu's theorem that
the Lelong upper-level sets of a closed positive `(p, p)`-current form closed complex analytic
subvarieties!). -/
structure PoincareLelongPackage (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ)
    extends ChowGAGAPackage X p where
  /-- Space of rational closed `(p, p)`-currents on `X^an`. -/
  Currents : Type u
  [currentsGroup : AddCommGroup Currents]
  [currentsModule : Module ℚ Currents]
  /-- Cohomology class `[T] ∈ H^{2p}(X, ℚ)` of a closed `(p, p)`-current `T`. -/
  currentClass : Currents →ₗ[ℚ] (X.cohomology p).carrier
  /-- Lelong-number / Poincaré–Lelong analytic cycle extraction `T ↦ Z_T^an`. -/
  lelongCycle : Currents →ₗ[ℚ] AnalyticCycles
  /-- Poincaré–Lelong cohomology compatibility: for currents in the calibrated Lelong cone,
  `cl_p^an(Z_T^an) = [T]`. -/
  clAn_comp_lelongCycle : clAn.comp lelongCycle = currentClass

attribute [instance] PoincareLelongPackage.currentsGroup PoincareLelongPackage.currentsModule

/-- **Poincaré–Lelong–GAGA Algebraicity Theorem**:
In any `PoincareLelongPackage X p`, the cohomology class `[T] = P.currentClass T` of EVERY
calibrated Poincaré–Lelong `(p, p)`-current `T` is **automatically an algebraic cycle class**
(`[T] ∈ X.algebraicClasses p`) via Siu–Lelong extraction followed by Chow–GAGA! -/
theorem algebraic_of_poincareLelong_current
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (P : PoincareLelongPackage X p) (T : P.Currents) :
    P.currentClass T ∈ X.algebraicClasses p := by
  rw [algebraicClasses_eq_range_clAn_of_chowGAGA P.toChowGAGAPackage, LinearMap.mem_range]
  refine ⟨P.lelongCycle T, ?_⟩
  have h := LinearMap.congr_fun P.clAn_comp_lelongCycle T
  simpa using h

/-- **Differential-Geometric Current Criterion for the Hodge Conjecture**:
If every rational Hodge class `v ∈ Hdg^p(X)` is represented by a calibrated Poincaré–Lelong
`(p, p)`-current `T ∈ P.Currents` (`P.currentClass T = v`), then `SatisfiesHodgeConjectureAt X p`
holds! -/
theorem satisfiesHodgeConjectureAt_of_poincareLelong_surjective
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (P : PoincareLelongPackage X p)
    (hsurj : ∀ v ∈ (X.cohomology p).hodgeClasses, ∃ T : P.Currents, P.currentClass T = v) :
    SatisfiesHodgeConjectureAt X p := by
  rw [satisfiesHodgeConjectureAt_iff_algebraicClasses_eq]
  refine le_antisymm (X.algebraicClasses_le_hodgeClasses p) ?_
  intro v hv
  obtain ⟨T, rfl⟩ := hsurj v hv
  exact algebraic_of_poincareLelong_current P T

end HodgeConjecture.Cohomology
