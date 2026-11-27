/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.Obstructions

/-!
# Analytic / Geometric de Rham–Dolbeault Complex, Kähler Laplacian Identity & Chow–GAGA Bridge

This file advances **Phase 2 (Analytic / Geometric GAGA & de Rham–Dolbeault Bridge)** of the
project roadmap, formalizing the three fundamental analytic-to-algebraic pillars that connect
complex differential geometry (`d = ∂ + ∂̄`, `Δ_d = 2 Δ_{∂̄}`) to algebraic cycles on smooth
projective varieties via **Chow's Theorem (1949)** and **Serre's GAGA (1956)**:

1. **Dolbeault Double Complex & de Rham Exterior Derivative (`DolbeaultComplexPackage`,
   `deRhamD_sq_eq_zero`, `biclosed_le_deRhamClosed`)**:
   From `∂² = 0`, `∂̄² = 0`, and `∂ ∂̄ + ∂̄ ∂ = 0` (Newlander–Nirenberg integrability), the total
   de Rham differential `d := ∂ + ∂̄` satisfies `d² = 0`, and every `(∂, ∂̄)`-biclosed form is
   de Rham closed (`ker ∂ ⊓ ker ∂̄ ≤ ker d`).
2. **Fundamental Kähler Laplacian Theorem & Harmonic Equivalence (`KahlerLaplacianPackage`,
   `kahler_laplacianDeRham_eq_add_and_two_dbar`, `kahler_harmonic_deRham_eq_dolbeault`)**:
   Under the Kähler cross-vanishing identities `∂ ∂̄* + ∂̄* ∂ = 0` and `∂̄ ∂* + ∂* ∂̄ = 0` (derived
   from `[Λ, ∂̄] = -i ∂*`) and `Δ_∂ = Δ_{∂̄}`, the de Rham Laplacian `Δ_d = d d* + d* d` satisfies:
   **`Δ_d = Δ_∂ + Δ_{∂̄} = 2 • Δ_{∂̄} = 2 • Δ_∂`**,
   and consequently the space of **de Rham harmonic forms equals the space of Dolbeault harmonic
   forms**: **`ker Δ_d = ker Δ_{∂̄} = ker Δ_∂`**!
3. **Serre GAGA & Chow Analytic-to-Algebraic Cycle Bridge (`ChowGAGAPackage`,
   `algebraicClasses_eq_range_clAn_of_chowGAGA`,
   `satisfiesHodgeConjectureAt_iff_analytic_surjective`,
   `no_surjective_chowGAGA_on_nonProjectiveTorus`)**:
   On a projective variety `X`, Chow–GAGA surjectivity `Z^p_alg(X)_ℚ ↠ Z^p_an(X^an)_ℚ` identifies
   `Alg^p(X) = range(cl_p^an)` and reduces `SatisfiesHodgeConjectureAt X p` to the **Analytic
   Hodge Conjecture** (representing every rational Hodge class by a closed complex analytic cycle),
   while proving no such surjective analytic-GAGA bridge can exist on `nonProjectiveTorusModel`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Legacy HodgeConjecture.Research

universe u

-- === BÖLÜM 1: Dolbeault Çift Kompleksi (∂, ∂̄) ve de Rham Türevi (d = ∂ + ∂̄, d² = 0) ===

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

-- === BÖLÜM 2: Temel Kähler Laplace Özdeşliği (Δ_d = 2 Δ_{∂̄}) ve Harmonik Form Eşitliği ===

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

-- === BÖLÜM 3: Serre GAGA ve Chow Analitik-Cebirsel Döngü Köprüsü ===

/-- **Chow–GAGA Analytic-to-Algebraic Cycle Bridge** at codimension `p` on a smooth complex
projective variety `X`:
packages the space of rational closed complex analytic cycles `Z^p_an(X^an)_ℚ`, the analytification
functor `Z ↦ Z^an`, the analytic fundamental class map `cl_p^an`, compatibility
`cl_p^an ∘ an = cl_p`, and **Chow's Theorem / Serre GAGA surjectivity** (`an` is surjective!). -/
structure ChowGAGAPackage (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Rational closed complex analytic cycles of codimension `p` on `X^an`. -/
  AnalyticCycles : Type u
  [analyticGroup : AddCommGroup AnalyticCycles]
  [analyticModule : Module ℚ AnalyticCycles]
  /-- Analytification functor `Z ↦ Z^an` from algebraic to analytic cycles. -/
  analytification : RationalCodimCycle X.scheme p →ₗ[ℚ] AnalyticCycles
  /-- Analytic fundamental class / Poincaré–Lelong cycle class map `cl_p^an`. -/
  clAn : AnalyticCycles →ₗ[ℚ] (X.cohomology p).carrier
  /-- Compatibility: `cl_p^an(Z^an) = cl_p(Z)`. -/
  clAn_comp_analytification : clAn.comp analytification = X.cycleClassMap p
  /-- **Chow's Theorem (1949) & Serre GAGA (1956)**: every closed analytic cycle on a projective
  variety is the analytification of an algebraic cycle! -/
  chow_surjective : Function.Surjective analytification

attribute [instance] ChowGAGAPackage.analyticGroup ChowGAGAPackage.analyticModule

/-- **Chow–GAGA Cycle Class Equality (`Alg^p(X) = range(cl_p^an)`)**:
On any projective variety equipped with a `ChowGAGAPackage X p`, the subspace of algebraic cycle
classes equals the subspace of analytic cycle classes! -/
theorem algebraicClasses_eq_range_clAn_of_chowGAGA
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ} (G : ChowGAGAPackage X p) :
    X.algebraicClasses p = LinearMap.range G.clAn := by
  ext v
  simp only [SmoothProjectiveHodgePackage.algebraicClasses, LinearMap.mem_range]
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

/-- **GAGA Reduction of the Hodge Conjecture to the Analytic Hodge Conjecture**:
In the presence of a `ChowGAGAPackage X p` (projective Chow–GAGA), `SatisfiesHodgeConjectureAt X p`
holds **if and only if** every rational Hodge class `v ∈ Hdg^p(X)` is the fundamental class of a
closed complex **analytic** cycle `z ∈ Z^p_an(X^an)_ℚ` (`cl_p^an(z) = v`)! -/
theorem satisfiesHodgeConjectureAt_iff_analytic_surjective
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ} (G : ChowGAGAPackage X p) :
    SatisfiesHodgeConjectureAt X p ↔
      ∀ v ∈ (X.cohomology p).hodgeClasses, ∃ z : G.AnalyticCycles, G.clAn z = v := by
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

/-- **Kähler Analytic-to-Cycle Bridge** on a general `CompactKahlerHodgePackage` `M` at
codimension `p`: tests whether analytic cycles `AnalyticCycles` surject from `M.Cycles p` and
factor `M.cycleClassMap p` (which holds on projective varieties by Chow–GAGA, but fails on
non-projective Kähler tori). -/
structure KahlerChowGAGAPackage (M : CompactKahlerHodgePackage.{u}) (p : ℕ) where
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
On our separated non-projective Kähler 2-torus counterexample (`nonProjectiveTorusModel :
CompactKahlerHodgePackage.{0}`), NO `KahlerChowGAGAPackage` at codimension `1` can have an analytic
cycle class map surjecting onto `Hdg¹(T)` — isolating **Chow–GAGA projectivity** as the exact
dividing line between projective varieties (where Lefschetz `(1, 1)` holds via GAGA) and
non-projective Kähler manifolds! -/
theorem no_surjective_chowGAGA_on_nonProjectiveTorus
    (G : KahlerChowGAGAPackage nonProjectiveTorusModel 1) :
    ¬ (∀ v ∈ (nonProjectiveTorusModel.cohomology 1).hodgeClasses,
        ∃ z : G.AnalyticCycles, G.clAn z = v) := by
  intro hAn
  have hHodge1 : SatisfiesKahlerHodgeConjectureAt nonProjectiveTorusModel 1 := by
    intro v hv
    obtain ⟨z, hz⟩ := hAn v hv
    obtain ⟨c, rfl⟩ := G.chow_surjective z
    refine ⟨c, ?_⟩
    have h := LinearMap.congr_fun G.clAn_comp_analytification c
    rw [← hz]
    simpa using h.symm
  exact not_satisfiesHodgeConjectureAt_nonProjectiveTorus hHodge1

end HodgeConjecture.Cohomology
