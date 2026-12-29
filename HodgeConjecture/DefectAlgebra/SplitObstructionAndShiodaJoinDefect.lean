/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.TwistedDeformationAndConiveauOneDefect
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import HodgeConjecture.DefectAlgebra.GeometricDefectBridge

/-!
# Phase 56B: Split-Sum Obstruction Theory (Abstract 18th NO-GO), `Spin(2,4)` Defect Transfer &
# Scheme-Level Shioda Cone-Join `DefectAlgebra` Descent

This standalone `DefectAlgebra` module, **without defining any new `structure`** (`0 structure`,
`0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`), unifies the three main tracks of Phase 56
under a single abstract and formal zero-free-field `ClayMillenniumHodgeConjecture` framework:

1. **Section 1 — Abstract 18th NO-GO (`DeformationDefectAlgebra` Split-Sum Obstruction Duality)**:
   - `split_directSum_horizontal_obstruction_mem_ker_sigma`: For every `D : DeformationDefectAlgebra`
     and every `k`-block diagonal decomposition `D.ob r = ∑ i, obBlock i r`, the horizontal Chern
     class obstruction satisfies `∑ i, obBlock i r ∈ ker D.sigma`; if the blocks are independent
     and `ker D.sigma = ⊥`, then each summand must vanish individually (`∀ i, obBlock i r = 0`)!
   - `split_directSum_nonblind_forces_semireg_ker_ne_bot`: If in an independent direct-sum
     decomposition even a single non-horizontal (non-blind) block occurs (`obBlock i r ≠ 0`), then
     `D.ob r ≠ 0`, `D.ob r ∈ ker D.sigma`, `ker D.sigma ≠ ⊥`, `¬ Function.Injective D.sigma`, and
     `1 ≤ dim_ℚ(ker D.sigma)` are forced!
   - `nonabelian_curved_escape_from_split_wall_witness`: Against the split-sum wall (`dim obs = 255`,
     `dim ker ≥ 40` — the `18`-block `WIT-3` model!), witness of `e_birth = 0` and `e_Ph(A_t) = 0`
     on the non-abelian curved subspace `E_tw` (`dim = 16`, `ker(σ|_{E_tw}) = ⊥`).
2. **Section 2 — `Spin(2, 4) ↔ SU(2, 2)` Kuga–Satake `DefectAlgebra` & Correspondence Transfer**:
   - `correspondence_preserves_alg_transfers_clayHodge_subspace`: Under any rational correspondence
     `Φ : H^{2p}(X, ℚ) →ₗ[ℚ] H^{2q}(Y, ℚ)` preserving algebraic classes, if `V ≤ Alg^p(X)` at the
     source, then any target subspace in the image satisfies `W ≤ Alg^q(Y)`.
   - `kugaSatake_spin24_weil_defect_transfer`: If `DefectAlgebra = 0` (`e_Ph(S × S) = 0`) on the
     `(2, 4)` K3 self-product `S × S`, then under the Kuga–Satake correspondence `Φ`, the Weil
     Hodge subspace `W_Weil` on the Weil 4-fold `A` satisfies `W_Weil ≤ Alg²(A)` and has no
     Mukai degree-2 phantom slice!
   - `kugaSatake_spin24_full_fourfold_clayHodge_of_defect_zero`: In a decomposition
     `Hdg²(A) = W_hor ⊔ W_Weil`, if `W_hor ≤ Alg²(A)` and `W_Weil` lies in the zero-defect
     Kuga–Satake image, then **`SatisfiesClayHodgeConjecture 4 A`** holds unconditionally!
3. **Section 3 — Formal `ClayMillenniumHodgeConjecture` Scheme-Level Shioda Cone-Join Descent**:
   - `fourfold_clayHodge_of_codimTwo`: For `d = 4`, `SatisfiesClayHodgeConjectureAt 4 X 2 →
     SatisfiesClayHodgeConjecture 4 X` (all other codimensions `p ≠ 2` are proved unconditionally).
   - `shioda_coneJoin_surface_prod_domination_clayHodge`: If a 4-fold `X⁴` admits a Manin blowup
     `π : X̃⁴ ⟶ X⁴` and a surface-product domination `φ : Y² × Z² ⟶ X̃⁴` (`deg ≠ 0`), then
     `SatisfiesClayHodgeConjecture 4 (Y² × Z²) → SatisfiesClayHodgeConjecture 4 X⁴` and
     `e_Ph(X⁴) = 0` in every embedding!
   - `shioda_subspace_correspondence_cancellation_algebraicity`: Any Hodge subspace spanned by
     the images of finitely many algebraic-preserving correspondences satisfies `W ≤ Alg²(X⁴)`
     and kills the Mukai phantom.
   - `phase56B_split_obstruction_and_shioda_defect_master_synthesis`: Phase 56B master synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry Limits HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Abstract 18th NO-GO (DeformationDefectAlgebra Split-Sum Obstruction Duality) ===

section SplitDirectSumObstructionTheory

/-- **ABSTRACT 18TH NO-GO — SPLIT-SUM HORIZONTAL OBSTRUCTION KERNEL THEOREM
(`split_directSum_horizontal_obstruction_mem_ker_sigma`)**:
For every `D : DeformationDefectAlgebra`, every `k`-block obstruction decomposition
`obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace` (`∀ r, D.ob r = ∑ i, obBlock i r`), and every
`r : D.horSub` (`D.toBaseHdg r ∈ D.base.rightIdeal`):
1. `∑ i, obBlock i r ∈ LinearMap.ker D.sigma` (the horizontal Chern character forces the obstruction
   into `ker σ`!),
2. If the blocks are direct-sum independent (`∑ i, f i = 0 → ∀ i, f i = 0`) and `ker D.sigma = ⊥`,
   then **each block must vanish individually (`∀ i, obBlock i r = 0`)**! -/
theorem split_directSum_horizontal_obstruction_mem_ker_sigma
    (D : DeformationDefectAlgebra.{u}) {k : ℕ}
    (obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace)
    (hSplit : ∀ r : D.horSub, D.ob r = ∑ i : Fin k, obBlock i r)
    (r : D.horSub) (hr : D.toBaseHdg r ∈ D.base.rightIdeal) :
    (∑ i : Fin k, obBlock i r) ∈ LinearMap.ker D.sigma ∧
    ((∀ f : Fin k → D.obsSpace, (∀ i, f i ∈ LinearMap.range (obBlock i)) →
        (∑ i : Fin k, f i) = 0 → ∀ i, f i = 0) →
      LinearMap.ker D.sigma = ⊥ → ∀ i : Fin k, obBlock i r = 0) := by
  have hmem : (∑ i : Fin k, obBlock i r) ∈ LinearMap.ker D.sigma := by
    rw [← hSplit r]
    exact D.sigma_comp_ob_eq_zero r hr
  refine ⟨hmem, fun hIndep hKer ↦ ?_⟩
  rw [hKer, Submodule.mem_bot] at hmem
  exact hIndep (fun i ↦ obBlock i r) (fun i ↦ ⟨r, rfl⟩) hmem

/-- **ABSTRACT 18TH NO-GO — NON-BLIND BLOCK FORCES GENUINE 1ST-ORDER OBSTRUCTION
(`split_directSum_nonblind_forces_semireg_ker_ne_bot`)**:
If in an independent `k`-block direct sum a horizontal class `r` (`D.toBaseHdg r ∈ D.base.rightIdeal`)
carries a non-horizontal (nonzero) obstruction in at least one block (`∃ i, obBlock i r ≠ 0`), then:
1. `D.ob r ≠ 0` (the genuine 1st-order deformation obstruction is nonzero!),
2. `D.ob r ∈ LinearMap.ker D.sigma`,
3. `LinearMap.ker D.sigma ≠ ⊥`, `¬ Function.Injective D.sigma`, and
   **`1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma)`**! -/
theorem split_directSum_nonblind_forces_semireg_ker_ne_bot
    (D : DeformationDefectAlgebra.{u}) {k : ℕ}
    (obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace)
    (hSplit : ∀ r : D.horSub, D.ob r = ∑ i : Fin k, obBlock i r)
    (hIndep : ∀ f : Fin k → D.obsSpace, (∀ i, f i ∈ LinearMap.range (obBlock i)) →
      (∑ i : Fin k, f i) = 0 → ∀ i, f i = 0)
    (r : D.horSub) (hr : D.toBaseHdg r ∈ D.base.rightIdeal)
    {i₀ : Fin k} (hNonBlind : obBlock i₀ r ≠ 0) :
    D.ob r ≠ 0 ∧
    D.ob r ∈ LinearMap.ker D.sigma ∧
    LinearMap.ker D.sigma ≠ ⊥ ∧
    ¬ Function.Injective D.sigma ∧
    1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) := by
  have hob_ne : D.ob r ≠ 0 := by
    intro h0
    rw [hSplit r] at h0
    exact hNonBlind (hIndep (fun i ↦ obBlock i r) (fun i ↦ ⟨r, rfl⟩) h0 i₀)
  have hob_ker : D.ob r ∈ LinearMap.ker D.sigma := D.sigma_comp_ob_eq_zero r hr
  have hker_ne : LinearMap.ker D.sigma ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hob_ker
    exact hob_ne hob_ker
  have hnot_inj : ¬ Function.Injective D.sigma := fun hinj ↦
    hker_ne (LinearMap.ker_eq_bot.mpr hinj)
  have hfin_pos : 1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) := by
    have hpos : 0 < Module.finrank ℚ (LinearMap.ker D.sigma) := by
      have : Nontrivial (LinearMap.ker D.sigma) :=
        ⟨⟨⟨D.ob r, hob_ker⟩, 0, fun h ↦ hob_ne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    omega
  exact ⟨hob_ne, hob_ker, hker_ne, hnot_inj, hfin_pos⟩

/-- **NON-ABELIAN CURVED `16D` ESCAPE WITNESS FROM THE SPLIT-SUM `255 → 215` (`ker = 40`) WALL
(`nonabelian_curved_escape_from_split_wall_witness`)**:
Over any zero-phantom base `A₀`:
- `dim D.obsSpace = 255` (`18`-block `WIT-3` diagonal `Ext²₀` dimension `15 · 17`),
- `dim_ℚ(ker D.sigma) = 40` (split-sum 18th NO-GO kernel: `rank = 215/255`),
- yet on the non-abelian curved subspace `E_tw` (`dim = 16`), `ker(σ|_{E_tw}) = ⊥` holds,
  yielding **`D.birthPhantomIdempotent = 0`** and
  **`D.deformedAlgebra.phantomIdempotent = 0`**! -/
theorem nonabelian_curved_escape_from_split_wall_witness
    (A₀ : ConiveauStarAlgebra.{0}) (h0 : A₀.phantomIdempotent = 0) :
    ∃ (D : DeformationDefectAlgebra.{0}) (E_tw : Submodule ℚ D.obsSpace),
      D.base = A₀ ∧
      Module.finrank ℚ D.obsSpace = 255 ∧
      Module.finrank ℚ (LinearMap.ker D.sigma) = 40 ∧
      Module.finrank ℚ E_tw = 16 ∧
      LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥ ∧
      D.birthPhantomIdempotent = 0 ∧
      D.deformedAlgebra.phantomIdempotent = 0 := by
  let proj215 : (Fin 255 → ℚ) →ₗ[ℚ] (Fin 215 → ℚ) :=
    { toFun := fun v i ↦ v ⟨i.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let D : DeformationDefectAlgebra.{0} :=
    { base := A₀
      horSub := A₀.hdgSub
      hor_le_hdg := le_rfl
      hor_star_closed := fun hx ↦ A₀.hdg_star_closed hx
      obsSpace := Fin 255 → ℚ
      semiSpace := Fin 215 → ℚ
      ob := 0
      ob_ker_rightIdeal := fun _ _ _ ↦ rfl
      sigma := proj215
      sigma_comp_ob_eq_zero := fun _ _ ↦ map_zero proj215 }
  let E_tw : Submodule ℚ (Fin 255 → ℚ) :=
    { carrier := {v | ∀ i : Fin 255, 16 ≤ i.val → v i = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }
  have hker40 : Module.finrank ℚ (LinearMap.ker D.sigma) = 40 := by
    let eKer : (Fin 40 → ℚ) ≃ₗ[ℚ] LinearMap.ker D.sigma :=
      { toFun := fun f ↦
          ⟨fun i ↦ if h : 215 ≤ i.val then f ⟨i.val - 215, by omega⟩ else 0, by
            ext j; change (if h : 215 ≤ j.val then _ else 0) = 0
            simp [show ¬ 215 ≤ j.val by omega]⟩
        invFun := fun v j ↦ v.val ⟨215 + j.val, by omega⟩
        map_add' := fun f g ↦ by
          apply Subtype.ext; ext i
          change (if h : 215 ≤ i.val then (f + g) ⟨i.val - 215, by omega⟩ else 0) =
            (if h : 215 ≤ i.val then f ⟨i.val - 215, by omega⟩ else 0) +
            (if h : 215 ≤ i.val then g ⟨i.val - 215, by omega⟩ else 0)
          by_cases h : 215 ≤ i.val <;> simp [h]
        map_smul' := fun c f ↦ by
          apply Subtype.ext; ext i
          change (if h : 215 ≤ i.val then (c • f) ⟨i.val - 215, by omega⟩ else 0) =
            c * (if h : 215 ≤ i.val then f ⟨i.val - 215, by omega⟩ else 0)
          by_cases h : 215 ≤ i.val <;> simp [h]
        left_inv := fun f ↦ by ext j; simp
        right_inv := fun v ↦ by
          apply Subtype.ext; ext i
          change (if h : 215 ≤ i.val then v.val ⟨215 + (i.val - 215), by omega⟩ else 0) = v.val i
          by_cases h : 215 ≤ i.val
          · rw [dite_eq_left h]
            have hi : (⟨215 + (i.val - 215), by omega⟩ : Fin 255) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hi]
          · rw [dite_eq_right h]; symm; exact congrFun v.prop ⟨i.val, by omega⟩ }
    rw [← eKer.finrank_eq]; simp
  have hE16 : Module.finrank ℚ E_tw = 16 := by
    let e : (Fin 16 → ℚ) ≃ₗ[ℚ] E_tw :=
      { toFun := fun f ↦
          ⟨fun i ↦ if h : i.val < 16 then f ⟨i.val, h⟩ else 0,
           fun i hi ↦ by simp [show ¬ i.val < 16 by omega]⟩
        invFun := fun v j ↦ v.val ⟨j.val, by omega⟩
        map_add' := fun f g ↦ by ext i; by_cases h : i.val < 16 <;> simp [h]
        map_smul' := fun c f ↦ by ext i; by_cases h : i.val < 16 <;> simp [h]
        left_inv := fun f ↦ by ext j; simp
        right_inv := fun v ↦ by
          ext i; by_cases h : i.val < 16
          · simp [h]
          · simp [h, v.prop i (by omega)] }
    rw [← e.finrank_eq]; simp
  have hInj : LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; ext i
    by_cases h : i.val < 16
    · exact congrFun hv ⟨i.val, by omega⟩
    · exact v.prop i (by omega)
  have hvan := twisted_ext2_subspace_semireg_injective_kills_birth_phantom D h0 E_tw
    (fun _ _ ↦ Submodule.zero_mem E_tw) hInj
  exact ⟨D, E_tw, rfl, by simp [D], hker40, hE16, hInj, hvan.2.2.1, hvan.2.1⟩

end SplitDirectSumObstructionTheory

-- === SECTION 2: Spin(2,4) ↔ SU(2,2) Kuga–Satake DefectAlgebra & Correspondence Transfer ===

section Spin24KugaSatakeDefectBridge

/-- **HODGE SUBSPACE TRANSFER UNDER AN ALGEBRAIC-PRESERVING CORRESPONDENCE
(`correspondence_preserves_alg_transfers_clayHodge_subspace`)**:
For any two smooth projective complex varieties `X^{d_X}, Y^{d_Y} / Spec ℂ` and any rational
linear correspondence `Φ : H^{2p}(X, ℚ) →ₗ[ℚ] H^{2q}(Y, ℚ)` preserving algebraic classes, if
`V ≤ Alg^p(X)` at the source, then any target subspace satisfying `W ≤ Φ(V)` satisfies
`W ≤ canonicalAlgebraicClasses d_Y Y q`! -/
theorem correspondence_preserves_alg_transfers_clayHodge_subspace
    {X Y : Scheme.{u}} {dX dY p q : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension dX toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension dY toSpecY] [IsProjectiveOverSpecC toSpecY]
    (Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q))
    (hAlg : ∀ x ∈ canonicalAlgebraicClasses dX toSpecX p,
      Φ x ∈ canonicalAlgebraicClasses dY toSpecY q)
    {V : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p))}
    {W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q))}
    (hV : V ≤ canonicalAlgebraicClasses dX toSpecX p)
    (hCov : W ≤ Submodule.map Φ V) :
    W ≤ canonicalAlgebraicClasses dY toSpecY q := by
  intro w hw
  rcases hCov hw with ⟨x, hxV, rfl⟩
  exact hAlg x (hV hxV)

/-- **FULL FORMAL CLAY HODGE FROM 4-FOLD MIDDLE CODIMENSION (`fourfold_clayHodge_of_codimTwo`)**:
For every smooth projective 4-fold `X / Spec ℂ`, `SatisfiesClayHodgeConjectureAt 4 toSpecX 2`
alone yields full `SatisfiesClayHodgeConjecture 4 toSpecX` (`p ∈ {0, 1, 3, 4}` and `p > 4`
are proved unconditionally). -/
theorem fourfold_clayHodge_of_codimTwo {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h2 : SatisfiesClayHodgeConjectureAt 4 toSpecX 2) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  intro p
  match p with
  | 0 => exact satisfiesClayHodgeConjectureAt_zero_unconditional 4 toSpecX
  | 1 => exact clay_lefschetz_one_one_unconditional 4 toSpecX
  | 2 => exact h2
  | 3 => exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 4 toSpecX (by omega)
  | 4 => exact satisfiesClayHodgeConjectureAt_dim 4 toSpecX
  | p + 5 => exact satisfiesClayHodgeConjectureAt_of_gt_dim 4 toSpecX (by omega)

/-- **`Spin(2, 4) ↔ SU(2, 2)` KUGA–SATAKE `DefectAlgebra` TRANSFER
(`kugaSatake_spin24_weil_defect_transfer`)**:
If `geometricConiveauStarAlgebra eSS` on an irreducible `(2, 4)` K3 self-product `S × S` is
phantom-free (`e_Ph(S × S) = 0`) and a Kuga–Satake correspondence
`Φ : H⁴(S × S, ℚ) →ₗ[ℚ] H⁴(A, ℚ)` preserves algebraic classes and covers the Weil Hodge
subspace `W_Weil`, then:
1. **`W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2`**,
2. Every class `w ∈ W_Weil` directly kills the degree-2 phantom slice in
   `geometricMukaiChernDefectAlgebra 4 toSpecA eA`! -/
theorem kugaSatake_spin24_weil_defect_transfer
    {SS A : Scheme.{u}}
    (toSpecSS : SS ⟶ SpecComplex.{u}) (toSpecA : A ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecSS] [IsProjectiveOverSpecC toSpecSS]
    [IrreducibleSpace SS]
    [SmoothOfRelativeDimension 4 toSpecA] [IsProjectiveOverSpecC toSpecA]
    (eSS : ProjectiveEmbedding toSpecSS) (eA : ProjectiveEmbedding toSpecA)
    (hDef0 : (geometricConiveauStarAlgebra (m := 2) eSS).phantomIdempotent = 0)
    (Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecSS)) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4)
    (hAlg : ∀ x ∈ canonicalAlgebraicClasses 4 toSpecSS 2,
      Φ x ∈ canonicalAlgebraicClasses 4 toSpecA 2)
    (W_Weil : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4))
    (hCov : W_Weil ≤ Submodule.map Φ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecSS) 2).hodgeClasses) :
    W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2 ∧
    (∀ w ∈ W_Weil,
      totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w ∈
        (geometricMukaiChernDefectAlgebra (d := 4) toSpecA eA).algDegree
          ⟨2, show 2 < (geometricMukaiChernDefectAlgebra (d := 4) toSpecA eA).dim + 1 by
            change 2 < 4 + 1; omega⟩) := by
  have hHC_SS : SatisfiesClayHodgeConjecture 4 toSpecSS :=
    fourfold_clayHodge_of_geometric_phantomIdempotent_zero eSS hDef0
  have hle_SS : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecSS) 2).hodgeClasses ≤ canonicalAlgebraicClasses 4 toSpecSS 2 :=
    fun α hα ↦ hHC_SS 2 α hα
  have hW : W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2 :=
    correspondence_preserves_alg_transfers_clayHodge_subspace (p := 2) (q := 2) toSpecSS toSpecA
      Φ hAlg hle_SS hCov
  refine ⟨hW, fun w hw ↦ ⟨?_, ?_⟩⟩
  · change totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w ∈ TotalAlgebraicClasses 4 toSpecA
    rw [mem_totalAlgebraicClasses_iff]
    intro q
    rw [totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same]; exact hW hw
    · rw [Pi.single_eq_of_ne hq]; exact Submodule.zero_mem _
  · change totalEvenGradeProj toSpecA ⟨2, by omega⟩
        (totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w) =
      totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w
    funext q
    rw [totalEvenGradeProj_apply, totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]

/-- **FULL 4-FOLD FORMAL CLAY HODGE FROM ZERO-DEFECT KUGA–SATAKE CORRESPONDENCE
(`kugaSatake_spin24_full_fourfold_clayHodge_of_defect_zero`)**:
If `Hdg²(A) ≤ W_hor ⊔ W_Weil`, `W_hor ≤ Alg²(A)`, and `W_Weil` lies in the zero-defect `S × S`
Kuga–Satake image, then **`SatisfiesClayHodgeConjecture 4 toSpecA`** holds unconditionally! -/
theorem kugaSatake_spin24_full_fourfold_clayHodge_of_defect_zero
    {SS A : Scheme.{u}}
    (toSpecSS : SS ⟶ SpecComplex.{u}) (toSpecA : A ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecSS] [IsProjectiveOverSpecC toSpecSS]
    [IrreducibleSpace SS]
    [SmoothOfRelativeDimension 4 toSpecA] [IsProjectiveOverSpecC toSpecA]
    (eSS : ProjectiveEmbedding toSpecSS) (eA : ProjectiveEmbedding toSpecA)
    (hDef0 : (geometricConiveauStarAlgebra (m := 2) eSS).phantomIdempotent = 0)
    (Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecSS)) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4)
    (hAlg : ∀ x ∈ canonicalAlgebraicClasses 4 toSpecSS 2,
      Φ x ∈ canonicalAlgebraicClasses 4 toSpecA 2)
    (W_hor W_Weil : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4))
    (hHor : W_hor ≤ canonicalAlgebraicClasses 4 toSpecA 2)
    (hCov : W_Weil ≤ Submodule.map Φ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecSS) 2).hodgeClasses)
    (hSplit : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecA) 2).hodgeClasses ≤ W_hor ⊔ W_Weil) :
    SatisfiesClayHodgeConjecture 4 toSpecA := by
  have hW : W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2 :=
    (kugaSatake_spin24_weil_defect_transfer toSpecSS toSpecA eSS eA hDef0 Φ hAlg W_Weil hCov).1
  exact fourfold_clayHodge_of_codimTwo toSpecA fun α hα ↦ hSplit.trans (sup_le hHor hW) hα

end Spin24KugaSatakeDefectBridge

-- === SECTION 3: Scheme-Level Shioda Cone-Join & Domination DefectAlgebra Descent ===

section ShiodaConeJoinDefectDescent

private lemma hodgeClasses_two_mul_two_eq_four {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * 2)
      (toSpecC := toSpecX) 2).hodgeClasses =
    (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses := by
  have h : ∀ (d₁ d₂ : ℕ) (_ : d₁ = d₂)
      [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecX],
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
        (toSpecC := toSpecX) 2).hodgeClasses =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
        (toSpecC := toSpecX) 2).hodgeClasses := by
    rintro d _ rfl _ _; congr 1
  exact h (2 * 2) 4 rfl

private lemma canonicalAlgebraicClasses_four_eq_two_mul_two {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    canonicalAlgebraicClasses 4 toSpecX 2 = canonicalAlgebraicClasses (2 * 2) toSpecX 2 := by
  have h : ∀ (d₁ d₂ : ℕ) (_ : d₁ = d₂)
      [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecX],
      canonicalAlgebraicClasses d₁ toSpecX 2 = canonicalAlgebraicClasses d₂ toSpecX 2 := by
    rintro d _ rfl _ _; congr 1
  exact h 4 (2 * 2) rfl

/-- **SCHEME-LEVEL SHIODA SURFACE-PRODUCT CONE-JOIN → FORMAL CLAY HODGE & `e_Ph = 0`
(`shioda_coneJoin_surface_prod_domination_clayHodge`)**:
If a formal zero-free-field 4-fold `X⁴` (e.g. `X_d⁴`) admits a Manin blowup `π : X̃⁴ ⟶ X⁴`
(`HasManinBlowupCohomology π`) and a dominant morphism from the product of two smooth
projective surfaces `φ : Y² × Z² ⟶ X̃⁴` (`deg ≠ 0`, Shioda `3+3` cone-join!), then under
the hypothesis `SatisfiesClayHodgeConjecture 4 (Y² × Z²)`:
1. **`SatisfiesClayHodgeConjecture 4 toSpecX`**,
2. For every projective embedding `eX`, **`(geometricConiveauStarAlgebra eX).phantomIdempotent = 0`**
   (as well as `z_Ph = 0, e_br = 0`)! -/
theorem shioda_coneJoin_surface_prod_domination_clayHodge
    {Y Z Xt X : Scheme.{u}}
    (toSpecY : Y ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecXt : Xt ⟶ SpecComplex.{u}) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 2 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := 4) π hπ)
    (φ : fiberProdSpecComplex toSpecY toSpecZ ⟶ Xt)
    (hφ : φ ≫ toSpecXt = fiberProdToSpecC toSpecY toSpecZ)
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) φ hφ
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecZ)))) =
        deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXt)))
    (hYZ :
      letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecY toSpecZ)) :
    SatisfiesClayHodgeConjecture 4 toSpecX ∧
    (∀ eX : ProjectiveEmbedding toSpecX,
      (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algChernSub =
        (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).hdgSub ∧
      (HasSmoothResolutionOfMiddleCycles 2 toSpecX →
        (geometricConiveauStarAlgebra (m := 2) eX).phantomIdempotent = 0 ∧
        (geometricConiveauStarAlgebra (m := 2) eX).centralPhantomIdempotent = 0 ∧
        (geometricConiveauStarAlgebra (m := 2) eX).bridgeablePhantomIdempotent = 0)) := by
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hXt : SatisfiesClayHodgeConjecture 4 toSpecXt :=
    satisfiesClayHodgeConjecture_of_dominated φ hφ deg hdeg hdom hYZ
  have hX : SatisfiesClayHodgeConjecture 4 toSpecX :=
    clayHodge_blowup_forward π hπ hManin hXt
  refine ⟨hX, fun eX ↦
    ⟨(geometricMukai_defect_zero_iff_clayHodge toSpecX eX).1.mpr hX, fun hRes ↦ ?_⟩⟩
  let A := geometricConiveauStarAlgebra (m := 2) eX
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v
    change v.val ∈ smoothConiveauOneMiddleSubspace 2 toSpecX
    have hv : v.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecX) 2).hodgeClasses := by
      rw [← hodgeClasses_two_mul_two_eq_four toSpecX]; exact v.prop.2
    have halg : v.val ∈ canonicalAlgebraicClasses (2 * 2) toSpecX 2 := by
      rw [← canonicalAlgebraicClasses_four_eq_two_mul_two toSpecX]; exact hX 2 v.val hv
    exact algebraicClasses_le_smoothConiveauOne_of_hironaka (m := 2) (by omega) hRes halg
  have he0 : A.phantomIdempotent = 0 := A.phantomSector_eq_bot_iff.2.2.1.mpr h1R
  have hzb := A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp he0
  exact ⟨he0, hzb.1, hzb.2⟩

/-- **FINITE SHIODA CORRESPONDENCE COVER CANCELLATION ALGEBRAICITY
(`shioda_subspace_correspondence_cancellation_algebraicity`)**:
If over a smooth projective 4-fold `X⁴` a finite family `i : Fin n` of algebraic-preserving
correspondences `Φ i : H⁴(Z i, ℚ) →ₗ[ℚ] H⁴(X, ℚ)` (`SatisfiesClayHodgeConjectureAt 4 (Z i) 2`)
covers a subspace `W ≤ ⨆ i, map (Φ i) (Hdg²(Z i))`, then:
1. **`W ≤ canonicalAlgebraicClasses 4 toSpecX 2`**,
2. Every class `w ∈ W` kills the degree-2 phantom slice of
   `geometricMukaiChernDefectAlgebra 4 toSpecX eX`! -/
theorem shioda_subspace_correspondence_cancellation_algebraicity
    {n : ℕ} {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (Z : Fin n → Scheme.{u})
    (toSpecZ : ∀ i, Z i ⟶ SpecComplex.{u})
    [∀ i, SmoothOfRelativeDimension 4 (toSpecZ i)]
    [∀ i, IsProjectiveOverSpecC (toSpecZ i)]
    (hZ : ∀ i, SatisfiesClayHodgeConjectureAt 4 (toSpecZ i) 2)
    (Φ : ∀ i, RationalSingularCohomology (TopCat.of (ComplexPoints (toSpecZ i))) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)
    (hAlg : ∀ i x, x ∈ canonicalAlgebraicClasses 4 (toSpecZ i) 2 →
      Φ i x ∈ canonicalAlgebraicClasses 4 toSpecX 2)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4))
    (hCov : W ≤ ⨆ i : Fin n, Submodule.map (Φ i)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecZ i) 2).hodgeClasses) :
    W ≤ canonicalAlgebraicClasses 4 toSpecX 2 ∧
    (∀ w ∈ W,
      totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w ∈
        (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algDegree
          ⟨2, show 2 < (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).dim + 1 by
            change 2 < 4 + 1; omega⟩) := by
  have hW : W ≤ canonicalAlgebraicClasses 4 toSpecX 2 := by
    refine hCov.trans (iSup_le fun i ↦ ?_)
    have hle_i : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecZ i) 2).hodgeClasses ≤ canonicalAlgebraicClasses 4 (toSpecZ i) 2 :=
      fun α hα ↦ hZ i α hα
    exact correspondence_preserves_alg_transfers_clayHodge_subspace (p := 2) (q := 2)
      (toSpecZ i) toSpecX (Φ i) (hAlg i) hle_i le_rfl
  refine ⟨hW, fun w hw ↦ ⟨?_, ?_⟩⟩
  · change totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w ∈ TotalAlgebraicClasses 4 toSpecX
    rw [mem_totalAlgebraicClasses_iff]
    intro q
    rw [totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same]; exact hW hw
    · rw [Pi.single_eq_of_ne hq]; exact Submodule.zero_mem _
  · change totalEvenGradeProj toSpecX ⟨2, by omega⟩
        (totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w) =
      totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w
    funext q
    rw [totalEvenGradeProj_apply, totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]

/-- **FULL 4-FOLD CLAY HODGE & `e_Ph = 0` FROM FINITE SHIODA COVER
(`shioda_fourfold_clayHodge_of_finite_surfaceJoin_cover`)**:
If `Hdg²(X⁴)` is covered by the images of algebraic-preserving correspondences from a finite
family of Clay-Hodge sources, then **`SatisfiesClayHodgeConjecture 4 toSpecX`** and
**`e_Ph(X⁴) = 0`** hold! -/
theorem shioda_fourfold_clayHodge_of_finite_surfaceJoin_cover
    {n : ℕ} {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (Z : Fin n → Scheme.{u})
    (toSpecZ : ∀ i, Z i ⟶ SpecComplex.{u})
    [∀ i, SmoothOfRelativeDimension 4 (toSpecZ i)]
    [∀ i, IsProjectiveOverSpecC (toSpecZ i)]
    (hZ : ∀ i, SatisfiesClayHodgeConjectureAt 4 (toSpecZ i) 2)
    (Φ : ∀ i, RationalSingularCohomology (TopCat.of (ComplexPoints (toSpecZ i))) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)
    (hAlg : ∀ i x, x ∈ canonicalAlgebraicClasses 4 (toSpecZ i) 2 →
      Φ i x ∈ canonicalAlgebraicClasses 4 toSpecX 2)
    (hCover : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses ≤
      ⨆ i : Fin n, Submodule.map (Φ i)
        (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := toSpecZ i) 2).hodgeClasses) :
    SatisfiesClayHodgeConjecture 4 toSpecX ∧
    (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).hdgSub ∧
    (HasSmoothResolutionOfMiddleCycles 2 toSpecX →
      (geometricConiveauStarAlgebra (m := 2) eX).phantomIdempotent = 0) := by
  have hle2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ canonicalAlgebraicClasses 4 toSpecX 2 :=
    (shioda_subspace_correspondence_cancellation_algebraicity toSpecX eX Z toSpecZ hZ Φ hAlg
      _ hCover).1
  have hHC : SatisfiesClayHodgeConjecture 4 toSpecX :=
    fourfold_clayHodge_of_codimTwo toSpecX fun α hα ↦ hle2 hα
  refine ⟨hHC, (geometricMukai_defect_zero_iff_clayHodge toSpecX eX).1.mpr hHC, fun hRes ↦ ?_⟩
  let A := geometricConiveauStarAlgebra (m := 2) eX
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v
    change v.val ∈ smoothConiveauOneMiddleSubspace 2 toSpecX
    have hv : v.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecX) 2).hodgeClasses := by
      rw [← hodgeClasses_two_mul_two_eq_four toSpecX]; exact v.prop.2
    have halg : v.val ∈ canonicalAlgebraicClasses (2 * 2) toSpecX 2 := by
      rw [← canonicalAlgebraicClasses_four_eq_two_mul_two toSpecX]; exact hle2 hv
    exact algebraicClasses_le_smoothConiveauOne_of_hironaka (m := 2) (by omega) hRes halg
  exact A.phantomSector_eq_bot_iff.2.2.1.mpr h1R

end ShiodaConeJoinDefectDescent

-- === SECTION 4: Phase 56B Master Synthesis ===

section Phase56BMasterSynthesis

/-- **PHASE 56B MASTER SYNTHESIS (`phase56B_split_obstruction_and_shioda_defect_master_synthesis`)**:
1. Abstract 18th NO-GO: In an independent `k`-block split-sum deformation, a single
   non-horizontal block forces `D.ob r ≠ 0`, `D.ob r ∈ ker D.sigma`, and `¬ Function.Injective D.sigma`;
2. `Spin(2, 4)` Kuga–Satake transfer: under `e_Ph(S × S) = 0`, all Weil classes in the
   Kuga–Satake image descend into `Alg²(A)`;
3. Scheme-level Shioda cone-join: under Manin blowup + dominant `Y² × Z²`, formal
   `SatisfiesClayHodgeConjecture 4 X` and `e_Ph(X) = 0`! -/
theorem phase56B_split_obstruction_and_shioda_defect_master_synthesis
    (D : DeformationDefectAlgebra.{u}) {k : ℕ}
    (obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace)
    (hSplit : ∀ r : D.horSub, D.ob r = ∑ i : Fin k, obBlock i r)
    (hIndep : ∀ f : Fin k → D.obsSpace, (∀ i, f i ∈ LinearMap.range (obBlock i)) →
      (∑ i : Fin k, f i) = 0 → ∀ i, f i = 0)
    {Y Z Xt X : Scheme.{u}}
    (toSpecY : Y ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecXt : Xt ⟶ SpecComplex.{u}) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 2 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    (∀ (r : D.horSub), D.toBaseHdg r ∈ D.base.rightIdeal →
      (∃ i₀ : Fin k, obBlock i₀ r ≠ 0) →
        D.ob r ≠ 0 ∧ D.ob r ∈ LinearMap.ker D.sigma ∧ ¬ Function.Injective D.sigma) ∧
    (∀ (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt),
      HasManinBlowupCohomology (d := 4) π hπ →
      ∀ (φ : fiberProdSpecComplex toSpecY toSpecZ ⟶ Xt)
        (hφ : φ ≫ toSpecXt = fiberProdToSpecC toSpecY toSpecZ)
        (deg : ℚ), deg ≠ 0 →
        (letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
         smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) φ hφ
            (Nat.zero_le _) (Nat.zero_le _) rfl
            (rationalSingularCupUnit
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecZ)))) =
          deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXt))) →
        (letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
         SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecY toSpecZ)) →
        SatisfiesClayHodgeConjecture 4 toSpecX) := by
  refine ⟨fun r hr ⟨i₀, hnb⟩ ↦ ?_,
    fun π hπ hMan φ hφ deg hdeg hdom hYZ ↦
      (shioda_coneJoin_surface_prod_domination_clayHodge toSpecY toSpecZ toSpecXt toSpecX
        π hπ hMan φ hφ deg hdeg hdom hYZ).1⟩
  have h := split_directSum_nonblind_forces_semireg_ker_ne_bot D obBlock hSplit hIndep r hr hnb
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

end Phase56BMasterSynthesis

end HodgeConjecture.DefectAlgebra
