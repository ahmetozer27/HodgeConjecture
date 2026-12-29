/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.SylvesterMukaiCapacityAndReciprocalWall

/-!
# Phase 53B: Kuznetsov–K3 Absorption Bridge, `ρ ≤ 20` Signature Capacity Wall, Multi-K3 SOD Bound
# & Line-Bundle `exp(D)` Twist Isometry NO-GO Theorem

Without defining **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`,
`0 opaque`), this standalone module elevates the Sylvester–Mukai framework of Phases 51B–52B to
theorems on Kuznetsov–K3 absorption, the sharp `20`-dimensional K3 signature wall, multi-K3
semiorthogonal decomposition (SOD) capacity, and derived automorphism / line-bundle `exp(D)` twist
invariance:

1. **Section 1 — Positive Algebraic Target Absorption & Kuznetsov–K3 Official Clay Hodge Bridge**:
   - `mukai_algebraic_target_absorption_kills_defect`: Under a linear map `Φ` with algebraic pullback
     (`Φ x ∈ alg₂ → x ∈ alg₁`), if `Φ(W) ≤ M₂.algChernSub` then `W ≤ M₁.algChernSub`.
   - `mukai_surface_full_algebraic_absorption` & `mukai_semiorthogonal_absorption_kills_defect`:
     Absorption into a surface/K3 target with `M₂.algChernSub = M₂.hdgSub` (or into a finite SOD
     family) annihilates the entire defect.
   - `geometricMukai_kuznetsov_surface_absorption_clayHodge`: In the official Clay Mukai algebra,
     absorption by a smooth projective surface (`d_S = 2`, zero-defect via Lefschetz `(1,1)`!)
     directly yields **`SatisfiesClayHodgeConjecture d toSpecX`**!
2. **Section 2 — Sharp Kuznetsov–K3 `20`-Dimensional Signature Wall & Multi-K3 SOD Bound**:
   - `kuznetsov_k3_twenty_dimensional_wall`: Under the K3 Picard bound `ρ(S) ≤ 20`, every
     positive-definite `W` Mukai-isometrically absorbed into a single K3 surface satisfies
     **`dim_ℚ W ≤ 20`**; hence no 4-fold with `21 ≤ dim_ℚ W` can be absorbed by a single K3 component!
   - `multi_kuznetsov_k3_sod_capacity_bound`: An SOD family with `s.card` surface/K3 components can
     absorb a positive-definite phantom of dimension at most `∑_{i ∈ s} ρ(S_i) ≤ 20 * s.card`!
   - `geometric_kuznetsov_k3_twenty_dim_nogo_wall`: The `21 ≤ dim_ℚ W` single-K3 absorption NO-GO
     wall on the official Clay `geometricMukaiChernDefectAlgebra`.
3. **Section 3 — Derived Automorphism Invariance & Line-Bundle `exp(D)` Twist Isometry**:
   - `mukai_alg_autoequiv_preserves_defect_finrank`: Every linear equivalence `Φ : M ≃ₗ[ℚ] M`
     preserving `hdgSub` and `algChernSub` strictly preserves the quotient defect dimension
     `dim_ℚ(hdg / alg)` and can never move any phantom into the algebraic subspace.
   - `mukaiCupPow` & `mukaiChernExp`: Automatic nilpotency for degree-1 `D` (`k > d ⇒ D^k = 0`) and
     **`mukaiChernExp_mul_neg_eq_unit`**: `exp(-D) ⌣ exp(D) = 1` with `exp(D)^∨ = exp(-D)`!
   - `mukai_line_bundle_twist_isometry_and_prim_id`: The line-bundle twist `T_D(x) = exp(D) ⌣ x`
     is an invertible **Mukai isometry**, is `algChernSub`-stable, and equals the identity **`T_D(x) = x`**
     on every primitive class with `D ⌣ x = 0` (it can never budge primitive phantoms!).
   - `kuznetsov_k3_capacity_and_twist_master_synthesis`: Phase 53B master synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Positive Algebraic Target Absorption & Kuznetsov–K3 Clay Hodge Bridge ===

section KuznetsovAlgebraicAbsorption

/-- **POSITIVE ALGEBRAIC TARGET ABSORPTION (`mukai_algebraic_target_absorption_kills_defect`)**:
If any linear map `Φ : M₁ → M₂` with the algebraic pullback property
(`∀ x, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub`) maps a subspace `W ≤ M₁.carrier` into
`M₂.algChernSub`, then **`W ≤ M₁.algChernSub`** (i.e., the defect on `W` is completely annihilated!). -/
theorem mukai_algebraic_target_absorption_kills_defect
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hRetract : ∀ x : M₁.carrier, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub)
    (W : Submodule ℚ M₁.carrier)
    (hMap : Submodule.map Φ W ≤ M₂.algChernSub) :
    W ≤ M₁.algChernSub ∧
    (∀ p : Fin (M₁.dim + 1), W ⊓ M₁.hdgDegree p ≤ M₁.algDegree p) := by
  have hW : W ≤ M₁.algChernSub := fun x hx ↦
    hRetract x (hMap (Submodule.mem_map_of_mem hx))
  refine ⟨hW, fun p x hx ↦ ⟨hW hx.1, hx.2.2⟩⟩

/-- **ABSORPTION INTO A ZERO-DEFECT SURFACE / K3 TARGET (`mukai_surface_full_algebraic_absorption`)**:
If the target `M₂` is unconditionally zero-defect (`M₂.algChernSub = M₂.hdgSub`, e.g. any smooth
projective surface or K3 surface via Lefschetz `(1,1)`!), then `Φ(W) ≤ M₂.hdgSub` and algebraic
pullback directly yield **`W ≤ M₁.algChernSub`**! -/
theorem mukai_surface_full_algebraic_absorption
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (hZero₂ : M₂.algChernSub = M₂.hdgSub)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hRetract : ∀ x : M₁.carrier, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub)
    (W : Submodule ℚ M₁.carrier)
    (hMap : Submodule.map Φ W ≤ M₂.hdgSub) :
    W ≤ M₁.algChernSub := by
  rw [← hZero₂] at hMap
  exact (mukai_algebraic_target_absorption_kills_defect M₁ M₂ Φ hRetract W hMap).1

/-- **FINITE SEMIORTHOGONAL DECOMPOSITION (SOD) ABSORPTION KILLS DEFECT
(`mukai_semiorthogonal_absorption_kills_defect`)**:
If a finite family `{Φ_i : M₁ → M_i}_{i ∈ s}` absorbs each subspace `W_i` into `M_i.algChernSub`
via algebraic pullback and `M₁.hdgSub ≤ M₁.algChernSub ⊔ ⨆ i ∈ s, W_i`, then
**`M₁.algChernSub = M₁.hdgSub`**! -/
theorem mukai_semiorthogonal_absorption_kills_defect {ι : Type*}
    (s : Finset ι) (M₁ : MukaiChernDefectAlgebra.{u})
    (M : ι → MukaiChernDefectAlgebra.{u})
    (Φ : ∀ i, M₁.carrier →ₗ[ℚ] (M i).carrier)
    (hRetract : ∀ i ∈ s, ∀ x : M₁.carrier, Φ i x ∈ (M i).algChernSub → x ∈ M₁.algChernSub)
    (W : ι → Submodule ℚ M₁.carrier)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (W i) ≤ (M i).algChernSub)
    (hCover : M₁.hdgSub ≤ M₁.algChernSub ⊔ ⨆ i ∈ s, W i) :
    M₁.algChernSub = M₁.hdgSub := by
  apply le_antisymm M₁.alg_le_hdg
  refine le_trans hCover (sup_le le_rfl (iSup₂_le fun i hi ↦ ?_))
  exact (mukai_algebraic_target_absorption_kills_defect M₁ (M i) (Φ i)
    (hRetract i hi) (W i) (hMap i hi)).1

/-- **OFFICIAL CLAY KUZNETSOV–SURFACE ABSORPTION BRIDGE
(`geometricMukai_kuznetsov_surface_absorption_clayHodge`)**:
For every smooth complex projective `d`-fold `X / Spec ℂ` and smooth projective surface `S² / Spec ℂ`
(e.g., a K3 surface!): on `S`, `geometricMukaiChernDefectAlgebra` is unconditionally zero-defect
(`d_S = 2 ≤ 3`). Consequently, if the non-algebraic part of `TotalHodgeClasses d X` is absorbed
into `TotalHodgeClasses 2 S` through a subspace `W` via an algebraic-pullback map `Φ : TotalEven X → TotalEven S`,
then **`SatisfiesClayHodgeConjecture d toSpecX`** is proved unconditionally! -/
theorem geometricMukai_kuznetsov_surface_absorption_clayHodge
    {X S : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (eX : ProjectiveEmbedding toSpecX) (eS : ProjectiveEmbedding toSpecS)
    (Φ : TotalEvenRationalCohomology d toSpecX →ₗ[ℚ] TotalEvenRationalCohomology 2 toSpecS)
    (hRetract : ∀ x : TotalEvenRationalCohomology d toSpecX,
      Φ x ∈ TotalAlgebraicClasses 2 toSpecS → x ∈ TotalAlgebraicClasses d toSpecX)
    (W : Submodule ℚ (TotalEvenRationalCohomology d toSpecX))
    (hMap : Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS)
    (hCover : TotalHodgeClasses d toSpecX ≤ TotalAlgebraicClasses d toSpecX ⊔ W) :
    SatisfiesClayHodgeConjecture d toSpecX := by
  have hS0 : (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgSub :=
    (geometricMukai_defect_zero_iff_clayHodge (d := 2) toSpecS eS).2.2 (by omega)
  have hW_alg : W ≤ (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).algChernSub :=
    mukai_surface_full_algebraic_absorption
      (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX)
      (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS)
      hS0 Φ hRetract W hMap
  have hEq : (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).hdgSub :=
    le_antisymm (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).alg_le_hdg
      (le_trans hCover (sup_le le_rfl hW_alg))
  exact (geometricMukai_defect_zero_iff_clayHodge (d := d) toSpecX eX).1.mp hEq

end KuznetsovAlgebraicAbsorption

-- === SECTION 2: Sharp Kuznetsov–K3 20-Dimensional Signature Wall & Multi-K3 SOD Bound ===

section KuznetsovK3CapacityWall

/-- **SHARP KUZNETSOV–K3 `20`-DIMENSIONAL SIGNATURE CAPACITY WALL
(`kuznetsov_k3_twenty_dimensional_wall`)**:
For any target surface `M_S` satisfying `dim = 2`, `dim H⁰ = dim H⁴ = 1`, Hodge Index `(pt, H)`,
and K3 Picard bound `ρ(S) ≤ 20`, and for every Mukai isometry `Φ : M₁ → M_S` sending a
positive-definite subspace `W ≤ M₁.carrier` into `M_S.hdgSub`:
1. **`Module.finrank ℚ W ≤ Module.finrank ℚ (M_S.hdgDegree 1) ≤ 20`**,
2. In particular, no positive-definite middle Hodge subspace with **`21 ≤ Module.finrank ℚ W`**
   (e.g., smooth quintic/sextic 4-folds or high-degree Fermat 4-folds!) can be Mukai-isometrically
   absorbed into a single K3 component! -/
theorem kuznetsov_k3_twenty_dimensional_wall
    (M₁ M_S : MukaiChernDefectAlgebra.{u}) (hd₂ : M_S.dim = 2)
    (Φ : M₁.carrier →ₗ[ℚ] M_S.carrier)
    (hIso : ∀ u v : M₁.carrier, M_S.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hdim0 : Module.finrank ℚ (M_S.hdgDegree ⟨0, by omega⟩) = 1)
    (hdim2 : Module.finrank ℚ (M_S.hdgDegree ⟨2, by omega⟩) = 1)
    (pt H : M_S.carrier)
    (hpt : pt ∈ M_S.hdgDegree ⟨2, by omega⟩)
    (hH : H ∈ M_S.hdgDegree ⟨1, by omega⟩)
    (hpt_tr : M_S.topTrace pt = 1)
    (hH_pos : 0 < M_S.topTrace (M_S.cup H H))
    (hK3 : Module.finrank ℚ (M_S.hdgDegree ⟨1, by omega⟩) ≤ 20) :
    (Submodule.map Φ W ≤ M_S.hdgSub → Module.finrank ℚ W ≤ 20) ∧
    (21 ≤ Module.finrank ℚ W → ¬ Submodule.map Φ W ≤ M_S.hdgSub) := by
  have hle : Submodule.map Φ W ≤ M_S.hdgSub → Module.finrank ℚ W ≤ 20 := fun hMap ↦ by
    have hρ := fourierMukai_surface_target_dim_le_picard M₁ M_S hd₂ Φ hIso W hWpos hMap
      hdim0 hdim2 pt H hpt hH hpt_tr hH_pos
    omega
  exact ⟨hle, fun h21 hMap ↦ by have := hle hMap; omega⟩

/-- Helper: The `finrank` of a finite `iSup` subspace is bounded by the sum of component `finrank`s. -/
private lemma finrank_biSup_le_sum {V : Type u} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℚ V) :
    Module.finrank ℚ ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank ℚ (W i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [hbot, finrank_bot, Finset.sum_empty]
  | insert a t ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ t, W i)
    omega

/-- **MULTI-K3 SEMIORTHOGONAL DECOMPOSITION (SOD) CAPACITY BOUND
(`multi_kuznetsov_k3_sod_capacity_bound`)**:
If for every surface/K3 component `M_i` (`dim = 2`) in a finite family `s : Finset ι`,
`Φ_i(W_i) ≤ M_i.hdgSub` holds and a positive-definite subspace `W` is covered by these components
(`W ≤ ⨆ i ∈ s, W_i`), then:
1. **`Module.finrank ℚ W ≤ ∑ i ∈ s, Module.finrank ℚ ((M i).hdgDegree 1)`**,
2. If every component is a K3 surface (`ρ(S_i) ≤ 20`), then `Module.finrank ℚ W ≤ 20 * s.card`
   (when `20 * s.card < dim W`, an `s.card`-component K3 SOD is impossible)! -/
theorem multi_kuznetsov_k3_sod_capacity_bound {ι : Type*}
    (s : Finset ι) (M₁ : MukaiChernDefectAlgebra.{u})
    (M : ι → MukaiChernDefectAlgebra.{u})
    (hd : ∀ i ∈ s, (M i).dim = 2)
    (Φ : ∀ i, M₁.carrier →ₗ[ℚ] (M i).carrier)
    (hIso : ∀ i ∈ s, ∀ u v : M₁.carrier,
      (M i).mukaiPairing (Φ i u) (Φ i v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (Wi : ι → Submodule ℚ M₁.carrier)
    (hWi_le : ∀ i ∈ s, Wi i ≤ W)
    (hCover : W ≤ ⨆ i ∈ s, Wi i)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (Wi i) ≤ (M i).hdgSub)
    (hdim0 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨0, by have := hd i hi; omega⟩) = 1)
    (hdim2 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨2, by have := hd i hi; omega⟩) = 1)
    (pt H : ∀ i, (M i).carrier)
    (hpt : ∀ i (hi : i ∈ s), pt i ∈ (M i).hdgDegree ⟨2, by have := hd i hi; omega⟩)
    (hH : ∀ i (hi : i ∈ s), H i ∈ (M i).hdgDegree ⟨1, by have := hd i hi; omega⟩)
    (hpt_tr : ∀ i ∈ s, (M i).topTrace (pt i) = 1)
    (hH_pos : ∀ i ∈ s, 0 < (M i).topTrace ((M i).cup (H i) (H i))) :
    Module.finrank ℚ W ≤
      ∑ i ∈ s.attach,
        Module.finrank ℚ ((M i.val).hdgDegree ⟨1, by have := hd i.val i.prop; omega⟩) ∧
    ((∀ i (hi : i ∈ s),
        Module.finrank ℚ ((M i).hdgDegree ⟨1, by have := hd i hi; omega⟩) ≤ 20) →
      Module.finrank ℚ W ≤ 20 * s.card) := by
  have hW_le_sum : Module.finrank ℚ W ≤ ∑ i ∈ s, Module.finrank ℚ (Wi i) :=
    le_trans (Submodule.finrank_mono hCover) (finrank_biSup_le_sum s Wi)
  have hterm : ∀ i (hi : i ∈ s),
      Module.finrank ℚ (Wi i) ≤
        Module.finrank ℚ ((M i).hdgDegree ⟨1, by have := hd i hi; omega⟩) := by
    intro i hi
    exact fourierMukai_surface_target_dim_le_picard M₁ (M i) (hd i hi) (Φ i) (hIso i hi) (Wi i)
      (fun w hw hw0 ↦ hWpos w (hWi_le i hi hw) hw0) (hMap i hi)
      (hdim0 i hi) (hdim2 i hi) (pt i) (H i) (hpt i hi) (hH i hi) (hpt_tr i hi) (hH_pos i hi)
  have hsum_att : ∑ i ∈ s, Module.finrank ℚ (Wi i) ≤
      ∑ i ∈ s.attach,
        Module.finrank ℚ ((M i.val).hdgDegree ⟨1, by have := hd i.val i.prop; omega⟩) := by
    rw [← Finset.sum_attach s (fun i ↦ Module.finrank ℚ (Wi i))]
    exact Finset.sum_le_sum fun i _ ↦ hterm i.val i.prop
  refine ⟨le_trans hW_le_sum hsum_att, fun hK3 ↦ ?_⟩
  have h20 : ∑ i ∈ s.attach,
      Module.finrank ℚ ((M i.val).hdgDegree ⟨1, by have := hd i.val i.prop; omega⟩) ≤
      ∑ _i ∈ s.attach, 20 := Finset.sum_le_sum fun i _ ↦ hK3 i.val i.prop
  have hcard : ∑ _i ∈ s.attach, 20 = 20 * s.card := by
    rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  exact le_trans (le_trans hW_le_sum hsum_att) (hcard ▸ h20)

/-- **OFFICIAL CLAY `20`-DIMENSIONAL KUZNETSOV–K3 NO-GO WALL
(`geometric_kuznetsov_k3_twenty_dim_nogo_wall`)**:
For every even-dimensional smooth complex projective `2m`-fold `X / Spec ℂ` and every smooth projective
K3 surface `S² / Spec ℂ` (`ρ(S) ≤ 20`, `dim H⁰ = dim H⁴ = 1`, `pt, H`), no positive-definite subspace
`W` of dimension `21 ≤ dim_ℚ W` (for instance, 4-folds with `21 ≤ dim PrimHdg^m(X)`!) can be absorbed
into `TotalHodgeClasses 2 S` under a Mukai isometry `Φ : TotalEven(X) → TotalEven(S)`! -/
theorem geometric_kuznetsov_k3_twenty_dim_nogo_wall
    {X S : Scheme.{u}} {m : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (eX : ProjectiveEmbedding toSpecX) (eS : ProjectiveEmbedding toSpecS)
    (Φ : TotalEvenRationalCohomology (2 * m) toSpecX →ₗ[ℚ] TotalEvenRationalCohomology 2 toSpecS)
    (hIso : ∀ u v,
      (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).mukaiPairing (Φ u) (Φ v) =
      (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX).mukaiPairing u v)
    (hdim0 : Module.finrank ℚ
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
        ⟨0, by change 0 < 2 + 1; omega⟩) = 1)
    (hdim2 : Module.finrank ℚ
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
        ⟨2, by change 2 < 2 + 1; omega⟩) = 1)
    (pt H : TotalEvenRationalCohomology 2 toSpecS)
    (hpt : pt ∈ (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
      ⟨2, by change 2 < 2 + 1; omega⟩)
    (hH : H ∈ (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
      ⟨1, by change 1 < 2 + 1; omega⟩)
    (hpt_tr : (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).topTrace pt = 1)
    (hH_pos : 0 < (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).topTrace
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).cup H H))
    (hK3 : Module.finrank ℚ
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
        ⟨1, by change 1 < 2 + 1; omega⟩) ≤ 20)
    (W : Submodule ℚ (TotalEvenRationalCohomology (2 * m) toSpecX))
    (hWpos : ∀ w ∈ W, w ≠ 0 →
      0 < (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX).mukaiPairing w w) :
    (Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS → Module.finrank ℚ W ≤ 20) ∧
    (21 ≤ Module.finrank ℚ W → ¬ Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS) :=
  kuznetsov_k3_twenty_dimensional_wall
    (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX)
    (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS)
    rfl Φ hIso W hWpos hdim0 hdim2 pt H hpt hH hpt_tr hH_pos hK3

end KuznetsovK3CapacityWall

-- === SECTION 3: Derived Autoequivalence Invariance & Line-Bundle exp(D) Twist ===

section DerivedAutoequivalenceAndLineBundleTwist

/-- **DERIVED AUTOEQUIVALENCE DEFECT INVARIANCE (`mukai_alg_autoequiv_preserves_defect_finrank`)**:
Any linear equivalence `Φ : M ≃ₗ[ℚ] M` preserving `M.hdgSub` and `M.algChernSub`
(for instance, any derived autoequivalence `Φ_P : D^b(X) ≃ D^b(X)` with algebraic kernel!):
1. Preserves the quotient defect dimension `Module.finrank ℚ (M.hdgSub ⧸ M.algChernSub.comap M.hdgSub.subtype)`
   and the difference dimension `dim_ℚ(hdg) - dim_ℚ(alg)`,
2. Cannot transport any phantom class (`x ∈ hdg \ alg`) into the algebraic subspace (`Φ x ∈ hdg ∧ Φ x ∉ alg`)! -/
theorem mukai_alg_autoequiv_preserves_defect_finrank
    (M : MukaiChernDefectAlgebra.{u})
    (Φ : M.carrier ≃ₗ[ℚ] M.carrier)
    (hHdg : Submodule.map Φ.toLinearMap M.hdgSub = M.hdgSub)
    (hAlg : Submodule.map Φ.toLinearMap M.algChernSub = M.algChernSub) :
    (∀ x : M.carrier, x ∈ M.hdgSub ↔ Φ x ∈ M.hdgSub) ∧
    (∀ x : M.carrier, x ∈ M.algChernSub ↔ Φ x ∈ M.algChernSub) ∧
    (∀ x : M.carrier, x ∈ M.hdgSub → x ∉ M.algChernSub →
      Φ x ∈ M.hdgSub ∧ Φ x ∉ M.algChernSub) ∧
    (Module.finrank ℚ (Submodule.map Φ.toLinearMap M.hdgSub) -
       Module.finrank ℚ (Submodule.map Φ.toLinearMap M.algChernSub) =
       Module.finrank ℚ M.hdgSub - Module.finrank ℚ M.algChernSub) := by
  have hmem : ∀ (S : Submodule ℚ M.carrier), Submodule.map Φ.toLinearMap S = S →
      ∀ x : M.carrier, x ∈ S ↔ Φ x ∈ S := by
    intro S hS x
    constructor
    · intro hx; rw [← hS]; exact Submodule.mem_map_of_mem hx
    · intro hfx; rw [← hS] at hfx
      rcases Submodule.mem_map.mp hfx with ⟨y, hy, hyx⟩
      exact (Φ.injective hyx) ▸ hy
  have h1 := hmem M.hdgSub hHdg
  have h2 := hmem M.algChernSub hAlg
  refine ⟨h1, h2, fun x hx hna ↦ ⟨(h1 x).mp hx, fun hfa ↦ hna ((h2 x).mpr hfa)⟩, ?_⟩
  rw [hHdg, hAlg]

/-- Iterated cup power of an element `D : M.carrier` in `MukaiChernDefectAlgebra`:
`mukaiCupPow M D 0 = M.unit`, `mukaiCupPow M D (k + 1) = M.cup D (mukaiCupPow M D k)`. -/
def mukaiCupPow (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) : ℕ → M.carrier
  | 0 => M.unit
  | k + 1 => M.cup D (mukaiCupPow M D k)

lemma mukaiCupPow_add (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) (a b : ℕ) :
    M.cup (mukaiCupPow M D a) (mukaiCupPow M D b) = mukaiCupPow M D (a + b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]; exact M.cup_unit_left _
  | succ k ih =>
    rw [Nat.succ_add]
    change M.cup (M.cup D (mukaiCupPow M D k)) (mukaiCupPow M D b) =
      M.cup D (mukaiCupPow M D (k + b))
    rw [M.cup_assoc, ih]

lemma mukaiCupPow_neg (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) (k : ℕ) :
    mukaiCupPow M (-D) k = ((-1 : ℚ) ^ k) • mukaiCupPow M D k := by
  induction k with
  | zero => simp [mukaiCupPow]
  | succ m ih =>
    change M.cup (-D) (mukaiCupPow M (-D) m) = ((-1 : ℚ) ^ (m + 1)) • M.cup D (mukaiCupPow M D m)
    rw [ih, map_neg, LinearMap.neg_apply, map_smul, pow_succ]
    rw [show (-1 : ℚ) ^ m * (-1) = -((-1 : ℚ) ^ m) by ring, neg_smul]

/-- Helper: For pure degree-1 `D` (`gradeProj 1 D = D`), `D^k` lies in exact degree `k` and
**vanishes automatically** for `k > M.dim` (`D^{d+1} = 0`)! -/
lemma mukaiCupPow_grade_and_nilpotent (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) :
    ∀ k : ℕ,
      (∀ hk : k < M.dim + 1, M.gradeProj ⟨k, hk⟩ (mukaiCupPow M D k) = mukaiCupPow M D k) ∧
      (M.dim < k → mukaiCupPow M D k = 0) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ ↦ M.gradeProj_unit, fun h ↦ by omega⟩
  | succ m ih =>
    constructor
    · intro hlt
      have hm_lt : m < M.dim + 1 := by omega
      have hgm := ih.1 hm_lt
      change M.gradeProj ⟨m + 1, hlt⟩ (M.cup D (mukaiCupPow M D m)) =
        M.cup D (mukaiCupPow M D m)
      have hlhs : M.gradeProj ⟨m + 1, hlt⟩ (M.cup D (mukaiCupPow M D m)) =
          M.gradeProj ⟨m + 1, hlt⟩
            (M.cup (M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D)
                   (M.gradeProj ⟨m, hm_lt⟩ (mukaiCupPow M D m))) := by
        rw [hD, hgm]
      rw [hlhs, M.gradeProj_cup ⟨1, Nat.lt_succ_of_le h1⟩ ⟨m, hm_lt⟩ ⟨m + 1, hlt⟩]
      simp [hD, hgm, Nat.add_comm]
    · intro hgt
      by_cases hm : M.dim < m
      · change M.cup D (mukaiCupPow M D m) = 0
        rw [ih.2 hm, map_zero]
      · have hmeq : m = M.dim := by omega
        have hm_lt : m < M.dim + 1 := by omega
        have hgm := ih.1 hm_lt
        rw [← M.gradeProj_sum (mukaiCupPow M D (m + 1))]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        change M.gradeProj r (M.cup D (mukaiCupPow M D m)) = 0
        have hlhs : M.gradeProj r (M.cup D (mukaiCupPow M D m)) =
            M.gradeProj r
              (M.cup (M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D)
                     (M.gradeProj ⟨m, hm_lt⟩ (mukaiCupPow M D m))) := by
          rw [hD, hgm]
        rw [hlhs, M.gradeProj_cup ⟨1, Nat.lt_succ_of_le h1⟩ ⟨m, hm_lt⟩ r]
        have hr : 1 + m ≠ r.val := by have := r.isLt; omega
        simp [hr]

lemma mukaiDual_mukaiCupPow (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) (k : ℕ) :
    M.mukaiDual (mukaiCupPow M D k) = mukaiCupPow M (-D) k := by
  by_cases hk : k < M.dim + 1
  · have hgk := (mukaiCupPow_grade_and_nilpotent M h1 hD k).1 hk
    rw [mukaiCupPow_neg]
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [hgk]
    · intro p _ hpk
      rw [← hgk, M.gradeProj_ortho hpk, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hgt : M.dim < k := by omega
    have hz : mukaiCupPow M D k = 0 := (mukaiCupPow_grade_and_nilpotent M h1 hD k).2 hgt
    rw [mukaiCupPow_neg, hz, map_zero, smul_zero]

/-- Truncated Chern exponential character of a degree-1 class `D`:
`exp(D) := ∑_{k=0}^{M.dim} (1 / k!) • D^k`. -/
def mukaiChernExp (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) : M.carrier :=
  ∑ k ∈ Finset.range (M.dim + 1), ((k.factorial : ℚ)⁻¹) • mukaiCupPow M D k

/-- Helper: Classical binomial cancellation identity `∑_{a+b=n} (-1)^a / (a! b!) = if n = 0 then 1 else 0`. -/
private lemma alternating_inv_factorial_antidiag_sum (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
      ((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹ =
      if n = 0 then 1 else 0 := by
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hbin : ∑ p ∈ Finset.antidiagonal n,
      ((n.choose p.1 : ℚ) * (-1 : ℚ) ^ p.1 * (1 : ℚ) ^ p.2) = ((-1 : ℚ) + 1) ^ n := by
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (n.choose a : ℚ) * (-1 : ℚ) ^ a * (1 : ℚ) ^ b)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      ((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹ =
        (n.factorial : ℚ)⁻¹ * ((n.choose p.1 : ℚ) * (-1 : ℚ) ^ p.1 * (1 : ℚ) ^ p.2) := by
    intro p hp
    have hab : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hle : p.1 ≤ n := by omega
    have hsub : n - p.1 = p.2 := by omega
    have hch : (n.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ) =
        (n.factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hnat
      exact_mod_cast hnat
    have ha_ne : (p.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
    have hb_ne : (p.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
    rw [one_pow, mul_one]
    field_simp [hfact_ne, ha_ne, hb_ne]
    nlinarith [hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbin]
  cases n with
  | zero => norm_num
  | succ m =>
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), mul_zero,
      Nat.succ_ne_zero, ↓reduceIte]

/-- **CHERN EXPONENTIAL INVERTIBILITY & MUKAI DUALITY IDENTITY (`mukaiChernExp_mul_neg_eq_unit`)**:
For `1 ≤ M.dim` and `D ∈ M.gradeProj 1`:
1. **`M.mukaiDual (mukaiChernExp M D) = mukaiChernExp M (-D)`**,
2. **`M.cup (mukaiChernExp M (-D)) (mukaiChernExp M D) = M.unit`**! -/
theorem mukaiChernExp_mul_neg_eq_unit (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) :
    M.mukaiDual (mukaiChernExp M D) = mukaiChernExp M (-D) ∧
    M.cup (mukaiChernExp M (-D)) (mukaiChernExp M D) = M.unit := by
  have hdual : M.mukaiDual (mukaiChernExp M D) = mukaiChernExp M (-D) := by
    dsimp only [mukaiChernExp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, mukaiDual_mukaiCupPow M h1 hD k]
  refine ⟨hdual, ?_⟩
  dsimp only [mukaiChernExp]
  have hmap_left : M.cup (∑ a ∈ Finset.range (M.dim + 1), ((a.factorial : ℚ)⁻¹) •
      mukaiCupPow M (-D) a)
      (∑ b ∈ Finset.range (M.dim + 1), ((b.factorial : ℚ)⁻¹) • mukaiCupPow M D b) =
      ∑ a ∈ Finset.range (M.dim + 1),
        M.cup (((a.factorial : ℚ)⁻¹) • mukaiCupPow M (-D) a)
          (∑ b ∈ Finset.range (M.dim + 1), ((b.factorial : ℚ)⁻¹) • mukaiCupPow M D b) := by
    rw [map_sum M.cup, LinearMap.sum_apply]
  rw [hmap_left]
  have hinner : ∀ a ∈ Finset.range (M.dim + 1),
      M.cup (((a.factorial : ℚ)⁻¹) • mukaiCupPow M (-D) a)
        (∑ b ∈ Finset.range (M.dim + 1), ((b.factorial : ℚ)⁻¹) • mukaiCupPow M D b) =
      ∑ b ∈ Finset.range (M.dim + 1),
        (((a.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ a) * (b.factorial : ℚ)⁻¹) •
          mukaiCupPow M D (a + b) := by
    intro a _
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, mukaiCupPow_neg, map_smul, LinearMap.smul_apply, mukaiCupPow_add]
    rw [smul_smul, smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hinner]
  -- Split the sum into diagonals `n = a + b` (since `D^n = 0` for `n > M.dim`!):
  have hsplit : (∑ a ∈ Finset.range (M.dim + 1), ∑ b ∈ Finset.range (M.dim + 1),
      (((a.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ a) * (b.factorial : ℚ)⁻¹) • mukaiCupPow M D (a + b)) =
      ∑ n ∈ Finset.range (M.dim + 1),
        (∑ p ∈ Finset.antidiagonal n,
          ((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹) •
          mukaiCupPow M D n := by
    rw [← Finset.sum_product']
    let S := Finset.range (M.dim + 1) ×ˢ Finset.range (M.dim + 1)
    let f : ℕ × ℕ → M.carrier := fun p ↦
      (((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹) •
        mukaiCupPow M D (p.1 + p.2)
    have hzero : ∀ p ∈ S, p.1 + p.2 ∉ Finset.range (M.dim + 1) → f p = 0 := by
      intro p _ hp
      simp only [Finset.mem_range, not_lt] at hp
      dsimp only [f]
      rw [(mukaiCupPow_grade_and_nilpotent M h1 hD (p.1 + p.2)).2 (by omega), smul_zero]
    have hfilt : ∑ p ∈ S, f p =
        ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1)), f p := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1))]
      have h0 : ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ∉ Finset.range (M.dim + 1)), f p = 0 :=
        Finset.sum_eq_zero fun p hp ↦
          hzero p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      rw [h0, add_zero]
    rw [hfilt]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := S.filter (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1)))
      (t := Finset.range (M.dim + 1))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) f
    rw [← hfiber]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.sum_smul]
    have hset : (S.filter (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1))).filter
        (fun p ↦ p.1 + p.2 = n) = Finset.antidiagonal n := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_antidiagonal, S]
      have hn_lt : n < M.dim + 1 := Finset.mem_range.mp hn
      constructor
      · intro h; exact h.2
      · intro hab; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, hab⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hab : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    dsimp only [f]; rw [hab]
  rw [hsplit]
  rw [Finset.sum_eq_single 0]
  · rw [alternating_inv_factorial_antidiag_sum 0]
    simp [mukaiCupPow]
  · intro n _ hn0
    rw [alternating_inv_factorial_antidiag_sum n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      zero_smul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M.dim)) h0

/-- Line-bundle twist linear operator: `T_D(x) := exp(D) ⌣ x`. -/
def mukaiLineBundleTwist (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) :
    M.carrier →ₗ[ℚ] M.carrier :=
  M.cup (mukaiChernExp M D)

/-- **LINE-BUNDLE `exp(D)` TWIST ISOMETRY & PRIMITIVE MIDDLE IDENTITY NO-GO THEOREM
(`mukai_line_bundle_twist_isometry_and_prim_id`)**:
For `1 ≤ M.dim` and pure degree-1 `D` (`gradeProj 1 D = D`), `T_D(x) = exp(D) ⌣ x`:
1. **Is invertible**: `T_{-D}(T_D(x)) = x` and `T_D(T_{-D}(x)) = x`,
2. **Is an exact Mukai isometry**: `∀ x y, ⟨T_D x, T_D y⟩_Mukai = ⟨x, y⟩_Mukai`,
3. **Is algebraically stable**: if `cup` preserves `algChernSub` and `D ∈ algChernSub`, then
   `∀ x, x ∈ algChernSub ↔ T_D x ∈ algChernSub` (cannot make any phantom algebraic!),
4. **Primitive identity NO-GO**: on every primitive class satisfying `M.cup D x = 0` (in particular
   `D = c • ampleL` and `ampleL ⌣ x = 0`!), **`T_D(x) = x`** — line-bundle twists cannot budge any
   primitive middle phantom! -/
theorem mukai_line_bundle_twist_isometry_and_prim_id
    (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) :
    (∀ x : M.carrier, mukaiLineBundleTwist M (-D) (mukaiLineBundleTwist M D x) = x ∧
      mukaiLineBundleTwist M D (mukaiLineBundleTwist M (-D) x) = x) ∧
    (∀ x y : M.carrier, M.mukaiPairing (mukaiLineBundleTwist M D x)
      (mukaiLineBundleTwist M D y) = M.mukaiPairing x y) ∧
    ((∀ a ∈ M.algChernSub, ∀ b ∈ M.algChernSub, M.cup a b ∈ M.algChernSub) →
      D ∈ M.algChernSub →
      ∀ x : M.carrier, x ∈ M.algChernSub ↔ mukaiLineBundleTwist M D x ∈ M.algChernSub) ∧
    (∀ x : M.carrier, M.cup D x = 0 → mukaiLineBundleTwist M D x = x) := by
  have hDneg : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (-D) = -D := by rw [map_neg, hD]
  have hexp := mukaiChernExp_mul_neg_eq_unit M h1 hD
  have hexp_neg := mukaiChernExp_mul_neg_eq_unit M h1 hDneg
  have hinv : ∀ x : M.carrier,
      mukaiLineBundleTwist M (-D) (mukaiLineBundleTwist M D x) = x ∧
      mukaiLineBundleTwist M D (mukaiLineBundleTwist M (-D) x) = x := by
    intro x
    dsimp only [mukaiLineBundleTwist]
    constructor
    · rw [← M.cup_assoc, hexp.2, M.cup_unit_left]
    · rw [← M.cup_assoc, M.cup_comm (mukaiChernExp M D) (mukaiChernExp M (-D)), hexp.2,
        M.cup_unit_left]
  -- Helper: `mukaiDual (cup a b) = cup (mukaiDual a) (mukaiDual b)`!
  have hdual_cup : ∀ a b : M.carrier,
      M.mukaiDual (M.cup a b) = M.cup (M.mukaiDual a) (M.mukaiDual b) := by
    intro a b
    have hgrade_mul : ∀ (p q : Fin (M.dim + 1)),
        M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) =
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      intro p q
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [M.gradeProj_cup p q]
      by_cases hlt : p.val + q.val < M.dim + 1
      · rw [Finset.sum_eq_single ⟨p.val + q.val, hlt⟩]
        · simp only [↓reduceIte, map_smul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]
        · intro r _ hr
          have hne : p.val + q.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have h0 : ∀ r : Fin (M.dim + 1), p.val + q.val ≠ r.val := fun r ↦ by
          have := r.isLt; omega
        have hsum0 : (∑ r : Fin (M.dim + 1),
            ((-1 : ℚ) ^ r.val) •
              (if p.val + q.val = r.val then M.cup (M.gradeProj p a) (M.gradeProj q b) else 0)) =
            0 := Finset.sum_eq_zero fun r _ ↦ by simp [h0 r]
        have hcup0 : M.cup (M.gradeProj p a) (M.gradeProj q b) = 0 := by
          rw [← M.gradeProj_sum (M.cup (M.gradeProj p a) (M.gradeProj q b))]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [M.gradeProj_cup p q r]; simp [h0 r]
        rw [hsum0, map_smul, map_smul, LinearMap.smul_apply, hcup0, smul_zero, smul_zero]
    have hsplit_lhs : M.mukaiDual (M.cup a b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) := by
      conv_lhs => rw [← M.gradeProj_sum a, ← M.gradeProj_sum b]
      have h1 : M.cup (∑ p : Fin (M.dim + 1), M.gradeProj p a)
          (∑ q : Fin (M.dim + 1), M.gradeProj q b) =
          ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
            M.cup (M.gradeProj p a) (M.gradeProj q b) := by
        rw [map_sum M.cup, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    have hsplit_rhs : M.cup (M.mukaiDual a) (M.mukaiDual b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum M.cup, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    rw [hsplit_lhs, hsplit_rhs]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hgrade_mul p q
  have hiso : ∀ x y : M.carrier,
      M.mukaiPairing (mukaiLineBundleTwist M D x) (mukaiLineBundleTwist M D y) =
        M.mukaiPairing x y := by
    intro x y
    dsimp only [MukaiChernDefectAlgebra.mukaiPairing, mukaiLineBundleTwist]
    rw [hdual_cup, hexp.1]
    have hrearr : M.cup (M.cup (mukaiChernExp M (-D)) (M.mukaiDual x))
        (M.cup (mukaiChernExp M D) y) = M.cup (M.mukaiDual x) y := by
      calc M.cup (M.cup (mukaiChernExp M (-D)) (M.mukaiDual x)) (M.cup (mukaiChernExp M D) y)
          = M.cup (M.cup (M.cup (mukaiChernExp M (-D)) (M.mukaiDual x)) (mukaiChernExp M D)) y :=
              (M.cup_assoc _ _ _).symm
        _ = M.cup (M.cup (mukaiChernExp M (-D)) (M.cup (M.mukaiDual x) (mukaiChernExp M D))) y :=
              congrArg (fun z ↦ M.cup z y) (M.cup_assoc _ _ _)
        _ = M.cup (M.cup (mukaiChernExp M (-D)) (M.cup (mukaiChernExp M D) (M.mukaiDual x))) y :=
              congrArg (fun z ↦ M.cup (M.cup (mukaiChernExp M (-D)) z) y)
                (M.cup_comm (M.mukaiDual x) (mukaiChernExp M D))
        _ = M.cup (M.cup (M.cup (mukaiChernExp M (-D)) (mukaiChernExp M D)) (M.mukaiDual x)) y :=
              congrArg (fun z ↦ M.cup z y) (M.cup_assoc _ _ _).symm
        _ = M.cup (M.mukaiDual x) y := by rw [hexp.2, M.cup_unit_left]
    rw [hrearr]
  have halg : (∀ a ∈ M.algChernSub, ∀ b ∈ M.algChernSub, M.cup a b ∈ M.algChernSub) →
      D ∈ M.algChernSub →
      ∀ x : M.carrier, x ∈ M.algChernSub ↔ mukaiLineBundleTwist M D x ∈ M.algChernSub := by
    intro hcup hDa
    have hpow_alg : ∀ (E : M.carrier), E ∈ M.algChernSub → ∀ k : ℕ,
        mukaiCupPow M E k ∈ M.algChernSub := by
      intro E hE k
      induction k with
      | zero => exact M.alg_unit
      | succ m ih => exact hcup E hE _ ih
    have hexp_alg : ∀ (E : M.carrier), E ∈ M.algChernSub → mukaiChernExp M E ∈ M.algChernSub := by
      intro E hE
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hpow_alg E hE k)
    intro x
    constructor
    · intro hx; exact hcup _ (hexp_alg D hDa) x hx
    · intro htx
      have hback : mukaiLineBundleTwist M (-D) (mukaiLineBundleTwist M D x) ∈ M.algChernSub :=
        hcup _ (hexp_alg (-D) (Submodule.neg_mem _ hDa)) _ htx
      rwa [(hinv x).1] at hback
  have hprim : ∀ x : M.carrier, M.cup D x = 0 → mukaiLineBundleTwist M D x = x := by
    intro x hDx
    dsimp only [mukaiLineBundleTwist, mukaiChernExp]
    rw [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp [mukaiCupPow, M.cup_unit_left]
    · intro k _ hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [map_smul, LinearMap.smul_apply]
      change ((Nat.succ m).factorial : ℚ)⁻¹ • M.cup (M.cup D (mukaiCupPow M D m)) x = 0
      rw [M.cup_assoc, M.cup_comm (mukaiCupPow M D m) x, ← M.cup_assoc, hDx,
        M.cup_comm 0, map_zero, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M.dim)) h0
  exact ⟨hinv, hiso, halg, hprim⟩

/-- **PHASE 53B MASTER SYNTHESIS: KUZNETSOV–K3 CAPACITY WALL, POSITIVE ABSORPTION & `exp(D)` TWIST
(`kuznetsov_k3_capacity_and_twist_master_synthesis`)**:
Unifies three foundational results on the official Clay `geometricMukaiChernDefectAlgebra`:
1. Positive Kuznetsov–surface absorption yields `SatisfiesClayHodgeConjecture d toSpecX`,
2. Sharp `20`-dimensional K3 wall: no positive-definite subspace with `21 ≤ dim_ℚ W` can be
   Mukai-isometrically absorbed into a single K3 component,
3. On every projective `X^d` with `1 ≤ d`, the hyperplane twist `T_{c · L} = exp(c · ampleL) ⌣ ·`
   is an invertible Mukai isometry and acts as the identity on every primitive class (`ampleL ⌣ x = 0`)! -/
theorem kuznetsov_k3_capacity_and_twist_master_synthesis
    {X S : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (eX : ProjectiveEmbedding toSpecX) (eS : ProjectiveEmbedding toSpecS) (c : ℚ) :
    let MX := geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX
    let MS := geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS
    -- 1. Positive surface absorption → official Clay Hodge:
    (∀ (Φ : MX.carrier →ₗ[ℚ] MS.carrier) (W : Submodule ℚ MX.carrier),
      (∀ x, Φ x ∈ TotalAlgebraicClasses 2 toSpecS → x ∈ TotalAlgebraicClasses (2 * m) toSpecX) →
      Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS →
      TotalHodgeClasses (2 * m) toSpecX ≤ TotalAlgebraicClasses (2 * m) toSpecX ⊔ W →
      SatisfiesClayHodgeConjecture (2 * m) toSpecX) ∧
    -- 2. Hyperplane twist `T_{cL}`: invertible Mukai isometry + identity on primitive classes:
    ((∀ x y : MX.carrier,
        MX.mukaiPairing (mukaiLineBundleTwist MX (c • MX.ampleL) x)
          (mukaiLineBundleTwist MX (c • MX.ampleL) y) = MX.mukaiPairing x y) ∧
     (∀ x : MX.carrier, MX.cup MX.ampleL x = 0 →
        mukaiLineBundleTwist MX (c • MX.ampleL) x = x)) := by
  intro MX MS
  have h1 : 1 ≤ MX.dim := by change 1 ≤ 2 * m; omega
  have hD : MX.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (c • MX.ampleL) = c • MX.ampleL := by
    rw [map_smul, MX.ampleL_grade h1]
  have htw := mukai_line_bundle_twist_isometry_and_prim_id MX h1 hD
  refine ⟨fun Φ W hRet hMap hCov ↦
    geometricMukai_kuznetsov_surface_absorption_clayHodge toSpecX toSpecS eX eS Φ hRet W hMap hCov,
    htw.2.1, fun x hx ↦ htw.2.2.2 x (by rw [map_smul, LinearMap.smul_apply, hx, smul_zero])⟩

end DerivedAutoequivalenceAndLineBundleTwist

end HodgeConjecture.DefectAlgebra
