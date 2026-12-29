/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.SylvesterMukaiSignatureDefect
public import HodgeConjecture.DefectAlgebra.DeformationMukaiCoupling

/-!
# Phase 52B: Quantitative Sylvester–Mukai Capacity, `ρ(Y) = 1` 4-Fold Single-FM NO-GO Wall,
# Saturation Reciprocal Boundary–Middle Swap & 6-Fold Two-Tier Capacity Splitting

This standalone module, **without defining any new `structure`** (`0 structure`, `0 sorry`, `0 admit`,
`0` custom `axiom`, `0 opaque`), upgrades the Sylvester–Witt signature bottleneck of Phase 51B to
quantitative capacity, multi-FM partner lower bounds, the `ρ(Y) = 1` single-FM NO-GO wall,
saturation-point reciprocal swap, and 6-fold two-tier splitting theorems:

1. **Section 1 — Extended Capacity, Multi-FM Lower Bound & Blowup Capacity Shift**:
   - `sylvester_mukai_extended_capacity_bound`: For positive-definite `W` landing in
     `LefBoundary(M₂) ⊔ A₀`, `dim_ℚ W ≤ dim H^{d₂-1, d₂-1} + dim H^{2d₂} + dim A₀` (`= 1 + ρ(Y) + dim A₀`).
   - `multi_fourierMukai_family_phantom_lower_bound`: For a finite family `{Φ_i : M → M_i}_{i ∈ s}`,
     `dim_ℚ W ≤ ∑_{i ∈ s} (dim H^{d_i-1, d_i-1} + dim H^{2d_i}) ≤ s.card * (1 + ρ_max)`.
   - `blowup_capacity_shift_sylvester_mukai`: An `r`-dimensional extra exceptional divisor increases
     capacity by at most `+r`.
2. **Section 2 — 4-Fold `ρ(Y) = 1` Single-FM NO-GO Wall & Saturation Reciprocal Boundary–Middle Swap**:
   - `fourfold_picardOne_singleFM_nogo_wall`: Into a target with `dim H^{d₂-1, d₂-1} = 1`,
     `dim H^{2d₂} = 1` (`1 + ρ = 2`, e.g. Weil `A_t` or smooth hypersurface `X_d^4 ⊂ ℙ⁵`), no
     positive-definite phantom with `3 ≤ dim_ℚ W` can escape into `LefBoundary(M₂)` via a
     single FM isometry!
   - `sylvester_mukai_saturation_orthogonal_neg_definite`: At exact saturation (`dim W = dim Nlow`,
     `dim L = 2 * dim W`, nondegenerate Mukai pairing on `L`), `W^⊥ ∩ L` is strictly
     **negative-definite** (`∀ y ≠ 0, ⟨y, y⟩ < 0`) and has dimension exactly `dim W`!
   - `sylvester_mukai_reciprocal_boundary_middle_swap`: Under a bijective Mukai isometry between
     4-folds at saturation, `Φ(LefBoundary(M₁))` necessarily projects non-trivially into middle
     cohomology `hdgDegree 2(M₂)` (reciprocal boundary ↔ middle swap)!
3. **Section 3 — 6-Fold Two-Tier Capacity (`d = 6, m = 3`), Deformation Coupling & Synthesis**:
   - `sixfold_lowerHalf_totally_isotropic` & `sixfold_two_tier_middle_escape_bound`:
     When `d₂ = 6`, for any positive-definite `W` landing in `Hdg_{≠ 3}(M₂)`,
     `dim_ℚ W ≤ dim H^{4,4} + (dim H^{5,5} + dim H^{6,6})` (`= dim Hdg²(Y) + (1 + ρ(Y))`)!
   - `deformation_sylvesterMukai_joint_escape_bound`: `DeformationDefectAlgebra` × Sylvester–Mukai.
   - `geometric_sylvesterMukai_capacity_master_synthesis`: Master synthesis including the single-FM
     `ρ = 1` NO-GO wall for `3 ≤ dim PrimHdg^m(X)` on the formal Clay
     `geometricMukaiChernDefectAlgebra`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Extended Capacity, Multi-FM Lower Bound & Blowup Shift ===

section ExtendedCapacityAndMultiFM

/-- Helper: For `Φ` preserving the positive-definite Mukai pairing on `W`, `dim (map Φ W) = dim W`
and positive definiteness on `map Φ W`. -/
private lemma mukai_posDef_map_finrank_and_pos (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w) :
    (∀ w ∈ W, Φ w = 0 → w = 0) ∧
    Module.finrank ℚ (Submodule.map Φ W) = Module.finrank ℚ W ∧
    (∀ y ∈ Submodule.map Φ W, y ≠ 0 → 0 < M₂.mukaiPairing y y) := by
  have hinj : ∀ w ∈ W, Φ w = 0 → w = 0 := by
    intro w hw h0; by_contra hne
    have hpos := hWpos w hw hne
    have hz : M₁.mukaiPairing w w = 0 := by
      rw [← hIso w w, h0]; dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp
    linarith
  have hfin : Module.finrank ℚ (Submodule.map Φ W) = Module.finrank ℚ W := by
    let ΦW : W →ₗ[ℚ] M₂.carrier := Φ.comp W.subtype
    have hΦW : Function.Injective ΦW := by
      rw [injective_iff_map_eq_zero]; intro ⟨w, hw⟩ h0; exact Subtype.ext (hinj w hw h0)
    have hran : LinearMap.range ΦW = Submodule.map Φ W := by ext y; simp [ΦW, Submodule.mem_map]
    rw [← hran, LinearMap.finrank_range_of_inj hΦW]
  have hpos : ∀ y ∈ Submodule.map Φ W, y ≠ 0 → 0 < M₂.mukaiPairing y y := by
    intro y hy hy0; rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
    rw [hIso w w]; exact hWpos w hw (fun h ↦ hy0 (by rw [h, map_zero]))
  exact ⟨hinj, hfin, hpos⟩

private lemma submodule_finrank_sup_le {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (U W : Submodule ℚ V) :
    Module.finrank ℚ ↥(U ⊔ W) ≤ Module.finrank ℚ U + Module.finrank ℚ W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- **EXTENDED SYLVESTER–MUKAI CAPACITY BOUND (`sylvester_mukai_extended_capacity_bound`)**:
When `M₂.dim ≥ 3`, if a Mukai isometry `Φ : M₁ → M₂` sends a positive-definite subspace
`W ≤ M₁.carrier` into `lefschetzBoundarySub M₂ ⊔ A₀` (e.g., the Lefschetz boundary plus an
algebraic middle subspace `A₀`), then:
**`Module.finrank ℚ W ≤ dim H^{d₂-1, d₂-1}(M₂) + dim H^{2d₂}(M₂) + dim A₀`**! -/
theorem sylvester_mukai_extended_capacity_bound
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (A₀ : Submodule ℚ M₂.carrier)
    (hMap : Submodule.map Φ W ≤ lefschetzBoundarySub M₂ ⊔ A₀) :
    Module.finrank ℚ W ≤
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) +
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩) +
      Module.finrank ℚ A₀ := by
  have hm := mukai_posDef_map_finrank_and_pos M₁ M₂ Φ hIso W hWpos
  have hlow := mukai_lowerBoundary_totally_isotropic_of_dim_ge_three M₂ hd₂
  let h1 : 1 ≤ M₂.dim := by omega
  let Nlow := mukaiLowerBoundarySub M₂ h1
  have hNlow_le : Nlow ≤ lefschetzBoundarySub M₂ ⊔ A₀ :=
    le_trans (by rw [hlow.2.1]; exact le_sup_left) le_sup_left
  have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le M₂.mukaiPairing
    (lefschetzBoundarySub M₂ ⊔ A₀) (Submodule.map Φ W) Nlow hMap hNlow_le hm.2.2
    (fun n hn ↦ le_of_eq (hlow.1 n hn n hn))
  have hsup_le : Module.finrank ℚ ↥(lefschetzBoundarySub M₂ ⊔ A₀) ≤
      Module.finrank ℚ (lefschetzBoundarySub M₂) + Module.finrank ℚ A₀ :=
    submodule_finrank_sup_le (lefschetzBoundarySub M₂) A₀
  have hbound : Module.finrank ℚ (Submodule.map Φ W) + Module.finrank ℚ Nlow ≤
      Module.finrank ℚ Nlow +
        (Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) +
         Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩)) +
        Module.finrank ℚ A₀ := by
    have hle := le_trans hSyl.2 hsup_le
    rw [hlow.2.2.2.1, hlow.2.2.2.2] at hle
    exact hle
  omega

/-- **MULTI-FOURIER–MUKAI FAMILY PHANTOM CAPACITY LOWER BOUND
(`multi_fourierMukai_family_phantom_lower_bound`)**:
Over a finite index set `s : Finset ι`, if for every `i ∈ s` the target `M_i` with `d_i ≥ 3`,
Mukai isometry `Φ_i : M → M_i`, and subspace `W_i ≤ W` satisfy `Φ_i(W_i) ≤ lefschetzBoundarySub (M_i)`,
and `W ≤ ⨆ i ∈ s, W_i` (the family covers the entire phantom `W` by boundary escape), then:
1. **`dim_ℚ W ≤ ∑ i ∈ s, (dim H^{d_i-1, d_i-1}(M_i) + dim H^{2 d_i}(M_i))`**,
2. If `dim H^{d_i-1, d_i-1}(M_i) + dim H^{2 d_i}(M_i) ≤ cap` for every `i ∈ s`, then
   **`dim_ℚ W ≤ s.card * cap`** (minimum number of FM partners lower bound: `|s| ≥ ⌈dim W / cap⌉`)! -/
theorem multi_fourierMukai_family_phantom_lower_bound {ι : Type*}
    (M : MukaiChernDefectAlgebra.{u})
    (s : Finset ι) (M_tgt : ι → MukaiChernDefectAlgebra.{u})
    (hd : ∀ i ∈ s, 3 ≤ (M_tgt i).dim)
    (Φ : ∀ i : ι, M.carrier →ₗ[ℚ] (M_tgt i).carrier)
    (hIso : ∀ i ∈ s, ∀ u v : M.carrier,
      (M_tgt i).mukaiPairing (Φ i u) (Φ i v) = M.mukaiPairing u v)
    (W : Submodule ℚ M.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M.mukaiPairing w w)
    (W_i : ι → Submodule ℚ M.carrier)
    (hWi_le : ∀ i ∈ s, W_i i ≤ W)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (W_i i) ≤ lefschetzBoundarySub (M_tgt i))
    (hCover : W ≤ ⨆ i ∈ s, W_i i) :
    let capOf (i : ι) (hi : i ∈ s) : ℕ :=
      Module.finrank ℚ ((M_tgt i).hdgDegree ⟨(M_tgt i).dim - 1, by have := hd i hi; omega⟩) +
      Module.finrank ℚ ((M_tgt i).hdgDegree ⟨(M_tgt i).dim, Nat.lt_succ_self _⟩)
    Module.finrank ℚ W ≤ ∑ i ∈ s.attach, capOf i.val i.property ∧
    (∀ cap : ℕ, (∀ i (hi : i ∈ s), capOf i hi ≤ cap) → Module.finrank ℚ W ≤ s.card * cap) := by
  classical
  intro capOf
  have hsup_bound : ∀ t : Finset ι,
      Module.finrank ℚ ↥(⨆ i ∈ t, W_i i) ≤ ∑ i ∈ t, Module.finrank ℚ (W_i i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.iSup_insert]
      exact le_trans (submodule_finrank_sup_le (W_i a) (⨆ i ∈ t', W_i i))
        (Nat.add_le_add_left ih _)
  have hW_le_sum : Module.finrank ℚ W ≤ ∑ i ∈ s, Module.finrank ℚ (W_i i) :=
    le_trans (Submodule.finrank_mono hCover) (hsup_bound s)
  have heach : ∀ i (hi : i ∈ s), Module.finrank ℚ (W_i i) ≤ capOf i hi := by
    intro i hi
    exact (fourierMukai_boundary_escape_dim_le_upperBoundary M (M_tgt i) (hd i hi)
      (Φ i) (hIso i hi) (W_i i) (fun w hw hw0 ↦ hWpos w (hWi_le i hi hw) hw0) (hMap i hi)).2
  have hsum : ∑ i ∈ s, Module.finrank ℚ (W_i i) ≤ ∑ i ∈ s.attach, capOf i.val i.property := by
    rw [← Finset.sum_attach s (fun i ↦ Module.finrank ℚ (W_i i))]
    exact Finset.sum_le_sum fun x _ ↦ heach x.val x.property
  have h1 : Module.finrank ℚ W ≤ ∑ i ∈ s.attach, capOf i.val i.property := le_trans hW_le_sum hsum
  refine ⟨h1, fun cap hcap ↦ ?_⟩
  have h2 : ∑ i ∈ s.attach, capOf i.val i.property ≤ ∑ _i ∈ s.attach, cap :=
    Finset.sum_le_sum fun x _ ↦ hcap x.val x.property
  rw [Finset.sum_const, Finset.card_attach, smul_eq_mul] at h2
  exact le_trans h1 h2

/-- **BLOWUP CAPACITY SHIFT (`blowup_capacity_shift_sylvester_mukai`)**:
When an `r`-dimensional extra exceptional divisor subspace `E_exc` (`dim E_exc = r`) is added
to the Lefschetz boundary of the target, the Sylvester–Mukai boundary escape capacity increases
by at most `+r`! -/
theorem blowup_capacity_shift_sylvester_mukai
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (E_exc : Submodule ℚ M₂.carrier) (r : ℕ) (hE : Module.finrank ℚ E_exc = r)
    (hMap : Submodule.map Φ W ≤ lefschetzBoundarySub M₂ ⊔ E_exc) :
    Module.finrank ℚ W ≤
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) +
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩) + r := by
  simpa [hE] using sylvester_mukai_extended_capacity_bound M₁ M₂ hd₂ Φ hIso W hWpos E_exc hMap

end ExtendedCapacityAndMultiFM

-- === SECTION 2: 4-Fold ρ(Y) = 1 Single-FM NO-GO Wall & Saturation Reciprocal Swap ===

section PicardOneWallAndReciprocalSwap

/-- **4-FOLD `ρ(Y) = 1` SINGLE-FM NO-GO WALL (`fourfold_picardOne_singleFM_nogo_wall`)**:
Into no target satisfying `M₂.dim ≥ 3`, `dim_ℚ H^{d₂-1, d₂-1}(M₂) = 1`, and `dim_ℚ H^{2d₂}(M₂) = 1`
(`1 + ρ(Y) = 2`, e.g. a Weil 4-fold `A_t` or smooth hypersurface `X_d^4 ⊂ ℙ⁵`!) can any
positive-definite phantom subspace of dimension `3 ≤ Module.finrank ℚ W` be sent into
`lefschetzBoundarySub M₂` via a single Mukai isometry! -/
theorem fourfold_picardOne_singleFM_nogo_wall
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim)
    (hPic1 : Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) = 1)
    (hTop1 : Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩) = 1)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hDim : 3 ≤ Module.finrank ℚ W) :
    ¬ Submodule.map Φ W ≤ lefschetzBoundarySub M₂ := by
  intro hMap
  have hle := (fourierMukai_boundary_escape_dim_le_upperBoundary M₁ M₂ hd₂ Φ hIso W hWpos hMap).2
  rw [hPic1, hTop1] at hle
  omega

/-- Helper: For a symmetric bilinear form, the orthogonal complement `W^⊥_L` in `L` of a subspace
`W ≤ L` on which the form is positive-definite satisfies `W ⊓ W^⊥_L = ⊥`, `W ⊔ W^⊥_L = L`, and
`dim(W^⊥_L) = dim L - dim W`. -/
private lemma posDef_orth_decomp_in_submodule {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (L W : Submodule ℚ V) (hWL : W ≤ L)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < B w w) :
    let Wperp : Submodule ℚ V :=
      { carrier := {y : V | y ∈ L ∧ ∀ w ∈ W, B w y = 0}
        add_mem' := fun {x y} hx hy ↦ ⟨L.add_mem hx.1 hy.1, fun w hw ↦ by
          rw [map_add, hx.2 w hw, hy.2 w hw, add_zero]⟩
        zero_mem' := ⟨L.zero_mem, fun w _ ↦ map_zero (B w)⟩
        smul_mem' := fun c {x} hx ↦ ⟨L.smul_mem c hx.1, fun w hw ↦ by
          rw [map_smul, hx.2 w hw, smul_zero]⟩ }
    W ⊓ Wperp = ⊥ ∧
    W ⊔ Wperp = L ∧
    Module.finrank ℚ W + Module.finrank ℚ Wperp = Module.finrank ℚ L := by
  intro Wperp
  have hdisj : W ⊓ Wperp = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxW, hxP⟩
    by_contra hx0
    have hpos := hWpos x hxW hx0
    have h0 := hxP.2 x hxW
    linarith
  -- The kernel of the restriction map `L →ₗ[ℚ] Module.Dual ℚ W` is exactly `Wperp`, and since its
  -- restriction to `W` is injective, `L →ₗ[ℚ] Dual W` is surjective, rank-nullity `dim W + dim Wperp = dim L`!
  let res : L →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun y ↦
        { toFun := fun w ↦ B w.val y.val
          map_add' := fun w₁ w₂ ↦ by
            change B (w₁.val + w₂.val) y.val = B w₁.val y.val + B w₂.val y.val
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun c w ↦ by
            change B (c • w.val) y.val = c • B w.val y.val
            rw [map_smul, LinearMap.smul_apply] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun w ↦ map_add (B w.val) y₁.val y₂.val
      map_smul' := fun c y ↦ LinearMap.ext fun w ↦ map_smul (B w.val) c y.val }
  have hker_eq : Submodule.map L.subtype (LinearMap.ker res) = Wperp := by
    ext x; constructor
    · rintro ⟨⟨y, hyL⟩, hyK, rfl⟩
      refine ⟨hyL, fun w hw ↦ ?_⟩
      have h0 : res ⟨y, hyL⟩ = 0 := LinearMap.mem_ker.mp hyK
      exact congrArg (fun f : Module.Dual ℚ W ↦ f ⟨w, hw⟩) h0
    · intro hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      change res ⟨x, hx.1⟩ = 0; ext ⟨w, hw⟩; exact hx.2 w hw
  have hker_fin : Module.finrank ℚ (LinearMap.ker res) = Module.finrank ℚ Wperp := by
    have hinj : Function.Injective (L.subtype.comp (LinearMap.ker res).subtype) :=
      L.subtype_injective.comp (LinearMap.ker res).subtype_injective
    have hran : LinearMap.range (L.subtype.comp (LinearMap.ker res).subtype) = Wperp := by
      rw [← hker_eq]; ext y; simp [Submodule.mem_map]
    rw [← hran, LinearMap.finrank_range_of_inj hinj]
  have hW_inj : Function.Injective (res.comp (Submodule.inclusion hWL)) := by
    rw [injective_iff_map_eq_zero]; intro ⟨w, hw⟩ h0
    have hww : B w w = 0 := congrArg (fun f : Module.Dual ℚ W ↦ f ⟨w, hw⟩) h0
    by_contra hw0
    have hne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    linarith [hWpos w hw hne]
  have hran_ge : Module.finrank ℚ W ≤ Module.finrank ℚ (LinearMap.range res) := by
    have hle : LinearMap.range (res.comp (Submodule.inclusion hWL)) ≤ LinearMap.range res := by
      rintro _ ⟨w, rfl⟩; exact ⟨Submodule.inclusion hWL w, rfl⟩
    rw [← LinearMap.finrank_range_of_inj hW_inj]
    exact Submodule.finrank_mono hle
  have hran_le : Module.finrank ℚ (LinearMap.range res) ≤ Module.finrank ℚ W := by
    calc Module.finrank ℚ (LinearMap.range res)
        ≤ Module.finrank ℚ (Module.Dual ℚ W) := Submodule.finrank_le _
      _ = Module.finrank ℚ W := Subspace.dual_finrank_eq
  have hran_eq : Module.finrank ℚ (LinearMap.range res) = Module.finrank ℚ W :=
    le_antisymm hran_le hran_ge
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [hran_eq, hker_fin] at hrn
  have hsum_le : W ⊔ Wperp ≤ L := sup_le hWL (fun _ hx ↦ hx.1)
  have hsum_fin : Module.finrank ℚ ↥(W ⊔ Wperp) = Module.finrank ℚ L := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [hdisj, finrank_bot, add_zero] at h
    omega
  have hsup_eq : W ⊔ Wperp = L := Submodule.eq_of_le_of_finrank_eq hsum_le hsum_fin
  exact ⟨hdisj, hsup_eq, hrn⟩

/-- **SATURATION-POINT ORTHOGONAL COMPLEMENT NEGATIVE DEFINITENESS
(`sylvester_mukai_saturation_orthogonal_neg_definite`)**:
In an even-dimensional (`2 ∣ M₂.dim`, `3 ≤ M₂.dim`) `MukaiChernDefectAlgebra`, if the Mukai
pairing is nondegenerate on `L := lefschetzBoundarySub M₂` and a positive-definite `W_im ≤ L`
reaches the exact saturation dimension (`dim W_im = dim Nlow` and `dim L = 2 * dim W_im`, e.g.,
`dim W_im = 2` on a `ρ(Y) = 1` 4-fold):
1. `W_im^⊥_L := {y ∈ L | ∀ w ∈ W_im, ⟨w, y⟩ = 0}` has dimension exactly `dim W_im` (`W_im ⊔ W_im^⊥_L = L`),
2. **`W_im^⊥_L` IS STRICTLY NEGATIVE-DEFINITE**: `∀ y ∈ W_im^⊥_L, y ≠ 0 → M₂.mukaiPairing y y < 0`! -/
theorem sylvester_mukai_saturation_orthogonal_neg_definite
    (M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim) (heven : Even M₂.dim)
    (W_im : Submodule ℚ M₂.carrier)
    (hWL : W_im ≤ lefschetzBoundarySub M₂)
    (hWpos : ∀ w ∈ W_im, w ≠ 0 → 0 < M₂.mukaiPairing w w)
    (hNondegL : ∀ y ∈ lefschetzBoundarySub M₂,
      (∀ z ∈ lefschetzBoundarySub M₂, M₂.mukaiPairing y z = 0) → y = 0)
    (hSat : Module.finrank ℚ (lefschetzBoundarySub M₂) =
      Module.finrank ℚ W_im + Module.finrank ℚ (mukaiLowerBoundarySub M₂ (by omega))) :
    let L := lefschetzBoundarySub M₂
    let Wperp : Submodule ℚ M₂.carrier :=
      { carrier := {y | y ∈ L ∧ ∀ w ∈ W_im, M₂.mukaiPairing w y = 0}
        add_mem' := fun {x y} hx hy ↦ ⟨L.add_mem hx.1 hy.1, fun w hw ↦ by
          rw [mukaiPairing_add_right, hx.2 w hw, hy.2 w hw, add_zero]⟩
        zero_mem' := ⟨L.zero_mem, fun w _ ↦ by
          dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp⟩
        smul_mem' := fun c {x} hx ↦ ⟨L.smul_mem c hx.1, fun w hw ↦ by
          rw [mukaiPairing_smul_right, hx.2 w hw, mul_zero]⟩ }
    W_im ⊓ Wperp = ⊥ ∧
    W_im ⊔ Wperp = L ∧
    Module.finrank ℚ Wperp = Module.finrank ℚ (mukaiLowerBoundarySub M₂ (by omega)) ∧
    (∀ y ∈ Wperp, y ≠ 0 → M₂.mukaiPairing y y < 0) := by
  intro L Wperp
  have hSymm : ∀ x y : M₂.carrier, M₂.mukaiPairing x y = M₂.mukaiPairing y x :=
    fun x y ↦ mukaiPairing_symm_of_even M₂ heven y x
  let B : M₂.carrier →ₗ[ℚ] M₂.carrier →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ M₂.mukaiPairing x y
          map_add' := fun y₁ y₂ ↦ mukaiPairing_add_right M₂ x y₁ y₂
          map_smul' := fun c y ↦ mukaiPairing_smul_right M₂ c x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ mukaiPairing_add_left M₂ x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ mukaiPairing_smul_left M₂ c x y }
  have hdec := posDef_orth_decomp_in_submodule B L W_im hWL hWpos
  have hdisj : W_im ⊓ Wperp = ⊥ := hdec.1
  have hsup : W_im ⊔ Wperp = L := hdec.2.1
  have hdim_sum : Module.finrank ℚ W_im + Module.finrank ℚ Wperp = Module.finrank ℚ L := hdec.2.2
  have hSat' : Module.finrank ℚ L =
      Module.finrank ℚ W_im + Module.finrank ℚ (mukaiLowerBoundarySub M₂ (by omega)) := hSat
  have hdim : Module.finrank ℚ Wperp = Module.finrank ℚ (mukaiLowerBoundarySub M₂ (by omega)) := by
    omega
  have hlow := mukai_lowerBoundary_totally_isotropic_of_dim_ge_three M₂ hd₂
  let Nlow := mukaiLowerBoundarySub M₂ (by omega)
  have hNlow_le : Nlow ≤ L := by
    change Nlow ≤ lefschetzBoundarySub M₂; rw [hlow.2.1]; exact le_sup_left
  -- Helper: There can be no `v` in `Wperp` with `0 < ⟨v, v⟩` (`W_im ⊕ ℚ·v` exceeds the dimension!):
  have hno_pos : ∀ v ∈ Wperp, M₂.mukaiPairing v v ≤ 0 := by
    intro v hv
    by_contra hlt; push Not at hlt
    have hv0 : v ≠ 0 := by
      intro h; subst h; simp [MukaiChernDefectAlgebra.mukaiPairing] at hlt
    let W' : Submodule ℚ M₂.carrier := W_im ⊔ Submodule.span ℚ {v}
    have hW'_le : W' ≤ L := sup_le hWL (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1))
    have hW'_pos : ∀ u ∈ W', u ≠ 0 → 0 < M₂.mukaiPairing u u := by
      intro u hu hu0
      rcases Submodule.mem_sup.mp hu with ⟨w, hw, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      have hpair : M₂.mukaiPairing (w + c • v) (w + c • v) =
          M₂.mukaiPairing w w + c * c * M₂.mukaiPairing v v := by
        rw [mukaiPairing_add_left, mukaiPairing_add_right, mukaiPairing_add_right,
          mukaiPairing_smul_right, mukaiPairing_smul_left, mukaiPairing_smul_left,
          mukaiPairing_smul_right, hv.2 w hw, hSymm v w, hv.2 w hw]
        ring
      rw [hpair]
      by_cases hw0 : w = 0
      · subst hw0
        have hc0 : c ≠ 0 := fun h ↦ hu0 (by rw [h, zero_smul, add_zero])
        have : M₂.mukaiPairing 0 0 = 0 := by dsimp [MukaiChernDefectAlgebra.mukaiPairing]; simp
        rw [this, zero_add]; exact mul_pos (mul_self_pos.mpr hc0) hlt
      · have h1 := hWpos w hw hw0
        have h2 : 0 ≤ c * c * M₂.mukaiPairing v v := mul_nonneg (mul_self_nonneg c) (le_of_lt hlt)
        linarith
    have hv_not : v ∉ W_im := fun hmem ↦ by
      have : v ∈ W_im ⊓ Wperp := ⟨hmem, hv⟩
      rw [hdisj, Submodule.mem_bot] at this; exact hv0 this
    have hW'_disj : W_im ⊓ Submodule.span ℚ {v} = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxW, hxv⟩
      rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; exact hv_not (by
          have := W_im.smul_mem c⁻¹ hxW; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
    have hspan_dim : Module.finrank ℚ (Submodule.span ℚ {v}) = 1 :=
      finrank_span_singleton hv0
    have hW'_dim : Module.finrank ℚ W' = Module.finrank ℚ W_im + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W_im (Submodule.span ℚ {v})
      rw [hW'_disj, finrank_bot, add_zero, hspan_dim] at h
      exact h
    have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le M₂.mukaiPairing
      L W' Nlow hW'_le hNlow_le hW'_pos (fun n hn ↦ le_of_eq (hlow.1 n hn n hn))
    have hle := hSyl.2
    rw [hW'_dim] at hle
    have hSatN : Module.finrank ℚ L = Module.finrank ℚ W_im + Module.finrank ℚ Nlow := hSat'
    omega
  -- Now for `y ∈ Wperp`, `y ≠ 0`, we cannot have `⟨y, y⟩ = 0` (otherwise, with `z ∈ Wperp` such that `⟨y, z⟩ ≠ 0`,
  -- we can choose `t • y + z ∈ Wperp` to have positive norm!):
  refine ⟨hdisj, hsup, hdim, fun y hy hy0 ↦ ?_⟩
  have hle0 := hno_pos y hy
  refine lt_of_le_of_ne hle0 fun h0 ↦ ?_
  -- Non-degeneracy on `Wperp` (`W_im ⊔ Wperp = L` and `hNondegL`):
  have hex_z : ∃ z ∈ Wperp, M₂.mukaiPairing y z ≠ 0 := by
    by_contra hall; push Not at hall
    apply hy0
    apply hNondegL y hy.1
    intro u hu
    change u ∈ L at hu
    rw [← hsup] at hu
    rcases Submodule.mem_sup.mp hu with ⟨w, hw, z, hz, rfl⟩
    rw [mukaiPairing_add_right, hSymm y w, hy.2 w hw, hall z hz, add_zero]
  rcases hex_z with ⟨z, hz, hyz⟩
  -- Choose `t := (1 - ⟨z, z⟩) / (2 * ⟨y, z⟩)` ⇒ `⟨t • y + z, t • y + z⟩ = 1 > 0`!
  let t : ℚ := (1 - M₂.mukaiPairing z z) / (2 * M₂.mukaiPairing y z)
  let v : M₂.carrier := t • y + z
  have hv_mem : v ∈ Wperp := Wperp.add_mem (Wperp.smul_mem t hy) hz
  have hv_pos : M₂.mukaiPairing v v = 1 := by
    dsimp only [v]
    rw [mukaiPairing_add_left, mukaiPairing_add_right, mukaiPairing_add_right,
      mukaiPairing_smul_left, mukaiPairing_smul_right, mukaiPairing_smul_left,
      mukaiPairing_smul_right, h0, hSymm z y]
    have h2 : (2 : ℚ) * M₂.mukaiPairing y z ≠ 0 := mul_ne_zero (by norm_num) hyz
    dsimp only [t]
    field_simp [h2]
    ring
  linarith [hno_pos v hv_mem]

/-- **SATURATION-POINT RECIPROCAL BOUNDARY–MIDDLE SWAP
(`sylvester_mukai_reciprocal_boundary_middle_swap`)**:
For a bijective Mukai isometry `Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier` between 4-folds
(`M₁.dim = 4`, `M₂.dim = 4`), if a positive-definite middle subspace `W ≤ M₁.hdgDegree 2`
(`W ≠ ⊥`) lands inside the target boundary `lefschetzBoundarySub M₂` and `dim LefB₁ ≥ dim LefB₂`:
1. `Φ(lefschetzBoundarySub M₁)` can NEVER remain inside `lefschetzBoundarySub M₂`
   (`¬ Submodule.map Φ.toLinearMap (lefschetzBoundarySub M₁) ≤ lefschetzBoundarySub M₂`),
2. Consequently, **necessarily `∃ x ∈ lefschetzBoundarySub M₁, M₂.gradeProj 2 (Φ x) ≠ 0`**
   (boundary classes jump into the target middle cohomology — reciprocal boundary ↔ middle swap!)! -/
theorem sylvester_mukai_reciprocal_boundary_middle_swap
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₁ : M₁.dim = 4) (hd₂ : M₂.dim = 4)
    (Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier)
    (hHdg : ∀ x ∈ M₁.hdgSub, Φ x ∈ M₂.hdgSub)
    (W : Submodule ℚ M₁.carrier)
    (hWmid : W ≤ M₁.hdgDegree ⟨2, by omega⟩)
    (hWne : W ≠ ⊥)
    (hMapW : Submodule.map Φ.toLinearMap W ≤ lefschetzBoundarySub M₂)
    (hDimGe : Module.finrank ℚ (lefschetzBoundarySub M₂) ≤
      Module.finrank ℚ (lefschetzBoundarySub M₁)) :
    ¬ Submodule.map Φ.toLinearMap (lefschetzBoundarySub M₁) ≤ lefschetzBoundarySub M₂ ∧
    ∃ x ∈ lefschetzBoundarySub M₁, M₂.gradeProj ⟨2, by omega⟩ (Φ x) ≠ 0 := by
  have hdisj : Disjoint W (lefschetzBoundarySub M₁) := by
    rw [Submodule.disjoint_def]
    intro x hxW hxB
    have hxm : M₁.gradeProj ⟨2, by omega⟩ x = x := (hWmid hxW).2
    have hxB2 : M₁.gradeProj ⟨2, by omega⟩ x = 0 := by
      -- `lefschetzBoundarySub M₁` is spanned exclusively by `p ∈ {0, 1, 3, 4}`!
      have hle_ker : lefschetzBoundarySub M₁ ≤ LinearMap.ker (M₁.gradeProj ⟨2, by omega⟩) := by
        refine iSup_le fun p ↦ iSup_le fun hp ↦ fun y hy ↦ ?_
        rw [LinearMap.mem_ker]
        have hne : (⟨2, by omega⟩ : Fin (M₁.dim + 1)) ≠ p := by
          intro heq; have hval := congrArg Fin.val heq; dsimp at hval
          rcases hp with h | h | h | h <;> omega
        rw [← hy.2, M₁.gradeProj_ortho hne]
      exact LinearMap.mem_ker.mp (hle_ker hxB)
    rw [← hxm, hxB2]
  have hnot_le :
      ¬ Submodule.map Φ.toLinearMap (lefschetzBoundarySub M₁) ≤ lefschetzBoundarySub M₂ := by
    intro hMapB
    have hsup_le : Submodule.map Φ.toLinearMap (W ⊔ lefschetzBoundarySub M₁) ≤
        lefschetzBoundarySub M₂ := by
      rw [Submodule.map_sup]; exact sup_le hMapW hMapB
    have hfin_map : Module.finrank ℚ (Submodule.map Φ.toLinearMap (W ⊔ lefschetzBoundarySub M₁)) =
        Module.finrank ℚ ↥(W ⊔ lefschetzBoundarySub M₁) := by
      have hinj : Function.Injective (Φ.toLinearMap.comp (W ⊔ lefschetzBoundarySub M₁).subtype) :=
        Φ.injective.comp Subtype.val_injective
      have hran : LinearMap.range (Φ.toLinearMap.comp (W ⊔ lefschetzBoundarySub M₁).subtype) =
          Submodule.map Φ.toLinearMap (W ⊔ lefschetzBoundarySub M₁) := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      rw [← hran, LinearMap.finrank_range_of_inj hinj]
    have hfin_sup : Module.finrank ℚ ↥(W ⊔ lefschetzBoundarySub M₁) =
        Module.finrank ℚ W + Module.finrank ℚ (lefschetzBoundarySub M₁) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W (lefschetzBoundarySub M₁)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h
      exact h
    have hW_pos : 0 < Module.finrank ℚ W := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨w, hw⟩, fun h ↦ hw0 (congrArg Subtype.val h)⟩
    have hle := Submodule.finrank_mono hsup_le
    rw [hfin_map, hfin_sup] at hle
    omega
  refine ⟨hnot_le, ?_⟩
  -- For `x ∈ lefschetzBoundarySub M₁` with `Φ x ∉ lefschetzBoundarySub M₂`, since `Φ x ∈ M₂.hdgSub`,
  -- `M₂.gradeProj 2 (Φ x) ≠ 0` is forced!
  have hex : ∃ x ∈ lefschetzBoundarySub M₁, Φ x ∉ lefschetzBoundarySub M₂ := by
    by_contra hall; push Not at hall
    apply hnot_le; rintro _ ⟨x, hx, rfl⟩; exact hall x hx
  rcases hex with ⟨x, hx, hxnot⟩
  refine ⟨x, hx, fun h20 ↦ hxnot ?_⟩
  have hxHdg1 : x ∈ M₁.hdgSub := by
    have hle : lefschetzBoundarySub M₁ ≤ M₁.hdgSub :=
      iSup_le fun p ↦ iSup_le fun _ ↦ fun y hy ↦ hy.1
    exact hle hx
  have hΦxHdg : Φ x ∈ M₂.hdgSub := hHdg x hxHdg1
  rw [← M₂.gradeProj_sum (Φ x)]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  by_cases hp2 : p.val = 2
  · have : p = ⟨2, by omega⟩ := Fin.ext hp2
    rw [this, h20]; exact Submodule.zero_mem _
  · have hpB : isLefschetzBoundaryDeg M₂.dim p := by
      dsimp only [isLefschetzBoundaryDeg]; have := p.isLt; omega
    have hle : M₂.hdgDegree p ≤ lefschetzBoundarySub M₂ :=
      le_iSup₂_of_le p hpB (le_refl (M₂.hdgDegree p))
    exact hle ⟨M₂.hdg_grade_closed p hΦxHdg, M₂.gradeProj_idem p (Φ x)⟩

end PicardOneWallAndReciprocalSwap

-- === SECTION 3: 6-Fold Two-Tier Capacity (d = 6), Deformation Coupling & Synthesis ===

section SixfoldTwoTierAndSynthesis

/-- Lower-half (`H⁰ ⊕ H^{1,1} ⊕ H^{2,2}`) subspace of a 6-fold (`M.dim = 6`). -/
def mukaiSixfoldLowerHalfSub (M : MukaiChernDefectAlgebra.{u}) (hd : M.dim = 6) :
    Submodule ℚ M.carrier :=
  M.hdgDegree ⟨0, by omega⟩ ⊔ M.hdgDegree ⟨1, by omega⟩ ⊔ M.hdgDegree ⟨2, by omega⟩

/-- Upper-half (`H^{4,4} ⊕ H^{5,5} ⊕ H^{6,6}`) subspace of a 6-fold (`M.dim = 6`). -/
def mukaiSixfoldUpperHalfSub (M : MukaiChernDefectAlgebra.{u}) (hd : M.dim = 6) :
    Submodule ℚ M.carrier :=
  M.hdgDegree ⟨4, by omega⟩ ⊔ M.hdgDegree ⟨5, by omega⟩ ⊔ M.hdgDegree ⟨6, by omega⟩

/-- 6-fold off-middle Hodge subspace
`Hdg_{≠ 3}(M) = H⁰ ⊕ H^{1,1} ⊕ H^{2,2} ⊕ H^{4,4} ⊕ H^{5,5} ⊕ H^{6,6}`. -/
def mukaiSixfoldOffMiddleSub (M : MukaiChernDefectAlgebra.{u}) (hd : M.dim = 6) :
    Submodule ℚ M.carrier :=
  mukaiSixfoldLowerHalfSub M hd ⊔ mukaiSixfoldUpperHalfSub M hd

/-- **6-FOLD LOWER-HALF TOTAL ISOTROPY (`sixfold_lowerHalf_totally_isotropic`)**:
For `M.dim = 6`, `N_low6 = H⁰ ⊕ H^{1,1} ⊕ H^{2,2}` is totally isotropic (`p + q ≤ 4 < 6`),
disjoint from the upper-half `N_high6 = H^{4,4} ⊕ H^{5,5} ⊕ H^{6,6}`, and
`dim Hdg_{≠ 3} = dim N_low6 + dim H^{4,4} + dim H^{5,5} + dim H^{6,6}`! -/
theorem sixfold_lowerHalf_totally_isotropic (M : MukaiChernDefectAlgebra.{u}) (hd : M.dim = 6) :
    (∀ u ∈ mukaiSixfoldLowerHalfSub M hd, ∀ v ∈ mukaiSixfoldLowerHalfSub M hd,
      M.mukaiPairing u v = 0) ∧
    Disjoint (mukaiSixfoldLowerHalfSub M hd) (mukaiSixfoldUpperHalfSub M hd) ∧
    Module.finrank ℚ (mukaiSixfoldOffMiddleSub M hd) =
      Module.finrank ℚ (mukaiSixfoldLowerHalfSub M hd) +
        (Module.finrank ℚ (M.hdgDegree ⟨4, by omega⟩) +
         Module.finrank ℚ (M.hdgDegree ⟨5, by omega⟩) +
         Module.finrank ℚ (M.hdgDegree ⟨6, by omega⟩)) := by
  let p0 : Fin (M.dim + 1) := ⟨0, by omega⟩
  let p1 : Fin (M.dim + 1) := ⟨1, by omega⟩
  let p2 : Fin (M.dim + 1) := ⟨2, by omega⟩
  let p4 : Fin (M.dim + 1) := ⟨4, by omega⟩
  let p5 : Fin (M.dim + 1) := ⟨5, by omega⟩
  let p6 : Fin (M.dim + 1) := ⟨6, by omega⟩
  have hpair_zero : ∀ (a b : Fin (M.dim + 1)), a.val ≤ 2 → b.val ≤ 2 →
      ∀ u ∈ M.hdgDegree a, ∀ v ∈ M.hdgDegree b, M.mukaiPairing u v = 0 := by
    intro a b ha hb u hu v hv
    exact (mukaiPairing_pure_grade_eq M a b hu.2 hv.2).1 (by omega)
  have hiso : ∀ u ∈ mukaiSixfoldLowerHalfSub M hd, ∀ v ∈ mukaiSixfoldLowerHalfSub M hd,
      M.mukaiPairing u v = 0 := by
    intro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨u01, hu01, u2, hu2, rfl⟩
    rcases Submodule.mem_sup.mp hu01 with ⟨u0, hu0, u1, hu1, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨v01, hv01, v2, hv2, rfl⟩
    rcases Submodule.mem_sup.mp hv01 with ⟨v0, hv0, v1, hv1, rfl⟩
    have hp0 : p0.val ≤ 2 := by dsimp [p0]; omega
    have hp1 : p1.val ≤ 2 := by dsimp [p1]; omega
    have hp2 : p2.val ≤ 2 := by dsimp [p2]; omega
    simp only [mukaiPairing_add_left, mukaiPairing_add_right]
    rw [hpair_zero p0 p0 hp0 hp0 u0 hu0 v0 hv0,
      hpair_zero p0 p1 hp0 hp1 u0 hu0 v1 hv1,
      hpair_zero p0 p2 hp0 hp2 u0 hu0 v2 hv2,
      hpair_zero p1 p0 hp1 hp0 u1 hu1 v0 hv0,
      hpair_zero p1 p1 hp1 hp1 u1 hu1 v1 hv1,
      hpair_zero p1 p2 hp1 hp2 u1 hu1 v2 hv2,
      hpair_zero p2 p0 hp2 hp0 u2 hu2 v0 hv0,
      hpair_zero p2 p1 hp2 hp1 u2 hu2 v1 hv1,
      hpair_zero p2 p2 hp2 hp2 u2 hu2 v2 hv2]
    norm_num
  have hproj_disj : ∀ (q : Fin (M.dim + 1)) (a b c : Fin (M.dim + 1)),
      q ≠ a → q ≠ b → q ≠ c →
      ∀ x ∈ M.hdgDegree a ⊔ M.hdgDegree b ⊔ M.hdgDegree c, M.gradeProj q x = 0 := by
    intro q a b c hqa hqb hqc x hx
    rcases Submodule.mem_sup.mp hx with ⟨xab, hxab, xc, hxc, rfl⟩
    rcases Submodule.mem_sup.mp hxab with ⟨xa, hxa, xb, hxb, rfl⟩
    rw [map_add, map_add, ← hxa.2, ← hxb.2, ← hxc.2,
      M.gradeProj_ortho hqa, M.gradeProj_ortho hqb, M.gradeProj_ortho hqc, add_zero, add_zero]
  have hdisj : Disjoint (mukaiSixfoldLowerHalfSub M hd) (mukaiSixfoldUpperHalfSub M hd) := by
    rw [Submodule.disjoint_def]
    intro x hxL hxH
    rcases Submodule.mem_sup.mp hxL with ⟨x01, hx01, x2, hx2, hxeq⟩
    rcases Submodule.mem_sup.mp hx01 with ⟨x0, hx0, x1, hx1, hxeq01⟩
    have hp0 : x0 = 0 := by
      have h01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
      have h02 : p0 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
      have hL : M.gradeProj p0 x = x0 := by
        rw [← hxeq, ← hxeq01, map_add, map_add, hx0.2, ← hx1.2, ← hx2.2,
          M.gradeProj_ortho h01, M.gradeProj_ortho h02, add_zero, add_zero]
      have hR := hproj_disj p0 p4 p5 p6
        (by intro h; have := congrArg Fin.val h; dsimp [p0, p4] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [p0, p5] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [p0, p6] at this; omega) x hxH
      exact hL.symm.trans hR
    have hp1 : x1 = 0 := by
      have h10 : p1 ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
      have h12 : p1 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
      have hL : M.gradeProj p1 x = x1 := by
        rw [← hxeq, ← hxeq01, map_add, map_add, ← hx0.2, hx1.2, ← hx2.2,
          M.gradeProj_ortho h10, M.gradeProj_ortho h12, zero_add, add_zero]
      have hR := hproj_disj p1 p4 p5 p6
        (by intro h; have := congrArg Fin.val h; dsimp [p1, p4] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [p1, p5] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [p1, p6] at this; omega) x hxH
      exact hL.symm.trans hR
    have hp2 : x2 = 0 := by
      have h20 : p2 ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
      have h21 : p2 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
      have hL : M.gradeProj p2 x = x2 := by
        rw [← hxeq, ← hxeq01, map_add, map_add, ← hx0.2, ← hx1.2, hx2.2,
          M.gradeProj_ortho h20, M.gradeProj_ortho h21, add_zero, zero_add]
      have hR := hproj_disj p2 p4 p5 p6
        (by intro h; have := congrArg Fin.val h; dsimp [p2, p4] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [p2, p5] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [p2, p6] at this; omega) x hxH
      exact hL.symm.trans hR
    rw [← hxeq, ← hxeq01, hp0, hp1, hp2, add_zero, add_zero]
  have hdisj45 : Disjoint (M.hdgDegree p4) (M.hdgDegree p5) := by
    rw [Submodule.disjoint_def]; intro x hx4 hx5
    have h0 := M.gradeProj_ortho (show p4 ≠ p5 by
      intro h; have := congrArg Fin.val h; dsimp [p4, p5] at this; omega) x
    rw [hx5.2, hx4.2] at h0; exact h0
  have hdisj45_6 : Disjoint (M.hdgDegree p4 ⊔ M.hdgDegree p5) (M.hdgDegree p6) := by
    rw [Submodule.disjoint_def]; intro x hx45 hx6
    rcases Submodule.mem_sup.mp hx45 with ⟨x4, hx4, x5, hx5, rfl⟩
    have h64 : p6 ≠ p4 := fun h ↦ by have := congrArg Fin.val h; dsimp [p4, p6] at this; omega
    have h65 : p6 ≠ p5 := fun h ↦ by have := congrArg Fin.val h; dsimp [p5, p6] at this; omega
    have h0 : M.gradeProj p6 (x4 + x5) = 0 := by
      rw [map_add, ← hx4.2, ← hx5.2,
        M.gradeProj_ortho h64, M.gradeProj_ortho h65, add_zero]
    rw [hx6.2] at h0; exact h0
  have hfin_high : Module.finrank ℚ (mukaiSixfoldUpperHalfSub M hd) =
      Module.finrank ℚ (M.hdgDegree p4) + Module.finrank ℚ (M.hdgDegree p5) +
      Module.finrank ℚ (M.hdgDegree p6) := by
    change Module.finrank ℚ ↥(M.hdgDegree p4 ⊔ M.hdgDegree p5 ⊔ M.hdgDegree p6) = _
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (M.hdgDegree p4 ⊔ M.hdgDegree p5)
      (M.hdgDegree p6)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (M.hdgDegree p4) (M.hdgDegree p5)
    rw [hdisj45_6.eq_bot, finrank_bot, add_zero] at h1
    rw [hdisj45.eq_bot, finrank_bot, add_zero] at h2
    rw [h1, h2]
  have hfin_off : Module.finrank ℚ (mukaiSixfoldOffMiddleSub M hd) =
      Module.finrank ℚ (mukaiSixfoldLowerHalfSub M hd) +
        (Module.finrank ℚ (M.hdgDegree p4) + Module.finrank ℚ (M.hdgDegree p5) +
         Module.finrank ℚ (M.hdgDegree p6)) := by
    dsimp only [mukaiSixfoldOffMiddleSub]
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (mukaiSixfoldLowerHalfSub M hd) (mukaiSixfoldUpperHalfSub M hd)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_high] at h
    exact h
  exact ⟨hiso, hdisj, hfin_off⟩

/-- **6-FOLD TWO-TIER CAPACITY SPLITTING (`sixfold_two_tier_middle_escape_bound`)**:
When `M₂.dim = 6` (a 6-fold target `Y`, e.g. `A_t × E²`), for every Mukai isometry `Φ : M₁ → M₂`
sending a positive-definite subspace `W ≤ M₁.carrier` into the off-middle
`Hdg_{≠ 3}(M₂) = mukaiSixfoldOffMiddleSub M₂`:
**`Module.finrank ℚ W ≤ dim H^{4,4}(M₂) + (dim H^{5,5}(M₂) + dim H^{6,6}(M₂))`**
(`= dim Hdg²(Y) + (1 + ρ(Y))` — couples 6-fold middle phantoms to codimension-2 Hodge classes!)! -/
theorem sixfold_two_tier_middle_escape_bound
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : M₂.dim = 6)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hMap : Submodule.map Φ W ≤ mukaiSixfoldOffMiddleSub M₂ hd₂) :
    Module.finrank ℚ W ≤
      Module.finrank ℚ (M₂.hdgDegree ⟨4, by omega⟩) +
      (Module.finrank ℚ (M₂.hdgDegree ⟨5, by omega⟩) +
       Module.finrank ℚ (M₂.hdgDegree ⟨6, by omega⟩)) := by
  have hm := mukai_posDef_map_finrank_and_pos M₁ M₂ Φ hIso W hWpos
  have h6 := sixfold_lowerHalf_totally_isotropic M₂ hd₂
  have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le M₂.mukaiPairing
    (mukaiSixfoldOffMiddleSub M₂ hd₂) (Submodule.map Φ W) (mukaiSixfoldLowerHalfSub M₂ hd₂)
    hMap le_sup_left hm.2.2 (fun n hn ↦ le_of_eq (h6.1 n hn n hn))
  have hle := hSyl.2
  rw [hm.2.1, h6.2.2] at hle
  omega

/-- **DEFORMATION × SYLVESTER–MUKAI JOINT ESCAPE BOUND
(`deformation_sylvesterMukai_joint_escape_bound`)**:
When a deformation phantom (`D.birthPhantomIdempotent ≠ 0`) born over a zero-phantom special fiber
(`D.base.phantomIdempotent = 0`) coexists with a positive-definite `W` escaping into `LefBoundary(M₂)`
via a Mukai isometry, SIMULTANEOUSLY:
1. `1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma)` (semiregularity kernel is nonzero!),
2. `Module.finrank ℚ W ≤ dim H^{d₂-1, d₂-1}(M₂) + dim H^{2d₂}(M₂)` (`= 1 + ρ(Y)`)! -/
theorem deformation_sylvesterMukai_joint_escape_bound
    (D : DeformationDefectAlgebra.{u}) (h0 : D.base.phantomIdempotent = 0)
    (hbirth : D.birthPhantomIdempotent ≠ 0)
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hMap : Submodule.map Φ W ≤ lefschetzBoundarySub M₂) :
    1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    Module.finrank ℚ W ≤
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) +
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩) := by
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).2
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hdef_ne : D.deformedAlgebra.phantomIdempotent ≠ 0 := by
    have heq : D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent := by
      change D.defPhantom - D.horPhantom = D.defPhantom
      have hhor0 : D.horPhantom = 0 := hhor.2.1
      rw [hhor0, sub_zero]
    exact heq ▸ hbirth
  have hP_pos : 0 < Module.finrank ℚ D.deformedAlgebra.phantomSector := by
    have hP_ne_bot : D.deformedAlgebra.phantomSector ≠ ⊥ := fun hbot ↦
      hdef_ne (D.deformedAlgebra.phantomSector_eq_bot_iff.1.mp hbot)
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨x, hx_mem⟩, fun h ↦ hx_ne (congrArg Subtype.val h)⟩
  exact ⟨by omega,
    (fourierMukai_boundary_escape_dim_le_upperBoundary M₁ M₂ hd₂ Φ hIso W hWpos hMap).2⟩

/-- **OFFICIAL CLAY SYLVESTER–MUKAI CAPACITY & `ρ = 1` SINGLE-FM NO-GO WALL MASTER SYNTHESIS
(`geometric_sylvesterMukai_capacity_master_synthesis`)**:
For every even-dimensional smooth complex projective `2m`-fold `X / Spec ℂ` (`m ≥ 1`), every `d₂ ≥ 3`
target `Y / Spec ℂ`, and every Mukai isometry `Φ : TotalEven(X) → TotalEven(Y)`:
1. On `Y` with `dim H^{d₂-1, d₂-1} = 1` and `dim H^{2d₂} = 1` (`ρ(Y) = 1`), no primitive middle Hodge
   subspace `W` of dimension `3 ≤ dim_ℚ W` can be sent into `LefBoundary(Y)` by a single FM isometry,
2. The extended `LefBoundary(Y) ⊔ A₀` capacity is bounded by `dim H^{d₂-1, d₂-1} + dim H^{2d₂} + dim A₀`,
3. When `d₂ = 6`, the off-middle `Hdg_{≠ 3}(Y)` escape is bounded by `dim H^{4,4}(Y) + dim H^{5,5}(Y) + dim H^{6,6}(Y)`! -/
theorem geometric_sylvesterMukai_capacity_master_synthesis
    {X Y : Scheme.{u}} {m d₂ : ℕ} (hd₂ : 3 ≤ d₂)
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecY]
    (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY)
    (Φ : TotalEvenRationalCohomology (2 * m) toSpecX →ₗ[ℚ] TotalEvenRationalCohomology d₂ toSpecY)
    (hIso : ∀ u v,
      (geometricMukaiChernDefectAlgebra (d := d₂) toSpecY eY).mukaiPairing (Φ u) (Φ v) =
      (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX).mukaiPairing u v) :
    let MX := geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX
    let MY := geometricMukaiChernDefectAlgebra (d := d₂) toSpecY eY
    (Module.finrank ℚ (MY.hdgDegree ⟨d₂ - 1, by change d₂ - 1 < d₂ + 1; omega⟩) = 1 →
     Module.finrank ℚ (MY.hdgDegree ⟨d₂, Nat.lt_succ_self d₂⟩) = 1 →
     ∀ W : Submodule ℚ MX.carrier,
       (∀ w ∈ W, w ≠ 0 → 0 < MX.mukaiPairing w w) →
       3 ≤ Module.finrank ℚ W →
       ¬ Submodule.map Φ W ≤ lefschetzBoundarySub MY) ∧
    (∀ (W : Submodule ℚ MX.carrier) (A₀ : Submodule ℚ MY.carrier),
       (∀ w ∈ W, w ≠ 0 → 0 < MX.mukaiPairing w w) →
       Submodule.map Φ W ≤ lefschetzBoundarySub MY ⊔ A₀ →
       Module.finrank ℚ W ≤
         Module.finrank ℚ (MY.hdgDegree ⟨d₂ - 1, by change d₂ - 1 < d₂ + 1; omega⟩) +
         Module.finrank ℚ (MY.hdgDegree ⟨d₂, Nat.lt_succ_self d₂⟩) +
         Module.finrank ℚ A₀) ∧
    (∀ (hd6 : MY.dim = 6) (W : Submodule ℚ MX.carrier),
       (∀ w ∈ W, w ≠ 0 → 0 < MX.mukaiPairing w w) →
       Submodule.map Φ W ≤ mukaiSixfoldOffMiddleSub MY hd6 →
       Module.finrank ℚ W ≤
         Module.finrank ℚ (MY.hdgDegree ⟨4, by omega⟩) +
         (Module.finrank ℚ (MY.hdgDegree ⟨5, by omega⟩) +
          Module.finrank ℚ (MY.hdgDegree ⟨6, by omega⟩))) :=
  ⟨fun hP1 hT1 W hWpos h3 ↦
     fourfold_picardOne_singleFM_nogo_wall _ _ hd₂ hP1 hT1 Φ hIso W hWpos h3,
   fun W A₀ hWpos hMap ↦
     sylvester_mukai_extended_capacity_bound _ _ hd₂ Φ hIso W hWpos A₀ hMap,
   fun hd6 W hWpos hMap ↦
     sixfold_two_tier_middle_escape_bound _ _ hd6 Φ hIso W hWpos hMap⟩

end SixfoldTwoTierAndSynthesis

end HodgeConjecture.DefectAlgebra
