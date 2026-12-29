/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.FourierMukaiDegreeMixingDefect
public import HodgeConjecture.Cohomology.PrimitiveIndexAndBertiniReduction

/-!
# Phase 51B: `SylvesterMukaiSignatureDefect` — Pure Boundary Isotropy, Universal Primitive Mukai
# Positivity & Sylvester–Witt `LefBoundary` Picard-Rank Bottleneck

Without defining any new `structure` (`0 structure`, `0 sorry`, `0 admit`, `0 axiom`, `0 opaque`),
this standalone module proves the **sharp quantitative signature bottlenecks** on Phase 50B's
degree-mixing Fourier–Mukai `LefBoundary` escape mechanism:

1. **Section 1 — Pure Boundary Degree Isotropy Wall (`d ≥ 3`)**:
   - `mukaiPairing_pure_grade_eq`: In pure degrees `p, q`, `p + q ≠ d ⇒ ⟨x, y⟩_Mukai = 0`,
     `p + q = d ⇒ ⟨x, y⟩_Mukai = (-1)^p · topTrace(x ⌣ y)`.
   - `mukai_pure_boundary_degree_isotropic_of_dim_ge_three`: When `M.dim ≥ 3`, every pure boundary
     degree `p ∈ {0, 1, d - 1, d}` is totally isotropic (`⟨y, y⟩_Mukai = 0`)!
   - `mukai_isometry_definite_cannot_land_in_pure_boundary`: Hence no primitive middle phantom
     with `⟨x, x⟩ ≠ 0` can be sent into a single pure boundary degree by a Mukai isometry —
     `(0, d)` or `(1, d - 1)` degree-mixing is forced!
2. **Section 2 — Sylvester–Witt Dimension Bottleneck (`d ≥ 3`, Surface `d = 2`, Curve `d = 1`)**:
   - `sylvester_posDef_disjoint_negSemidef_finrank_le`: For positive-definite `W` and negative
     semidefinite `N` subspaces, `W ∩ N = ⊥` and `dim_ℚ W + dim_ℚ N ≤ dim_ℚ L`!
   - `mukai_lowerBoundary_totally_isotropic_of_dim_ge_three`: For `d ≥ 3`, the lower boundary
     `N_low = hdgDegree 0 ⊔ hdgDegree 1` is totally isotropic.
   - `fourierMukai_boundary_escape_dim_le_upperBoundary`: For `d₂ ≥ 3`, every positive-definite `W`
     landing in `LefBoundary(M₂)` satisfies `dim_ℚ W ≤ dim_ℚ(hdgDegree(d₂-1)) + dim_ℚ(hdgDegree d₂)`
     (`= 1 + ρ(Y)`)!
   - `fourierMukai_surface_target_dim_le_picard`: On a surface target (`d₂ = 2`, e.g. K3!),
     via `N₂ = Span{1 - pt, H}`, `dim_ℚ W ≤ dim_ℚ(hdgDegree 1)` (`= ρ(S)`)!
   - `fourierMukai_curve_target_dim_le_one`: On a curve target (`d₂ = 1`), `dim_ℚ W ≤ 1`!
3. **Section 3 — Official Clay Primitive Positivity, Sharpness Witness (`dim W = 1 + ρ`) & Synthesis**:
   - `geometricMukai_primitiveMiddle_pos_definite`: In every even dimension `d = 2m`, on the official
     `geometricMukaiChernDefectAlgebra`, `PrimHdg^m(X)` is positive-definite (`⟨x, x⟩ > 0`)!
   - `sylvester_mukai_picard_bound_sharp_witness`: Explicit sharpness witness realizing equality
     `dim W = 2 = 1 + 1` (`1 + pt`, `H + H³`) in the `ρ(Y) = 1` 4-fold model!
   - `geometric_sylvester_mukai_bottleneck_synthesis`: Official Clay + `DefectAlgebra` synthesis!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Pure Degree Pairing & Pure Boundary Degree Isotropy Wall ===

section PureBoundaryIsotropicity

/-- **PURE DEGREE MUKAI PAIRING (`mukaiPairing_pure_grade_eq`)**:
For `x ∈ M.hdgDegree p` and `y ∈ M.hdgDegree q`:
1. If `p.val + q.val ≠ M.dim`, then `M.mukaiPairing x y = 0`,
2. If `p.val + q.val = M.dim`, then `M.mukaiPairing x y = (-1 : ℚ) ^ p.val * M.topTrace (M.cup x y)`. -/
theorem mukaiPairing_pure_grade_eq (M : MukaiChernDefectAlgebra.{u})
    (p q : Fin (M.dim + 1)) {x y : M.carrier}
    (hx : M.gradeProj p x = x) (hy : M.gradeProj q y = y) :
    (p.val + q.val ≠ M.dim → M.mukaiPairing x y = 0) ∧
    (p.val + q.val = M.dim → M.mukaiPairing x y = (-1 : ℚ) ^ p.val * M.topTrace (M.cup x y)) := by
  have hcup : M.topTrace (M.cup x y) =
      if p.val + q.val = M.dim then M.topTrace (M.cup x y) else 0 := by
    rw [← M.topTrace_grade (M.cup x y), ← hx, ← hy, M.gradeProj_cup p q ⟨M.dim, Nat.lt_succ_self _⟩]
    split_ifs with h
    · rw [hx, hy]
    · rw [map_zero]
  have hdual : M.mukaiDual x = ((-1 : ℚ) ^ p.val) • x := by
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p]
    · rw [hx]
    · intro r _ hrp
      rw [← hx, M.gradeProj_ortho hrp, smul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hpair : M.mukaiPairing x y = ((-1 : ℚ) ^ p.val) * M.topTrace (M.cup x y) := by
    dsimp only [MukaiChernDefectAlgebra.mukaiPairing]
    rw [hdual, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  constructor
  · intro hne
    simp [hpair, hcup, hne]
  · intro _; exact hpair

/-- **PURE BOUNDARY DEGREE ISOTROPY WALL**
(`mukai_pure_boundary_degree_isotropic_of_dim_ge_three`):
For every `M : MukaiChernDefectAlgebra` with `M.dim ≥ 3`, **EVERY** `y ∈ M.hdgDegree p` in each of
the boundary degrees `p ∈ {0, 1, d - 1, d}` is totally isotropic: **`M.mukaiPairing y y = 0`**! -/
theorem mukai_pure_boundary_degree_isotropic_of_dim_ge_three
    (M : MukaiChernDefectAlgebra.{u}) (hd : 3 ≤ M.dim)
    (p : Fin (M.dim + 1)) (hp : isLefschetzBoundaryDeg M.dim p)
    {y : M.carrier} (hy : y ∈ M.hdgDegree p) :
    M.mukaiPairing y y = 0 := by
  have hne : p.val + p.val ≠ M.dim := by
    rcases hp with h0 | h1 | hpred | htop <;> omega
  exact (mukaiPairing_pure_grade_eq M p p hy.2 hy.2).1 hne

/-- **DEFINITE-SIGN PHANTOM CANNOT LAND IN A PURE BOUNDARY DEGREE
(`mukai_isometry_definite_cannot_land_in_pure_boundary`)**:
When `M₂.dim ≥ 3`, any linear transfer `Φ : M₁ → M₂` preserving the Mukai pairing cannot send
any `x` with `M₁.mukaiPairing x x ≠ 0` (for example, any nonzero primitive middle Hodge class!) into
a single pure boundary degree `M₂.hdgDegree p` (`p ∈ {0, 1, d₂ - 1, d₂}`)!
Thus, a `LefBoundary` escape must necessarily perform `(0, d₂)` or `(1, d₂ - 1)` **degree-mixing**! -/
theorem mukai_isometry_definite_cannot_land_in_pure_boundary
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    {x : M₁.carrier} (hx : M₁.mukaiPairing x x ≠ 0)
    (p : Fin (M₂.dim + 1)) (hp : isLefschetzBoundaryDeg M₂.dim p) :
    Φ x ∉ M₂.hdgDegree p := by
  intro hmem
  have h0 : M₂.mukaiPairing (Φ x) (Φ x) = 0 :=
    mukai_pure_boundary_degree_isotropic_of_dim_ge_three M₂ hd₂ p hp hmem
  rw [hIso x x] at h0
  exact hx h0

end PureBoundaryIsotropicity

-- === SECTION 2: Sylvester–Witt Dimension Bottleneck (d ≥ 3, Surface d = 2, Curve d = 1) ===

section SylvesterWittBottleneck

/-- **SYLVESTER–WITT ISOTROPIC / NEGATIVE SEMIDEFINITE DIMENSION BOUND
(`sylvester_posDef_disjoint_negSemidef_finrank_le`)**:
On a finite-dimensional `ℚ`-vector space `V` and a function `B : V → V → ℚ`, inside a subspace
`L : Submodule ℚ V`:
- if `B` is positive-definite on `W ≤ L` (`∀ w ∈ W, w ≠ 0 → 0 < B w w`),
- and `B` is negative semidefinite on `N ≤ L` (`∀ n ∈ N, B n n ≤ 0`), then
**`Disjoint W N`** and **`Module.finrank ℚ W + Module.finrank ℚ N ≤ Module.finrank ℚ L`**! -/
theorem sylvester_posDef_disjoint_negSemidef_finrank_le
    {V : Type u} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (B : V → V → ℚ) (L W N : Submodule ℚ V) (hWL : W ≤ L) (hNL : N ≤ L)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < B w w)
    (hNneg : ∀ n ∈ N, B n n ≤ 0) :
    Disjoint W N ∧
    Module.finrank ℚ W + Module.finrank ℚ N ≤ Module.finrank ℚ L := by
  have hdisj : Disjoint W N := by
    rw [Submodule.disjoint_def]
    intro v hvW hvN
    by_contra hv0
    have hpos : 0 < B v v := hWpos v hvW hv0
    have hneg : B v v ≤ 0 := hNneg v hvN
    linarith
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W N
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℚ ↥(W ⊔ N) ≤ Module.finrank ℚ ↥L :=
    Submodule.finrank_mono (sup_le hWL hNL)
  exact ⟨hdisj, hsum ▸ hle⟩

/-- For `M.dim ≥ 3`, the lower-boundary `N_low := hdgDegree 0 ⊔ hdgDegree 1` and upper-boundary
`N_high := hdgDegree (d - 1) ⊔ hdgDegree d` subspaces. -/
def mukaiLowerBoundarySub (M : MukaiChernDefectAlgebra.{u}) (hd : 1 ≤ M.dim) :
    Submodule ℚ M.carrier :=
  M.hdgDegree ⟨0, Nat.zero_lt_succ M.dim⟩ ⊔ M.hdgDegree ⟨1, Nat.lt_succ_of_le hd⟩

def mukaiUpperBoundarySub (M : MukaiChernDefectAlgebra.{u}) (hd : 1 ≤ M.dim) :
    Submodule ℚ M.carrier :=
  M.hdgDegree ⟨M.dim - 1, by omega⟩ ⊔ M.hdgDegree ⟨M.dim, Nat.lt_succ_self M.dim⟩

/-- **LOWER-BOUNDARY TOTAL ISOTROPY AND BOUNDARY DECOMPOSITION (`d ≥ 3`)
(`mukai_lowerBoundary_totally_isotropic_of_dim_ge_three`)**:
For every `M : MukaiChernDefectAlgebra` with `M.dim ≥ 3`:
1. `mukaiLowerBoundarySub M` is totally isotropic (`∀ u v ∈ N_low, M.mukaiPairing u v = 0`),
2. `lefschetzBoundarySub M = mukaiLowerBoundarySub M ⊔ mukaiUpperBoundarySub M`,
3. `Disjoint (mukaiLowerBoundarySub M) (mukaiUpperBoundarySub M)`,
4. `dim_ℚ(lefschetzBoundarySub M) = dim_ℚ(N_low) + dim_ℚ(N_high)` and
   `dim_ℚ(N_high) = dim_ℚ(hdgDegree (d - 1)) + dim_ℚ(hdgDegree d)`! -/
theorem mukai_lowerBoundary_totally_isotropic_of_dim_ge_three
    (M : MukaiChernDefectAlgebra.{u}) (hd : 3 ≤ M.dim) :
    let h1 : 1 ≤ M.dim := by omega
    let Nlow := mukaiLowerBoundarySub M h1
    let Nhigh := mukaiUpperBoundarySub M h1
    (∀ u ∈ Nlow, ∀ v ∈ Nlow, M.mukaiPairing u v = 0) ∧
    lefschetzBoundarySub M = Nlow ⊔ Nhigh ∧
    Disjoint Nlow Nhigh ∧
    Module.finrank ℚ (lefschetzBoundarySub M) =
      Module.finrank ℚ Nlow + Module.finrank ℚ Nhigh ∧
    Module.finrank ℚ Nhigh =
      Module.finrank ℚ (M.hdgDegree ⟨M.dim - 1, by omega⟩) +
      Module.finrank ℚ (M.hdgDegree ⟨M.dim, Nat.lt_succ_self M.dim⟩) := by
  intro h1 Nlow Nhigh
  let p0 : Fin (M.dim + 1) := ⟨0, Nat.zero_lt_succ M.dim⟩
  let p1 : Fin (M.dim + 1) := ⟨1, Nat.lt_succ_of_le h1⟩
  let pm : Fin (M.dim + 1) := ⟨M.dim - 1, by omega⟩
  let pd : Fin (M.dim + 1) := ⟨M.dim, Nat.lt_succ_self M.dim⟩
  have hiso : ∀ u ∈ Nlow, ∀ v ∈ Nlow, M.mukaiPairing u v = 0 := by
    intro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨u0, hu0, u1, hu1, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨v0, hv0, v1, hv1, rfl⟩
    rw [mukaiPairing_add_left, mukaiPairing_add_right, mukaiPairing_add_right]
    rw [(mukaiPairing_pure_grade_eq M p0 p0 hu0.2 hv0.2).1 (by dsimp [p0]; omega),
      (mukaiPairing_pure_grade_eq M p0 p1 hu0.2 hv1.2).1 (by dsimp [p0, p1]; omega),
      (mukaiPairing_pure_grade_eq M p1 p0 hu1.2 hv0.2).1 (by dsimp [p0, p1]; omega),
      (mukaiPairing_pure_grade_eq M p1 p1 hu1.2 hv1.2).1 (by dsimp [p1]; omega)]
    norm_num
  have hsup : lefschetzBoundarySub M = Nlow ⊔ Nhigh := by
    apply le_antisymm
    · refine iSup_le fun p ↦ iSup_le fun hp ↦ ?_
      rcases hp with h0 | h1' | hm | hd'
      · have : p = p0 := Fin.ext h0
        rw [this]; exact le_sup_of_le_left le_sup_left
      · have : p = p1 := Fin.ext h1'
        rw [this]; exact le_sup_of_le_left le_sup_right
      · have : p = pm := Fin.ext hm
        rw [this]; exact le_sup_of_le_right le_sup_left
      · have : p = pd := Fin.ext hd'
        rw [this]; exact le_sup_of_le_right le_sup_right
    · refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · exact le_iSup₂_of_le p0 (Or.inl rfl) le_rfl
      · exact le_iSup₂_of_le p1 (Or.inr (Or.inl rfl)) le_rfl
      · exact le_iSup₂_of_le pm (Or.inr (Or.inr (Or.inl rfl))) le_rfl
      · exact le_iSup₂_of_le pd (Or.inr (Or.inr (Or.inr rfl))) le_rfl
  have hdisj_lh : Disjoint Nlow Nhigh := by
    rw [Submodule.disjoint_def]
    intro x hxL hxH
    rcases Submodule.mem_sup.mp hxL with ⟨u0, hu0, u1, hu1, hxu⟩
    rcases Submodule.mem_sup.mp hxH with ⟨um, hum, ud, hud, hxv⟩
    have hp0_ne : p0 ≠ pm ∧ p0 ≠ pd :=
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [p0, pm] at this; omega,
       fun h ↦ by have := congrArg Fin.val h; dsimp [p0, pd] at this; omega⟩
    have hp1_ne : p1 ≠ pm ∧ p1 ≠ pd :=
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [p1, pm] at this; omega,
       fun h ↦ by have := congrArg Fin.val h; dsimp [p1, pd] at this; omega⟩
    have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
    have hu0_zero : u0 = 0 := by
      have hL : M.gradeProj p0 x = u0 := by
        rw [← hxu, map_add, hu0.2, ← hu1.2, M.gradeProj_ortho hp01, add_zero]
      have hR : M.gradeProj p0 x = 0 := by
        rw [← hxv, map_add, ← hum.2, ← hud.2, M.gradeProj_ortho hp0_ne.1,
          M.gradeProj_ortho hp0_ne.2, add_zero]
      exact hL.symm.trans hR
    have hu1_zero : u1 = 0 := by
      have hL : M.gradeProj p1 x = u1 := by
        rw [← hxu, map_add, ← hu0.2, M.gradeProj_ortho hp01.symm, hu1.2, zero_add]
      have hR : M.gradeProj p1 x = 0 := by
        rw [← hxv, map_add, ← hum.2, ← hud.2, M.gradeProj_ortho hp1_ne.1,
          M.gradeProj_ortho hp1_ne.2, add_zero]
      exact hL.symm.trans hR
    rw [← hxu, hu0_zero, hu1_zero, add_zero]
  have hdisj_md : Disjoint (M.hdgDegree pm) (M.hdgDegree pd) := by
    rw [Submodule.disjoint_def]
    intro x hxm hxd
    have hpmd : pm ≠ pd := by intro h; have := congrArg Fin.val h; dsimp [pm, pd] at this; omega
    have h0 := M.gradeProj_ortho hpmd x
    rw [hxd.2, hxm.2] at h0
    exact h0
  have hfin_tot : Module.finrank ℚ (lefschetzBoundarySub M) =
      Module.finrank ℚ Nlow + Module.finrank ℚ Nhigh := by
    rw [hsup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq Nlow Nhigh
    rw [hdisj_lh.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hfin_high : Module.finrank ℚ Nhigh =
      Module.finrank ℚ (M.hdgDegree pm) + Module.finrank ℚ (M.hdgDegree pd) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M.hdgDegree pm) (M.hdgDegree pd)
    rw [hdisj_md.eq_bot, finrank_bot, add_zero] at h
    exact h
  exact ⟨hiso, hsup, hdisj_lh, hfin_tot, hfin_high⟩

/-- **FOURIER–MUKAI `LefBoundary` PICARD-RANK BOTTLENECK (`d₂ ≥ 3`)
(`fourierMukai_boundary_escape_dim_le_upperBoundary`)**:
When `M₂.dim ≥ 3`, if a Mukai-pairing-preserving transfer `Φ : M₁ → M₂` maps a positive-definite
subspace `W ≤ M₁.hdgSub` (`∀ w ∈ W, w ≠ 0 → 0 < ⟨w, w⟩_Mukai`, e.g. a primitive middle phantom
subspace!) into `lefschetzBoundarySub M₂`:
1. `Φ` is injective on `W` (`W ∩ ker Φ = ⊥`),
2. **`Module.finrank ℚ W ≤ dim_ℚ(M₂.hdgDegree (d₂ - 1)) + dim_ℚ(M₂.hdgDegree d₂)`**
   (geometrically **`dim_ℚ W ≤ 1 + ρ(Y)`**!)! -/
theorem fourierMukai_boundary_escape_dim_le_upperBoundary
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : 3 ≤ M₂.dim)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hMap : Submodule.map Φ W ≤ lefschetzBoundarySub M₂) :
    (∀ w ∈ W, Φ w = 0 → w = 0) ∧
    Module.finrank ℚ W ≤
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) +
      Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩) := by
  have hinj : ∀ w ∈ W, Φ w = 0 → w = 0 := by
    intro w hw h0
    by_contra hne
    have hpos := hWpos w hw hne
    have hz : M₁.mukaiPairing w w = 0 := by
      rw [← hIso w w, h0]; dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp
    linarith
  have hfin_map : Module.finrank ℚ (Submodule.map Φ W) = Module.finrank ℚ W := by
    let ΦW : W →ₗ[ℚ] M₂.carrier := Φ.comp W.subtype
    have hΦW_inj : Function.Injective ΦW := by
      rw [injective_iff_map_eq_zero]
      intro ⟨w, hw⟩ h0
      exact Subtype.ext (hinj w hw h0)
    have hran : LinearMap.range ΦW = Submodule.map Φ W := by
      ext y; simp [ΦW, Submodule.mem_map]
    rw [← hran, LinearMap.finrank_range_of_inj hΦW_inj]
  have hlow := mukai_lowerBoundary_totally_isotropic_of_dim_ge_three M₂ hd₂
  let h1 : 1 ≤ M₂.dim := by omega
  let Nlow := mukaiLowerBoundarySub M₂ h1
  have hNlow_le : Nlow ≤ lefschetzBoundarySub M₂ := by
    rw [hlow.2.1]; exact le_sup_left
  have hMap_pos : ∀ y ∈ Submodule.map Φ W, y ≠ 0 → 0 < M₂.mukaiPairing y y := by
    intro y hy hy0
    rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
    rw [hIso w w]
    exact hWpos w hw hw0
  have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le M₂.mukaiPairing
    (lefschetzBoundarySub M₂) (Submodule.map Φ W) Nlow hMap hNlow_le hMap_pos
    (fun n hn ↦ le_of_eq (hlow.1 n hn n hn))
  have hbound : Module.finrank ℚ (Submodule.map Φ W) + Module.finrank ℚ Nlow ≤
      Module.finrank ℚ Nlow +
        (Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim - 1, by omega⟩) +
         Module.finrank ℚ (M₂.hdgDegree ⟨M₂.dim, Nat.lt_succ_self M₂.dim⟩)) := by
    have h1' := hSyl.2
    rw [hlow.2.2.2.1, hlow.2.2.2.2] at h1'
    exact h1'
  exact ⟨hinj, by omega⟩

/-- **SURFACE TARGET (`d₂ = 2`, E.G. K3!) PICARD-RANK BOTTLENECK
(`fourierMukai_surface_target_dim_le_picard`)**:
Under `M₂.dim = 2` (surface target `S`, `lefschetzBoundarySub M₂ = hdgSub`), `dim hdgDegree 0 = 1`,
`dim hdgDegree 2 = 1`, `⟨1, pt⟩ = 1`, and `H ∈ hdgDegree 1` (`topTrace(H²) > 0`), via the
2-dimensional negative-definite subspace `N₂ = Span{1 - pt, H}`, every positive-definite phantom
subspace `W` embeddable from `M₁` into `M₂` by a Mukai isometry is subject to the bound:
**`Module.finrank ℚ W ≤ Module.finrank ℚ (M₂.hdgDegree ⟨1, ...⟩)`** (`= ρ(S)`, `≤ 20` for K3)! -/
theorem fourierMukai_surface_target_dim_le_picard
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : M₂.dim = 2)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hMap : Submodule.map Φ W ≤ M₂.hdgSub)
    (hdim0 : Module.finrank ℚ (M₂.hdgDegree ⟨0, by omega⟩) = 1)
    (hdim2 : Module.finrank ℚ (M₂.hdgDegree ⟨2, by omega⟩) = 1)
    (pt H : M₂.carrier)
    (hpt : pt ∈ M₂.hdgDegree ⟨2, by omega⟩)
    (hH : H ∈ M₂.hdgDegree ⟨1, by omega⟩)
    (hpt_tr : M₂.topTrace pt = 1)
    (hH_pos : 0 < M₂.topTrace (M₂.cup H H)) :
    Module.finrank ℚ W ≤ Module.finrank ℚ (M₂.hdgDegree ⟨1, by omega⟩) := by
  let p0 : Fin (M₂.dim + 1) := ⟨0, by omega⟩
  let p1 : Fin (M₂.dim + 1) := ⟨1, by omega⟩
  let p2 : Fin (M₂.dim + 1) := ⟨2, by omega⟩
  let u₀ : M₂.carrier := M₂.unit - pt
  let N₂ : Submodule ℚ M₂.carrier := Submodule.span ℚ {u₀, H}
  have hu0_mem : u₀ ∈ M₂.hdgSub := Submodule.sub_mem _ M₂.hdg_unit hpt.1
  have hN2_le : N₂ ≤ M₂.hdgSub := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact hu0_mem
    · exact hH.1
  have h1_g0 : M₂.gradeProj p0 M₂.unit = M₂.unit := M₂.gradeProj_unit
  have hpair_11 : M₂.mukaiPairing M₂.unit M₂.unit = 0 :=
    (mukaiPairing_pure_grade_eq M₂ p0 p0 h1_g0 h1_g0).1 (by dsimp [p0]; omega)
  have hpair_pp : M₂.mukaiPairing pt pt = 0 :=
    (mukaiPairing_pure_grade_eq M₂ p2 p2 hpt.2 hpt.2).1 (by dsimp [p2]; omega)
  have hpair_1p : M₂.mukaiPairing M₂.unit pt = 1 := by
    rw [(mukaiPairing_pure_grade_eq M₂ p0 p2 h1_g0 hpt.2).2 (by dsimp [p0, p2]; omega)]
    rw [M₂.cup_unit_left, hpt_tr]; norm_num
  have hpair_p1 : M₂.mukaiPairing pt M₂.unit = 1 := by
    rw [mukaiPairing_symm_of_even M₂ ⟨1, by omega⟩, hpair_1p]
  have hpair_u0 : M₂.mukaiPairing u₀ u₀ = -2 := by
    dsimp only [u₀]
    rw [mukaiPairing_sub_left, mukaiPairing_sub_right, mukaiPairing_sub_right,
      hpair_11, hpair_1p, hpair_p1, hpair_pp]
    norm_num
  have hpair_u0H : M₂.mukaiPairing u₀ H = 0 := by
    dsimp only [u₀]
    rw [mukaiPairing_sub_left,
      (mukaiPairing_pure_grade_eq M₂ p0 p1 h1_g0 hH.2).1 (by dsimp [p0, p1]; omega),
      (mukaiPairing_pure_grade_eq M₂ p2 p1 hpt.2 hH.2).1 (by dsimp [p2, p1]; omega), sub_zero]
  have hpair_Hu0 : M₂.mukaiPairing H u₀ = 0 := by
    rw [mukaiPairing_symm_of_even M₂ ⟨1, by omega⟩, hpair_u0H]
  have hpair_HH : M₂.mukaiPairing H H = -M₂.topTrace (M₂.cup H H) := by
    rw [(mukaiPairing_pure_grade_eq M₂ p1 p1 hH.2 hH.2).2 (by dsimp [p1]; omega)]
    norm_num
  have hN2_neg : ∀ n ∈ N₂, M₂.mukaiPairing n n ≤ 0 := by
    intro n hn
    rw [Submodule.mem_span_pair] at hn
    rcases hn with ⟨a, b, rfl⟩
    rw [mukaiPairing_add_left, mukaiPairing_add_right, mukaiPairing_add_right,
      mukaiPairing_smul_left, mukaiPairing_smul_right, mukaiPairing_smul_left,
      mukaiPairing_smul_right, mukaiPairing_smul_left, mukaiPairing_smul_right,
      mukaiPairing_smul_left, mukaiPairing_smul_right,
      hpair_u0, hpair_u0H, hpair_Hu0, hpair_HH]
    have ha2 : 0 ≤ a * a := mul_self_nonneg a
    have hb2 : 0 ≤ b * b := mul_self_nonneg b
    nlinarith
  have hN2_dim : Module.finrank ℚ N₂ = 2 := by
    let f : (Fin 2 → ℚ) →ₗ[ℚ] N₂ :=
      { toFun := fun v ↦ ⟨v 0 • u₀ + v 1 • H,
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
        map_add' := fun v w ↦ Subtype.ext (by
          simp only [Submodule.coe_add, Pi.add_apply, add_smul]
          abel)
        map_smul' := fun c v ↦ Subtype.ext (by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul,
            RingHom.id_apply]) }
    let e : (Fin 2 → ℚ) ≃ₗ[ℚ] N₂ :=
      LinearEquiv.ofBijective f
        ⟨by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have h0 : v 0 • u₀ + v 1 • H = 0 := congrArg Subtype.val hv
          have hp_u0 : M₂.mukaiPairing (v 0 • u₀ + v 1 • H) u₀ = 0 := by
            rw [h0]; dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp
          rw [mukaiPairing_add_left, mukaiPairing_smul_left, mukaiPairing_smul_left,
            hpair_u0, hpair_Hu0] at hp_u0
          have hp_H : M₂.mukaiPairing (v 0 • u₀ + v 1 • H) H = 0 := by
            rw [h0]; dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp
          rw [mukaiPairing_add_left, mukaiPairing_smul_left, mukaiPairing_smul_left,
            hpair_u0H, hpair_HH] at hp_H
          funext i; fin_cases i
          · simp; linarith
          · simp; nlinarith,
         by
          rintro ⟨x, hx⟩
          rw [Submodule.mem_span_pair] at hx
          rcases hx with ⟨a, b, rfl⟩
          exact ⟨![a, b], Subtype.ext (by simp [f])⟩⟩
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  -- `dim hdgSub = dim hdgDegree 0 + dim hdgDegree 1 + dim hdgDegree 2 = 2 + dim hdgDegree 1`
  have hhdg_fin : Module.finrank ℚ M₂.hdgSub = 2 + Module.finrank ℚ (M₂.hdgDegree p1) := by
    have hsup : M₂.hdgSub = M₂.hdgDegree p0 ⊔ M₂.hdgDegree p1 ⊔ M₂.hdgDegree p2 := by
      apply le_antisymm
      · intro x hx
        rw [← M₂.gradeProj_sum x]
        have hsum3 : ∑ p : Fin (M₂.dim + 1), M₂.gradeProj p x =
            M₂.gradeProj p0 x + M₂.gradeProj p1 x + M₂.gradeProj p2 x := by
          have hcard : (Finset.univ : Finset (Fin (M₂.dim + 1))) = {p0, p1, p2} := by
            ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have hq := q.isLt
            by_cases h0 : q.val = 0
            · exact Or.inl (Fin.ext h0)
            · by_cases h1 : q.val = 1
              · exact Or.inr (Or.inl (Fin.ext h1))
              · exact Or.inr (Or.inr (Fin.ext (by dsimp [p2]; omega)))
          have hp01 : p0 ≠ p1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
          have hp02 : p0 ≠ p2 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
          have hp12 : p1 ≠ p2 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
          rw [hcard, Finset.sum_insert (by simp [hp01, hp02]), Finset.sum_insert (by simp [hp12]),
            Finset.sum_singleton, add_assoc]
        rw [hsum3]
        exact Submodule.add_mem _ (Submodule.mem_sup_left
          (Submodule.add_mem _
            (Submodule.mem_sup_left ⟨M₂.hdg_grade_closed p0 hx, M₂.gradeProj_idem p0 x⟩)
            (Submodule.mem_sup_right ⟨M₂.hdg_grade_closed p1 hx, M₂.gradeProj_idem p1 x⟩)))
          (Submodule.mem_sup_right ⟨M₂.hdg_grade_closed p2 hx, M₂.gradeProj_idem p2 x⟩)
      · exact sup_le (sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)) (fun _ h ↦ h.1)
    have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
    have hp02 : p0 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
    have hp12 : p1 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
    have hd01 : Disjoint (M₂.hdgDegree p0) (M₂.hdgDegree p1) := by
      rw [Submodule.disjoint_def]; intro x hx0 hx1
      have h := M₂.gradeProj_ortho hp01 x; rw [hx1.2, hx0.2] at h; exact h
    have hd01_2 : Disjoint (M₂.hdgDegree p0 ⊔ M₂.hdgDegree p1) (M₂.hdgDegree p2) := by
      rw [Submodule.disjoint_def]; intro x hx01 hx2
      rcases Submodule.mem_sup.mp hx01 with ⟨a, ha, b, hb, hab⟩
      have h := congrArg (M₂.gradeProj p2) hab
      rw [map_add, ← ha.2, ← hb.2, M₂.gradeProj_ortho hp02.symm, M₂.gradeProj_ortho hp12.symm,
        add_zero, hx2.2] at h
      exact h.symm
    rw [hsup]
    have h1' := Submodule.finrank_sup_add_finrank_inf_eq (M₂.hdgDegree p0 ⊔ M₂.hdgDegree p1)
      (M₂.hdgDegree p2)
    rw [hd01_2.eq_bot, finrank_bot, add_zero] at h1'
    have h2' := Submodule.finrank_sup_add_finrank_inf_eq (M₂.hdgDegree p0) (M₂.hdgDegree p1)
    rw [hd01.eq_bot, finrank_bot, add_zero] at h2'
    rw [h1', h2', hdim0, hdim2]; omega
  have hfin_map : Module.finrank ℚ (Submodule.map Φ W) = Module.finrank ℚ W := by
    let ΦW : W →ₗ[ℚ] M₂.carrier := Φ.comp W.subtype
    have hΦW_inj : Function.Injective ΦW := by
      rw [injective_iff_map_eq_zero]
      intro ⟨w, hw⟩ h0
      apply Subtype.ext
      by_contra hne
      have hpos := hWpos w hw hne
      have hz : M₁.mukaiPairing w w = 0 := by
        rw [← hIso w w, show Φ w = 0 from h0]
        dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp
      linarith
    have hran : LinearMap.range ΦW = Submodule.map Φ W := by
      ext y; simp [ΦW, Submodule.mem_map]
    rw [← hran, LinearMap.finrank_range_of_inj hΦW_inj]
  have hMap_pos : ∀ y ∈ Submodule.map Φ W, y ≠ 0 → 0 < M₂.mukaiPairing y y := by
    intro y hy hy0
    rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
    rw [hIso w w]
    exact hWpos w hw (fun h ↦ hy0 (by rw [h, map_zero]))
  have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le M₂.mukaiPairing
    M₂.hdgSub (Submodule.map Φ W) N₂ hMap hN2_le hMap_pos hN2_neg
  have hle := hSyl.2
  rw [hfin_map, hN2_dim, hhdg_fin] at hle
  dsimp only [p1] at hle
  omega

/-- **CURVE TARGET (`d₂ = 1`) DIMENSION-1 BOTTLENECK (`fourierMukai_curve_target_dim_le_one`)**:
On a curve target with `M₂.dim = 1`, since `hdgDegree 0` is totally isotropic, for every
positive-definite phantom subspace `W` embeddable from `M₁` into `M₂` by a Mukai isometry,
**`Module.finrank ℚ W ≤ Module.finrank ℚ (M₂.hdgDegree ⟨1, ...⟩)`** (`= 1`!)! -/
theorem fourierMukai_curve_target_dim_le_one
    (M₁ M₂ : MukaiChernDefectAlgebra.{u}) (hd₂ : M₂.dim = 1)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hIso : ∀ u v : M₁.carrier, M₂.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hMap : Submodule.map Φ W ≤ M₂.hdgSub) :
    Module.finrank ℚ W ≤ Module.finrank ℚ (M₂.hdgDegree ⟨1, by omega⟩) := by
  let p0 : Fin (M₂.dim + 1) := ⟨0, by omega⟩
  let p1 : Fin (M₂.dim + 1) := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hsup : M₂.hdgSub = M₂.hdgDegree p0 ⊔ M₂.hdgDegree p1 := by
    apply le_antisymm
    · intro x hx
      rw [← M₂.gradeProj_sum x]
      have hcard : (Finset.univ : Finset (Fin (M₂.dim + 1))) = {p0, p1} := by
        ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hq := q.isLt
        by_cases h0 : q.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by dsimp [p1]; omega))
      rw [hcard, Finset.sum_pair hp01]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨M₂.hdg_grade_closed p0 hx, M₂.gradeProj_idem p0 x⟩)
        (Submodule.mem_sup_right ⟨M₂.hdg_grade_closed p1 hx, M₂.gradeProj_idem p1 x⟩)
    · exact sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hd01 : Disjoint (M₂.hdgDegree p0) (M₂.hdgDegree p1) := by
    rw [Submodule.disjoint_def]; intro x hx0 hx1
    have h := M₂.gradeProj_ortho hp01 x; rw [hx1.2, hx0.2] at h; exact h
  have hfin_tot : Module.finrank ℚ M₂.hdgSub =
      Module.finrank ℚ (M₂.hdgDegree p0) + Module.finrank ℚ (M₂.hdgDegree p1) := by
    rw [hsup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M₂.hdgDegree p0) (M₂.hdgDegree p1)
    rw [hd01.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hfin_map : Module.finrank ℚ (Submodule.map Φ W) = Module.finrank ℚ W := by
    let ΦW : W →ₗ[ℚ] M₂.carrier := Φ.comp W.subtype
    have hΦW_inj : Function.Injective ΦW := by
      rw [injective_iff_map_eq_zero]
      intro ⟨w, hw⟩ h0
      apply Subtype.ext
      by_contra hne
      have hpos := hWpos w hw hne
      have hz : M₁.mukaiPairing w w = 0 := by
        rw [← hIso w w, show Φ w = 0 from h0]
        dsimp only [MukaiChernDefectAlgebra.mukaiPairing]; simp
      linarith
    have hran : LinearMap.range ΦW = Submodule.map Φ W := by
      ext y; simp [ΦW, Submodule.mem_map]
    rw [← hran, LinearMap.finrank_range_of_inj hΦW_inj]
  have hMap_pos : ∀ y ∈ Submodule.map Φ W, y ≠ 0 → 0 < M₂.mukaiPairing y y := by
    intro y hy hy0
    rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
    rw [hIso w w]
    exact hWpos w hw (fun h ↦ hy0 (by rw [h, map_zero]))
  have hN0_iso : ∀ n ∈ M₂.hdgDegree p0, M₂.mukaiPairing n n ≤ 0 := fun n hn ↦
    le_of_eq ((mukaiPairing_pure_grade_eq M₂ p0 p0 hn.2 hn.2).1 (by dsimp [p0]; omega))
  have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le M₂.mukaiPairing
    M₂.hdgSub (Submodule.map Φ W) (M₂.hdgDegree p0) hMap (fun _ h ↦ h.1) hMap_pos hN0_iso
  have hle := hSyl.2
  rw [hfin_map, hfin_tot] at hle
  dsimp only [p1] at hle
  omega

end SylvesterWittBottleneck

-- === SECTION 3: Official Clay Primitive Positivity, Sharpness Witness & Unified Synthesis ===

section GeometricPositivityAndSharpness

/-- **OFFICIAL CLAY UNIVERSAL EVEN-DIMENSIONAL PRIMITIVE MUKAI POSITIVITY
(`geometricMukai_primitiveMiddle_pos_definite`)**:
For every even-dimensional smooth complex projective `2m`-fold `X / Spec ℂ` and every embedding `e`,
on the official `M := geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX e`, for **EVERY** nonzero
primitive middle Hodge class `γ ∈ P^{2m}(X, ℚ) ∩ Hdg^m(X)`, its single-degree embedding
`v = totalCohomSingle (2 * m) toSpecX ⟨m, ...⟩ γ` satisfies:
1. `v ∈ M.hdgDegree ⟨m, ...⟩`,
2. **`0 < M.mukaiPairing v v`** (universal positive-definiteness — direct Mukai coupling of
   Phase 27A's `primitive_hodgeClasses_poincareSelfPairing_pos`!)! -/
theorem geometricMukai_primitiveMiddle_pos_definite {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hprim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m))
    (hhdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hne : γ ≠ 0) :
    let M := geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX e
    let pm : Fin (2 * m + 1) := ⟨m, by omega⟩
    let v : M.carrier := totalCohomSingle (2 * m) toSpecX pm γ
    v ∈ M.hdgDegree pm ∧ 0 < M.mukaiPairing v v := by
  intro M pm v
  have hv_proj : M.gradeProj pm v = v := by
    funext q
    change totalEvenGradeProj toSpecX pm v q = v q
    simp only [v, totalEvenGradeProj_apply, totalCohomSingle_apply]
    by_cases hq : q = pm
    · subst hq; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]
  have hv_hdg : v ∈ M.hdgSub := by
    change totalCohomSingle (2 * m) toSpecX pm γ ∈ TotalHodgeClasses (2 * m) toSpecX
    rw [mem_totalHodgeClasses_iff]
    intro q
    let Hq := smoothProjective_canonicalPureHodgeStructureEven
      (d := 2 * m) (toSpecC := toSpecX) q.val
    change (totalCohomSingle (2 * m) toSpecX pm γ q : Hq.carrier) ∈ Hq.hodgeClasses
    rw [totalCohomSingle_apply]
    by_cases hq : q = pm
    · subst hq; rw [Pi.single_eq_same]; exact hhdg
    · rw [Pi.single_eq_of_ne hq]; exact Submodule.zero_mem _
  have hpair_eq : M.mukaiPairing v v =
      (-1 : ℚ) ^ m * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ γ := by
    rw [(mukaiPairing_pure_grade_eq M pm pm hv_proj hv_proj).2
      (by dsimp [M, geometricMukaiChernDefectAlgebra, pm]; omega)]
    congr 1
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
      ((totalEvenCup toSpecX v v) ⟨2 * m, Nat.lt_succ_self _⟩) =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
        (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) γ γ))
    congr 1
    dsimp only [totalEvenCup, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single pm]
    · rw [Finset.sum_eq_single pm]
      · simp only [show pm.val + pm.val = 2 * m by dsimp [pm]; omega, ↓reduceDIte]
        dsimp only [evenCohGradeCup, v]
        rw [totalCohomSingle_apply, Pi.single_eq_same]
      · intro b _ hb
        split_ifs with h
        · exfalso; apply hb; ext; dsimp [pm] at h ⊢; omega
        · rfl
      · intro h; exact absurd (Finset.mem_univ pm) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h
      · dsimp only [evenCohGradeCup, v]
        rw [totalCohomSingle_apply, Pi.single_eq_of_ne ha, map_zero, LinearMap.zero_apply, map_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ pm) h
  have hpos := primitive_hodgeClasses_poincareSelfPairing_pos (m := m) e hprim hhdg hne
  exact ⟨⟨hv_hdg, hv_proj⟩, hpair_eq ▸ hpos⟩

/-- **100% SHARPNESS WITNESS OF THE SYLVESTER–MUKAI `dim W ≤ 1 + ρ(Y)` BOUND
(`sylvester_mukai_picard_bound_sharp_witness`)**:
On the `d = 4`, `ρ(Y) = 1` hyperbolic boundary model `L = H⁰ ⊕ H^{1,1} ⊕ H^{3,3} ⊕ H⁸ ≅ ℚ⁴`
(`⟨(a₀, a₁, a₃, a₄), (b₀, b₁, b₃, b₄)⟩ = a₀ b₄ + a₄ b₀ - a₁ b₃ - a₃ b₁`):
1. The lower boundary `N_low = {(a₀, a₁, 0, 0)}` is totally isotropic and 2-dimensional (`dim N_low = 2`),
2. `W = Span{(1, 0, 0, 1), (0, 1, -1, 0)}` is 2-dimensional (`dim W = 2 = 1 + ρ(Y)` — the critical
   dimension `dim W_A = 2` of a Weil 4-fold!) and positive-definite (`⟨w, w⟩_Mukai > 0` for all nonzero `w ∈ W`),
3. And this bound is unimprovable: `dim_ℚ W' ≤ 2` for every positive-definite `W' ≤ ℚ⁴`! -/
theorem sylvester_mukai_picard_bound_sharp_witness :
    let B : (Fin 4 → ℚ) → (Fin 4 → ℚ) → ℚ := fun u v ↦
      u 0 * v 3 + u 3 * v 0 - u 1 * v 2 - u 2 * v 1
    let Nlow : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ {![1, 0, 0, 0], ![0, 1, 0, 0]}
    let W : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ {![1, 0, 0, 1], ![0, 1, -1, 0]}
    (∀ n ∈ Nlow, B n n = 0) ∧
    (∀ w ∈ W, w ≠ 0 → 0 < B w w) ∧
    Module.finrank ℚ Nlow = 2 ∧
    Module.finrank ℚ W = 2 ∧
    (∀ W' : Submodule ℚ (Fin 4 → ℚ), (∀ w ∈ W', w ≠ 0 → 0 < B w w) →
      Module.finrank ℚ W' ≤ 2) := by
  intro B Nlow W
  have hN0 : ∀ n ∈ Nlow, B n n = 0 := by
    intro n hn; rw [Submodule.mem_span_pair] at hn
    rcases hn with ⟨a, b, rfl⟩; dsimp only [B]; simp
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < B w w := by
    intro w hw hw0; rw [Submodule.mem_span_pair] at hw
    rcases hw with ⟨a, b, rfl⟩
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h
      exact hw0 (by rw [h.1, h.2]; simp)
    have hB : B (a • ![1, 0, 0, 1] + b • ![0, 1, -1, 0])
        (a • ![1, 0, 0, 1] + b • ![0, 1, -1, 0]) = 2 * a ^ 2 + 2 * b ^ 2 := by
      dsimp only [B]; simp; ring
    rw [hB]
    rcases hne with ha | hb
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have : 0 ≤ b ^ 2 := sq_nonneg b; nlinarith
    · have : 0 ≤ a ^ 2 := sq_nonneg a
      have : 0 < b ^ 2 := sq_pos_of_ne_zero hb; nlinarith
  have hNdim : Module.finrank ℚ Nlow = 2 := by
    let f : (Fin 2 → ℚ) →ₗ[ℚ] Nlow :=
      { toFun := fun v ↦ ⟨v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0],
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
        map_add' := fun u v ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
        map_smul' := fun c v ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
    let e : (Fin 2 → ℚ) ≃ₗ[ℚ] Nlow := LinearEquiv.ofBijective f
      ⟨by rw [injective_iff_map_eq_zero]; intro v hv
          have h0 := congrArg Subtype.val hv
          funext i; fin_cases i
          · simpa [f] using congrFun h0 0
          · simpa [f] using congrFun h0 1,
       by rintro ⟨x, hx⟩; rw [Submodule.mem_span_pair] at hx
          rcases hx with ⟨a, b, rfl⟩; exact ⟨![a, b], Subtype.ext (by simp [f])⟩⟩
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hWdim : Module.finrank ℚ W = 2 := by
    let g : (Fin 2 → ℚ) →ₗ[ℚ] W :=
      { toFun := fun v ↦ ⟨v 0 • ![1, 0, 0, 1] + v 1 • ![0, 1, -1, 0],
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
        map_add' := fun u v ↦ Subtype.ext (by
          simp only [Submodule.coe_add, Pi.add_apply, add_smul]; abel)
        map_smul' := fun c v ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
    let e : (Fin 2 → ℚ) ≃ₗ[ℚ] W := LinearEquiv.ofBijective g
      ⟨by rw [injective_iff_map_eq_zero]; intro v hv
          have h0 := congrArg Subtype.val hv
          funext i; fin_cases i
          · simpa [g] using congrFun h0 0
          · simpa [g] using congrFun h0 1,
       by rintro ⟨x, hx⟩; rw [Submodule.mem_span_pair] at hx
          rcases hx with ⟨a, b, rfl⟩; exact ⟨![a, b], Subtype.ext (by simp [g])⟩⟩
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hmax : ∀ W' : Submodule ℚ (Fin 4 → ℚ), (∀ w ∈ W', w ≠ 0 → 0 < B w w) →
      Module.finrank ℚ W' ≤ 2 := by
    intro W' hW'
    have hSyl := sylvester_posDef_disjoint_negSemidef_finrank_le B ⊤ W' Nlow le_top le_top hW'
      (fun n hn ↦ le_of_eq (hN0 n hn))
    have h4 : Module.finrank ℚ (⊤ : Submodule ℚ (Fin 4 → ℚ)) = 4 := by
      rw [finrank_top, Module.finrank_fin_fun]
    have hle := hSyl.2
    rw [hNdim, h4] at hle
    omega
  exact ⟨hN0, hWpos, hNdim, hWdim, hmax⟩

/-- **OFFICIAL CLAY SYLVESTER–MUKAI BOTTLENECK MASTER SYNTHESIS
(`geometric_sylvester_mukai_bottleneck_synthesis`)**:
For every even-dimensional smooth complex projective `2m`-fold `X / Spec ℂ` (`m ≥ 1`), every `d₂ ≥ 3`
smooth complex projective target `Y / Spec ℂ`, and every Mukai-pairing-preserving linear transfer
`Φ : TotalEven(X) → TotalEven(Y)`:
1. Every nonzero primitive middle Hodge class `γ ∈ PrimHdg^m(X)` of `X` has positive-definite
   Mukai norm (`0 < ⟨v_γ, v_γ⟩_Mukai`),
2. `Φ(v_γ)` can never land in a single pure boundary degree of `Y` (`p ∈ {0, 1, d₂ - 1, d₂}`),
3. The dimension of any positive-definite primitive subspace `W` mapped by `Φ` into
   `lefschetzBoundarySub` of `Y` is bounded by `dim_ℚ H^{d₂-1,d₂-1}(Y) + dim_ℚ H^{2d₂}(Y)` (`= 1 + ρ(Y)`)! -/
theorem geometric_sylvester_mukai_bottleneck_synthesis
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
    (∀ (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
      γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eX (le_rfl : 2 * m ≤ 2 * m) →
      γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecX) m).hodgeClasses →
      γ ≠ 0 →
      let v : MX.carrier := totalCohomSingle (2 * m) toSpecX ⟨m, by omega⟩ γ
      0 < MX.mukaiPairing v v ∧
      ∀ (p : Fin (d₂ + 1)), isLefschetzBoundaryDeg d₂ p → Φ v ∉ MY.hdgDegree p) ∧
    (∀ (W : Submodule ℚ MX.carrier),
      (∀ w ∈ W, w ≠ 0 → 0 < MX.mukaiPairing w w) →
      Submodule.map Φ W ≤ lefschetzBoundarySub MY →
      Module.finrank ℚ W ≤
        Module.finrank ℚ (MY.hdgDegree ⟨d₂ - 1, by change d₂ - 1 < d₂ + 1; omega⟩) +
        Module.finrank ℚ (MY.hdgDegree ⟨d₂, Nat.lt_succ_self d₂⟩)) := by
  intro MX MY
  refine ⟨fun γ hprim hhdg hne ↦ ?_, fun W hWpos hMap ↦
    (fourierMukai_boundary_escape_dim_le_upperBoundary MX MY hd₂ Φ hIso W hWpos hMap).2⟩
  have hpos := (geometricMukai_primitiveMiddle_pos_definite eX hprim hhdg hne).2
  exact ⟨hpos, fun p hp ↦
    mukai_isometry_definite_cannot_land_in_pure_boundary MX MY hd₂ Φ hIso (ne_of_gt hpos) p hp⟩

end GeometricPositivityAndSharpness

end HodgeConjecture.DefectAlgebra
