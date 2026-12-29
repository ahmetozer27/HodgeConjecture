/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.ConiveauStarStructureTheory
public import HodgeConjecture.DefectAlgebra.GeometricDefectBridge

/-!
# Phase 45A-1: `ConiveauStarAlgebra` `⋆`-Wedderburn Decomposition & Multi-Step Spectral Tower

Without adding **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`),
this module lifts the abstract star-algebra theory of `HodgeConjecture/DefectAlgebra/` to finite-dimensional
`⋆`-semisimple structure theory and the multi-step coniveau spectral tower:

1. **Section 1 — `⋆`-Semisimplicity, Orthogonal Ideal Complements & Central Two-Sided Projectors**:
   - `starOrtho_rightIdeal_isRightIdeal`: The orthogonal complement `I⊥` of any right ideal `I` is also a right ideal.
   - `starOrtho_twoSidedIdeal_isTwoSided`: The orthogonal complement `J⊥` of any two-sided ideal `J` is also a
     two-sided ideal (`J · J⊥ = 0`).
   - `twoSidedIdeal_proj_central`: The Baer/Rickart projector of any two-sided ideal is central.
2. **Section 2 — Finite-Dimensional `⋆`-Wedderburn Minimal Central Idempotent Decomposition & 3-Way Trichotomy**:
   - `isMinimalCentralStarIdempotent_iff_simple_factor`: A minimal central `⋆`-idempotent `z` is equivalent
     precisely to a simple two-sided `⋆`-factor `z · Hdg`.
   - `exists_wedderburn_central_decomp`: Every `ConiveauStarAlgebra` decomposes into finitely many pairwise orthogonal
     minimal central `⋆`-idempotents (`∑ z_i = 1`, `tr(1) = ∑ tr(z_i)`).
   - `wedderburn_threeWay_phantom_classification`: Every simple factor `z` belongs to one of exactly 3 classes:
     (1) pure coniveau (`z * e_Ph = 0`), (2) pure central phantom (`z * e_Ph = z`), or
     (3) pure bridgeable mixed (`z * z_Ph = 0`, `z * e_br ≠ 0`, `z · B₁₂ ≠ ⊥`).
   - `bridgeablePhantom_ne_zero_iff_peirce12_ne_bot`:
     `e_br ≠ 0 ↔ B₁₂ ≠ ⊥ ↔ ∃ x ∈ B₁₂, x ≠ 0 ∧ x² = 0`!
   - `bridgeablePhantom_eq_zero_of_no_nilpotent` & `bridgeablePhantom_eq_zero_of_commutative`:
     In nilpotent-free / commutative / division algebras, `e_br = 0` and `e_Ph = z_Ph` identically.
3. **Section 3 — Multi-Step Coniveau Spectral Tower & 2-Layer Geometric Decomposition**:
   - `coniveauTower_ortho_spectral_decomp`: Pairwise orthogonal spectral difference projectors `Δ_j = p_j - p_{j+1}`
     and trace additivity for a descending tower of right ideals `I_0 ≥ I_1 ≥ … ≥ I_k`.
   - `algebraic_coniveau_phantom_threeWay_split`: 3-way orthogonal decomposition `1 = e_alg + e_ind + e_Ph`
     for nested `I_alg ≤ R ≤ Hdg`.
   - `geometric_twoLayer_fourfold_ind_eq_zero` &
     `geometric_twoLayer_sixfold_prod_projLine_ind_zero`: On every 4-fold, `e_ind = 0` unconditionally;
     on `B⁵ × ℙ¹`, `e_Ph = 0` unconditionally and `HC(B⁵, 2) → e_ind = 0`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

namespace ConiveauStarAlgebra

variable (A : ConiveauStarAlgebra.{u})

-- === SECTION 1: ⋆-Semisimplicity, Orthogonal Ideal Complements & Central Two-Sided Projectors ===

section StarSemisimplicity

/-- **THE ORTHOGONAL COMPLEMENT OF A RIGHT IDEAL IS ALSO A RIGHT IDEAL (`starOrtho_rightIdeal_isRightIdeal`)**:
Since `⟨x, y * a⟩ = tr(x⋆ y a) = tr((x a⋆)⋆ y) = ⟨x a⋆, y⟩ = 0`, for every right ideal `I ≤ Hdg`,
`I⊥` is automatically a right ideal! -/
theorem starOrtho_rightIdeal_isRightIdeal (I : Submodule ℚ A.hdgSub)
    (hI : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I)
    {y : A.hdgSub} (a : A.hdgSub) (hy : y ∈ A.starOrtho I) :
    y * a ∈ A.starOrtho I := by
  intro x hx
  change A.hdgTr (A.hdgStar x * (y * a)) = 0
  have h1 : A.hdgTr (A.hdgStar x * (y * a)) =
      A.hdgTr (A.hdgStar (x * A.hdgStar a) * y) := by
    rw [A.hdgStar_mul, A.hdgStar_involutive, ← mul_assoc, A.hdgTr_mul_comm, ← mul_assoc]
  rw [h1]
  exact hy (x * A.hdgStar a) (hI (A.hdgStar a) hx)

/-- **THE ORTHOGONAL COMPLEMENT OF A TWO-SIDED IDEAL IS ALSO TWO-SIDED (`starOrtho_twoSidedIdeal_isTwoSided`)**:
For every two-sided ideal `J ≤ Hdg`, `J⊥` is also a two-sided ideal and satisfies `J · J⊥ = J⊥ · J = 0`! -/
theorem starOrtho_twoSidedIdeal_isTwoSided (J : Submodule ℚ A.hdgSub)
    (hR : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ J → r * a ∈ J)
    (hL : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ J → a * r ∈ J) :
    (∀ {y : A.hdgSub} (a : A.hdgSub), y ∈ A.starOrtho J → y * a ∈ A.starOrtho J) ∧
    (∀ (a : A.hdgSub) {y : A.hdgSub}, y ∈ A.starOrtho J → a * y ∈ A.starOrtho J) ∧
    (∀ x ∈ J, ∀ y ∈ A.starOrtho J, x * y = 0 ∧ y * x = 0) := by
  have hOR : ∀ {y : A.hdgSub} (a : A.hdgSub), y ∈ A.starOrtho J → y * a ∈ A.starOrtho J :=
    fun {y} a hy ↦ A.starOrtho_rightIdeal_isRightIdeal J hR a hy
  have hOL : ∀ (a : A.hdgSub) {y : A.hdgSub}, y ∈ A.starOrtho J → a * y ∈ A.starOrtho J := by
    intro a y hy x hx
    change A.hdgTr (A.hdgStar x * (a * y)) = 0
    have h1 : A.hdgTr (A.hdgStar x * (a * y)) =
        A.hdgTr (A.hdgStar (A.hdgStar a * x) * y) := by
      rw [A.hdgStar_mul, A.hdgStar_involutive, mul_assoc]
    rw [h1]
    exact hy (A.hdgStar a * x) (hL (A.hdgStar a) hx)
  have hmul0 : ∀ x ∈ J, ∀ y ∈ A.starOrtho J, x * y = 0 ∧ y * x = 0 := by
    intro x hx y hy
    have hdisj := (A.isCompl_starOrtho J).disjoint
    refine ⟨(Submodule.disjoint_def.mp hdisj) (x * y) (hR y hx) (hOL x hy),
            (Submodule.disjoint_def.mp hdisj) (y * x) (hL y hx) (hOR x hy)⟩
  exact ⟨hOR, hOL, hmul0⟩

/-- **THE PROJECTOR ONTO A TWO-SIDED IDEAL IS CENTRAL (`twoSidedIdeal_proj_central`)**:
For every two-sided ideal `J ≤ Hdg`, `p := A.rightIdealProj J hR` satisfies:
1. `p⋆ = p`, `p² = p`, and `∀ a, a * p = p * a` (central `⋆`-idempotent);
2. `∀ x, x ∈ J ↔ p * x = x`;
3. `∀ y, y ∈ J⊥ ↔ p * y = 0`! -/
theorem twoSidedIdeal_proj_central (J : Submodule ℚ A.hdgSub)
    (hR : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ J → r * a ∈ J)
    (hL : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ J → a * r ∈ J) :
    let p := A.rightIdealProj J hR
    A.hdgStar p = p ∧
    p * p = p ∧
    (∀ a : A.hdgSub, a * p = p * a) ∧
    (∀ x : A.hdgSub, x ∈ J ↔ p * x = x) ∧
    (∀ y : A.hdgSub, y ∈ A.starOrtho J ↔ p * y = 0) := by
  intro p
  have hs := A.rightIdealProj_spec J hR
  let B := A.withRightIdeal J hR
  have hcent : ∀ a : A.hdgSub, a * p = p * a :=
    (B.rightIdeal_twoSided_iff_five_equiv.mp hL).2.2.2.mp hL
  have hJ_iff : ∀ x : A.hdgSub, x ∈ J ↔ p * x = x := fun x ↦ by
    constructor
    · intro hx; exact hs.2.2.2.1 x hx
    · intro hx; rw [← hx]; exact hR x hs.2.2.1
  have hO_iff : ∀ y : A.hdgSub, y ∈ A.starOrtho J ↔ p * y = 0 := fun y ↦ by
    constructor
    · intro hy
      rcases (hs.2.2.2.2.2.1 y).mp hy with ⟨a, rfl⟩
      rw [← mul_assoc, mul_sub, mul_one, hs.2.1, sub_self, zero_mul]
    · intro hy
      refine (hs.2.2.2.2.2.1 y).mpr ⟨y, ?_⟩
      rw [sub_mul, one_mul, hy, sub_zero]
  exact ⟨hs.1, hs.2.1, hcent, hJ_iff, hO_iff⟩

end StarSemisimplicity

-- === SECTION 2: Finite-Dimensional ⋆-Wedderburn Decomposition & 3-Way Phantom Trichotomy ===

section WedderburnDecomposition

/-- Definition of a central `⋆`-idempotent: `z⋆ = z`, `z² = z`, and `∀ a, a * z = z * a`. -/
def IsCentralStarIdempotent (z : A.hdgSub) : Prop :=
  A.hdgStar z = z ∧ z * z = z ∧ ∀ a : A.hdgSub, a * z = z * a

/-- Definition of a minimal central `⋆`-idempotent (`z ≠ 0` and cannot be split into a smaller
central `⋆`-idempotent). -/
def IsMinimalCentralStarIdempotent (z : A.hdgSub) : Prop :=
  A.IsCentralStarIdempotent z ∧ z ≠ 0 ∧
    ∀ w : A.hdgSub, A.IsCentralStarIdempotent w → w * z = w → w = 0 ∨ w = z

/-- The two-sided `⋆`-ideal `z · Hdg` generated by a central `⋆`-idempotent `z`. -/
def centralIdeal (z : A.hdgSub) : Submodule ℚ A.hdgSub where
  carrier := {x | z * x = x}
  add_mem' {x y} hx hy := by
    change z * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero z
  smul_mem' q {x} hx := by
    change z * (q • x) = q • x
    rw [mul_smul_comm, hx]

lemma mem_centralIdeal_iff (z x : A.hdgSub) : x ∈ A.centralIdeal z ↔ z * x = x := Iff.rfl

lemma centralIdeal_mul_right {z : A.hdgSub} {x : A.hdgSub} (a : A.hdgSub)
    (hx : x ∈ A.centralIdeal z) : x * a ∈ A.centralIdeal z := by
  change z * (x * a) = x * a
  rw [← mul_assoc, hx]

lemma centralIdeal_mul_left {z : A.hdgSub} (hz : A.IsCentralStarIdempotent z)
    (a : A.hdgSub) {x : A.hdgSub} (hx : x ∈ A.centralIdeal z) : a * x ∈ A.centralIdeal z := by
  change z * (a * x) = a * x
  rw [← mul_assoc, ← hz.2.2 a, mul_assoc, hx]

lemma centralIdeal_proj_eq {z : A.hdgSub} (hz : A.IsCentralStarIdempotent z) :
    A.rightIdealProj (A.centralIdeal z) (fun a hx ↦ A.centralIdeal_mul_right a hx) = z := by
  have hs := A.rightIdealProj_spec (A.centralIdeal z) (fun a hx ↦ A.centralIdeal_mul_right a hx)
  refine (hs.2.2.2.2.2.2 z hz.1 hz.2.1 ?_).symm
  intro x
  constructor
  · intro hx; exact ⟨x, hx.symm⟩
  · rintro ⟨a, rfl⟩; change z * (z * a) = z * a; rw [← mul_assoc, hz.2.1]

/-- **MINIMAL CENTRAL IDEMPOTENT ↔ SIMPLE TWO-SIDED FACTOR
(`isMinimalCentralStarIdempotent_iff_simple_factor`)**:
For a nonzero central `⋆`-idempotent `z`, `IsMinimalCentralStarIdempotent z` is equivalent to
`centralIdeal z` containing only the two-sided ideals `⊥` and `centralIdeal z`! -/
theorem isMinimalCentralStarIdempotent_iff_simple_factor {z : A.hdgSub}
    (hz : A.IsCentralStarIdempotent z) (hne : z ≠ 0) :
    A.IsMinimalCentralStarIdempotent z ↔
      ∀ J : Submodule ℚ A.hdgSub, J ≤ A.centralIdeal z →
        (∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ J → r * a ∈ J) →
        (∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ J → a * r ∈ J) →
        J = ⊥ ∨ J = A.centralIdeal z := by
  constructor
  · intro hmin J hJle hJR hJL
    have hspec := A.twoSidedIdeal_proj_central J hJR hJL
    let w := A.rightIdealProj J hJR
    have hw_cent : A.IsCentralStarIdempotent w := ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    have hw_mem : w ∈ A.centralIdeal z :=
      hJle (A.rightIdealProj_spec J hJR).2.2.1
    have hwz : w * z = w := by rw [hz.2.2 w]; exact hw_mem
    rcases hmin.2.2 w hw_cent hwz with hw0 | hwz_eq
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hwx : w * x = x := (hspec.2.2.2.1 x).mp hx
      rw [hw0, zero_mul] at hwx
      exact hwx.symm
    · right
      apply le_antisymm hJle
      intro x hx
      refine (hspec.2.2.2.1 x).mpr ?_
      change w * x = x
      rw [hwz_eq]
      exact hx
  · intro hsimp
    refine ⟨hz, hne, fun w hw hwz ↦ ?_⟩
    have hle : A.centralIdeal w ≤ A.centralIdeal z := by
      intro x hx
      change z * x = x
      rw [← hx, ← mul_assoc, ← hz.2.2 w, hwz]
    rcases hsimp (A.centralIdeal w) hle
        (fun a hx ↦ A.centralIdeal_mul_right a hx)
        (fun a {_} hx ↦ A.centralIdeal_mul_left hw a hx) with hbot | htop
    · left
      have hw_in : w ∈ A.centralIdeal w := hw.2.1
      rw [hbot, Submodule.mem_bot] at hw_in
      exact hw_in
    · right
      have hz_in : z ∈ A.centralIdeal w := by
        rw [htop]; exact hz.2.1
      have h1 : w * z = z := hz_in
      exact hwz.symm.trans h1

/-- Helper induction: Every central `⋆`-idempotent `u` decomposes as a finite sum of pairwise
orthogonal minimal central `⋆`-idempotents. -/
private lemma exists_wedderburn_decomp_of_central :
    ∀ (n : ℕ) (u : A.hdgSub), A.IsCentralStarIdempotent u →
      Module.finrank ℚ (A.centralIdeal u) ≤ n →
      ∃ (k : ℕ) (z : Fin k → A.hdgSub),
        (∀ i, A.IsMinimalCentralStarIdempotent (z i)) ∧
        (∀ i j, i ≠ j → z i * z j = 0) ∧
        (∑ i : Fin k, z i) = u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hdim
    by_cases hu0 : u = 0
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      simp [hu0]
    · by_cases hmin : A.IsMinimalCentralStarIdempotent u
      · refine ⟨1, fun _ ↦ u, fun _ ↦ hmin, fun i j hij ↦ by
          exact (hij (Subsingleton.elim i j)).elim, by simp⟩
      · have hex : ∃ w : A.hdgSub, A.IsCentralStarIdempotent w ∧ w * u = w ∧
            w ≠ 0 ∧ w ≠ u := by
          by_contra hall
          push Not at hall
          apply hmin
          refine ⟨hu, hu0, fun w hw hwu ↦ ?_⟩
          by_cases hw0 : w = 0
          · exact Or.inl hw0
          · exact Or.inr (hall w hw hwu hw0)
        rcases hex with ⟨w, hw, hwu, hw0, hwu_ne⟩
        let v := u - w
        have hv : A.IsCentralStarIdempotent v := by
          have huw : u * w = w := by rw [← hu.2.2 w]; exact hwu
          refine ⟨by rw [map_sub, hu.1, hw.1], ?_, fun a ↦ ?_⟩
          · dsimp only [v]
            rw [mul_sub, sub_mul, sub_mul, hu.2.1, hwu, huw, hw.2.1]; abel
          · dsimp only [v]
            rw [mul_sub, sub_mul, hu.2.2 a, hw.2.2 a]
        have hv0 : v ≠ 0 := fun h ↦ hwu_ne (sub_eq_zero.mp h).symm
        have hwv : w * v = 0 := by
          dsimp only [v]; rw [mul_sub, hwu, hw.2.1, sub_self]
        have hvw : v * w = 0 := by rw [← hv.2.2 w]; exact hwv
        have hvu : v * u = v := by
          dsimp only [v]; rw [sub_mul, hu.2.1, hwu]
        -- Show `centralIdeal w ⊔ centralIdeal v = centralIdeal u` and `Disjoint`:
        have hdisj : Disjoint (A.centralIdeal w) (A.centralIdeal v) := by
          rw [Submodule.disjoint_def]
          intro x hxw hxv
          have h1 : w * x = x := hxw
          have h2 : v * x = x := hxv
          rw [← h1, ← h2, ← mul_assoc, hwv, zero_mul]
        have hsup : A.centralIdeal w ⊔ A.centralIdeal v = A.centralIdeal u := by
          apply le_antisymm
          · refine sup_le ?_ ?_
            · intro x hx
              change u * x = x
              rw [← hx, ← mul_assoc, ← hu.2.2 w, hwu]
            · intro x hx
              change u * x = x
              rw [← hx, ← mul_assoc, ← hu.2.2 v, hvu]
          · intro x hx
            have hx_eq : x = w * x + v * x := by
              dsimp only [v]; rw [← add_mul, add_sub_cancel]; exact hx.symm
            rw [hx_eq]
            refine Submodule.add_mem_sup ?_ ?_
            · change w * (w * x) = w * x; rw [← mul_assoc, hw.2.1]
            · change v * (v * x) = v * x; rw [← mul_assoc, hv.2.1]
        have hfin_add : Module.finrank ℚ (A.centralIdeal w) +
            Module.finrank ℚ (A.centralIdeal v) = Module.finrank ℚ (A.centralIdeal u) := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq (A.centralIdeal w) (A.centralIdeal v)
          rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at h
          exact h.symm
        have hw_pos : 0 < Module.finrank ℚ (A.centralIdeal w) :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨w, hw.2.1⟩, ⟨0, Submodule.zero_mem _⟩,
            fun h ↦ hw0 (congrArg Subtype.val h)⟩⟩
        have hv_pos : 0 < Module.finrank ℚ (A.centralIdeal v) :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv.2.1⟩, ⟨0, Submodule.zero_mem _⟩,
            fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
        have hdim_w : Module.finrank ℚ (A.centralIdeal w) < n := by omega
        have hdim_v : Module.finrank ℚ (A.centralIdeal v) < n := by omega
        obtain ⟨k₁, z₁, hz₁_min, hz₁_orth, hz₁_sum⟩ :=
          ih (Module.finrank ℚ (A.centralIdeal w)) hdim_w w hw le_rfl
        obtain ⟨k₂, z₂, hz₂_min, hz₂_orth, hz₂_sum⟩ :=
          ih (Module.finrank ℚ (A.centralIdeal v)) hdim_v v hv le_rfl
        have hz₁_mul : ∀ i, z₁ i * w = z₁ i := fun i ↦ by
          rw [← hz₁_sum, Finset.mul_sum]
          rw [Finset.sum_eq_single i]
          · exact (hz₁_min i).1.2.1
          · intro j _ hji; exact hz₁_orth i j hji.symm
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hz₂_mul : ∀ j, z₂ j * v = z₂ j := fun j ↦ by
          rw [← hz₂_sum, Finset.mul_sum]
          rw [Finset.sum_eq_single j]
          · exact (hz₂_min j).1.2.1
          · intro l _ hlj; exact hz₂_orth j l hlj.symm
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        refine ⟨k₁ + k₂, Fin.append z₁ z₂, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · simpa only [Fin.append_left] using hz₁_min i₁
          · simpa only [Fin.append_right] using hz₂_min i₂
        · intro i j hij
          revert hij
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · refine Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ _ ↦ ?_) j
            · simp only [Fin.append_left]
              exact hz₁_orth i₁ j₁ (fun h ↦ hij (by rw [h]))
            · simp only [Fin.append_left, Fin.append_right]
              rw [← hz₁_mul i₁, ← hz₂_mul j₂, ← (hz₂_min j₂).1.2.2 v,
                mul_assoc (z₁ i₁) w, ← mul_assoc w v, hwv, zero_mul, mul_zero]
          · refine Fin.addCases (fun j₁ _ ↦ ?_) (fun j₂ hij ↦ ?_) j
            · simp only [Fin.append_right, Fin.append_left]
              rw [← hz₂_mul i₂, ← hz₁_mul j₁, ← (hz₁_min j₁).1.2.2 w,
                mul_assoc (z₂ i₂) v, ← mul_assoc v w, hvw, zero_mul, mul_zero]
            · simp only [Fin.append_right]
              exact hz₂_orth i₂ j₂ (fun h ↦ hij (by rw [h]))
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, hz₁_sum, hz₂_sum]
          dsimp only [v]; abel

/-- **FINITE-DIMENSIONAL `⋆`-WEDDERBURN CENTRAL DECOMPOSITION THEOREM (`exists_wedderburn_central_decomp`)**:
For every `ConiveauStarAlgebra`, there exist finitely many pairwise orthogonal minimal central
`⋆`-idempotents `z_1, …, z_k` such that:
1. Each `z_i` generates a simple two-sided `⋆`-factor `z_i · Hdg`,
2. `∀ i ≠ j, z_i * z_j = 0`,
3. `∑ z_i = 1`,
4. `tr(1) = ∑ tr(z_i)` and `∀ i, 0 < tr(z_i)`! -/
theorem exists_wedderburn_central_decomp :
    ∃ (k : ℕ) (z : Fin k → A.hdgSub),
      (∀ i, A.IsMinimalCentralStarIdempotent (z i)) ∧
      (∀ i j, i ≠ j → z i * z j = 0) ∧
      (∑ i : Fin k, z i) = 1 ∧
      A.hdgTr 1 = ∑ i : Fin k, A.hdgTr (z i) ∧
      (∀ i, 0 < A.hdgTr (z i)) := by
  have h1 : A.IsCentralStarIdempotent 1 :=
    ⟨A.hdgStar_one, one_mul 1, fun a ↦ (mul_one a).trans (one_mul a).symm⟩
  obtain ⟨k, z, hmin, horth, hsum⟩ :=
    A.exists_wedderburn_decomp_of_central (Module.finrank ℚ (A.centralIdeal 1)) 1 h1 le_rfl
  refine ⟨k, z, hmin, horth, hsum, ?_, ?_⟩
  · rw [← hsum, map_sum]
  · intro i
    have hpos := A.starInner_pos_of_ne_zero (hmin i).2.1
    change 0 < A.hdgTr (A.hdgStar (z i) * z i) at hpos
    rwa [(hmin i).1.1, (hmin i).1.2.1] at hpos

/-- **WEDDERBURN 3-WAY PHANTOM TRICHOTOMY (`wedderburn_threeWay_phantom_classification`)**:
For every minimal central `⋆`-idempotent `z` (every simple factor `z · Hdg`), exactly one of 3
mutually exclusive cases holds:
1. **Pure Coniveau**: `z * e_Ph = 0` (`z ∈ R`, `z * z_Ph = 0`, `z * e_br = 0`);
2. **Pure Central Phantom**: `z * e_Ph = z` (`z * z_Ph = z`, `z * e_br = 0`, `∀ r ∈ R, z * r = 0`);
3. **Pure Bridgeable Mixed**: `z * z_Ph = 0`, `z * e_br = z * e_Ph ≠ 0`, `z * e_con ≠ 0`, and
   `∃ x ∈ B₁₂, z * x = x ∧ x ≠ 0 ∧ x² = 0`! -/
theorem wedderburn_threeWay_phantom_classification {z : A.hdgSub}
    (hmin : A.IsMinimalCentralStarIdempotent z) :
    (z * A.phantomIdempotent = 0 ∧ z ∈ A.rightIdeal ∧
      z * A.centralPhantomIdempotent = 0 ∧ z * A.bridgeablePhantomIdempotent = 0) ∨
    (z * A.phantomIdempotent = z ∧ z * A.centralPhantomIdempotent = z ∧
      z * A.bridgeablePhantomIdempotent = 0 ∧ ∀ r ∈ A.rightIdeal, z * r = 0) ∨
    (z * A.centralPhantomIdempotent = 0 ∧
      z * A.bridgeablePhantomIdempotent = z * A.phantomIdempotent ∧
      z * A.phantomIdempotent ≠ 0 ∧
      z * A.coniveauIdempotent ≠ 0 ∧
      ∃ x : A.hdgSub, x ∈ A.peirce12 ∧ z * x = x ∧ x ≠ 0 ∧ x * x = 0) := by
  have hz := hmin.1
  have hsimp := (A.isMinimalCentralStarIdempotent_iff_simple_factor hz hmin.2.1).mp hmin
  let Jz : Submodule ℚ A.hdgSub := A.twoSidedConiveauIdeal ⊓ A.centralIdeal z
  have hJz_R : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ Jz → r * a ∈ Jz := fun a hr ↦
    ⟨A.twoSidedConiveauIdeal_mul_right a hr.1, A.centralIdeal_mul_right a hr.2⟩
  have hJz_L : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ Jz → a * r ∈ Jz := fun a {_} hr ↦
    ⟨A.twoSidedConiveauIdeal_mul_left a hr.1, A.centralIdeal_mul_left hz a hr.2⟩
  have hcb := A.central_and_bridgeable_phantom_decomp
  have hePh_split : A.phantomIdempotent =
      A.centralPhantomIdempotent + A.bridgeablePhantomIdempotent := hcb.2.2.2.2.1.1
  rcases A.phantomIdempotent_properties with ⟨_, ⟨_, _, _, hcp⟩, _, _, ⟨hc_R, _⟩⟩
  have hsum_cp := A.coniveauIdempotent_add_phantomIdempotent
  rcases hsimp Jz inf_le_right hJz_R hJz_L with hJz_bot | hJz_top
  · -- Case 2: `J ⊓ z·Hdg = ⊥` => Pure Central Phantom!
    right; left
    have hzr0 : ∀ r ∈ A.rightIdeal, z * r = 0 := by
      intro r hr
      have hmem : z * r ∈ Jz := by
        refine ⟨A.twoSidedConiveauIdeal_mul_left z (A.rightIdeal_le_twoSidedConiveauIdeal hr), ?_⟩
        change z * (z * r) = z * r; rw [← mul_assoc, hz.2.1]
      rw [hJz_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hzzc0 : z * A.centralConiveauIdempotent = 0 := by
      have hmem : z * A.centralConiveauIdempotent ∈ Jz := by
        refine ⟨A.twoSidedConiveauIdeal_mul_left z
          (A.rightIdealProj_spec A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right).2.2.1,
          ?_⟩
        change z * (z * A.centralConiveauIdempotent) = z * A.centralConiveauIdempotent
        rw [← mul_assoc, hz.2.1]
      rw [hJz_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hzzP : z * A.centralPhantomIdempotent = z := by
      change z * (1 - A.centralConiveauIdempotent) = z
      rw [mul_sub, mul_one, hzzc0, sub_zero]
    have hzeBr0 : z * A.bridgeablePhantomIdempotent = 0 := by
      rw [← hzzP, mul_assoc, hcb.2.2.1.1, mul_zero]
    have hzePh : z * A.phantomIdempotent = z := by
      rw [hePh_split, mul_add, hzzP, hzeBr0, add_zero]
    exact ⟨hzePh, hzzP, hzeBr0, hzr0⟩
  · -- `z ∈ J`, hence `z * z_Ph = 0` and `z * e_br = z * e_Ph`:
    have hz_in_J : z ∈ A.twoSidedConiveauIdeal := by
      have hz_in : z ∈ Jz := by rw [hJz_top]; exact hz.2.1
      exact hz_in.1
    have hzzc : z * A.centralConiveauIdempotent = z := by
      have h : A.centralConiveauIdempotent * z = z :=
        (A.rightIdealProj_spec A.twoSidedConiveauIdeal
          A.twoSidedConiveauIdeal_mul_right).2.2.2.1 z hz_in_J
      rw [hz.2.2 A.centralConiveauIdempotent] at h
      exact h
    have hzzP0 : z * A.centralPhantomIdempotent = 0 := by
      change z * (1 - A.centralConiveauIdempotent) = 0
      rw [mul_sub, mul_one, hzzc, sub_self]
    have hzeBr_eq : z * A.bridgeablePhantomIdempotent = z * A.phantomIdempotent := by
      rw [hePh_split, mul_add, hzzP0, zero_add]
    by_cases hze0 : z * A.phantomIdempotent = 0
    · -- Case 1: Pure Coniveau!
      left
      have hz_con : z * A.coniveauIdempotent = z := by
        have h1 : z * A.coniveauIdempotent + z * A.phantomIdempotent = z := by
          rw [← mul_add, hsum_cp, mul_one]
        rwa [hze0, add_zero] at h1
      have hz_R : z ∈ A.rightIdeal := by
        rw [← hz_con, ← hz.2.2 A.coniveauIdempotent]
        exact A.rightIdeal_mul_right z hc_R
      exact ⟨hze0, hz_R, hzzP0, hzeBr_eq.trans hze0⟩
    · -- Case 3: Pure Bridgeable Mixed!
      right; right
      have hzc_ne : z * A.coniveauIdempotent ≠ 0 := by
        intro hzc0
        have hzr0 : ∀ r ∈ A.rightIdeal, z * r = 0 := by
          intro r hr
          have hr_eq := (A.mem_rightIdeal_iff_coniveauIdempotent_mul r).mp hr
          rw [← hr_eq, ← mul_assoc, hzc0, zero_mul]
        have hJz0 : ∀ x ∈ A.twoSidedConiveauIdeal, z * x = 0 := by
          intro x hx
          refine Submodule.span_induction (p := fun y _ ↦ z * y = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, r, hr, rfl⟩
            rw [← mul_assoc, ← hz.2.2 a, mul_assoc, hzr0 r hr, mul_zero]
          · exact mul_zero z
          · intro u v _ _ hu hv; rw [mul_add, hu, hv, add_zero]
          · intro q u _ hu; rw [mul_smul_comm, hu, smul_zero]
        have hzz0 := hJz0 z hz_in_J
        rw [hz.2.1] at hzz0
        exact hmin.2.1 hzz0
      have hex_b12 : ∃ x : A.hdgSub, x ∈ A.peirce12 ∧ z * x = x ∧ x ≠ 0 ∧ x * x = 0 := by
        by_contra hno
        push Not at hno
        have hzb12_zero : ∀ y ∈ A.peirce12, z * y = 0 := by
          intro y hy
          by_contra hne
          rcases (A.peirce_fourBlock_characterization.2.1 y).mp hy with ⟨a, rfl⟩
          have hmem : z * (A.coniveauIdempotent * a * A.phantomIdempotent) ∈ A.peirce12 := by
            refine (A.peirce_fourBlock_characterization.2.1 _).mpr ⟨z * a, ?_⟩
            rw [← mul_assoc, ← mul_assoc, ← hz.2.2 A.coniveauIdempotent]
            simp only [mul_assoc]
          have hfix : z * (z * (A.coniveauIdempotent * a * A.phantomIdempotent)) =
              z * (A.coniveauIdempotent * a * A.phantomIdempotent) := by
            rw [← mul_assoc, hz.2.1]
          have hsq : (z * (A.coniveauIdempotent * a * A.phantomIdempotent)) *
              (z * (A.coniveauIdempotent * a * A.phantomIdempotent)) = 0 := by
            have h1 : A.phantomIdempotent * (z * A.coniveauIdempotent) = 0 := by
              rw [← mul_assoc, hz.2.2 A.phantomIdempotent, mul_assoc,
                A.phantomIdempotent_properties.2.1.2.2.1, mul_zero]
            calc (z * (A.coniveauIdempotent * a * A.phantomIdempotent)) *
                  (z * (A.coniveauIdempotent * a * A.phantomIdempotent))
                = z * A.coniveauIdempotent * a *
                  (A.phantomIdempotent * (z * A.coniveauIdempotent)) * a *
                  A.phantomIdempotent := by simp only [mul_assoc]
              _ = 0 := by rw [h1, mul_zero, zero_mul, zero_mul]
          exact hno _ hmem hfix hne hsq
        -- If `z * B₁₂ = 0`, then `R ⊓ centralIdeal z` is a two-sided ideal inside `centralIdeal z`!
        let Rz : Submodule ℚ A.hdgSub := A.rightIdeal ⊓ A.centralIdeal z
        have hRz_R : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ Rz → r * a ∈ Rz := fun a hr ↦
          ⟨A.rightIdeal_mul_right a hr.1, A.centralIdeal_mul_right a hr.2⟩
        have hRz_L : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ Rz → a * r ∈ Rz := by
          intro a r hr
          refine ⟨?_, A.centralIdeal_mul_left hz a hr.2⟩
          -- Show `z * (e_con * a * e_Ph) = 0` and `e_Ph * (z * a) * e_con = 0`, so `a * r ∈ R`:
          have h12 : z * (A.coniveauIdempotent * A.hdgStar a * A.phantomIdempotent) = 0 :=
            hzb12_zero _ ((A.peirce_fourBlock_characterization.2.1 _).mpr ⟨A.hdgStar a, rfl⟩)
          have h21 : A.phantomIdempotent * (a * z) * A.coniveauIdempotent = 0 := by
            have hst := congrArg A.hdgStar h12
            rw [map_zero, A.hdgStar_mul, A.hdgStar_mul, A.hdgStar_mul,
              hz.1, A.phantomIdempotent_properties.1.1, A.phantomIdempotent_properties.1.2,
              A.hdgStar_involutive] at hst
            have hst' : A.phantomIdempotent * (a * (A.coniveauIdempotent * z)) = 0 := by
              simpa only [mul_assoc] using hst
            rw [hz.2.2 A.coniveauIdempotent, ← mul_assoc a z A.coniveauIdempotent,
              ← mul_assoc] at hst'
            exact hst'
          have hr_eq : r = A.coniveauIdempotent * r :=
            ((A.mem_rightIdeal_iff_coniveauIdempotent_mul r).mp hr.1).symm
          have hzr : z * r = r := hr.2
          have hphar : A.phantomIdempotent * (a * r) = 0 := by
            calc A.phantomIdempotent * (a * r)
                = A.phantomIdempotent * (a * (z * (A.coniveauIdempotent * r))) := by
                    rw [← hr_eq, hzr]
              _ = (A.phantomIdempotent * (a * z) * A.coniveauIdempotent) * r := by
                    simp only [mul_assoc]
              _ = 0 := by rw [h21, zero_mul]
          have hcar : A.coniveauIdempotent * (a * r) = a * r := by
            have h1 : A.coniveauIdempotent * (a * r) + A.phantomIdempotent * (a * r) = a * r := by
              rw [← add_mul, hsum_cp, one_mul]
            rwa [hphar, add_zero] at h1
          exact (A.mem_rightIdeal_iff_coniveauIdempotent_mul (a * r)).mpr hcar
        rcases hsimp Rz inf_le_right hRz_R hRz_L with hRz_bot | hRz_top
        · have hmem : z * A.coniveauIdempotent ∈ Rz := by
            refine ⟨by rw [← hz.2.2 A.coniveauIdempotent]; exact A.rightIdeal_mul_right z hc_R, ?_⟩
            change z * (z * A.coniveauIdempotent) = z * A.coniveauIdempotent
            rw [← mul_assoc, hz.2.1]
          rw [hRz_bot, Submodule.mem_bot] at hmem
          exact hzc_ne hmem
        · have hz_in_R : z ∈ A.rightIdeal := by
            have hmem : z ∈ Rz := by rw [hRz_top]; exact hz.2.1
            exact hmem.1
          have h0 : A.phantomIdempotent * z = 0 :=
            A.phantomSector_mul_rightIdeal_eq_zero A.phantomIdempotent_mem_phantomSector hz_in_R
          rw [hz.2.2 A.phantomIdempotent] at h0
          exact hze0 h0
      exact ⟨hzzP0, hzeBr_eq, hze0, hzc_ne, hex_b12⟩

/-- **EXACT CHARACTERIZATION OF THE BRIDGEABLE PHANTOM
(`bridgeablePhantom_ne_zero_iff_peirce12_ne_bot`)**:
`e_br ≠ 0 ↔ B₁₂ ≠ ⊥ ↔ ∃ x ∈ B₁₂, x ≠ 0 ∧ x² = 0`! -/
theorem bridgeablePhantom_ne_zero_iff_peirce12_ne_bot :
    (A.bridgeablePhantomIdempotent ≠ 0 ↔ A.peirce12 ≠ ⊥) ∧
    (A.peirce12 ≠ ⊥ ↔ ∃ x : A.hdgSub, x ∈ A.peirce12 ∧ x ≠ 0 ∧ x * x = 0) := by
  have h5 := A.rightIdeal_twoSided_iff_five_equiv
  have hcb := A.central_and_bridgeable_phantom_decomp
  have h1 : A.bridgeablePhantomIdempotent = 0 ↔ A.peirce12 = ⊥ := by
    rw [hcb.2.2.2.2.2.1]
    constructor
    · intro hcent
      have h2s : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal := by
        exact (h5.mp (by
          -- Use `h5.mpr` via `h5`'s fourth iff: wait, extract directly from `e_Ph` central!
          intro a r hr
          have hhp : A.phantomIdempotent * (a * r) = 0 := by
            rw [← mul_assoc, ← hcent a, mul_assoc,
              A.phantomSector_mul_rightIdeal_eq_zero A.phantomIdempotent_mem_phantomSector hr,
              mul_zero]
          have hsum := A.coniveauIdempotent_add_phantomIdempotent
          have hcar : A.coniveauIdempotent * (a * r) = a * r := by
            have h := congrArg (· * (a * r)) hsum
            rw [add_mul, one_mul, hhp, add_zero] at h
            exact h
          exact (A.mem_rightIdeal_iff_coniveauIdempotent_mul (a * r)).mpr hcar)) |> fun h ↦
            h5.mpr h
      exact (h5.mp h2s).2.1.mp h2s
    · intro hbot
      have h2s : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal := by
        have hp := A.peirce_fourBlock_pairwise_ortho_and_span
        have h21_bot : A.peirce21 = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro y hy
          rcases (A.peirce_fourBlock_characterization.2.2.1 y).mp hy with ⟨a, rfl⟩
          have hst_mem : A.hdgStar (A.phantomIdempotent * a * A.coniveauIdempotent) ∈
              A.peirce12 := by
            refine (A.peirce_fourBlock_characterization.2.1 _).mpr ⟨A.hdgStar a, ?_⟩
            rw [A.hdgStar_mul, A.hdgStar_mul, A.phantomIdempotent_properties.1.1,
              A.phantomIdempotent_properties.1.2, mul_assoc]
          rw [hbot, Submodule.mem_bot] at hst_mem
          have h0 := congrArg A.hdgStar hst_mem
          rwa [A.hdgStar_involutive, map_zero] at h0
        have hLR : A.leftIdeal = A.rightIdeal := by
          rw [← hp.2.2.2.2.2.2.2.2.1, h21_bot, sup_bot_eq, ← hp.2.2.2.2.2.2.1, hbot, sup_bot_eq]
        intro a r hr
        rw [← hLR] at hr ⊢
        exact A.leftIdeal_mul_left a hr
      exact (h5.mp h2s).2.2.1.mp h2s
  have h2 : A.peirce12 ≠ ⊥ ↔ ∃ x : A.hdgSub, x ∈ A.peirce12 ∧ x ≠ 0 ∧ x * x = 0 := by
    constructor
    · intro hne
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨x, hx, hx0, ?_⟩
      rcases (A.peirce_fourBlock_characterization.2.1 x).mp hx with ⟨a, rfl⟩
      calc (A.coniveauIdempotent * a * A.phantomIdempotent) *
            (A.coniveauIdempotent * a * A.phantomIdempotent)
          = A.coniveauIdempotent * a * (A.phantomIdempotent * A.coniveauIdempotent) * a *
            A.phantomIdempotent := by simp only [mul_assoc]
        _ = 0 := by
            rw [A.phantomIdempotent_properties.2.1.2.2.1, mul_zero, zero_mul, zero_mul]
    · rintro ⟨x, hx, hx0, _⟩ hbot
      rw [hbot, Submodule.mem_bot] at hx
      exact hx0 hx
  exact ⟨not_iff_not.mpr h1, h2⟩

/-- **NO BRIDGEABLE PHANTOM IN A NILPOTENT-FREE ALGEBRA
(`bridgeablePhantom_eq_zero_of_no_nilpotent`)**:
In any `ConiveauStarAlgebra` satisfying `∀ x, x² = 0 → x = 0` (in particular, division algebras and
their products!), `e_br = 0`, `e_Ph = z_Ph`, and `B₁₂ = ⊥` hold identically! -/
theorem bridgeablePhantom_eq_zero_of_no_nilpotent
    (hred : ∀ x : A.hdgSub, x * x = 0 → x = 0) :
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomIdempotent = A.centralPhantomIdempotent ∧
    A.peirce12 = ⊥ := by
  have hbr := A.bridgeablePhantom_ne_zero_iff_peirce12_ne_bot
  have hb12 : A.peirce12 = ⊥ := by
    by_contra hne
    obtain ⟨x, _, hx0, hxsq⟩ := hbr.2.mp hne
    exact hx0 (hred x hxsq)
  have heBr0 : A.bridgeablePhantomIdempotent = 0 := by
    by_contra hne
    exact (hbr.1.mp hne) hb12
  have heq : A.phantomIdempotent = A.centralPhantomIdempotent := by
    have hsplit := A.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
    rwa [heBr0, add_zero] at hsplit
  exact ⟨heBr0, heq, hb12⟩

/-- **NO BRIDGEABLE PHANTOM IN A COMMUTATIVE ALGEBRA
(`bridgeablePhantom_eq_zero_of_commutative`)**:
If `A.hdgSub` is commutative (e.g., multiplicity-free Abelian symmetry commutants!), then
`e_br = 0`, `e_Ph = z_Ph`, and `B₁₂ = ⊥` hold identically! -/
theorem bridgeablePhantom_eq_zero_of_commutative
    (hcomm : ∀ x y : A.hdgSub, x * y = y * x) :
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomIdempotent = A.centralPhantomIdempotent ∧
    A.peirce12 = ⊥ := by
  have heBr0 : A.bridgeablePhantomIdempotent = 0 :=
    A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.1.mpr
      (fun x ↦ hcomm x A.phantomIdempotent)
  have heq : A.phantomIdempotent = A.centralPhantomIdempotent := by
    have hsplit := A.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
    rwa [heBr0, add_zero] at hsplit
  have hb12 : A.peirce12 = ⊥ := by
    by_contra hne
    exact (A.bridgeablePhantom_ne_zero_iff_peirce12_ne_bot.1.mpr hne) heBr0
  exact ⟨heBr0, heq, hb12⟩

end WedderburnDecomposition

-- === SECTION 3: Multi-Step Coniveau Spectral Tower & 2-Layer Algebraicity Decomposition ===

section ConiveauSpectralTower

/-- **MULTI-STEP CONIVEAU SPECTRAL TOWER DECOMPOSITION (`coniveauTower_ortho_spectral_decomp`)**:
For any descending chain of right ideals `I_0 ≥ I_1 ≥ … ≥ I_k` and their canonical Baer/Rickart
projectors `p_j := rightIdealProj (I_j)`, the difference projectors `Δ_j := p_j - p_{j+1}`:
1. Are pairwise orthogonal `⋆`-idempotents (`Δ_j⋆ = Δ_j`, `Δ_j² = Δ_j`, `Δ_{j₁} * Δ_{j₂} = 0`),
2. Are orthogonal to the final step `p_k` (`Δ_j * p_k = 0`),
3. Telescope as `(∑ j, Δ_j) + p_k = p_0`,
4. Satisfy trace additivity `tr(p_0) = (∑ j, tr(Δ_j)) + tr(p_k)` and `∀ j, 0 ≤ tr(Δ_j)`! -/
theorem coniveauTower_ortho_spectral_decomp {k : ℕ}
    (I : Fin (k + 1) → Submodule ℚ A.hdgSub)
    (hR : ∀ j : Fin (k + 1), ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I j → r * a ∈ I j)
    (hanti : ∀ i j : Fin (k + 1), i ≤ j → I j ≤ I i) :
    let p : Fin (k + 1) → A.hdgSub := fun j ↦ A.rightIdealProj (I j) (hR j)
    let Δ : Fin k → A.hdgSub := fun j ↦ p j.castSucc - p j.succ
    (∀ j : Fin k, A.hdgStar (Δ j) = Δ j ∧ Δ j * Δ j = Δ j) ∧
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Δ j₁ * Δ j₂ = 0) ∧
    (∀ j : Fin k, Δ j * p (Fin.last k) = 0 ∧ p (Fin.last k) * Δ j = 0) ∧
    (∑ j : Fin k, Δ j) + p (Fin.last k) = p 0 ∧
    A.hdgTr (p 0) = (∑ j : Fin k, A.hdgTr (Δ j)) + A.hdgTr (p (Fin.last k)) ∧
    (∀ j : Fin k, 0 ≤ A.hdgTr (Δ j)) := by
  intro p Δ
  have hspec : ∀ j, A.hdgStar (p j) = p j ∧ p j * p j = p j := fun j ↦
    ⟨(A.rightIdealProj_spec (I j) (hR j)).1, (A.rightIdealProj_spec (I j) (hR j)).2.1⟩
  have hmul_le : ∀ {a b : Fin (k + 1)}, a ≤ b → p b * p a = p b ∧ p a * p b = p b := by
    intro a b hab
    have hord := A.rightIdeal_proj_order_iff (I b) (I a) (hR b) (hR a)
    exact ⟨hord.1.mp (hanti a b hab), hord.2.1.mp (hanti a b hab)⟩
  have hΔ_idemp : ∀ j : Fin k, A.hdgStar (Δ j) = Δ j ∧ Δ j * Δ j = Δ j := fun j ↦ by
    have hle : j.castSucc ≤ j.succ := Fin.le_def.mpr (Nat.le_succ j.val)
    rcases hmul_le hle with ⟨h1, h2⟩
    refine ⟨by dsimp only [Δ]; rw [map_sub, (hspec _).1, (hspec _).1], ?_⟩
    dsimp only [Δ]
    rw [mul_sub, sub_mul, sub_mul, (hspec _).2, h1, h2, (hspec _).2]; abel
  have hΔ_orth : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Δ j₁ * Δ j₂ = 0 := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : j₁.castSucc ≤ j₂.castSucc := Fin.le_def.mpr (Nat.le_of_lt hlt)
      have hle2 : j₁.succ ≤ j₂.castSucc := Fin.le_def.mpr hlt
      have hle3 : j₁.castSucc ≤ j₂.succ := Fin.le_def.mpr (Nat.le_of_lt (Nat.lt_succ_of_lt hlt))
      have hle4 : j₁.succ ≤ j₂.succ := Fin.le_def.mpr (Nat.succ_le_succ (Nat.le_of_lt hlt))
      dsimp only [Δ]
      rw [mul_sub, sub_mul, sub_mul, (hmul_le hle1).2, (hmul_le hle2).2,
        (hmul_le hle3).2, (hmul_le hle4).2]; abel
    · have hle1 : j₂.castSucc ≤ j₁.castSucc := Fin.le_def.mpr (Nat.le_of_lt hgt)
      have hle2 : j₂.succ ≤ j₁.castSucc := Fin.le_def.mpr hgt
      have hle3 : j₂.castSucc ≤ j₁.succ := Fin.le_def.mpr (Nat.le_of_lt (Nat.lt_succ_of_lt hgt))
      have hle4 : j₂.succ ≤ j₁.succ := Fin.le_def.mpr (Nat.succ_le_succ (Nat.le_of_lt hgt))
      dsimp only [Δ]
      rw [mul_sub, sub_mul, sub_mul, (hmul_le hle1).1, (hmul_le hle2).1,
        (hmul_le hle3).1, (hmul_le hle4).1]; abel
  have hΔ_last : ∀ j : Fin k, Δ j * p (Fin.last k) = 0 ∧ p (Fin.last k) * Δ j = 0 := fun j ↦ by
    have hle1 : j.castSucc ≤ Fin.last k := Fin.le_last _
    have hle2 : j.succ ≤ Fin.last k := Fin.le_last _
    refine ⟨by dsimp only [Δ]; rw [sub_mul, (hmul_le hle1).2, (hmul_le hle2).2, sub_self],
            by dsimp only [Δ]; rw [mul_sub, (hmul_le hle1).1, (hmul_le hle2).1, sub_self]⟩
  have htele : ∀ (m : ℕ) (f : Fin (m + 1) → A.hdgSub),
      (∑ j : Fin m, (f j.castSucc - f j.succ)) + f (Fin.last m) = f 0 := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ihm =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hrec := ihm (fun i ↦ f i.castSucc)
      have hfl : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      have hsum_eq : (∑ i : Fin m, (f i.castSucc.castSucc - f i.castSucc.succ)) =
          ∑ x : Fin m, (f x.castSucc.castSucc - f x.succ.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hsum_eq, hfl]
      have hadd : (∑ x : Fin m, (f x.castSucc.castSucc - f x.succ.castSucc)) +
          (f (Fin.last m).castSucc - f (Fin.last (m + 1))) + f (Fin.last (m + 1)) =
          (∑ x : Fin m, (f x.castSucc.castSucc - f x.succ.castSucc)) +
            f (Fin.last m).castSucc := by abel
      rw [hadd]
      exact hrec
  have hsum : (∑ j : Fin k, Δ j) + p (Fin.last k) = p 0 := htele k p
  have htr : A.hdgTr (p 0) = (∑ j : Fin k, A.hdgTr (Δ j)) + A.hdgTr (p (Fin.last k)) := by
    rw [← hsum, map_add, map_sum]
  have hnn : ∀ j : Fin k, 0 ≤ A.hdgTr (Δ j) := fun j ↦ by
    have h := A.starInner_nonneg (Δ j)
    change 0 ≤ A.hdgTr (A.hdgStar (Δ j) * Δ j) at h
    rwa [(hΔ_idemp j).1, (hΔ_idemp j).2] at h
  exact ⟨hΔ_idemp, hΔ_orth, hΔ_last, hsum, htr, hnn⟩

/-- **2-LAYER ALGEBRAICITY vs. CONIVEAU-1 PHANTOM DECOMPOSITION
(`algebraic_coniveau_phantom_threeWay_split`)**:
For nested `I_alg ≤ A.rightIdeal ≤ Hdg`, with `e_alg := rightIdealProj I_alg`,
`e_ind := e_con - e_alg` (sub-dimension induction defect), and `e_Ph := 1 - e_con` (coniveau-1 phantom):
1. All three are pairwise orthogonal `⋆`-idempotents;
2. `e_alg + e_ind + e_Ph = 1` and `tr(1) = tr(e_alg) + tr(e_ind) + tr(e_Ph)` (`≥ 0`);
3. `e_alg = 1 ↔ e_ind = 0 ∧ e_Ph = 0`;
4. `I_alg = A.rightIdeal ↔ e_ind = 0`! -/
theorem algebraic_coniveau_phantom_threeWay_split
    (I_alg : Submodule ℚ A.hdgSub)
    (hAlg_R : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I_alg → r * a ∈ I_alg)
    (hle : I_alg ≤ A.rightIdeal) :
    let eAlg := A.rightIdealProj I_alg hAlg_R
    let eInd := A.coniveauIdempotent - eAlg
    let ePh := A.phantomIdempotent
    (A.hdgStar eAlg = eAlg ∧ eAlg * eAlg = eAlg) ∧
    (A.hdgStar eInd = eInd ∧ eInd * eInd = eInd) ∧
    (eAlg * eInd = 0 ∧ eInd * eAlg = 0 ∧ eAlg * ePh = 0 ∧ eInd * ePh = 0) ∧
    eAlg + eInd + ePh = 1 ∧
    A.hdgTr 1 = A.hdgTr eAlg + A.hdgTr eInd + A.hdgTr ePh ∧
    (0 ≤ A.hdgTr eAlg ∧ 0 ≤ A.hdgTr eInd ∧ 0 ≤ A.hdgTr ePh) ∧
    (eAlg = 1 ↔ eInd = 0 ∧ ePh = 0) ∧
    (I_alg = A.rightIdeal ↔ eInd = 0) := by
  intro eAlg eInd ePh
  have hsA := A.rightIdealProj_spec I_alg hAlg_R
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, hc_star⟩, ⟨hp_sq, hc_sq, hpc, hcp⟩, _, _, _⟩
  have hsum_cp := A.coniveauIdempotent_add_phantomIdempotent
  have hord := A.rightIdeal_proj_order_iff I_alg A.rightIdeal hAlg_R A.rightIdeal_mul_right
  have hac : eAlg * A.coniveauIdempotent = eAlg := hord.1.mp hle
  have hca : A.coniveauIdempotent * eAlg = eAlg := hord.2.1.mp hle
  have heInd_star : A.hdgStar eInd = eInd := by
    dsimp only [eInd]; rw [map_sub, hc_star, hsA.1]
  have heInd_sq : eInd * eInd = eInd := by
    dsimp only [eInd]; rw [mul_sub, sub_mul, sub_mul, hc_sq, hac, hca, hsA.2.1]; abel
  have hai : eAlg * eInd = 0 := by dsimp only [eInd]; rw [mul_sub, hac, hsA.2.1, sub_self]
  have hia : eInd * eAlg = 0 := by dsimp only [eInd]; rw [sub_mul, hca, hsA.2.1, sub_self]
  have hap : eAlg * ePh = 0 := by rw [← hac, mul_assoc, hcp, mul_zero]
  have hip : eInd * ePh = 0 := by dsimp only [eInd]; rw [sub_mul, hcp, hap, sub_self]
  have htot : eAlg + eInd + ePh = 1 := by
    dsimp only [eInd, ePh]; rw [add_sub_cancel]; exact hsum_cp
  have htr : A.hdgTr 1 = A.hdgTr eAlg + A.hdgTr eInd + A.hdgTr ePh := by
    rw [← htot, map_add, map_add]
  have hnnA : 0 ≤ A.hdgTr eAlg := by
    have h := A.starInner_nonneg eAlg
    change 0 ≤ A.hdgTr (A.hdgStar eAlg * eAlg) at h; rwa [hsA.1, hsA.2.1] at h
  have hnnI : 0 ≤ A.hdgTr eInd := by
    have h := A.starInner_nonneg eInd
    change 0 ≤ A.hdgTr (A.hdgStar eInd * eInd) at h; rwa [heInd_star, heInd_sq] at h
  have hnnP : 0 ≤ A.hdgTr ePh := by
    have h := A.starInner_nonneg ePh
    change 0 ≤ A.hdgTr (A.hdgStar ePh * ePh) at h; rwa [hp_star, hp_sq] at h
  have h1_iff : eAlg = 1 ↔ eInd = 0 ∧ ePh = 0 := by
    constructor
    · intro h1
      have htr0 : A.hdgTr eInd + A.hdgTr ePh = 0 := by
        rw [h1] at htr; linarith
      have htrI0 : A.hdgTr eInd = 0 := by linarith
      have htrP0 : A.hdgTr ePh = 0 := by linarith
      have hI0 : eInd = 0 := (A.starInner_self_eq_zero_iff eInd).mp (by
        change A.hdgTr (A.hdgStar eInd * eInd) = 0; rwa [heInd_star, heInd_sq])
      have hP0 : ePh = 0 := (A.starInner_self_eq_zero_iff ePh).mp (by
        change A.hdgTr (A.hdgStar ePh * ePh) = 0; rwa [hp_star, hp_sq])
      exact ⟨hI0, hP0⟩
    · rintro ⟨hI0, hP0⟩
      rw [hI0, hP0, add_zero, add_zero] at htot
      exact htot
  have heq_iff : I_alg = A.rightIdeal ↔ eInd = 0 := by
    constructor
    · intro heq
      have he_eq : eAlg = A.coniveauIdempotent := by
        refine (A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right).2.2.2.2.2.2
          eAlg hsA.1 hsA.2.1 ?_
        intro x; rw [← heq]; exact hsA.2.2.2.2.1 x
      dsimp only [eInd]; rw [he_eq, sub_self]
    · intro hI0
      have he_eq : eAlg = A.coniveauIdempotent := (sub_eq_zero.mp hI0).symm
      apply le_antisymm hle
      intro x hx
      obtain ⟨a, rfl⟩ := (A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right).2.2.2.2.1 x
        |>.mp hx
      refine (hsA.2.2.2.2.1 _).mpr ⟨a, ?_⟩
      change A.coniveauIdempotent * a = eAlg * a
      rw [he_eq]
  exact ⟨⟨hsA.1, hsA.2.1⟩, ⟨heInd_star, heInd_sq⟩, ⟨hai, hia, hap, hip⟩, htot, htr,
    ⟨hnnA, hnnI, hnnP⟩, h1_iff, heq_iff⟩

end ConiveauSpectralTower

end ConiveauStarAlgebra

-- === SECTION 4: 2-Layer Geometric Defect Decomposition on 4-Folds and 6-Folds ===

section GeometricTwoLayerDefect

/-- Converts an element of `geometricConiveauStarAlgebra e` into an actual operator in `End_ℚ(V)`. -/
def geomEndOf {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (f : (geometricConiveauStarAlgebra (m := m) e).hdgSub) :
    Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) :=
  f.val

/-- The **coniveau-1 algebraic right ideal** in `geometricConiveauStarAlgebra e`:
`I_conAlg(e) := {f ∈ R(e) | ∀ v, (f v).val ∈ Alg^m(X)}` (`I_conAlg ≤ R` unconditionally!). -/
def primConiveauAlgRightIdeal {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ (geometricConiveauStarAlgebra (m := m) e).hdgSub where
  carrier := {f | f ∈ (geometricConiveauStarAlgebra (m := m) e).rightIdeal ∧
    ∀ v : primitiveMiddleHodgeSubspace (m := m) e,
      (geomEndOf (m := m) e f v).val ∈ canonicalAlgebraicClasses (2 * m) toSpecX m}
  add_mem' {_ _} hf hg :=
    ⟨Submodule.add_mem _ hf.1 hg.1, fun v ↦ Submodule.add_mem _ (hf.2 v) (hg.2 v)⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  smul_mem' q {_} hf :=
    ⟨Submodule.smul_mem _ q hf.1, fun v ↦ Submodule.smul_mem _ q (hf.2 v)⟩

lemma primConiveauAlgRightIdeal_mul_right {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    {f : (geometricConiveauStarAlgebra (m := m) e).hdgSub}
    (g : (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hf : f ∈ primConiveauAlgRightIdeal (m := m) e) :
    f * g ∈ primConiveauAlgRightIdeal (m := m) e :=
  ⟨(geometricConiveauStarAlgebra (m := m) e).rightIdeal_mul_right g hf.1,
   fun v ↦ hf.2 (geomEndOf (m := m) e g v)⟩

lemma primConiveauAlgRightIdeal_le_rightIdeal {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    primConiveauAlgRightIdeal (m := m) e ≤
      (geometricConiveauStarAlgebra (m := m) e).rightIdeal :=
  fun _ hf ↦ hf.1

/-- **UNCONDITIONAL `e_ind = 0` THEOREM ON 4-FOLDS (`geometric_twoLayer_fourfold_ind_eq_zero`)**:
For **EVERY** smooth projective 4-fold `X⁴` and embedding `e`, since `I_conAlg(e) = R(e)` holds
unconditionally, the sub-dimension induction defect is **identically zero** (`e_ind = 0`, `e_alg = e_con`,
`e_alg + e_Ph = 1`): on 4-folds, the sole open obstruction is `e_Ph` (the coniveau-1 phantom)! -/
theorem geometric_twoLayer_fourfold_ind_eq_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [hsm : SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    let _ : SmoothOfRelativeDimension (2 * 2) toSpecX := hsm
    let A := geometricConiveauStarAlgebra (m := 2) e
    let I_alg := primConiveauAlgRightIdeal (m := 2) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
    let eInd := A.coniveauIdempotent - eAlg
    I_alg = A.rightIdeal ∧
    eInd = 0 ∧
    eAlg = A.coniveauIdempotent ∧
    eAlg + A.phantomIdempotent = 1 := by
  intro _ A I_alg eAlg eInd
  have hEq : I_alg = A.rightIdeal := by
    apply le_antisymm (primConiveauAlgRightIdeal_le_rightIdeal (m := 2) e)
    intro f hf
    refine ⟨hf, fun v ↦ ?_⟩
    have hcon_mem :
        (geomEndOf (m := 2) e f v).val ∈ smoothConiveauSubspace 1 (2 * 2) 2 toSpecX := by
      have h1 : geomEndOf (m := 2) e f v ∈ coniveauOnePrimitiveHodge (m := 2) e := hf v
      rw [smoothConiveauSubspace_one_middle_eq (m := 2) toSpecX]
      exact h1
    have hhdg : (geomEndOf (m := 2) e f v).val ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * 2)
          (toSpecC := toSpecX) 2).hodgeClasses := (geomEndOf (m := 2) e f v).prop.2
    exact hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := 1) (d := 2 * 2) (p := 2) toSpecX
      (fun Y d_Y toSpecY _ _ hdrop hcod hpd ↦ by
        have hq : 2 - (2 * 2 - d_Y) = 0 ∨ 2 - (2 * 2 - d_Y) = 1 := by omega
        rcases hq with h0 | h1
        · rw [h0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
        · rw [h1]; exact clay_lefschetz_one_one_unconditional d_Y toSpecY)
      hhdg hcon_mem
  have hsplit := A.algebraic_coniveau_phantom_threeWay_split I_alg
    (primConiveauAlgRightIdeal_mul_right (m := 2) e)
    (primConiveauAlgRightIdeal_le_rightIdeal (m := 2) e)
  have hInd0 : eInd = 0 := hsplit.2.2.2.2.2.2.2.mp hEq
  have heAlg_eq : eAlg = A.coniveauIdempotent := (sub_eq_zero.mp hInd0).symm
  have hsum : eAlg + A.phantomIdempotent = 1 := by
    rw [heAlg_eq]; exact A.coniveauIdempotent_add_phantomIdempotent
  exact ⟨hEq, hInd0, heAlg_eq, hsum⟩

/-- **CONIVEAU-1 + CLAY-HODGE TWO-LAYER COLLAPSE IN ALL EVEN DIMENSIONS
(`geometric_twoLayer_eq_zero_of_coniveauOne_and_clayAt`)**:
For any `2m`-fold `X^{2m}`, if `N¹_sm H^{2m}(X) = ⊤`, then `e_Ph = 0`, `e_alg + e_ind = 1`, and
`SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m → e_ind = 0 ∧ e_alg = 1`! -/
theorem geometric_twoLayer_eq_zero_of_coniveauOne_and_clayAt {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (hcon : smoothConiveauSubspace 1 (2 * m) m toSpecX = ⊤) :
    let A := geometricConiveauStarAlgebra (m := m) e
    let I_alg := primConiveauAlgRightIdeal (m := m) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := m) e)
    let eInd := A.coniveauIdempotent - eAlg
    A.phantomIdempotent = 0 ∧
    eAlg + eInd = 1 ∧
    (SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m → eInd = 0 ∧ eAlg = 1) := by
  intro A I_alg eAlg eInd
  have h0 := geometric_defectAlgebra_zero_of_coniveauOne_eq_top (m := m) e hcon
  have hePh0 : A.phantomIdempotent = 0 := h0.1
  have hsplit := A.algebraic_coniveau_phantom_threeWay_split I_alg
    (primConiveauAlgRightIdeal_mul_right (m := m) e)
    (primConiveauAlgRightIdeal_le_rightIdeal (m := m) e)
  have hsum : eAlg + eInd = 1 := by
    have h := hsplit.2.2.2.1
    rwa [hePh0, add_zero] at h
  refine ⟨hePh0, hsum, fun hClay ↦ ?_⟩
  have hEq : I_alg = A.rightIdeal := by
    apply le_antisymm (primConiveauAlgRightIdeal_le_rightIdeal (m := m) e)
    intro f hf
    exact ⟨hf, fun v ↦ hClay (geomEndOf (m := m) e f v).val (geomEndOf (m := m) e f v).prop.2⟩
  have hInd0 : eInd = 0 := hsplit.2.2.2.2.2.2.2.mp hEq
  have heAlg1 : eAlg = 1 := hsplit.2.2.2.2.2.2.1.mpr ⟨hInd0, hePh0⟩
  exact ⟨hInd0, heAlg1⟩

/-- **6-FOLD `B⁵ × ℙ¹` TWO-LAYER DEFECT CONTRAST
(`geometric_twoLayer_sixfold_prod_projLine_ind_zero`)**:
For every 5-fold `B⁵`, on the 6-fold `W⁶ := B⁵ × ℙ¹`:
1. The coniveau-1 phantom is **UNCONDITIONALLY ZERO** (`e_Ph = 0`, `e_alg + e_ind = 1`);
2. Whenever `W⁶` satisfies middle codimension-3 Clay Hodge (in particular, whenever all 5-folds
   satisfy codimension-2 Clay Hodge!), the second layer also collapses: `e_ind = 0` and `e_alg = 1`! -/
theorem geometric_twoLayer_sixfold_prod_projLine_ind_zero {B : Scheme.{u}}
    (toSpecB : B ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 5 toSpecB] [IsProjectiveOverSpecC toSpecB]
    (e : ProjectiveEmbedding (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))) :
    let toSpecW := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
    let _ : SmoothOfRelativeDimension (2 * 3) toSpecW :=
      (inferInstance : SmoothOfRelativeDimension 6 toSpecW)
    let A := geometricConiveauStarAlgebra (m := 3) e
    let I_alg := primConiveauAlgRightIdeal (m := 3) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 3) e)
    let eInd := A.coniveauIdempotent - eAlg
    A.phantomIdempotent = 0 ∧
    eAlg + eInd = 1 ∧
    (SatisfiesClayHodgeConjectureAt (2 * 3) toSpecW 3 → eInd = 0 ∧ eAlg = 1) ∧
    ((∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY],
        SatisfiesClayHodgeConjectureAt 5 toSpecY 2) → eInd = 0 ∧ eAlg = 1) := by
  intro toSpecW _ A I_alg eAlg eInd
  have hcon : smoothConiveauSubspace 1 (2 * 3) 3 toSpecW = ⊤ := by
    let _ : SmoothOfRelativeDimension (2 * 2 + 1) toSpecB :=
      (inferInstance : SmoothOfRelativeDimension 5 toSpecB)
    exact prod_projLine_coniveauOne_eq_top (m := 2) toSpecB
  have h := geometric_twoLayer_eq_zero_of_coniveauOne_and_clayAt (m := 3) e hcon
  refine ⟨h.1, h.2.1, h.2.2, fun hFive ↦ ?_⟩
  exact h.2.2 ((prod_projLine_sixfold_hodge_equiv_fivefold.mpr hFive) B toSpecB)

end GeometricTwoLayerDefect

end HodgeConjecture.DefectAlgebra
