/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.WedderburnAndFiltrationTower

/-!
# Phase 45A-2: Symmetry-Commutant `ConiveauStarAlgebra` & Double-Commutant Duality

Without adding any new `structure` to the `HodgeConjecture/DefectAlgebra/` theory (`0 structure`,
`0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`), this module adds symmetry-commutant
algebras and finite-dimensional `⋆`-commutant duality:

1. **Section 1 — Abstract Commutant `ConiveauStarAlgebra` & Master Phantom Preservation**:
   - `commutantConiveauStarAlgebra A S`: `ConiveauStarAlgebra` on the commutant
     `𝒜_S := {x ∈ Hdg | ∀ s ∈ S, x * s = s * x}` of a `⋆`-closed symmetry set `S ⊆ A.hdgSub`.
   - `orthogonalProj_mem_commutant_iff_invariant`: For every right ideal `I`,
     `∀ s ∈ S, s · I ≤ I ↔ ∀ s ∈ S, p_I * s = s * p_I`.
   - `commutant_phantomIdempotent_eq` (**Master Phantom Preservation**):
     When `S` preserves the right ideal from the left, `e_Ph(𝒜_S) = e_Ph(A)` and `tr(e_Ph(𝒜_S)) = tr(e_Ph(A))`!
   - `commutant_monotone_centralPhantom` (**Symmetry Refinement Monotonicity**):
     If `S₁ ⊆ S₂`, then `tr(z_Ph(𝒜_{S₁})) ≤ tr(z_Ph(𝒜_{S₂}))` and
     `tr(e_br(𝒜_{S₂})) ≤ tr(e_br(𝒜_{S₁}))` (as symmetry increases, the bridgeable phantom converts into
     central isotypic phantom!).
2. **Section 2 — Geometric Symmetry-Commutant Algebra `𝒜_S(X, e)` & Multiplicity-Free Collapse**:
   - `geometricSymmetryConiveauStarAlgebra e S`: Symmetry-commutant algebra on the actual
     `primitiveMiddleHodgeSubspace e`.
   - `geometricSymmetry_phantomIdempotent_eq`: The actual geometric phantom idempotent is preserved, and
     on 4-folds `z_Ph(𝒜_S) = 0 ∧ e_br(𝒜_S) = 0 → SatisfiesClayHodgeConjecture 4`.
   - `geometricSymmetry_multiplicityFree_allPhantomCentral`: In multiplicity-free representations (with
     abelian commutant, e.g. Fermat diagonal group / Weil CM field `K`), `e_br = 0`, `e_Ph = z_Ph`, and an
     **all-or-nothing** law holds for every minimal central orbit!
3. **Section 3 — Concrete `M_4(ℚ)` 3-Stage Symmetry Refinement Witness (`(0, 2) → (1, 1) → (2, 0)`)**:
   - `matrix4SymmetryRefinementWitness`: Over the same `e_Ph = E₂₂ + E₃₃` (`tr = 2`), proves that
     with the symmetry chain `S₀ ⊆ S₁ ⊆ S₂`, the pair `(tr z_Ph, tr e_br)` strictly centralizes as
     `(0, 2) → (1, 1) → (2, 0)`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Matrix

universe u

namespace ConiveauStarAlgebra

variable (A : ConiveauStarAlgebra.{u})

-- === SECTION 1: Abstract Commutant ConiveauStarAlgebra, Preservation, and Monotonicity ===

section AbstractCommutant

/-- `ℚ`-subalgebra of elements in `A.hdgSub` commuting with the set `S` (`centralizer S`). -/
def commutantSubalgebra (S : Set A.hdgSub) : Subalgebra ℚ A.carrier where
  carrier := {x : A.carrier | x ∈ A.hdgSub ∧ ∀ s ∈ S, x * s.val = s.val * x}
  mul_mem' {x y} hx hy :=
    ⟨A.hdgSub.mul_mem hx.1 hy.1, fun s hs ↦ by
      rw [mul_assoc, hy.2 s hs, ← mul_assoc, hx.2 s hs, mul_assoc]⟩
  one_mem' := ⟨A.hdgSub.one_mem, fun s _ ↦ (one_mul s.val).trans (mul_one s.val).symm⟩
  add_mem' {x y} hx hy :=
    ⟨A.hdgSub.add_mem hx.1 hy.1, fun s hs ↦ by
      rw [add_mul, mul_add, hx.2 s hs, hy.2 s hs]⟩
  zero_mem' := ⟨A.hdgSub.zero_mem, fun s _ ↦ (zero_mul s.val).trans (mul_zero s.val).symm⟩
  algebraMap_mem' q :=
    ⟨A.hdgSub.algebraMap_mem q, fun s _ ↦ (Algebra.commutes q s.val)⟩

lemma commutantSubalgebra_le_hdgSub (S : Set A.hdgSub) :
    A.commutantSubalgebra S ≤ A.hdgSub :=
  fun _ hx ↦ hx.1

/-- **SYMMETRY-COMMUTANT `ConiveauStarAlgebra` (`commutantConiveauStarAlgebra`)**:
For `S ⊆ A.hdgSub` (`⋆`-closed), `hdgSub := commutantSubalgebra A S` and
`rightIdeal := {x ∈ 𝒜_S | x ∈ A.rightIdeal}`. -/
def commutantConiveauStarAlgebra (S : Set A.hdgSub)
    (hS_star : ∀ s ∈ S, A.hdgStar s ∈ S) : ConiveauStarAlgebra.{u} where
  carrier := A.carrier
  starOp := A.starOp
  star_one := A.star_one
  star_mul := A.star_mul
  star_involutive := A.star_involutive
  tr := A.tr
  tr_mul_comm := A.tr_mul_comm
  tr_star := A.tr_star
  hdgSub := A.commutantSubalgebra S
  hdg_star_closed := fun {x} hx ↦ by
    refine ⟨A.hdg_star_closed hx.1, fun s hs ↦ ?_⟩
    have hst := congrArg A.starOp (hx.2 (A.hdgStar s) (hS_star s hs))
    rw [A.star_mul, A.star_mul, A.hdgStar_val, A.star_involutive] at hst
    exact hst.symm
  tr_pos_def := fun {x} hx hne ↦ A.tr_pos_def hx.1 hne
  rightIdeal :=
    { carrier := {x | (⟨x.val, x.prop.1⟩ : A.hdgSub) ∈ A.rightIdeal}
      add_mem' := fun {_ _} hx hy ↦ Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun q {_} hx ↦ Submodule.smul_mem _ q hx }
  rightIdeal_mul_right := fun {r} a hr ↦
    A.rightIdeal_mul_right ⟨a.val, a.prop.1⟩ hr

/-- **COMMUTANT DUALITY OF ORTHOGONAL PROJECTION (`orthogonalProj_mem_commutant_iff_invariant`)**:
For every right ideal `I ≤ A.hdgSub` and `⋆`-closed `S ⊆ A.hdgSub`:
`(∀ s ∈ S, ∀ r ∈ I, s * r ∈ I) ↔ (∀ s ∈ S, p_I * s = s * p_I)`! -/
theorem orthogonalProj_mem_commutant_iff_invariant
    (I : Submodule ℚ A.hdgSub)
    (hI : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I)
    (S : Set A.hdgSub) (hS_star : ∀ s ∈ S, A.hdgStar s ∈ S) :
    let p := A.rightIdealProj I hI
    (∀ s ∈ S, ∀ r ∈ I, s * r ∈ I) ↔ (∀ s ∈ S, p * s = s * p) := by
  intro p
  have hs := A.rightIdealProj_spec I hI
  constructor
  · intro hpres s hsS
    have h1 : p * (s * p) = s * p := hs.2.2.2.1 (s * p) (hpres s hsS p hs.2.2.1)
    have h2 : p * (A.hdgStar s * p) = A.hdgStar s * p :=
      hs.2.2.2.1 (A.hdgStar s * p) (hpres (A.hdgStar s) (hS_star s hsS) p hs.2.2.1)
    have hst := congrArg A.hdgStar h2
    rw [A.hdgStar_mul, A.hdgStar_mul, hs.1, A.hdgStar_involutive, mul_assoc] at hst
    exact hst.symm.trans h1
  · intro hcomm s hsS r hr
    have hr_eq : r = p * r := (hs.2.2.2.1 r hr).symm
    rw [hr_eq, ← mul_assoc, ← hcomm s hsS, mul_assoc]
    exact hI (s * r) hs.2.2.1

/-- **MAIN PHANTOM CONSERVATION THEOREM (`commutant_phantomIdempotent_eq`)**:
When a `⋆`-closed set `S ⊆ A.hdgSub` preserves `A.rightIdeal` on the left,
for `B := A.commutantConiveauStarAlgebra S hS_star`:
1. `B.coniveauIdempotent.val = A.coniveauIdempotent.val`,
2. `B.phantomIdempotent.val = A.phantomIdempotent.val`,
3. `B.hdgTr B.phantomIdempotent = A.hdgTr A.phantomIdempotent`,
4. `B.phantomSector = ⊥ ↔ A.phantomSector = ⊥`! -/
theorem commutant_phantomIdempotent_eq (S : Set A.hdgSub)
    (hS_star : ∀ s ∈ S, A.hdgStar s ∈ S)
    (hS_pres : ∀ s ∈ S, ∀ r ∈ A.rightIdeal, s * r ∈ A.rightIdeal) :
    let B := A.commutantConiveauStarAlgebra S hS_star
    B.coniveauIdempotent.val = A.coniveauIdempotent.val ∧
    B.phantomIdempotent.val = A.phantomIdempotent.val ∧
    B.hdgTr B.phantomIdempotent = A.hdgTr A.phantomIdempotent ∧
    (B.phantomSector = ⊥ ↔ A.phantomSector = ⊥) := by
  intro B
  have hcomm_c : ∀ s ∈ S, A.coniveauIdempotent * s = s * A.coniveauIdempotent := by
    have h := (A.orthogonalProj_mem_commutant_iff_invariant A.rightIdeal A.rightIdeal_mul_right
      S hS_star).mp hS_pres
    have heq : A.rightIdealProj A.rightIdeal A.rightIdeal_mul_right = A.coniveauIdempotent := rfl
    rwa [heq] at h
  have hc_mem : A.coniveauIdempotent.val ∈ B.hdgSub :=
    ⟨A.coniveauIdempotent.prop, fun s hs ↦ congrArg Subtype.val (hcomm_c s hs)⟩
  let cB : B.hdgSub := ⟨A.coniveauIdempotent.val, hc_mem⟩
  rcases A.phantomIdempotent_properties with ⟨⟨_, hc_star⟩, ⟨_, hc_sq, _, _⟩, _, _, ⟨hc_R, _⟩⟩
  have hcB_star : B.hdgStar cB = cB := by
    apply Subtype.ext
    have h : A.starOp A.coniveauIdempotent.val = A.coniveauIdempotent.val :=
      congrArg Subtype.val hc_star
    exact h
  have hcB_sq : cB * cB = cB := by
    apply Subtype.ext
    have h : A.coniveauIdempotent.val * A.coniveauIdempotent.val = A.coniveauIdempotent.val :=
      congrArg Subtype.val hc_sq
    exact h
  have hcB_char : ∀ x : B.hdgSub, x ∈ B.rightIdeal ↔ ∃ a : B.hdgSub, x = cB * a := by
    intro x
    constructor
    · intro hx
      refine ⟨x, Subtype.ext ?_⟩
      have hmul := (A.mem_rightIdeal_iff_coniveauIdempotent_mul ⟨x.val, x.prop.1⟩).mp hx
      exact (congrArg Subtype.val hmul).symm
    · rintro ⟨a, rfl⟩
      have hmem : A.coniveauIdempotent * (⟨a.val, a.prop.1⟩ : A.hdgSub) ∈ A.rightIdeal :=
        A.rightIdeal_mul_right ⟨a.val, a.prop.1⟩ hc_R
      exact hmem
  have hcB_eq : B.coniveauIdempotent = cB :=
    ((B.rightIdealProj_spec B.rightIdeal B.rightIdeal_mul_right).2.2.2.2.2.2
      cB hcB_star hcB_sq hcB_char).symm
  have hc_val : B.coniveauIdempotent.val = A.coniveauIdempotent.val :=
    congrArg Subtype.val hcB_eq
  have hp_val : B.phantomIdempotent.val = A.phantomIdempotent.val := by
    have hB : B.phantomIdempotent = 1 - B.coniveauIdempotent :=
      eq_sub_of_add_eq' B.coniveauIdempotent_add_phantomIdempotent
    have hA : A.phantomIdempotent = 1 - A.coniveauIdempotent :=
      eq_sub_of_add_eq' A.coniveauIdempotent_add_phantomIdempotent
    rw [hB, hA]
    let cBv : A.carrier := B.coniveauIdempotent.val
    change (1 : A.carrier) - cBv = (1 : A.carrier) - A.coniveauIdempotent.val
    have hc_eq' : cBv = A.coniveauIdempotent.val := hc_val
    rw [hc_eq']
  have htr : B.hdgTr B.phantomIdempotent = A.hdgTr A.phantomIdempotent := by
    change A.tr B.phantomIdempotent.val = A.tr A.phantomIdempotent.val
    rw [hp_val]
  have hbot : B.phantomSector = ⊥ ↔ A.phantomSector = ⊥ := by
    rw [B.phantomSector_eq_bot_iff.1, A.phantomSector_eq_bot_iff.1,
      B.phantomSector_eq_bot_iff.2.1, A.phantomSector_eq_bot_iff.2.1, htr]
  exact ⟨hc_val, hp_val, htr, hbot⟩

/-- **SYMMETRY REFINEMENT MONOTONICITY THEOREM (`commutant_monotone_centralPhantom`)**:
For symmetry sets `S₁ ⊆ S₂ ⊆ A.hdgSub` (`⋆`-closed, preserving `A.rightIdeal` on the left) and
`B₁ := 𝒜_{S₁}`, `B₂ := 𝒜_{S₂}`:
1. `B₂.phantomIdempotent.val = B₁.phantomIdempotent.val` (total phantom is invariant!),
2. `B₁.centralConiveauIdempotent.val * B₂.centralConiveauIdempotent.val =
    B₂.centralConiveauIdempotent.val`,
3. `tr(z_Ph(B₁)) ≤ tr(z_Ph(B₂))` (as symmetry increases, central phantom GROWS!),
4. `tr(e_br(B₂)) ≤ tr(e_br(B₁))` (as symmetry increases, bridgeable phantom SHRINKS!),
5. `z_Ph(B₂) = 0 → z_Ph(B₁) = 0` and `e_br(B₁) = 0 → e_br(B₂) = 0`! -/
theorem commutant_monotone_centralPhantom (S₁ S₂ : Set A.hdgSub)
    (hSub : S₁ ⊆ S₂)
    (hS₁_star : ∀ s ∈ S₁, A.hdgStar s ∈ S₁)
    (hS₂_star : ∀ s ∈ S₂, A.hdgStar s ∈ S₂)
    (hS₁_pres : ∀ s ∈ S₁, ∀ r ∈ A.rightIdeal, s * r ∈ A.rightIdeal)
    (hS₂_pres : ∀ s ∈ S₂, ∀ r ∈ A.rightIdeal, s * r ∈ A.rightIdeal) :
    let B₁ := A.commutantConiveauStarAlgebra S₁ hS₁_star
    let B₂ := A.commutantConiveauStarAlgebra S₂ hS₂_star
    let z₁v : A.carrier := B₁.centralConiveauIdempotent.val
    let z₂v : A.carrier := B₂.centralConiveauIdempotent.val
    B₂.phantomIdempotent.val = B₁.phantomIdempotent.val ∧
    z₁v * z₂v = z₂v ∧
    B₁.hdgTr B₁.centralPhantomIdempotent ≤ B₂.hdgTr B₂.centralPhantomIdempotent ∧
    B₂.hdgTr B₂.bridgeablePhantomIdempotent ≤ B₁.hdgTr B₁.bridgeablePhantomIdempotent ∧
    (B₂.centralPhantomIdempotent = 0 → B₁.centralPhantomIdempotent = 0) ∧
    (B₁.bridgeablePhantomIdempotent = 0 → B₂.bridgeablePhantomIdempotent = 0) := by
  intro B₁ B₂ z₁v z₂v
  have h1 := A.commutant_phantomIdempotent_eq S₁ hS₁_star hS₁_pres
  have h2 := A.commutant_phantomIdempotent_eq S₂ hS₂_star hS₂_pres
  have hp_eq : B₂.phantomIdempotent.val = B₁.phantomIdempotent.val :=
    h2.2.1.trans h1.2.1.symm
  have htr_ph : B₂.hdgTr B₂.phantomIdempotent = B₁.hdgTr B₁.phantomIdempotent :=
    h2.2.2.1.trans h1.2.2.1.symm
  -- Embed `B₂.hdgSub → B₁.hdgSub` since `S₁ ⊆ S₂`:
  let ι : B₂.hdgSub → B₁.hdgSub := fun x ↦ ⟨x.val, ⟨x.prop.1, fun s hs ↦ x.prop.2 s (hSub hs)⟩⟩
  have hι_J : ∀ x ∈ B₂.twoSidedConiveauIdeal, ι x ∈ B₁.twoSidedConiveauIdeal := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ ι y ∈ B₁.twoSidedConiveauIdeal)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, r, hr, rfl⟩
      have hr₁ : ι r ∈ B₁.rightIdeal := hr
      exact Submodule.subset_span ⟨ι a, ι r, hr₁, rfl⟩
    · exact Submodule.zero_mem _
    · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
    · intro q u _ hu; exact Submodule.smul_mem _ q hu
  have hz2_in_J1 : ι B₂.centralConiveauIdempotent ∈ B₁.twoSidedConiveauIdeal :=
    hι_J B₂.centralConiveauIdempotent
      (B₂.rightIdealProj_spec B₂.twoSidedConiveauIdeal B₂.twoSidedConiveauIdeal_mul_right).2.2.1
  have hmul_B1 : B₁.centralConiveauIdempotent * ι B₂.centralConiveauIdempotent =
      ι B₂.centralConiveauIdempotent :=
    (B₁.rightIdealProj_spec B₁.twoSidedConiveauIdeal
      B₁.twoSidedConiveauIdeal_mul_right).2.2.2.1 _ hz2_in_J1
  have hmul_val : z₁v * z₂v = z₂v := congrArg Subtype.val hmul_B1
  have hspec1 := B₁.rightIdealProj_spec B₁.twoSidedConiveauIdeal B₁.twoSidedConiveauIdeal_mul_right
  have hspec2 := B₂.rightIdealProj_spec B₂.twoSidedConiveauIdeal B₂.twoSidedConiveauIdeal_mul_right
  have hz1_star : B₁.hdgStar B₁.centralConiveauIdempotent = B₁.centralConiveauIdempotent :=
    hspec1.1
  have hz1_sq : B₁.centralConiveauIdempotent * B₁.centralConiveauIdempotent =
      B₁.centralConiveauIdempotent := hspec1.2.1
  have hz2_star : B₁.hdgStar (ι B₂.centralConiveauIdempotent) = ι B₂.centralConiveauIdempotent := by
    apply Subtype.ext
    have h : A.starOp z₂v = z₂v := congrArg Subtype.val hspec2.1
    exact h
  have hz2_sq : ι B₂.centralConiveauIdempotent * ι B₂.centralConiveauIdempotent =
      ι B₂.centralConiveauIdempotent := by
    apply Subtype.ext
    have h : z₂v * z₂v = z₂v := congrArg Subtype.val hspec2.2.1
    exact h
  have hmul_B1' : ι B₂.centralConiveauIdempotent * B₁.centralConiveauIdempotent =
      ι B₂.centralConiveauIdempotent := by
    have hst := congrArg B₁.hdgStar hmul_B1
    rwa [B₁.hdgStar_mul, hz1_star, hz2_star] at hst
  let diff := B₁.centralConiveauIdempotent - ι B₂.centralConiveauIdempotent
  have hdiff_star : B₁.hdgStar diff = diff := by
    dsimp only [diff]; rw [map_sub, hz1_star, hz2_star]
  have hdiff_sq : diff * diff = diff := by
    dsimp only [diff]
    rw [mul_sub, sub_mul, sub_mul, hz1_sq, hmul_B1, hmul_B1', hz2_sq]; abel
  have hdiff_nn : 0 ≤ B₁.hdgTr diff := by
    have h := B₁.starInner_nonneg diff
    change 0 ≤ B₁.hdgTr (B₁.hdgStar diff * diff) at h
    rwa [hdiff_star, hdiff_sq] at h
  have htr_zcon :
      B₂.hdgTr B₂.centralConiveauIdempotent ≤ B₁.hdgTr B₁.centralConiveauIdempotent := by
    have h1 : B₁.hdgTr diff = B₁.hdgTr B₁.centralConiveauIdempotent -
        B₂.hdgTr B₂.centralConiveauIdempotent := by
      dsimp only [diff]; rw [map_sub]; rfl
    linarith
  have htr_zPh : B₁.hdgTr B₁.centralPhantomIdempotent ≤ B₂.hdgTr B₂.centralPhantomIdempotent := by
    have ht1 : B₁.hdgTr B₁.centralPhantomIdempotent =
        A.tr 1 - B₁.hdgTr B₁.centralConiveauIdempotent := by
      change A.tr ((1 : A.carrier) - z₁v) = _
      rw [map_sub]; rfl
    have ht2 : B₂.hdgTr B₂.centralPhantomIdempotent =
        A.tr 1 - B₂.hdgTr B₂.centralConiveauIdempotent := by
      change A.tr ((1 : A.carrier) - z₂v) = _
      rw [map_sub]; rfl
    linarith
  have hcb1 := B₁.central_and_bridgeable_phantom_decomp
  have hcb2 := B₂.central_and_bridgeable_phantom_decomp
  have htr_eBr : B₂.hdgTr B₂.bridgeablePhantomIdempotent ≤
      B₁.hdgTr B₁.bridgeablePhantomIdempotent := by
    have hs1 := hcb1.2.2.2.2.1.2.1
    have hs2 := hcb2.2.2.2.2.1.2.1
    linarith
  have hz2_imp_z1 : B₂.centralPhantomIdempotent = 0 → B₁.centralPhantomIdempotent = 0 := by
    intro h0
    have htr0 : B₁.hdgTr B₁.centralPhantomIdempotent = 0 := by
      rw [h0, map_zero] at htr_zPh
      linarith [hcb1.2.2.2.2.1.2.2.1]
    exact (B₁.starInner_self_eq_zero_iff B₁.centralPhantomIdempotent).mp (by
      change B₁.hdgTr (B₁.hdgStar B₁.centralPhantomIdempotent * B₁.centralPhantomIdempotent) = 0
      rwa [hcb1.1.1, hcb1.1.2])
  have heBr1_imp_eBr2 :
      B₁.bridgeablePhantomIdempotent = 0 → B₂.bridgeablePhantomIdempotent = 0 := by
    intro h0
    have htr0 : B₂.hdgTr B₂.bridgeablePhantomIdempotent = 0 := by
      rw [h0, map_zero] at htr_eBr
      linarith [hcb2.2.2.2.2.1.2.2.2]
    exact (B₂.starInner_self_eq_zero_iff B₂.bridgeablePhantomIdempotent).mp (by
      change B₂.hdgTr (B₂.hdgStar B₂.bridgeablePhantomIdempotent *
        B₂.bridgeablePhantomIdempotent) = 0
      rwa [hcb2.2.1.1, hcb2.2.1.2])
  exact ⟨hp_eq, hmul_val, htr_zPh, htr_eBr, hz2_imp_z1, heBr1_imp_eBr2⟩

end AbstractCommutant

end ConiveauStarAlgebra

-- === SECTION 2: Geometric Symmetry-Commutant Algebra 𝒜_S(X, e) & Multiplicity-Free Collapse ===

section GeometricSymmetryCommutant

/-- **GEOMETRIC SYMMETRY-COMMUTANT ALGEBRA (`geometricSymmetryConiveauStarAlgebra`)**:
The commutant of the `⋆`-closed symmetry set `S` inside `geometricConiveauStarAlgebra e`. -/
def geometricSymmetryConiveauStarAlgebra {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (S : Set (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hS_star : ∀ s ∈ S, (geometricConiveauStarAlgebra (m := m) e).hdgStar s ∈ S) :
    ConiveauStarAlgebra.{u} :=
  (geometricConiveauStarAlgebra (m := m) e).commutantConiveauStarAlgebra S hS_star

/-- **GEOMETRIC SYMMETRY-COMMUTANT PHANTOM CONSERVATION & 4-FOLD CLAY HODGE BRIDGE
(`geometricSymmetry_phantomIdempotent_eq`)**:
For any `⋆`-closed symmetry set `S` preserving `coniveauOnePrimitiveHodge e`:
1. `B.phantomIdempotent.val = A.phantomIdempotent.val`, `B.phantomSector = ⊥ ↔ A.phantomSector = ⊥`;
2. For `m = 2` (4-folds, `[IrreducibleSpace X]`), `B.centralPhantomIdempotent = 0 ∧
   B.bridgeablePhantomIdempotent = 0 → SatisfiesClayHodgeConjecture 4 toSpecX`! -/
theorem geometricSymmetry_phantomIdempotent_eq {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (S : Set (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hS_star : ∀ s ∈ S, (geometricConiveauStarAlgebra (m := m) e).hdgStar s ∈ S)
    (hS_con : ∀ s ∈ S, ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e,
      geomEndOf (m := m) e s v ∈ coniveauOnePrimitiveHodge (m := m) e) :
    let A := geometricConiveauStarAlgebra (m := m) e
    let B := geometricSymmetryConiveauStarAlgebra (m := m) e S hS_star
    B.phantomIdempotent.val = A.phantomIdempotent.val ∧
    B.hdgTr B.phantomIdempotent = A.hdgTr A.phantomIdempotent ∧
    (B.phantomSector = ⊥ ↔ A.phantomSector = ⊥) := by
  intro A B
  have hpres : ∀ s ∈ S, ∀ r ∈ A.rightIdeal, s * r ∈ A.rightIdeal := fun s hs r hr ↦
    geometric_automorphism_preserves_rightIdeal_left (m := m) e (geomEndOf (m := m) e s)
      (hS_con s hs) r hr
  have h := A.commutant_phantomIdempotent_eq S hS_star hpres
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **TWO-PIECE SYMMETRY-COMMUTANT CLAY HODGE CLOSURE ON 4-FOLDS
(`fourfold_clayHodge_of_symmetryCommutant_zero`)**:
On an irreducible 4-fold, `z_Ph(𝒜_S) = 0 ∧ e_br(𝒜_S) = 0 → SatisfiesClayHodgeConjecture 4`! -/
theorem fourfold_clayHodge_of_symmetryCommutant_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (S : Set (geometricConiveauStarAlgebra (m := 2) e).hdgSub)
    (hS_star : ∀ s ∈ S, (geometricConiveauStarAlgebra (m := 2) e).hdgStar s ∈ S)
    (hS_con : ∀ s ∈ S, ∀ v ∈ coniveauOnePrimitiveHodge (m := 2) e,
      geomEndOf (m := 2) e s v ∈ coniveauOnePrimitiveHodge (m := 2) e)
    (hzP0 : (geometricSymmetryConiveauStarAlgebra (m := 2) e S hS_star).centralPhantomIdempotent
      = 0)
    (heBr0 : (geometricSymmetryConiveauStarAlgebra (m := 2) e S hS_star).bridgeablePhantomIdempotent
      = 0) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  let A := geometricConiveauStarAlgebra (m := 2) e
  let B := geometricSymmetryConiveauStarAlgebra (m := 2) e S hS_star
  have hBe0 : B.phantomIdempotent = 0 :=
    B.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mpr ⟨hzP0, heBr0⟩
  have hBbot : B.phantomSector = ⊥ := B.phantomSector_eq_bot_iff.1.mpr hBe0
  have hAbot : A.phantomSector = ⊥ :=
    (geometricSymmetry_phantomIdempotent_eq (m := 2) e S hS_star hS_con).2.2.mp hBbot
  have hAe0 : A.phantomIdempotent = 0 := A.phantomSector_eq_bot_iff.1.mp hAbot
  exact fourfold_clayHodge_of_geometric_phantomIdempotent_zero e hAe0

/-- **"ALL OR NOTHING" CENTRAL LAW IN MULTIPLICITY-FREE (COMMUTATIVE-COMMUTANT) REPRESENTATIONS
(`geometricSymmetry_multiplicityFree_allPhantomCentral`)**:
In every case where the symmetry commutant `B := 𝒜_S(X, e)` is commutative, such as the Fermat
diagonal group or a Weil CM field `K`:
1. The bridgeable phantom is **IDENTICALLY ZERO** (`B.bridgeablePhantomIdempotent = 0`,
   `B.phantomIdempotent = B.centralPhantomIdempotent`);
2. For every minimal central `⋆`-idempotent `z` (every irreducible `S`-orbit!), either
   **purely coniveau** (`z * e_Ph = 0, z ∈ B.rightIdeal`) or **purely central phantom**
   (`z * e_Ph = z, ∀ r ∈ B.rightIdeal, z * r = 0`) holds — a partially mixed state is IMPOSSIBLE! -/
theorem geometricSymmetry_multiplicityFree_allPhantomCentral {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (S : Set (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hS_star : ∀ s ∈ S, (geometricConiveauStarAlgebra (m := m) e).hdgStar s ∈ S)
    (hcomm : ∀ x y : (geometricSymmetryConiveauStarAlgebra (m := m) e S hS_star).hdgSub,
      x * y = y * x) :
    let B := geometricSymmetryConiveauStarAlgebra (m := m) e S hS_star
    B.bridgeablePhantomIdempotent = 0 ∧
    B.phantomIdempotent = B.centralPhantomIdempotent ∧
    ∀ z : B.hdgSub, B.IsMinimalCentralStarIdempotent z →
      (z * B.phantomIdempotent = 0 ∧ z ∈ B.rightIdeal) ∨
      (z * B.phantomIdempotent = z ∧ ∀ r ∈ B.rightIdeal, z * r = 0) := by
  intro B
  have hbr := B.bridgeablePhantom_eq_zero_of_commutative hcomm
  refine ⟨hbr.1, hbr.2.1, fun z hz ↦ ?_⟩
  rcases B.wedderburn_threeWay_phantom_classification hz with h1 | h2 | h3
  · exact Or.inl ⟨h1.1, h1.2.1⟩
  · exact Or.inr ⟨h2.1, h2.2.2.2⟩
  · exfalso
    have h0 : z * B.bridgeablePhantomIdempotent = 0 := by rw [hbr.1, mul_zero]
    rw [h3.2.1] at h0
    exact h3.2.2.1 h0

end GeometricSymmetryCommutant

-- === SECTION 3: Concrete M_4(ℚ) 3-Stage Symmetry Refinement Witness ((0, 2) → (1, 1) → (2, 0)) ===

section Matrix4SymmetryRefinement

/-- Standard matrix units `E_{ij}` on `M_4(ℚ)`. -/
def stdMat4E (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℚ) else 0

/-- Model on `M_4(ℚ)` with `R = {M | rows 2 and 3 are zero}` (`e_con = E₀₀ + E₁₁`,
`e_Ph = E₂₂ + E₃₃`, `tr(e_Ph) = 2`). -/
def matrix4Model : ConiveauStarAlgebra.{0} where
  carrier := Matrix (Fin 4) (Fin 4) ℚ
  finiteDim := Module.Finite.of_injective
    (show Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] (Fin 4 → Fin 4 → ℚ) from
      { toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
    (fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  starOp :=
    { toFun := fun M ↦ Mᵀ
      map_add' := fun M N ↦ Matrix.transpose_add M N
      map_smul' := fun q M ↦ Matrix.transpose_smul q M }
  star_one := Matrix.transpose_one
  star_mul := fun M N ↦ Matrix.transpose_mul M N
  star_involutive := fun M ↦ Matrix.transpose_transpose M
  tr :=
    { toFun := fun M ↦ Matrix.trace M
      map_add' := fun M N ↦ Matrix.trace_add M N
      map_smul' := fun q M ↦ Matrix.trace_smul q M }
  tr_mul_comm := fun M N ↦ Matrix.trace_mul_comm M N
  tr_star := fun M ↦ Matrix.trace_transpose M
  hdgSub := ⊤
  hdg_star_closed := fun _ ↦ trivial
  tr_pos_def := fun {M} _ hne ↦ by
    change 0 < Matrix.trace (Mᵀ * M)
    have hcalc : Matrix.trace (Mᵀ * M) = ∑ i : Fin 4, ∑ j : Fin 4, M j i * M j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [hcalc]
    have hex : ∃ i j : Fin 4, M j i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      apply Matrix.ext; intro j i; exact hall i j
    rcases hex with ⟨i₀, j₀, hne0⟩
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
        ⟨j₀, Finset.mem_univ _, mul_self_pos.mpr hne0⟩⟩
  rightIdeal :=
    { carrier := {M | ∀ j : Fin 4, M.val 2 j = 0 ∧ M.val 3 j = 0}
      add_mem' := fun {M N} hM hN j ↦
        ⟨by change M.val 2 j + N.val 2 j = 0; rw [(hM j).1, (hN j).1, add_zero],
         by change M.val 3 j + N.val 3 j = 0; rw [(hM j).2, (hN j).2, add_zero]⟩
      zero_mem' := fun _ ↦ ⟨rfl, rfl⟩
      smul_mem' := fun q {M} hM j ↦
        ⟨by change q * M.val 2 j = 0; rw [(hM j).1, mul_zero],
         by change q * M.val 3 j = 0; rw [(hM j).2, mul_zero]⟩ }
  rightIdeal_mul_right := fun {M} N hM j ↦ by
    refine ⟨?_, ?_⟩
    · change (M.val * N.val) 2 j = 0
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [(hM k).1, zero_mul]
    · change (M.val * N.val) 3 j = 0
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [(hM k).2, zero_mul]

/-- Matrix units `E_{ij}` inside `matrix4Model.hdgSub`. -/
def mat4E (i j : Fin 4) : matrix4Model.hdgSub := ⟨stdMat4E i j, trivial⟩

/-- Blok simetri operatörü `D_blk := E₀₀ + E₁₁ + E₂₂ = diag(1, 1, 1, 0)`. -/
def mat4BlockSym : matrix4Model.hdgSub := mat4E 0 0 + mat4E 1 1 + mat4E 2 2

/-- Stage 0 symmetry set: `S₀ = ∅` (commutant `= M_4(ℚ)`). -/
def mat4Sym0 : Set matrix4Model.hdgSub := ∅

/-- Stage 1 symmetry set: `S₁ = {D_blk}` (commutant `= M_3(ℚ) × ℚ`). -/
def mat4Sym1 : Set matrix4Model.hdgSub := {mat4BlockSym}

/-- Stage 2 symmetry set: `S₂ = {D_blk, E₀₀, E₁₁, E₂₂}` (commutant `= ℚ⁴`). -/
def mat4Sym2 : Set matrix4Model.hdgSub := {mat4BlockSym, mat4E 0 0, mat4E 1 1, mat4E 2 2}

private lemma mat4E_star (i j : Fin 4) : matrix4Model.hdgStar (mat4E i j) = mat4E j i := by
  apply Subtype.ext
  change (stdMat4E i j)ᵀ = stdMat4E j i
  apply Matrix.ext; intro r c
  simp [stdMat4E, and_comm]

lemma mat4Sym0_star : ∀ s ∈ mat4Sym0, matrix4Model.hdgStar s ∈ mat4Sym0 :=
  fun _ h ↦ h.elim

lemma mat4Sym1_star : ∀ s ∈ mat4Sym1, matrix4Model.hdgStar s ∈ mat4Sym1 := by
  rintro s rfl
  change matrix4Model.hdgStar (mat4E 0 0 + mat4E 1 1 + mat4E 2 2) = mat4BlockSym
  rw [map_add, map_add, mat4E_star, mat4E_star, mat4E_star]
  rfl

lemma mat4Sym2_star : ∀ s ∈ mat4Sym2, matrix4Model.hdgStar s ∈ mat4Sym2 := by
  rintro s (rfl | rfl | rfl | rfl)
  · left
    change matrix4Model.hdgStar (mat4E 0 0 + mat4E 1 1 + mat4E 2 2) = mat4BlockSym
    rw [map_add, map_add, mat4E_star, mat4E_star, mat4E_star]; rfl
  · right; left; exact mat4E_star 0 0
  · right; right; left; exact mat4E_star 1 1
  · right; right; right; exact mat4E_star 2 2

private lemma mat4E_diag_pres_right (k : Fin 4) :
    ∀ r ∈ matrix4Model.rightIdeal, mat4E k k * r ∈ matrix4Model.rightIdeal := by
  intro r hr j
  let R : Matrix (Fin 4) (Fin 4) ℚ := r.val
  have hr' : ∀ c : Fin 4, R 2 c = 0 ∧ R 3 c = 0 := hr
  refine ⟨?_, ?_⟩
  · change (stdMat4E k k * R) 2 j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l = 2
    · subst hl; rw [(hr' j).1, mul_zero]
    · have : stdMat4E k k 2 l = 0 := by
        simp only [stdMat4E, Matrix.of_apply]; split_ifs with h <;> [omega; rfl]
      rw [this, zero_mul]
  · change (stdMat4E k k * R) 3 j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l = 3
    · subst hl; rw [(hr' j).2, mul_zero]
    · have : stdMat4E k k 3 l = 0 := by
        simp only [stdMat4E, Matrix.of_apply]; split_ifs with h <;> [omega; rfl]
      rw [this, zero_mul]

private lemma mat4BlockSym_pres_right :
    ∀ r ∈ matrix4Model.rightIdeal, mat4BlockSym * r ∈ matrix4Model.rightIdeal := by
  intro r hr
  dsimp only [mat4BlockSym]
  rw [add_mul, add_mul]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (mat4E_diag_pres_right 0 r hr) (mat4E_diag_pres_right 1 r hr))
    (mat4E_diag_pres_right 2 r hr)

private lemma mat4Sym0_pres :
    ∀ s ∈ mat4Sym0, ∀ r ∈ matrix4Model.rightIdeal, s * r ∈ matrix4Model.rightIdeal :=
  fun _ h ↦ h.elim

private lemma mat4Sym1_pres :
    ∀ s ∈ mat4Sym1, ∀ r ∈ matrix4Model.rightIdeal, s * r ∈ matrix4Model.rightIdeal := by
  rintro s rfl; exact mat4BlockSym_pres_right

private lemma mat4Sym2_pres :
    ∀ s ∈ mat4Sym2, ∀ r ∈ matrix4Model.rightIdeal, s * r ∈ matrix4Model.rightIdeal := by
  rintro s (rfl | rfl | rfl | rfl)
  · exact mat4BlockSym_pres_right
  · exact mat4E_diag_pres_right 0
  · exact mat4E_diag_pres_right 1
  · exact mat4E_diag_pres_right 2

/-- **CONCRETE `M_4(ℚ)` 3-STAGE SYMMETRY REFINEMENT WITNESS (`matrix4SymmetryRefinementWitness`)**:
On the same `e_Ph = E₂₂ + E₃₃` (`tr(e_Ph) = 2`) with the symmetry chain `S₀ ⊆ S₁ ⊆ S₂`:
- **Stage 0 (`M_4(ℚ)`)**: `tr(z_Ph) = 0`, `tr(e_br) = 2`;
- **Stage 1 (`M_3(ℚ) × ℚ`)**: `tr(z_Ph) = 1`, `tr(e_br) = 1`;
- **Stage 2 (`ℚ⁴`)**: `tr(z_Ph) = 2`, `tr(e_br) = 0`! -/
theorem matrix4SymmetryRefinementWitness :
    let B₀ := matrix4Model.commutantConiveauStarAlgebra mat4Sym0 mat4Sym0_star
    let B₁ := matrix4Model.commutantConiveauStarAlgebra mat4Sym1 mat4Sym1_star
    let B₂ := matrix4Model.commutantConiveauStarAlgebra mat4Sym2 mat4Sym2_star
    B₀.hdgTr B₀.phantomIdempotent = 2 ∧
    B₀.hdgTr B₀.centralPhantomIdempotent = 0 ∧
    B₀.hdgTr B₀.bridgeablePhantomIdempotent = 2 ∧
    B₁.hdgTr B₁.phantomIdempotent = 2 ∧
    B₁.hdgTr B₁.centralPhantomIdempotent = 1 ∧
    B₁.hdgTr B₁.bridgeablePhantomIdempotent = 1 ∧
    B₂.hdgTr B₂.phantomIdempotent = 2 ∧
    B₂.hdgTr B₂.centralPhantomIdempotent = 2 ∧
    B₂.hdgTr B₂.bridgeablePhantomIdempotent = 0 := by
  intro B₀ B₁ B₂
  -- 1. Identify `matrix4Model.coniveauIdempotent = E₀₀ + E₁₁` and `tr(e_Ph) = 2`:
  let c0 : matrix4Model.hdgSub := mat4E 0 0 + mat4E 1 1
  have hc0_star : matrix4Model.hdgStar c0 = c0 := by
    dsimp only [c0]; rw [map_add, mat4E_star, mat4E_star]
  have hc0_sq : c0 * c0 = c0 := by
    apply Subtype.ext
    change (stdMat4E 0 0 + stdMat4E 1 1) * (stdMat4E 0 0 + stdMat4E 1 1) =
      stdMat4E 0 0 + stdMat4E 1 1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [stdMat4E, Matrix.add_apply, Matrix.mul_apply]
  have hc0_char : ∀ x : matrix4Model.hdgSub,
      x ∈ matrix4Model.rightIdeal ↔ ∃ a : matrix4Model.hdgSub, x = c0 * a := by
    intro x
    let M : Matrix (Fin 4) (Fin 4) ℚ := x.val
    constructor
    · intro hx
      refine ⟨x, Subtype.ext ?_⟩
      change M = (stdMat4E 0 0 + stdMat4E 1 1) * M
      apply Matrix.ext; intro i j
      fin_cases i
      · simp [stdMat4E, Matrix.mul_apply]
      · simp [stdMat4E, Matrix.mul_apply]
      · have h2 : M 2 j = 0 := (hx j).1
        simp [stdMat4E, Matrix.mul_apply, h2]
      · have h3 : M 3 j = 0 := (hx j).2
        simp [stdMat4E, Matrix.mul_apply, h3]
    · rintro ⟨a, rfl⟩ j
      let N : Matrix (Fin 4) (Fin 4) ℚ := a.val
      refine ⟨?_, ?_⟩
      · change ((stdMat4E 0 0 + stdMat4E 1 1) * N) 2 j = 0
        simp [stdMat4E, Matrix.mul_apply]
      · change ((stdMat4E 0 0 + stdMat4E 1 1) * N) 3 j = 0
        simp [stdMat4E, Matrix.mul_apply]
  have hc_eq : matrix4Model.coniveauIdempotent = c0 :=
    ((matrix4Model.rightIdealProj_spec matrix4Model.rightIdeal
      matrix4Model.rightIdeal_mul_right).2.2.2.2.2.2 c0 hc0_star hc0_sq hc0_char).symm
  have htr_A_ph : matrix4Model.hdgTr matrix4Model.phantomIdempotent = 2 := by
    have h1 := matrix4Model.trace_unit_eq_coniveau_add_phantom
    have htr1 : matrix4Model.hdgTr 1 = 4 := by
      change Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℚ) = 4
      simp [Matrix.trace]
    have htrc : matrix4Model.hdgTr matrix4Model.coniveauIdempotent = 2 := by
      rw [hc_eq]
      change Matrix.trace (stdMat4E 0 0 + stdMat4E 1 1) = 2
      simp [Matrix.trace, stdMat4E, Fin.sum_univ_four]; norm_num
    linarith
  have hcons0 := matrix4Model.commutant_phantomIdempotent_eq mat4Sym0 mat4Sym0_star mat4Sym0_pres
  have hcons1 := matrix4Model.commutant_phantomIdempotent_eq mat4Sym1 mat4Sym1_star mat4Sym1_pres
  have hcons2 := matrix4Model.commutant_phantomIdempotent_eq mat4Sym2 mat4Sym2_star mat4Sym2_pres
  have htr0_ph : B₀.hdgTr B₀.phantomIdempotent = 2 := hcons0.2.2.1.trans htr_A_ph
  have htr1_ph : B₁.hdgTr B₁.phantomIdempotent = 2 := hcons1.2.2.1.trans htr_A_ph
  have htr2_ph : B₂.hdgTr B₂.phantomIdempotent = 2 := hcons2.2.2.1.trans htr_A_ph
  -- 2. Stage 0 (`M_4(ℚ)`): `1 = E₀₀ + E₁₁ + E₂₀ E₀₂ + E₃₀ E₀₃ ∈ J₀`, so `z_Ph(B₀) = 0`:
  have h0_zP0 : B₀.centralPhantomIdempotent = 0 := by
    refine B₀.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.1.mpr ?_
    let mk0 : Fin 4 → Fin 4 → B₀.hdgSub := fun i j ↦
      ⟨stdMat4E i j, ⟨trivial, fun _ h ↦ h.elim⟩⟩
    have hR0 : ∀ j : Fin 4, mk0 0 j ∈ B₀.rightIdeal := fun j c ↦
      ⟨by change stdMat4E 0 j 2 c = 0; simp [stdMat4E],
       by change stdMat4E 0 j 3 c = 0; simp [stdMat4E]⟩
    have hR1 : mk0 1 1 ∈ B₀.rightIdeal := fun c ↦
      ⟨by change stdMat4E 1 1 2 c = 0; simp [stdMat4E],
       by change stdMat4E 1 1 3 c = 0; simp [stdMat4E]⟩
    have h1_eq : mk0 0 0 + mk0 1 1 + mk0 2 0 * mk0 0 2 + mk0 3 0 * mk0 0 3 = (1 : B₀.hdgSub) := by
      apply Subtype.ext
      change stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 0 * stdMat4E 0 2 +
        stdMat4E 3 0 * stdMat4E 0 3 = (1 : Matrix (Fin 4) (Fin 4) ℚ)
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [stdMat4E, Matrix.add_apply, Matrix.mul_apply]
    rw [← h1_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (B₀.rightIdeal_le_twoSidedConiveauIdeal (hR0 0))
      (B₀.rightIdeal_le_twoSidedConiveauIdeal hR1))
      (Submodule.subset_span ⟨mk0 2 0, mk0 0 2, hR0 2, rfl⟩))
      (Submodule.subset_span ⟨mk0 3 0, mk0 0 3, hR0 3, rfl⟩)
  have htr0_zP : B₀.hdgTr B₀.centralPhantomIdempotent = 0 := by rw [h0_zP0, map_zero]
  have htr0_eBr : B₀.hdgTr B₀.bridgeablePhantomIdempotent = 2 := by
    linarith [B₀.central_and_bridgeable_phantom_decomp.2.2.2.2.1.2.1]
  -- 3. Stage 1 (`M_3(ℚ) × ℚ`): `z_con(B₁) = D_blk` (`tr = 3`), so `tr(z_Ph(B₁)) = 1`:
  have hD_ent : ∀ r c : Fin 4, (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) r c =
      if r = c ∧ r ≠ 3 then (1 : ℚ) else 0 := by
    intro r c
    fin_cases r <;> fin_cases c <;> simp [stdMat4E]
  have hcomm_blk : ∀ (i j : Fin 4), i ≠ 3 → j ≠ 3 →
      stdMat4E i j * (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) =
      (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) * stdMat4E i j := by
    intro i j hi hj
    apply Matrix.ext; intro r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∑ k : Fin 4, stdMat4E i j r k *
        (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) k c = stdMat4E i j r c := by
      rw [Finset.sum_eq_single j]
      · rw [hD_ent j c]; simp only [stdMat4E, Matrix.of_apply]
        by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, Ne.symm, hj]
      · intro k _ hkj; simp [stdMat4E, hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hR : ∑ k : Fin 4, (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) r k *
        stdMat4E i j k c = stdMat4E i j r c := by
      rw [Finset.sum_eq_single i]
      · rw [hD_ent r i]; simp only [stdMat4E, Matrix.of_apply]
        by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, Ne.symm, hi]
      · intro k _ hki; simp [stdMat4E, hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hL, hR]
  let mk1 : ∀ (i j : Fin 4), i ≠ 3 → j ≠ 3 → B₁.hdgSub := fun i j hi hj ↦
    ⟨stdMat4E i j, ⟨trivial, fun s hs ↦ by
      rcases hs with rfl
      exact hcomm_blk i j hi hj⟩⟩
  let zBlk : B₁.hdgSub := mk1 0 0 (by decide) (by decide) +
    mk1 1 1 (by decide) (by decide) + mk1 2 2 (by decide) (by decide)
  have hzBlk_star : B₁.hdgStar zBlk = zBlk := by
    apply Subtype.ext
    change (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2)ᵀ =
      stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [stdMat4E]
  have hzBlk_sq : zBlk * zBlk = zBlk := by
    apply Subtype.ext
    change (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) *
      (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) =
      stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [stdMat4E, Matrix.add_apply, Matrix.mul_apply]
  have hzBlk_J1 : zBlk ∈ B₁.twoSidedConiveauIdeal := by
    have hR00 : mk1 0 0 (by decide) (by decide) ∈ B₁.rightIdeal := fun c ↦
      ⟨by change stdMat4E 0 0 2 c = 0; simp [stdMat4E],
       by change stdMat4E 0 0 3 c = 0; simp [stdMat4E]⟩
    have hR11 : mk1 1 1 (by decide) (by decide) ∈ B₁.rightIdeal := fun c ↦
      ⟨by change stdMat4E 1 1 2 c = 0; simp [stdMat4E],
       by change stdMat4E 1 1 3 c = 0; simp [stdMat4E]⟩
    have hR02 : mk1 0 2 (by decide) (by decide) ∈ B₁.rightIdeal := fun c ↦
      ⟨by change stdMat4E 0 2 2 c = 0; simp [stdMat4E],
       by change stdMat4E 0 2 3 c = 0; simp [stdMat4E]⟩
    have h22_eq : mk1 2 0 (by decide) (by decide) * mk1 0 2 (by decide) (by decide) =
        mk1 2 2 (by decide) (by decide) := by
      apply Subtype.ext
      change stdMat4E 2 0 * stdMat4E 0 2 = stdMat4E 2 2
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [stdMat4E, Matrix.mul_apply]
    dsimp only [zBlk]
    rw [← h22_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (B₁.rightIdeal_le_twoSidedConiveauIdeal hR00)
      (B₁.rightIdeal_le_twoSidedConiveauIdeal hR11))
      (Submodule.subset_span ⟨mk1 2 0 (by decide) (by decide),
        mk1 0 2 (by decide) (by decide), hR02, rfl⟩)
  have hB1_row3 : ∀ x : B₁.hdgSub, ∀ j : Fin 4, j ≠ 3 →
      (show Matrix (Fin 4) (Fin 4) ℚ from x.val) 3 j = 0 := by
    intro x j hj
    let M : Matrix (Fin 4) (Fin 4) ℚ := x.val
    have hcomm := x.prop.2 mat4BlockSym rfl
    have hent := congrFun (congrFun hcomm 3) j
    change (M * (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2)) 3 j =
      ((stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) * M) 3 j at hent
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    have hL : ∑ k : Fin 4, M 3 k * (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) k j = M 3 j := by
      rw [Finset.sum_eq_single j]
      · rw [hD_ent j j]; simp [hj]
      · intro k _ hkj; rw [hD_ent k j]; simp [hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hR : ∑ k : Fin 4, (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) 3 k * M k j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hD_ent 3 k]; simp
    rwa [hL, hR] at hent
  have hJ1_row3 : ∀ x ∈ B₁.twoSidedConiveauIdeal, ∀ j : Fin 4,
      (show Matrix (Fin 4) (Fin 4) ℚ from x.val) 3 j = 0 := by
    intro x hx
    refine Submodule.span_induction
      (p := fun y _ ↦ ∀ j : Fin 4, (show Matrix (Fin 4) (Fin 4) ℚ from y.val) 3 j = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, r, hr, rfl⟩ j
      let Ma : Matrix (Fin 4) (Fin 4) ℚ := a.val
      let Mr : Matrix (Fin 4) (Fin 4) ℚ := r.val
      change (Ma * Mr) 3 j = 0
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      have ha0 : Ma 3 0 = 0 := hB1_row3 a 0 (by decide)
      have ha1 : Ma 3 1 = 0 := hB1_row3 a 1 (by decide)
      have ha2 : Ma 3 2 = 0 := hB1_row3 a 2 (by decide)
      have hr3 : Mr 3 j = 0 := (hr j).2
      rw [ha0, ha1, ha2, hr3]; ring
    · intro _; rfl
    · intro u v _ _ hu hv j
      change (show Matrix (Fin 4) (Fin 4) ℚ from u.val) 3 j +
        (show Matrix (Fin 4) (Fin 4) ℚ from v.val) 3 j = 0
      rw [hu j, hv j, add_zero]
    · intro q u _ hu j
      change q * (show Matrix (Fin 4) (Fin 4) ℚ from u.val) 3 j = 0
      rw [hu j, mul_zero]
  have hzBlk_char : ∀ x : B₁.hdgSub,
      x ∈ B₁.twoSidedConiveauIdeal ↔ ∃ a : B₁.hdgSub, x = zBlk * a := by
    intro x
    constructor
    · intro hx
      refine ⟨x, Subtype.ext ?_⟩
      let M : Matrix (Fin 4) (Fin 4) ℚ := x.val
      change M = (stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2) * M
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      by_cases hi3 : i = 3
      · subst hi3
        have h3 : M 3 j = 0 := hJ1_row3 x hx j
        rw [h3]
        exact (Finset.sum_eq_zero fun k _ ↦ by rw [hD_ent 3 k]; simp).symm
      · rw [Finset.sum_eq_single i]
        · rw [hD_ent i i]; simp [hi3]
        · intro k _ hki; rw [hD_ent i k]; simp [Ne.symm hki]
        · intro h; exact (h (Finset.mem_univ i)).elim
    · rintro ⟨a, rfl⟩; exact B₁.twoSidedConiveauIdeal_mul_right a hzBlk_J1
  have hzCon1_eq : B₁.centralConiveauIdempotent = zBlk :=
    ((B₁.rightIdealProj_spec B₁.twoSidedConiveauIdeal
      B₁.twoSidedConiveauIdeal_mul_right).2.2.2.2.2.2 zBlk hzBlk_star hzBlk_sq hzBlk_char).symm
  have htr1_zP : B₁.hdgTr B₁.centralPhantomIdempotent = 1 := by
    let M1 : Matrix (Fin 4) (Fin 4) ℚ := B₁.centralConiveauIdempotent.val
    change Matrix.trace ((1 : Matrix (Fin 4) (Fin 4) ℚ) - M1) = 1
    have hM1 : M1 = stdMat4E 0 0 + stdMat4E 1 1 + stdMat4E 2 2 := congrArg Subtype.val hzCon1_eq
    rw [hM1]
    simp [Matrix.trace, stdMat4E, Fin.sum_univ_four]; norm_num
  have htr1_eBr : B₁.hdgTr B₁.bridgeablePhantomIdempotent = 1 := by
    linarith [B₁.central_and_bridgeable_phantom_decomp.2.2.2.2.1.2.1]
  -- 4. Stage 2 (`ℚ⁴`): every `x ∈ B₂.hdgSub` is diagonal, hence `B₂.hdgSub` is commutative!
  let mat2Val : B₂.hdgSub → Matrix (Fin 4) (Fin 4) ℚ := fun x ↦ x.val
  have hB2_diag : ∀ (x : B₂.hdgSub) (i j : Fin 4), i ≠ j → mat2Val x i j = 0 := by
    intro x i j hij
    have hEk : ∀ (k : Fin 4), mat4E k k ∈ mat4Sym2 → (i = k ∨ j = k) → mat2Val x i j = 0 := by
      intro k hk hijk
      have hcomm := x.prop.2 (mat4E k k) hk
      have hent := congrFun (congrFun hcomm i) j
      change (mat2Val x * stdMat4E k k) i j = (stdMat4E k k * mat2Val x) i j at hent
      rw [Matrix.mul_apply, Matrix.mul_apply] at hent
      have hL : ∑ l : Fin 4, mat2Val x i l * stdMat4E k k l j =
          if j = k then mat2Val x i j else 0 := by
        rw [Finset.sum_eq_single k]
        · simp only [stdMat4E, Matrix.of_apply]
          by_cases hjk : j = k <;> simp [hjk]
        · intro l _ hlk; simp [stdMat4E, hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hR : ∑ l : Fin 4, stdMat4E k k i l * mat2Val x l j =
          if i = k then mat2Val x i j else 0 := by
        rw [Finset.sum_eq_single k]
        · simp only [stdMat4E, Matrix.of_apply]
          by_cases hik : i = k <;> simp [hik]
        · intro l _ hlk; simp [stdMat4E, hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hL, hR] at hent
      rcases hijk with rfl | rfl
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hij h.symm).elim)] at hent
        exact hent.symm
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)] at hent
        exact hent
    fin_cases i
    · exact hEk 0 (Or.inr (Or.inl rfl)) (Or.inl rfl)
    · exact hEk 1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
    · exact hEk 2 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
    · fin_cases j
      · exact hEk 0 (Or.inr (Or.inl rfl)) (Or.inr rfl)
      · exact hEk 1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr rfl)
      · exact hEk 2 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr rfl)
      · exact (hij rfl).elim
  have hB2_comm : ∀ x y : B₂.hdgSub, x * y = y * x := by
    intro x y
    apply Subtype.ext
    change mat2Val x * mat2Val y = mat2Val y * mat2Val x
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; exact mul_comm _ _
      · rw [hB2_diag x i k hik, hB2_diag y i k hik, zero_mul, zero_mul]
    · have hl : ∑ k : Fin 4, mat2Val x i k * mat2Val y k j = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; rw [hB2_diag y i j hij, mul_zero]
          · rw [hB2_diag x i k hik, zero_mul]
      have hr : ∑ k : Fin 4, mat2Val y i k * mat2Val x k j = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; rw [hB2_diag x i j hij, mul_zero]
          · rw [hB2_diag y i k hik, zero_mul]
      rw [hl, hr]
  have hB2_eBr0 : B₂.bridgeablePhantomIdempotent = 0 :=
    (B₂.bridgeablePhantom_eq_zero_of_commutative hB2_comm).1
  have htr2_eBr : B₂.hdgTr B₂.bridgeablePhantomIdempotent = 0 := by rw [hB2_eBr0, map_zero]
  have htr2_zP : B₂.hdgTr B₂.centralPhantomIdempotent = 2 := by
    linarith [B₂.central_and_bridgeable_phantom_decomp.2.2.2.2.1.2.1]
  exact ⟨htr0_ph, htr0_zP, htr0_eBr, htr1_ph, htr1_zP, htr1_eBr, htr2_ph, htr2_zP, htr2_eBr⟩

end Matrix4SymmetryRefinement

end HodgeConjecture.DefectAlgebra
